import Winnow.Shrincs.Wots

/-! # BIP SHRINCS FXMSS (Flexible XMSS: UXMSS and BXMSS) algorithms

Port of `fxmss_node`, `fxmss_sign`, and `fxmss_pubkey_from_sig` from `impl/shrincs.py`.
Uses `shrU64` (returning `0` for `shift ≥ 64`) rather than Lean's mod-64 `UInt64.shiftRight`,
ensuring exact parity with Python for deep UXMSS trees (`leaf_depth ≥ 64`, up to depth `255`). -/

namespace Winnow.Shrincs

/-- Exact logical right shift of a `UInt64` by a `Nat` count (`0` when `shift ≥ 64`). -/
@[inline] def shrU64 (x : UInt64) (shift : Nat) : UInt64 :=
  if shift ≥ 64 then 0 else x >>> shift.toUInt64

/-- Structurally recursive FXMSS subtree computation bounded by remaining depth `fuel`. -/
def fxmssNodeGo (seed : SeedMidstate) (skSeed : ByteArray) (treeShape treeDepth : UInt8)
    (nodeIndex : UInt64) (nodeHeight : UInt8) : Nat → ByteArray
  | 0 => wotsCPubkeyGenWith seed skSeed nodeHeight nodeIndex treeShape treeDepth
  | fuel + 1 =>
    if treeShape == FXMSS_SHAPE_UNBALANCED && nodeIndex == 1 then
      wotsCPubkeyGenWith seed skSeed nodeHeight nodeIndex treeShape treeDepth
    else
      let lchildIdx := nodeIndex <<< 1
      let childHeight := nodeHeight - 1
      let lchild := fxmssNodeGo seed skSeed treeShape treeDepth lchildIdx childHeight fuel
      let rchild := fxmssNodeGo seed skSeed treeShape treeDepth (lchildIdx + 1) childHeight fuel
      HWith seed (.fxmss { height := nodeHeight, index := nodeIndex }) (lchild ++ rchild)

/-- FXMSS node computation using a cached `SeedMidstate`. -/
def fxmssNodeWith (seed : SeedMidstate) (skSeed : ByteArray) (nodeIndex : UInt64)
    (nodeHeight : UInt8) (treeShape treeDepth : UInt8) : ByteArray :=
  let nodeDepth := FXMSS_HEIGHT - nodeHeight.toNat
  let fuel := treeDepth.toNat - nodeDepth
  fxmssNodeGo seed skSeed treeShape treeDepth nodeIndex nodeHeight fuel

/-- FXMSS internal node computation (`fxmss_node`). -/
def fxmssNode (skSeed : ByteArray) (nodeIndex : UInt64) (nodeHeight : UInt8) (pkSeed : ByteArray)
    (treeShape treeDepth : UInt8) : ByteArray :=
  fxmssNodeWith (SeedMidstate.ofPkSeed pkSeed) skSeed nodeIndex nodeHeight treeShape treeDepth

/-- FXMSS signing using a cached `SeedMidstate`. -/
def fxmssSignWith (seed : SeedMidstate) (messageDigest skSeed : ByteArray)
    (leafIndex : UInt64) (leafHeight : UInt8) (treeShape treeDepth : UInt8) :
    Except ShrincsError ByteArray := do
  let leafDepth := FXMSS_HEIGHT - leafHeight.toNat
  let wotsSig ← wotsCSignWith seed messageDigest skSeed leafHeight leafIndex treeShape treeDepth
  let mut out := ByteArray.emptyWithCapacity (2 + WOTS_C_CHAINS_SIZE + 16 * leafDepth)
  out := out ++ wotsSig
  for level in [0:leafDepth] do
    let siblingIndex := (shrU64 leafIndex level) ^^^ 1
    let siblingHeight := UInt8.ofNat (leafHeight.toNat + level)
    out := out ++ fxmssNodeWith seed skSeed siblingIndex siblingHeight treeShape treeDepth
  return out

/-- FXMSS signing (`fxmss_sign`). -/
def fxmssSign (messageDigest skSeed : ByteArray) (leafIndex : UInt64) (leafHeight : UInt8)
    (pkSeed : ByteArray) (treeShape treeDepth : UInt8) : Except ShrincsError ByteArray :=
  fxmssSignWith (SeedMidstate.ofPkSeed pkSeed) messageDigest skSeed leafIndex leafHeight treeShape treeDepth

/-- FXMSS root recovery from signature using a cached `SeedMidstate`. -/
def fxmssPubkeyFromSigWith (seed : SeedMidstate) (leafIndex : UInt64) (leafHeight : UInt8)
    (signature messageDigest : ByteArray) : Option ByteArray := Id.run do
  let leafDepth := FXMSS_HEIGHT - leafHeight.toNat
  if signature.size != 2 + WOTS_C_CHAINS_SIZE + 16 * leafDepth then return none
  let wotsSig := signature.extract 0 (2 + WOTS_C_CHAINS_SIZE)
  let xmssAuth := signature.extract (2 + WOTS_C_CHAINS_SIZE) signature.size
  let some initNode := wotsCPubkeyFromSigWith seed wotsSig messageDigest leafHeight leafIndex
    | return none
  let mut node := initNode
  for level in [0:leafDepth] do
    let ancestorIndex := shrU64 leafIndex level
    let parent : FxmssTree := {
      height := UInt8.ofNat (leafHeight.toNat + level + 1)
      index := ancestorIndex >>> 1
    }
    let sibling := xmssAuth.extract (level * 16) ((level + 1) * 16)
    if (ancestorIndex &&& 1) == 0 then
      node := HWith seed (.fxmss parent) (node ++ sibling)
    else
      node := HWith seed (.fxmss parent) (sibling ++ node)
  return some node

/-- FXMSS root recovery (`fxmss_pubkey_from_sig`). -/
def fxmssPubkeyFromSig (leafIndex : UInt64) (leafHeight : UInt8)
    (signature messageDigest pkSeed : ByteArray) : Option ByteArray :=
  fxmssPubkeyFromSigWith (SeedMidstate.ofPkSeed pkSeed) leafIndex leafHeight signature messageDigest

end Winnow.Shrincs
