import Winnow.Shrincs.Hash

/-! # BIP SHRINCS FORS (Forest of Random Subsets) algorithms

Port of `fors_sk_gen`, `fors_node`, `fors_sign`, and `fors_pubkey_from_sig` from
`impl/shrincs.py` (SLH-DSA Algorithms 14–17). -/

namespace Winnow.Shrincs

/-- Derives a secret 16-byte FORS leaf preimage using a cached `SeedMidstate`. -/
@[inline] def forsSkGenWith (seed : SeedMidstate) (skSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex nodeIndex : UInt32) : ByteArray :=
  PRFWith seed skSeed (.fors { height := layer, index := treeAddress, keypairIndex, treeIndex := nodeIndex })

/-- FORS secret preimage generation (`fors_sk_gen`). -/
def forsSkGen (skSeed pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex nodeIndex : UInt32) : ByteArray :=
  forsSkGenWith (SeedMidstate.ofPkSeed pkSeed) skSeed layer treeAddress keypairIndex nodeIndex

/-- Recursively computes the FORS node at `(nodeIndex, nodeHeight)` using a cached `SeedMidstate`. -/
def forsNodeWith (seed : SeedMidstate) (skSeed : ByteArray) (nodeIndex : UInt32) (nodeHeight : Nat)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  match nodeHeight with
  | 0 =>
    let preimage := forsSkGenWith seed skSeed layer treeAddress keypairIndex nodeIndex
    FWith seed
      (.forsTree { height := layer, index := treeAddress, keypairIndex, treeHeight := 0, treeIndex := nodeIndex })
      preimage
  | h + 1 =>
    let lchildIdx := nodeIndex <<< 1
    let lchild := forsNodeWith seed skSeed lchildIdx h layer treeAddress keypairIndex
    let rchild := forsNodeWith seed skSeed (lchildIdx + 1) h layer treeAddress keypairIndex
    HWith seed
      (.forsTree { height := layer, index := treeAddress, keypairIndex, treeHeight := (h + 1).toUInt32, treeIndex := nodeIndex })
      (lchild ++ rchild)

/-- FORS internal node computation (`fors_node`). -/
def forsNode (skSeed : ByteArray) (nodeIndex : UInt32) (nodeHeight : Nat) (pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  forsNodeWith (SeedMidstate.ofPkSeed pkSeed) skSeed nodeIndex nodeHeight layer treeAddress keypairIndex

/-- FORS signing using a cached `SeedMidstate`. -/
def forsSignWith (seed : SeedMidstate) (messageDigest skSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray := Id.run do
  let indexSet := base2b messageDigest SPHX_FORS_HEIGHT SPHX_FORS_COUNT
  let treeSize : Nat := 1 <<< SPHX_FORS_HEIGHT
  let mut out := ByteArray.emptyWithCapacity FORS_SIGNATURE_SIZE
  for i in [0:SPHX_FORS_COUNT] do
    let idx := indexSet[i]?.getD 0
    let treeIndex : UInt32 := (i * treeSize + idx).toUInt32
    let preimage := forsSkGenWith seed skSeed layer treeAddress keypairIndex treeIndex
    out := out ++ preimage
    for j in [0:SPHX_FORS_HEIGHT] do
      let siblingIndex := (treeIndex >>> j.toUInt32) ^^^ 1
      out := out ++ forsNodeWith seed skSeed siblingIndex j layer treeAddress keypairIndex
  return out

/-- FORS signing (`fors_sign`). -/
def forsSign (messageDigest skSeed pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  forsSignWith (SeedMidstate.ofPkSeed pkSeed) messageDigest skSeed layer treeAddress keypairIndex

/-- FORS public key recovery from signature using a cached `SeedMidstate`. -/
def forsPubkeyFromSigWith (seed : SeedMidstate) (signature messageDigest : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray := Id.run do
  let indexSet := base2b messageDigest SPHX_FORS_HEIGHT SPHX_FORS_COUNT
  let treeSize : Nat := 1 <<< SPHX_FORS_HEIGHT
  let treeSigStride : Nat := 16 * (SPHX_FORS_HEIGHT + 1)
  let mut roots := ByteArray.emptyWithCapacity (SPHX_FORS_COUNT * 16)
  for i in [0:SPHX_FORS_COUNT] do
    let sigOffset := i * treeSigStride
    let preimage := signature.extract sigOffset (sigOffset + 16)
    let idx := indexSet[i]?.getD 0
    let treeIndex : UInt32 := (i * treeSize + idx).toUInt32
    let mut node := FWith seed
      (.forsTree { height := layer, index := treeAddress, keypairIndex, treeHeight := 0, treeIndex })
      preimage
    for j in [0:SPHX_FORS_HEIGHT] do
      let parent : ForsTree := {
        height := layer
        index := treeAddress
        keypairIndex
        treeHeight := (j + 1).toUInt32
        treeIndex := treeIndex >>> (j + 1).toUInt32
      }
      let sibOffset := sigOffset + 16 * (j + 1)
      let sibling := signature.extract sibOffset (sibOffset + 16)
      if ((treeIndex >>> j.toUInt32) &&& 1) == 1 then
        node := HWith seed (.forsTree parent) (sibling ++ node)
      else
        node := HWith seed (.forsTree parent) (node ++ sibling)
    roots := roots ++ node
  return T_kWith seed { height := layer, index := treeAddress, keypairIndex } roots

/-- FORS public key recovery (`fors_pubkey_from_sig`). -/
def forsPubkeyFromSig (signature messageDigest pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  forsPubkeyFromSigWith (SeedMidstate.ofPkSeed pkSeed) signature messageDigest layer treeAddress keypairIndex

end Winnow.Shrincs
