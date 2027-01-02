import PqcCt.Shrincs.Wots

/-! # BIP SHRINCS stateless XMSS and Hypertree algorithms

Port of `xmss_node`, `xmss_sign`, `xmss_pubkey_from_sig`, `hypertree_sign`, and
`hypertree_verify` from `impl/shrincs.py` (SLH-DSA Algorithms 9–13). -/

namespace PqcCt.Shrincs

/-! ## XMSS (stateless path) -/

/-- Recursively computes the XMSS node at `(nodeIndex, nodeHeight)` using a cached `SeedMidstate`. -/
def xmssNodeWith (seed : SeedMidstate) (skSeed : ByteArray) (nodeIndex : UInt32) (nodeHeight : Nat)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray :=
  match nodeHeight with
  | 0 => wotsTwPubkeyGenWith seed skSeed layer treeAddress nodeIndex
  | h + 1 =>
    let lchildIdx := nodeIndex <<< 1
    let lchild := xmssNodeWith seed skSeed lchildIdx h layer treeAddress
    let rchild := xmssNodeWith seed skSeed (lchildIdx + 1) h layer treeAddress
    HWith seed
      (.xmss { height := layer, index := treeAddress, treeHeight := (h + 1).toUInt32, treeIndex := nodeIndex })
      (lchild ++ rchild)

/-- XMSS internal node computation (`xmss_node`). -/
def xmssNode (skSeed : ByteArray) (nodeIndex : UInt32) (nodeHeight : Nat) (pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray :=
  xmssNodeWith (SeedMidstate.ofPkSeed pkSeed) skSeed nodeIndex nodeHeight layer treeAddress

/-- XMSS signing using a cached `SeedMidstate`. -/
def xmssSignWith (seed : SeedMidstate) (message skSeed : ByteArray) (keypairIndex : UInt32)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray := Id.run do
  let wotsSig := wotsTwSignWith seed message skSeed layer treeAddress keypairIndex
  let mut out := ByteArray.emptyWithCapacity SPHX_XMSS_SIGNATURE_SIZE
  out := out ++ wotsSig
  for j in [0:SPHX_XMSS_HEIGHT] do
    let siblingIndex := (keypairIndex >>> j.toUInt32) ^^^ 1
    out := out ++ xmssNodeWith seed skSeed siblingIndex j layer treeAddress
  return out

/-- XMSS signing (`xmss_sign`). -/
def xmssSign (message skSeed : ByteArray) (keypairIndex : UInt32) (pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray :=
  xmssSignWith (SeedMidstate.ofPkSeed pkSeed) message skSeed keypairIndex layer treeAddress

/-- XMSS root recovery from signature using a cached `SeedMidstate`. -/
def xmssPubkeyFromSigWith (seed : SeedMidstate) (keypairIndex : UInt32) (signature message : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray := Id.run do
  let wotsSig := signature.extract 0 WOTS_TW_CHAINS_SIZE
  let xmssAuth := signature.extract WOTS_TW_CHAINS_SIZE SPHX_XMSS_SIGNATURE_SIZE
  let mut node := wotsTwPubkeyFromSigWith seed wotsSig message layer treeAddress keypairIndex
  for k in [0:SPHX_XMSS_HEIGHT] do
    let parent : XmssTree := {
      height := layer
      index := treeAddress
      treeHeight := (k + 1).toUInt32
      treeIndex := keypairIndex >>> (k + 1).toUInt32
    }
    let sibling := xmssAuth.extract (k * 16) ((k + 1) * 16)
    if ((keypairIndex >>> k.toUInt32) &&& 1) == 1 then
      node := HWith seed (.xmss parent) (sibling ++ node)
    else
      node := HWith seed (.xmss parent) (node ++ sibling)
  return node

/-- XMSS root recovery (`xmss_pubkey_from_sig`). -/
def xmssPubkeyFromSig (keypairIndex : UInt32) (signature message pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) : ByteArray :=
  xmssPubkeyFromSigWith (SeedMidstate.ofPkSeed pkSeed) keypairIndex signature message layer treeAddress

/-! ## Hypertree (stateless path) -/

private def hypertreeSignGo (seed : SeedMidstate) (skSeed : ByteArray) (leafMask : UInt64)
    (j rem : Nat) (msg : ByteArray) (curTree : UInt64) (curLeaf : UInt32) (out : ByteArray) :
    ByteArray :=
  match rem with
  | 0 => out
  | r + 1 =>
    let layer := j.toUInt8
    let layerSig := xmssSignWith seed msg skSeed curLeaf layer curTree
    let nextMsg := xmssPubkeyFromSigWith seed curLeaf layerSig msg layer curTree
    let nextLeaf := (curTree &&& leafMask).toUInt32
    let nextTree := curTree >>> SPHX_XMSS_HEIGHT.toUInt64
    hypertreeSignGo seed skSeed leafMask (j + 1) r nextMsg nextTree nextLeaf (out ++ layerSig)

/-- Hypertree signing using a cached `SeedMidstate`. -/
def hypertreeSignWith (seed : SeedMidstate) (message skSeed : ByteArray)
    (treeIndex : UInt64) (leafIndex : UInt32) : ByteArray :=
  let leafMask : UInt64 := (1 <<< SPHX_XMSS_HEIGHT.toUInt64) - 1
  hypertreeSignGo seed skSeed leafMask 0 SPHX_LAYER_COUNT message treeIndex leafIndex
    (ByteArray.emptyWithCapacity HYPERTREE_SIGNATURE_SIZE)

/-- Hypertree signing (`hypertree_sign`). -/
def hypertreeSign (message skSeed pkSeed : ByteArray) (treeIndex : UInt64) (leafIndex : UInt32) : ByteArray :=
  hypertreeSignWith (SeedMidstate.ofPkSeed pkSeed) message skSeed treeIndex leafIndex

/-- Hypertree verification using a cached `SeedMidstate`. -/
def hypertreeVerifyWith (seed : SeedMidstate) (message signature : ByteArray)
    (treeIndex : UInt64) (leafIndex : UInt32) (slRoot : ByteArray) : Bool := Id.run do
  let leafMask : UInt64 := (1 <<< SPHX_XMSS_HEIGHT.toUInt64) - 1
  let mut msg := message
  let mut curTree := treeIndex
  let mut curLeaf := leafIndex
  for j in [0:SPHX_LAYER_COUNT] do
    let layer := j.toUInt8
    let layerSig := signature.extract (j * SPHX_XMSS_SIGNATURE_SIZE) ((j + 1) * SPHX_XMSS_SIGNATURE_SIZE)
    msg := xmssPubkeyFromSigWith seed curLeaf layerSig msg layer curTree
    curLeaf := (curTree &&& leafMask).toUInt32
    curTree := curTree >>> SPHX_XMSS_HEIGHT.toUInt64
  return msg == slRoot

/-- Hypertree verification (`hypertree_verify`). -/
def hypertreeVerify (message signature pkSeed : ByteArray)
    (treeIndex : UInt64) (leafIndex : UInt32) (slRoot : ByteArray) : Bool :=
  hypertreeVerifyWith (SeedMidstate.ofPkSeed pkSeed) message signature treeIndex leafIndex slRoot

end PqcCt.Shrincs
