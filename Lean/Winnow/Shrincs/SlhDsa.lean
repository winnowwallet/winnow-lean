import Winnow.Shrincs.Xmss
import Winnow.Shrincs.Fors

/-! # BIP SHRINCS SLH-DSA stateless signing and verification

Port of `slh_dsa_digest_message`, `slh_dsa_sign`, and `slh_dsa_verify` from
`impl/shrincs.py` (SLH-DSA Algorithms 22 and 24). -/

namespace Winnow.Shrincs

/-- Derives `(forsDigest, treeIndex, leafIndex)` from `(r, pkSeed, slRoot, message)` under `H_msg_sl`. -/
def slhDsaDigestMessage (r pkSeed slRoot message : ByteArray) : ByteArray × UInt64 × UInt32 :=
  let digest := H_msg_sl r pkSeed slRoot message
  let forsDigest := digest.extract 0 FORS_DIGEST_SIZE
  let treeIndexDigest := digest.extract FORS_DIGEST_SIZE (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE)
  let leafIndexDigest := digest.extract (FORS_DIGEST_SIZE + SPHX_DIGEST_TREE_INDEX_SIZE) SPHX_DIGEST_PREFIX_SIZE
  let treeIndex : UInt64 := (fromBytesBE treeIndexDigest % (1 <<< SPHX_TREE_INDEX_BITS)).toUInt64
  let leafIndex : UInt32 := (fromBytesBE leafIndexDigest % (1 <<< SPHX_XMSS_HEIGHT)).toUInt32
  (forsDigest, treeIndex, leafIndex)

/-- SLH-DSA stateless signing (`slh_dsa_sign`).
Precondition: `ctx.size ≤ 255`. When `optRand` is `none`, uses `pkSeed` (deterministic mode). -/
def slhDsaSign (message ctx skSeed skPrf pkSeed slRoot : ByteArray) (optRand : Option ByteArray) : ByteArray :=
  let contextualizedMsg := ⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ message
  let rand := optRand.getD pkSeed
  let r := PRF_msg_sl skPrf rand contextualizedMsg
  let (forsDigest, treeIndex, leafIndex) := slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
  let seed := SeedMidstate.ofPkSeed pkSeed
  let forsSig := forsSignWith seed forsDigest skSeed 0 treeIndex leafIndex
  let forsPk := forsPubkeyFromSigWith seed forsSig forsDigest 0 treeIndex leafIndex
  let htSig := hypertreeSignWith seed forsPk skSeed treeIndex leafIndex
  r ++ forsSig ++ htSig

/-- SLH-DSA stateless verification (`slh_dsa_verify`). -/
def slhDsaVerify (message signature ctx pkSeed slRoot : ByteArray) : Bool :=
  if signature.size != SPHX_SIGNATURE_SIZE then
    false
  else
    let contextualizedMsg := ⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ message
    let r := signature.extract 0 16
    let forsSig := signature.extract 16 (16 + FORS_SIGNATURE_SIZE)
    let htSig := signature.extract (16 + FORS_SIGNATURE_SIZE) SPHX_SIGNATURE_SIZE
    let (forsDigest, treeIndex, leafIndex) := slhDsaDigestMessage r pkSeed slRoot contextualizedMsg
    let seed := SeedMidstate.ofPkSeed pkSeed
    let forsPk := forsPubkeyFromSigWith seed forsSig forsDigest 0 treeIndex leafIndex
    hypertreeVerifyWith seed forsPk htSig treeIndex leafIndex slRoot

end Winnow.Shrincs
