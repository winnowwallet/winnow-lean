import Winnow.Shrincs.SlhDsa
import Winnow.Shrincs.Fxmss
import Winnow.Shrincs.State

/-! # BIP SHRINCS top-level key generation, signing, and verification

Port of `shrincs_keygen`, `shrincs_pubkey_from_seckey`, `shrincs_sign`, and `shrincs_verify`
from `impl/shrincs.py`. -/

namespace Winnow.Shrincs

/-- Generates an 82-byte SHRINCS secret key and 48-byte SHRINCS public key from a 48-byte `seed`
and a 2-byte `sfStructure` (`shrincs_keygen`). -/
def keygen (seed sfStructure : ByteArray) : Except ShrincsError (ByteArray × ByteArray) := do
  if seed.size != SHRINCS_SEED_SIZE then
    .error (.invalidSeedLength seed.size)
  else
    let (treeShape, treeDepth) ← parseFxmssStructure sfStructure
    let skSeed := seed.extract 0 16
    let skPrf := seed.extract 16 32
    let pkSeed := seed.extract 32 48
    let seedCtx := SeedMidstate.ofPkSeed pkSeed
    let slRoot := xmssNodeWith seedCtx skSeed 0 SPHX_XMSS_HEIGHT (SPHX_LAYER_COUNT - 1).toUInt8 0
    let sfRoot := fxmssNodeWith seedCtx skSeed 0 FXMSS_HEIGHT_U8 treeShape treeDepth
    let seckey := skSeed ++ skPrf ++ pkSeed ++ slRoot ++ sfStructure ++ sfRoot
    let pubkey := pkSeed ++ slRoot ++ sfRoot
    return (seckey, pubkey)

/-- Extracts the 48-byte public key (`pk_seed || sl_root || sf_root`) from an 82-byte SHRINCS secret key
(`shrincs_pubkey_from_seckey`). -/
def pubkeyFromSeckey (seckey : ByteArray) : ByteArray :=
  seckey.extract 32 64 ++ seckey.extract 66 82

/-- Signs `message` under context `ctx` with an 82-byte SHRINCS secret key (`shrincs_sign`).
Uses the compact stateful FXMSS path when `stateCtr` selects a valid leaf, or falls back to
the stateless SLH-DSA path when `stateCtr` is `none` or past the tree's stateful budget. -/
def sign (message ctx seckey : ByteArray) (stateCtr : Option UInt64)
    (optRand : Option ByteArray := none) : Except ShrincsError ByteArray := do
  if ctx.size > SHRINCS_MAX_CTX_SIZE then
    .error .contextTooLong
  else if seckey.size != SHRINCS_SECKEY_SIZE then
    .error (.invalidSeckeyLength seckey.size)
  else
    if let some r := optRand then
      if r.size != 16 then
        return ← .error (.invalidOptRandLength r.size)
    let skSeed := seckey.extract 0 16
    let skPrf := seckey.extract 16 32
    let pkSeed := seckey.extract 32 48
    let slRoot := seckey.extract 48 64
    let sfStructure := seckey.extract 64 66
    let sfRoot := seckey.extract 66 82
    let (treeShape, treeDepth) ← parseFxmssStructure sfStructure
    match sfLeafSelect sfStructure stateCtr with
    | none =>
      -- Stateless SLH-DSA path, bound to `sfRoot`.
      return ⟨#[FXMSS_HEIGHT_U8]⟩ ++ slhDsaSign (sfRoot ++ message) ctx skSeed skPrf pkSeed slRoot optRand
    | some (leafIndex, leafHeight) =>
      -- Stateful FXMSS path, bound to `ctx` and `slRoot`.
      let boundMessage := ⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ slRoot ++ message
      let r := PRF_msg_sf skPrf pkSeed leafHeight leafIndex boundMessage
      let messageDigest := H_msg_sf r pkSeed sfRoot leafHeight leafIndex boundMessage
      let fxmssSig ← fxmssSign messageDigest skSeed leafIndex leafHeight pkSeed treeShape treeDepth
      let leafDepth := FXMSS_HEIGHT - leafHeight.toNat
      let leafIndexWidth := ceildiv (min leafDepth FXMSS_INDEX_BITS) 8
      let leafIndexBytes := toBytesBE leafIndex.toNat leafIndexWidth
      return ⟨#[leafHeight]⟩ ++ r ++ leafIndexBytes ++ fxmssSig

/-- Verifies a stateful or stateless SHRINCS `signature` on `message` under `ctx` and 48-byte `pubkey`
(`shrincs_verify`). Returns `false` for invalid lengths, oversized contexts, or failed verification. -/
def verify (message signature ctx pubkey : ByteArray) : Bool :=
  if ctx.size > SHRINCS_MAX_CTX_SIZE then
    false
  else if pubkey.size != SHRINCS_PUBKEY_SIZE then
    false
  else if hsig : signature.size = 0 then
    false
  else
    let pkSeed := pubkey.extract 0 16
    let slRoot := pubkey.extract 16 32
    let sfRoot := pubkey.extract 32 48
    let indicator := signature[0]'(by omega)
    if indicator == FXMSS_HEIGHT_U8 then
      slhDsaVerify (sfRoot ++ message) (signature.extract 1 signature.size) ctx pkSeed slRoot
    else
      if signature.size < SHRINCS_SF_SIGNATURE_SIZE_MIN || signature.size > SHRINCS_SF_SIGNATURE_SIZE_MAX then
        false
      else
        let r := signature.extract 1 17
        let leafHeight := indicator
        let leafDepth := FXMSS_HEIGHT - leafHeight.toNat
        let leafIndexSize := ceildiv (min leafDepth FXMSS_INDEX_BITS) 8
        let leafIndexNat := fromBytesBE (signature.extract 17 (17 + leafIndexSize))
        if leafDepth < FXMSS_INDEX_BITS && leafIndexNat ≥ (1 <<< leafDepth) then
          false
        else
          let leafIndex := leafIndexNat.toUInt64
          let fxmssSig := signature.extract (17 + leafIndexSize) signature.size
          if fxmssSig.size != 2 + WOTS_C_CHAINS_SIZE + leafDepth * 16 then
            false
          else
            let boundMessage := ⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ slRoot ++ message
            let messageDigest := H_msg_sf r pkSeed sfRoot leafHeight leafIndex boundMessage
            match fxmssPubkeyFromSig leafIndex leafHeight fxmssSig messageDigest pkSeed with
            | none => false
            | some root => root == sfRoot

end Winnow.Shrincs
