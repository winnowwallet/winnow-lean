import Secp.Sha256
import Winnow.Shrincs.Address

/-! # BIP SHRINCS tweaked hash functions, PRFs, and SHA-256 midstate caching

Implements `hmac_sha256`, `T_sl`, `T_sf`, `T_k`, `F`, `H`, `H_grind`, `PRF`,
`H_msg_sl`, `H_msg_sf`, `PRF_msg_sl`, and `PRF_msg_sf` over `Secp.Sha256`.

Every tweaked hash prefixes its SHA-256 input with the 64-byte block `pk_seed || zeros(48)`.
`SeedMidstate` caches the SHA-256 compression state after that first block, halving SHA-256
compressions across `F`, `H`, `PRF`, `H_grind`, `T_sl`, `T_sf`, and `T_k`. -/

namespace Winnow.Shrincs

private def zeros4 : ByteArray := zeros 4
private def zeros8 : ByteArray := zeros 8
private def zeros48 : ByteArray := zeros 48
private def ff48 : ByteArray := replicateByte 0xFF 48

-- Precomputed SHA-256 padding + 8-byte big-endian bit-length tails for fixed single-block suffixes
-- following the 64-byte `pk_seed || zeros(48)` block:
--   suffix 38 bytes -> total 102 bytes (816 bits = 0x0330): 0x80 + 17 zeros + length (26 bytes)
private def pad38Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0x30]⟩
--   suffix 54 bytes -> total 118 bytes (944 bits = 0x03b0): 0x80 + 1 zero + length (10 bytes)
private def pad54Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xb0]⟩
--   suffix 52 bytes -> total 116 bytes (928 bits = 0x03a0): 0x80 + 3 zeros + length (12 bytes)
private def pad52Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xa0]⟩

/-- First 16 bytes (words `h0..h3` big-endian) of a SHA-256 state. Always 16 bytes. -/
@[inline] def stateToBytes16 (s : Secp.Sha256.State) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 16) s.h0) s.h1) s.h2) s.h3

/-- Precomputed SHA-256 midstate of `pk_seed || zeros(48)` when `pk_seed` is 16 bytes. -/
structure SeedMidstate where
  pkSeed : ByteArray
  mid : Option Secp.Sha256.State

/-- Builds a `SeedMidstate` by compressing `pkSeed || zeros(48)` once when `pkSeed.size == 16`. -/
def SeedMidstate.ofPkSeed (pkSeed : ByteArray) : SeedMidstate :=
  if pkSeed.size == 16 then
    let blk := pkSeed ++ zeros48
    { pkSeed, mid := some (Secp.Sha256.compress Secp.Sha256.H0 blk 0) }
  else
    { pkSeed, mid := none }

/-- Continues SHA-256 from `mid` (already having absorbed `prefixLen` bytes, a multiple of 64),
hashes `suffix`, and returns the truncated 16-byte digest. -/
def hashFromMidstate16 (mid : Secp.Sha256.State) (prefixLen : Nat) (suffix : ByteArray) : ByteArray := Id.run do
  let rem := (suffix.size + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let totalSize := suffix.size + 1 + padZeros + 8
  let mut b := ByteArray.emptyWithCapacity totalSize
  b := b ++ suffix
  b := b.push 0x80
  for _ in [0:padZeros] do b := b.push 0
  let bits := (prefixLen + suffix.size) * 8
  for i in [0:8] do
    b := b.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  let mut h := mid
  for i in [0:b.size / 64] do
    h := Secp.Sha256.compress h b (64 * i)
  return stateToBytes16 h

/-- Evaluates `sha256(pk_seed || zeros(48) || suffix)[:16]` using the cached midstate when available. -/
def hashWithSeed16 (seed : SeedMidstate) (suffix : ByteArray) : ByteArray :=
  match seed.mid with
  | some mid => hashFromMidstate16 mid 64 suffix
  | none => (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ suffix)).extract 0 16

/-- Bounds-clean HMAC-SHA256 (`hmac_sha256` from BIP SHRINCS / RFC 2104). -/
def hmacSha256 (key message : ByteArray) : ByteArray := Id.run do
  let k := if key.size > 64 then Secp.Sha256.hash key else key
  let mut ipad := ByteArray.emptyWithCapacity 64
  let mut opad := ByteArray.emptyWithCapacity 64
  for i in [0:64] do
    let kb : UInt8 := if h : i < k.size then k[i]'h else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
  let inner := Secp.Sha256.hash (ipad ++ message)
  return Secp.Sha256.hash (opad ++ inner)

/-! ## Tweaked hash functions (midstate-accelerated and public forms) -/

/-- `T_sl(pk_seed, ADRS, M_l)` using a precomputed `SeedMidstate`. -/
def T_slWith (seed : SeedMidstate) (adrs : WotsTwPk) (ml : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + ml.size)) ++ ml
  hashWithSeed16 seed suffix

/-- Compresses `WOTS_TW_CHAIN_COUNT` WOTS-TW chain tips into a 16-byte hash. -/
def T_sl (pkSeed : ByteArray) (adrs : WotsTwPk) (ml : ByteArray) : ByteArray :=
  T_slWith (SeedMidstate.ofPkSeed pkSeed) adrs ml

/-- `T_sf(pk_seed, ADRS, M_l)` using a precomputed `SeedMidstate`. -/
def T_sfWith (seed : SeedMidstate) (adrs : WotsCPk) (ml : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + ml.size)) ++ ml
  hashWithSeed16 seed suffix

/-- Compresses `WOTS_C_CHAIN_COUNT` WOTS+C chain tips into a 16-byte hash. -/
def T_sf (pkSeed : ByteArray) (adrs : WotsCPk) (ml : ByteArray) : ByteArray :=
  T_sfWith (SeedMidstate.ofPkSeed pkSeed) adrs ml

/-- `T_k(pk_seed, ADRS, M_k)` using a precomputed `SeedMidstate`. -/
def T_kWith (seed : SeedMidstate) (adrs : ForsRoots) (mk : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + mk.size)) ++ mk
  hashWithSeed16 seed suffix

/-- Compresses `SPHX_FORS_COUNT` FORS tree roots into a 16-byte hash. -/
def T_k (pkSeed : ByteArray) (adrs : ForsRoots) (mk : ByteArray) : ByteArray :=
  T_kWith (SeedMidstate.ofPkSeed pkSeed) adrs mk

/-- `F(pk_seed, ADRS, M_1)` using a precomputed `SeedMidstate` (single SHA-256 block for 16-byte `m1`). -/
def FWith (seed : SeedMidstate) (adrs : FAdrs) (m1 : ByteArray) : ByteArray :=
  match seed.mid with
  | some mid =>
    if m1.size == 16 then
      let blk := adrs.pushInto (ByteArray.emptyWithCapacity 64) ++ m1 ++ pad38Tail
      stateToBytes16 (Secp.Sha256.compress mid blk 0)
    else
      hashFromMidstate16 mid 64 (adrs.serialize ++ m1)
  | none =>
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs.serialize ++ m1)).extract 0 16

/-- Tweaked hash function `F`: iterates Winternitz chains and hashes FORS leaves. -/
def F (pkSeed : ByteArray) (adrs : FAdrs) (m1 : ByteArray) : ByteArray :=
  FWith (SeedMidstate.ofPkSeed pkSeed) adrs m1

/-- `H(pk_seed, ADRS, M_2)` using a precomputed `SeedMidstate` (single SHA-256 block for 32-byte `m2`). -/
def HWith (seed : SeedMidstate) (adrs : HAdrs) (m2 : ByteArray) : ByteArray :=
  match seed.mid with
  | some mid =>
    if m2.size == 32 then
      let blk := adrs.pushInto (ByteArray.emptyWithCapacity 64) ++ m2 ++ pad54Tail
      stateToBytes16 (Secp.Sha256.compress mid blk 0)
    else
      hashFromMidstate16 mid 64 (adrs.serialize ++ m2)
  | none =>
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs.serialize ++ m2)).extract 0 16

/-- Tweaked hash function `H`: combines a 32-byte pair of Merkle child nodes into their 16-byte parent. -/
def H (pkSeed : ByteArray) (adrs : HAdrs) (m2 : ByteArray) : ByteArray :=
  HWith (SeedMidstate.ofPkSeed pkSeed) adrs m2

/-- `H_grind(pk_seed, ADRS, digest, counter)` using a precomputed `SeedMidstate` (single block for 32-byte `digest`). -/
def H_grindWith (seed : SeedMidstate) (adrs : WotsCGrind) (digest : ByteArray) (counter : UInt16) : ByteArray :=
  match seed.mid with
  | some mid =>
    if digest.size == 32 then
      let blk := adrs.pushPrefix10 (ByteArray.emptyWithCapacity 64) ++ digest ++ zeros8
      let blk := pushU16BE blk counter ++ pad52Tail
      stateToBytes16 (Secp.Sha256.compress mid blk 0)
    else
      let suffix := adrs.serializePrefix10 ++ digest ++ zeros8 ++ pushU16BE (ByteArray.emptyWithCapacity 2) counter
      hashFromMidstate16 mid 64 suffix
  | none =>
    let suffix := adrs.serializePrefix10 ++ digest ++ zeros8 ++ pushU16BE (ByteArray.emptyWithCapacity 2) counter
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ suffix)).extract 0 16

/-- Tweaked hash function `H_grind`: hashes leading 10 ADRS bytes, 32-byte digest, 8 zero bytes, and 2-byte counter. -/
def H_grind (pkSeed : ByteArray) (adrs : WotsCGrind) (digest : ByteArray) (counter : UInt16) : ByteArray :=
  H_grindWith (SeedMidstate.ofPkSeed pkSeed) adrs digest counter

/-- `PRF(pk_seed, sk_seed, ADRS)` using a precomputed `SeedMidstate` (single block for 16-byte `skSeed`). -/
def PRFWith (seed : SeedMidstate) (skSeed : ByteArray) (adrs : PrfAdrs) : ByteArray :=
  match seed.mid with
  | some mid =>
    if skSeed.size == 16 then
      let blk := adrs.pushInto (ByteArray.emptyWithCapacity 64) ++ skSeed ++ pad38Tail
      stateToBytes16 (Secp.Sha256.compress mid blk 0)
    else
      hashFromMidstate16 mid 64 (adrs.serialize ++ skSeed)
  | none =>
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs.serialize ++ skSeed)).extract 0 16

/-- Pseudorandom function `PRF`: derives a secret 16-byte preimage from `skSeed`. -/
def PRF (pkSeed skSeed : ByteArray) (adrs : PrfAdrs) : ByteArray :=
  PRFWith (SeedMidstate.ofPkSeed pkSeed) skSeed adrs

/-! ## Message digest functions and per-message randomizer PRFs -/

/-- Encodes `(leafHeight, leafIndex)` as the 9-byte leaf position `to_bytes(height, 1) || to_bytes(index, 8)`. -/
@[inline] def encodeLeafPos (leafHeight : UInt8) (leafIndex : UInt64) : ByteArray :=
  pushU64BE ((ByteArray.emptyWithCapacity 9).push leafHeight) leafIndex

/-- Stateless message digest `H_msg_sl`: `sha256(R || pk_seed || sha256(R || pk_seed || sl_root || M) || zeros(4))`. -/
def H_msg_sl (r pkSeed slRoot msg : ByteArray) : ByteArray :=
  let inner := Secp.Sha256.hash (r ++ pkSeed ++ slRoot ++ msg)
  Secp.Sha256.hash (r ++ pkSeed ++ inner ++ zeros4)

/-- Stateful message digest `H_msg_sf`: `sha256(R || pk_seed || sha256(R || pk_seed || sf_root || leaf || M) || leaf)`. -/
def H_msg_sf (r pkSeed sfRoot : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64) (msg : ByteArray) : ByteArray :=
  let leaf := encodeLeafPos leafHeight leafIndex
  let inner := Secp.Sha256.hash (r ++ pkSeed ++ sfRoot ++ leaf ++ msg)
  Secp.Sha256.hash (r ++ pkSeed ++ inner ++ leaf)

/-- Stateless per-message randomizer `PRF_msg_sl`: `hmac_sha256(sk_prf, opt_rand || M)[:16]`. -/
def PRF_msg_sl (skPrf optRand msg : ByteArray) : ByteArray :=
  (hmacSha256 skPrf (optRand ++ msg)).extract 0 16

/-- Stateful per-message randomizer `PRF_msg_sf`: `hmac_sha256(sk_prf || 0xFF^48, pk_seed || leaf || M)[:16]`. -/
def PRF_msg_sf (skPrf pkSeed : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64) (msg : ByteArray) : ByteArray :=
  let leaf := encodeLeafPos leafHeight leafIndex
  (hmacSha256 (skPrf ++ ff48) (pkSeed ++ leaf ++ msg)).extract 0 16

end Winnow.Shrincs
