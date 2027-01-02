import Secp.Sha256
import PqcCt.Shrincs.Address
import PqcCt.Shrincs.SecretHash

/-! # BIP SHRINCS tweaked hash functions, PRFs, and SHA-256 midstate caching (`PqcCt.Shrincs.Hash`)

Public verification paths (`F`, `H`, `H_grind`, `T_sl`, `T_sf`, `T_k`, `H_msg_*`) run on fast
plain `Secp.Sha256`. All secret-keyed functions (`PRF`, `PRF_msg_sl`, `PRF_msg_sf`) route through
`PqcCt.Shrincs.SecretHash` -> **`SecpCt.SecretSha256.compress`**. -/

namespace PqcCt.Shrincs

private def zeros4 : ByteArray := zeros 4
private def zeros8 : ByteArray := zeros 8
private def zeros48 : ByteArray := zeros 48

private def pad38Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0x30]⟩
private def pad54Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xb0]⟩
private def pad52Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xa0]⟩

@[inline] def stateToBytes16 (s : Secp.Sha256.State) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 16) s.h0) s.h1) s.h2) s.h3

structure SeedMidstate where
  pkSeed : ByteArray
  mid : Option Secp.Sha256.State

def SeedMidstate.ofPkSeed (pkSeed : ByteArray) : SeedMidstate :=
  if pkSeed.size == 16 then
    let blk := pkSeed ++ zeros48
    { pkSeed, mid := some (Secp.Sha256.compress Secp.Sha256.H0 blk 0) }
  else
    { pkSeed, mid := none }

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

def hashWithSeed16 (seed : SeedMidstate) (suffix : ByteArray) : ByteArray :=
  match seed.mid with
  | some mid => hashFromMidstate16 mid 64 suffix
  | none => (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ suffix)).extract 0 16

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

def T_slWith (seed : SeedMidstate) (adrs : WotsTwPk) (ml : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + ml.size)) ++ ml
  hashWithSeed16 seed suffix

def T_sl (pkSeed : ByteArray) (adrs : WotsTwPk) (ml : ByteArray) : ByteArray :=
  T_slWith (SeedMidstate.ofPkSeed pkSeed) adrs ml

def T_sfWith (seed : SeedMidstate) (adrs : WotsCPk) (ml : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + ml.size)) ++ ml
  hashWithSeed16 seed suffix

def T_sf (pkSeed : ByteArray) (adrs : WotsCPk) (ml : ByteArray) : ByteArray :=
  T_sfWith (SeedMidstate.ofPkSeed pkSeed) adrs ml

def T_kWith (seed : SeedMidstate) (adrs : ForsRoots) (mk : ByteArray) : ByteArray :=
  let suffix := adrs.pushInto (ByteArray.emptyWithCapacity (22 + mk.size)) ++ mk
  hashWithSeed16 seed suffix

def T_k (pkSeed : ByteArray) (adrs : ForsRoots) (mk : ByteArray) : ByteArray :=
  T_kWith (SeedMidstate.ofPkSeed pkSeed) adrs mk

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

def F (pkSeed : ByteArray) (adrs : FAdrs) (m1 : ByteArray) : ByteArray :=
  FWith (SeedMidstate.ofPkSeed pkSeed) adrs m1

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

def H (pkSeed : ByteArray) (adrs : HAdrs) (m2 : ByteArray) : ByteArray :=
  HWith (SeedMidstate.ofPkSeed pkSeed) adrs m2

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

def H_grind (pkSeed : ByteArray) (adrs : WotsCGrind) (digest : ByteArray) (counter : UInt16) : ByteArray :=
  H_grindWith (SeedMidstate.ofPkSeed pkSeed) adrs digest counter

/-- Secret PRF routed through `SecpCt.SecretSha256.compress` when `pkSeed` and `skSeed` are 16 bytes. -/
def PRFWith (seed : SeedMidstate) (skSeed : ByteArray) (adrs : PrfAdrs) : ByteArray :=
  match seed.mid with
  | some mid =>
    if skSeed.size == 16 then
      SecretHash.prfFromMid16 mid skSeed adrs.serialize
    else
      hashFromMidstate16 mid 64 (adrs.serialize ++ skSeed)
  | none =>
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs.serialize ++ skSeed)).extract 0 16

def PRF (pkSeed skSeed : ByteArray) (adrs : PrfAdrs) : ByteArray :=
  PRFWith (SeedMidstate.ofPkSeed pkSeed) skSeed adrs

@[inline] def encodeLeafPos (leafHeight : UInt8) (leafIndex : UInt64) : ByteArray :=
  pushU64BE ((ByteArray.emptyWithCapacity 9).push leafHeight) leafIndex

def H_msg_sl (r pkSeed slRoot msg : ByteArray) : ByteArray :=
  let inner := Secp.Sha256.hash (r ++ pkSeed ++ slRoot ++ msg)
  Secp.Sha256.hash (r ++ pkSeed ++ inner ++ zeros4)

def H_msg_sf (r pkSeed sfRoot : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64) (msg : ByteArray) : ByteArray :=
  let leaf := encodeLeafPos leafHeight leafIndex
  let inner := Secp.Sha256.hash (r ++ pkSeed ++ sfRoot ++ leaf ++ msg)
  Secp.Sha256.hash (r ++ pkSeed ++ inner ++ leaf)

/-- Stateless per-message randomizer routed through `SecpCt.SecretSha256.compress` when `skPrf` is 16 bytes. -/
def PRF_msg_sl (skPrf optRand msg : ByteArray) : ByteArray :=
  if skPrf.size == 16 then
    SecretHash.hmacSha256Trunc16 skPrf 0x00 (optRand ++ msg)
  else
    (hmacSha256 skPrf (optRand ++ msg)).extract 0 16

/-- Stateful per-message randomizer routed through `SecpCt.SecretSha256.compress` when `skPrf` is 16 bytes. -/
def PRF_msg_sf (skPrf pkSeed : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64) (msg : ByteArray) : ByteArray :=
  let leaf := encodeLeafPos leafHeight leafIndex
  if skPrf.size == 16 then
    SecretHash.hmacSha256Trunc16 skPrf 0xFF (pkSeed ++ leaf ++ msg)
  else
    (hmacSha256 (skPrf ++ replicateByte 0xFF 48) (pkSeed ++ leaf ++ msg)).extract 0 16

end PqcCt.Shrincs
