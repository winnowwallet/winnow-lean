import Secp.Sha256

/-! # Standalone minimal-TCB FXMSS / XMSS boot image verifier (`PqcCt.BootVerify`)

Self-contained ~220-LOC SHA-256 verifier for `SILOEL1F` and `GO2` OTA boot images (reusing the exact
BIP SHRINCS Draft v0.2.0 stateful FXMSS / WOTS+C wire format and ADRS encoding).

- **Zero heap secrets**: operates strictly on public images, signatures, and 48-byte root pubkeys.
- **Zero dependency** on signing, SLH-DSA, FORS, `SecretSha256`, or state-log modules — imports
  only pure `Secp.Sha256`.
- **Bounds-clean**: zero panicking `!` indexing accessors. -/

namespace PqcCt.BootVerify

/-! ## Wire & Parameter Constants (BIP SHRINCS Draft v0.2.0) -/

def fxmssHeight : Nat := 255
def fxmssIndexBits : Nat := 64
def wotsCChains : Nat := 32
def wotsCChainsSize : Nat := 512       -- 32 × 16B
def wotsCConstSum : Nat := 240
def pubkeySize : Nat := 48             -- pk_seed(16) || sl_root(16) || sf_root(16)
def maxCtxSize : Nat := 255
def sfSigMinSize : Nat := 1 + 16 + 1 + 2 + wotsCChainsSize + 16
def sfSigMaxSize : Nat := 1 + 16 + 8 + 2 + wotsCChainsSize + 16 * fxmssHeight

private def adrsWotsCHash : UInt8 := 16
private def adrsWotsCPk : UInt8 := 17
private def adrsFxmssTree : UInt8 := 18
private def adrsWotsCGrind : UInt8 := 22

private def zeros48 : ByteArray := ⟨Array.replicate 48 0⟩
private def zeros8 : ByteArray := ⟨Array.replicate 8 0⟩

-- Precomputed SHA-256 padding tails after the 64-byte `pk_seed || zeros(48)` block
private def pad38Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0x30]⟩
private def pad54Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xb0]⟩
private def pad52Tail : ByteArray :=
  ⟨#[0x80, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x03, 0xa0]⟩

/-! ## Compact Byte & Word Helpers -/

@[inline] private def ceildiv (a b : Nat) : Nat := (a + b - 1) / b

@[inline] private def shrU64 (x : UInt64) (shift : Nat) : UInt64 :=
  if shift ≥ 64 then 0 else x >>> shift.toUInt64

@[inline] private def pushU16BE (out : ByteArray) (x : UInt16) : ByteArray :=
  out.push (x >>> 8).toUInt8 |>.push x.toUInt8

@[inline] private def pushU32BE (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

@[inline] private def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  out.push (x >>> 56).toUInt8 |>.push (x >>> 48).toUInt8 |>.push (x >>> 40).toUInt8
    |>.push (x >>> 32).toUInt8 |>.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8
    |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

@[inline] private def fromBytesBE (s : ByteArray) : Nat :=
  s.foldl (fun acc x => acc * 256 + x.toNat) 0

@[inline] private def stateToBytes16 (s : Secp.Sha256.State) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 16) s.h0) s.h1) s.h2) s.h3

@[inline] private def packAdrs (height : UInt8) (index : UInt64) (tag : UInt8)
    (w1 w2 w3 : UInt32) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE ((pushU64BE ((ByteArray.emptyWithCapacity 22).push height) index).push tag) w1) w2) w3

@[inline] private def encodeLeafPos (height : UInt8) (index : UInt64) : ByteArray :=
  pushU64BE ((ByteArray.emptyWithCapacity 9).push height) index

/-- Precomputed SHA-256 midstate of `pk_seed || zeros(48)` (halves compression count). -/
structure SeedMid where
  pkSeed : ByteArray
  mid : Option Secp.Sha256.State

def SeedMid.ofPkSeed (pkSeed : ByteArray) : SeedMid :=
  if pkSeed.size == 16 then
    { pkSeed, mid := some (Secp.Sha256.compress Secp.Sha256.H0 (pkSeed ++ zeros48) 0) }
  else
    { pkSeed, mid := none }

private def hashFromMid16 (mid : Secp.Sha256.State) (suffix : ByteArray) : ByteArray := Id.run do
  let rem := (suffix.size + 1) % 64
  let padZeros := if rem ≤ 56 then 56 - rem else 120 - rem
  let mut b := ByteArray.emptyWithCapacity (suffix.size + 1 + padZeros + 8)
  b := b ++ suffix
  b := b.push 0x80
  for _ in [0:padZeros] do b := b.push 0
  let bits := (64 + suffix.size) * 8
  for i in [0:8] do
    b := b.push (UInt8.ofNat (bits >>> (8 * (7 - i))))
  let mut h := mid
  for i in [0:b.size / 64] do
    h := Secp.Sha256.compress h b (64 * i)
  return stateToBytes16 h

private def hashF (seed : SeedMid) (h : UInt8) (idx : UInt64) (ci hi : UInt32) (m1 : ByteArray) : ByteArray :=
  let adrs := packAdrs h idx adrsWotsCHash 0 ci hi
  match seed.mid with
  | some mid =>
    if m1.size == 16 then
      stateToBytes16 (Secp.Sha256.compress mid (adrs ++ m1 ++ pad38Tail) 0)
    else
      hashFromMid16 mid (adrs ++ m1)
  | none => (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs ++ m1)).extract 0 16

private def hashH (seed : SeedMid) (h : UInt8) (idx : UInt64) (m2 : ByteArray) : ByteArray :=
  let adrs := packAdrs h idx adrsFxmssTree 0 0 0
  match seed.mid with
  | some mid =>
    if m2.size == 32 then
      stateToBytes16 (Secp.Sha256.compress mid (adrs ++ m2 ++ pad54Tail) 0)
    else
      hashFromMid16 mid (adrs ++ m2)
  | none => (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs ++ m2)).extract 0 16

private def hashTsf (seed : SeedMid) (h : UInt8) (idx : UInt64) (tips : ByteArray) : ByteArray :=
  let adrs := packAdrs h idx adrsWotsCPk 0 0 0
  match seed.mid with
  | some mid => hashFromMid16 mid (adrs ++ tips)
  | none => (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ adrs ++ tips)).extract 0 16

private def hashGrind (seed : SeedMid) (h : UInt8) (idx : UInt64) (digest : ByteArray) (ctr : UInt16) : ByteArray :=
  let pfx := (pushU64BE ((ByteArray.emptyWithCapacity 10).push h) idx).push adrsWotsCGrind
  match seed.mid with
  | some mid =>
    if digest.size == 32 then
      let blk := pushU16BE (pfx ++ digest ++ zeros8) ctr ++ pad52Tail
      stateToBytes16 (Secp.Sha256.compress mid blk 0)
    else
      hashFromMid16 mid (pfx ++ digest ++ zeros8 ++ pushU16BE (ByteArray.emptyWithCapacity 2) ctr)
  | none =>
    let suffix := pfx ++ digest ++ zeros8 ++ pushU16BE (ByteArray.emptyWithCapacity 2) ctr
    (Secp.Sha256.hash (seed.pkSeed ++ zeros48 ++ suffix)).extract 0 16

private def hashMsgSf (r pkSeed sfRoot : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64)
    (msg : ByteArray) : ByteArray :=
  let leaf := encodeLeafPos leafHeight leafIndex
  let inner := Secp.Sha256.hash (r ++ pkSeed ++ sfRoot ++ leaf ++ msg)
  Secp.Sha256.hash (r ++ pkSeed ++ inner ++ leaf)

/-- Split 16 bytes into 32 4-bit big-endian nibbles and validate constant sum `240`. -/
private def wotsCMapDigest (seed : SeedMid) (digest : ByteArray) (h : UInt8) (idx : UInt64)
    (ctr : UInt16) : Option (Array Nat) := Id.run do
  let hashed := hashGrind seed h idx digest ctr
  let mut idxs := Array.emptyWithCapacity wotsCChains
  let mut sum := 0
  for i in [0:16] do
    let b := if hb : i < hashed.size then hashed[i]'hb else 0
    let hi := (b >>> 4).toNat
    let lo := (b &&& 0x0F).toNat
    idxs := idxs.push hi |>.push lo
    sum := sum + hi + lo
  if sum == wotsCConstSum then some idxs else none

private def wotsCChain (seed : SeedMid) (node : ByteArray) (start : Nat) (h : UInt8) (idx : UInt64)
    (ci : UInt32) : ByteArray := Id.run do
  let mut cur := node
  for j in [start:15] do
    cur := hashF seed h idx ci j.toUInt32 cur
  return cur

/-! ## Public Verification Entry Points -/

/-- Recover a WOTS+C public key from a 514-byte signature (`counter || 32 × 16B chains`). -/
def wotsCRecover (seed : SeedMid) (sig digest : ByteArray) (leafHeight : UInt8) (leafIndex : UInt64) :
    Option ByteArray := Id.run do
  if sig.size != 2 + wotsCChainsSize then return none
  let ctr := (fromBytesBE (sig.extract 0 2)).toUInt16
  let some idxs := wotsCMapDigest seed digest leafHeight leafIndex ctr | return none
  let mut tips := ByteArray.emptyWithCapacity wotsCChainsSize
  for i in [0:wotsCChains] do
    let start := if hi : i < idxs.size then idxs[i]'hi else 0
    let elem := sig.extract (2 + i * 16) (2 + (i + 1) * 16)
    tips := tips ++ wotsCChain seed elem start leafHeight leafIndex i.toUInt32
  return some (hashTsf seed leafHeight leafIndex tips)

/-- Verify an FXMSS signature (`fxmss_pubkey_from_sig == expectedRoot`). -/
def verifyFxmss (leafIndex : UInt64) (leafHeight : UInt8) (fxmssSig digest pkSeed expectedRoot : ByteArray) : Bool := Id.run do
  if pkSeed.size != 16 || expectedRoot.size != 16 || digest.size != 32 then return false
  let leafDepth := fxmssHeight - leafHeight.toNat
  if fxmssSig.size != 2 + wotsCChainsSize + 16 * leafDepth then return false
  let seed := SeedMid.ofPkSeed pkSeed
  let wotsSig := fxmssSig.extract 0 (2 + wotsCChainsSize)
  let auth := fxmssSig.extract (2 + wotsCChainsSize) fxmssSig.size
  let some initNode := wotsCRecover seed wotsSig digest leafHeight leafIndex | return false
  let mut node := initNode
  for level in [0:leafDepth] do
    let anc := shrU64 leafIndex level
    let parentH := UInt8.ofNat (leafHeight.toNat + level + 1)
    let parentIdx := anc >>> 1
    let sib := auth.extract (level * 16) ((level + 1) * 16)
    if (anc &&& 1) == 0 then
      node := hashH seed parentH parentIdx (node ++ sib)
    else
      node := hashH seed parentH parentIdx (sib ++ node)
  return node == expectedRoot

/-- Verify a standalone single-tree XMSS signature of explicit depth `treeDepth ≤ 64`. -/
def verifyXmss (leafIndex : UInt64) (treeDepth : Nat) (sig digest pkSeed expectedRoot : ByteArray) : Bool :=
  if treeDepth > 64 || leafIndex.toNat ≥ (1 <<< treeDepth) then false
  else
    let leafHeight := UInt8.ofNat (fxmssHeight - treeDepth)
    verifyFxmss leafIndex leafHeight sig digest pkSeed expectedRoot

/-- Verify a full stateful SHRINCS boot signature (`indicator(1) || r(16) || leafIdx || fxmssSig`)
against a 48-byte root public key (`pk_seed || sl_root || sf_root`), context `ctx`, and `message`.
Rejects stateless (`indicator = 255`) signatures so early boot accepts only compact FXMSS proofs. -/
def verifyBootSig (message sig ctx pubkey : ByteArray) : Bool :=
  if ctx.size > maxCtxSize || pubkey.size != pubkeySize then false
  else if hsig : sig.size < sfSigMinSize || sig.size > sfSigMaxSize then false
  else
    let pkSeed := pubkey.extract 0 16
    let slRoot := pubkey.extract 16 32
    let sfRoot := pubkey.extract 32 48
    let leafHeight := sig[0]'(by
      have hge : ¬ sig.size < sfSigMinSize := by
        intro hlt
        exact hsig (by simp [hlt])
      have hmin : sfSigMinSize = 548 := rfl
      omega)
    if leafHeight == 255 then false
    else
      let r := sig.extract 1 17
      let leafDepth := fxmssHeight - leafHeight.toNat
      let idxWidth := ceildiv (min leafDepth fxmssIndexBits) 8
      let leafIdxNat := fromBytesBE (sig.extract 17 (17 + idxWidth))
      if leafDepth < fxmssIndexBits && leafIdxNat ≥ (1 <<< leafDepth) then false
      else
        let leafIdx := leafIdxNat.toUInt64
        let fxmssSig := sig.extract (17 + idxWidth) sig.size
        if fxmssSig.size != 2 + wotsCChainsSize + leafDepth * 16 then false
        else
          let boundMsg := ⟨#[0, ctx.size.toUInt8]⟩ ++ ctx ++ slRoot ++ message
          let digest := hashMsgSf r pkSeed sfRoot leafHeight leafIdx boundMsg
          verifyFxmss leafIdx leafHeight fxmssSig digest pkSeed sfRoot

end PqcCt.BootVerify
