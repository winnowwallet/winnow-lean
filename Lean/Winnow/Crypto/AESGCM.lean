import Winnow.Crypto.AES

/-! # AES-GCM (NIST SP 800-38D), as CryptoKit's `AES.GCM` uses it

A 16-byte tag, any additional authenticated data, 128-, 192- or 256-bit keys, and a nonce of at least
12 bytes as CryptoKit's `AES.GCM.Nonce` accepts: 12 bytes give `J0 = nonce ‖ 0³¹ ‖ 1`, a longer one is
GHASHed into `J0`. `SealedBox.combined` is CryptoKit's `combined` layout, nonce ‖ ciphertext ‖ tag, which
exists only for a 12-byte nonce (CryptoKit's is nil otherwise).

GHASH multiplies in GF(2¹²⁸) one bit at a time over two `UInt64` halves with masks instead of branches, so
its running time does not depend on the data or on H; the tag is compared in constant time and nothing is
decrypted before it matches. Both AES and GHASH run branchlessly over machine words with zero per-block
heap allocations.

Failures are CryptoKit's: `authenticationFailure` for a wrong key, nonce, data or tag;
`incorrectParameterSize` for a nonce under 12 bytes or a combined box shorter than nonce and tag;
`incorrectKeySize` for a key that is not 16, 24 or 32 bytes. -/

namespace Winnow.AESGCM
open Winnow.AES

inductive Error where
  | authenticationFailure
  | incorrectParameterSize
  | incorrectKeySize
  deriving Repr, BEq, Inhabited

def Error.name : Error → String
  | .authenticationFailure => "authenticationFailure"
  | .incorrectParameterSize => "incorrectParameterSize"
  | .incorrectKeySize => "incorrectKeySize"

def nonceSize : Nat := 12
def tagSize : Nat := 16

/-- A 128-bit field element, big-endian halves (bit 0 of the spec is the top bit of `hi`). -/
structure Elem where
  hi : UInt64
  lo : UInt64
  deriving BEq, Inhabited

@[inline] def Elem.ofBytes (b : @& ByteArray) (off : Nat := 0) : Elem :=
  let s := ByteSpan.whole b
  let o := off.toUSize
  { hi := s.getU64BE b o, lo := s.getU64BE b (o + 8) }

@[inline] def Elem.ofBlock (x : Block) : Elem :=
  { hi := (x.s0.toUInt64 <<< 32) ||| x.s1.toUInt64,
    lo := (x.s2.toUInt64 <<< 32) ||| x.s3.toUInt64 }

@[inline] private def blockOfElem (x : Elem) : Block :=
  { s0 := (x.hi >>> 32).toUInt32, s1 := x.hi.toUInt32,
    s2 := (x.lo >>> 32).toUInt32, s3 := x.lo.toUInt32 }

@[inline] private def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  out.push (x >>> 56).toUInt8 |>.push (x >>> 48).toUInt8 |>.push (x >>> 40).toUInt8 |>.push (x >>> 32).toUInt8
    |>.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

def Elem.toBytes (x : Elem) : ByteArray :=
  pushU64BE (pushU64BE (ByteArray.emptyWithCapacity 16) x.hi) x.lo

@[inline] def Elem.xor (a b : Elem) : Elem := { hi := a.hi ^^^ b.hi, lo := a.lo ^^^ b.lo }

/-- X·Y in GF(2¹²⁸) with the GCM bit order and reduction polynomial (SP 800-38D, Algorithm 1), with masks
in place of branches. -/
def mul (x y : Elem) : Elem := Id.run do
  let mut zh : UInt64 := 0
  let mut zl : UInt64 := 0
  let mut vh := y.hi
  let mut vl := y.lo
  let mut i : UInt64 := 0
  while i < 128 do
    let word := if i < 64 then x.hi else x.lo
    let bit := (word >>> (63 - (i &&& 63))) &&& 1
    let take := 0 - bit
    zh := zh ^^^ (vh &&& take)
    zl := zl ^^^ (vl &&& take)
    let carry := 0 - (vl &&& 1)
    vl := (vl >>> 1) ||| (vh <<< 63)
    vh := (vh >>> 1) ^^^ (0xE100000000000000 &&& carry)
    i := i + 1
  return { hi := zh, lo := zl }

/-- Zero-copy `GHASH_H` over `(data, rawSpan)` zero-padded to whole 16-byte blocks, continuing from `acc` (0 heap allocations). -/
def ghashPaddedSpan (h : Elem) (acc : Elem) (data : @& ByteArray) (rawSpan : @& ByteSpan) : Elem := Id.run do
  let s := ByteSpan.ofOffLen data rawSpan.off rawSpan.len
  let len := s.len
  let mut y := acc
  let mut off : USize := 0
  while 16 ≤ len - off do
    let blk : Elem := { hi := s.getU64BE data off, lo := s.getU64BE data (off + 8) }
    y := mul (y.xor blk) h
    off := off + 16
  let rem := len - off
  if rem != 0 then
    let mut hi : UInt64 := 0
    let mut lo : UInt64 := 0
    let mut j : USize := 0
    while j < rem do
      let b := (s.getU8 data (off + j)).toUInt64
      if j < 8 then
        hi := hi ||| (b <<< ((7 - j).toUInt64 <<< 3))
      else
        lo := lo ||| (b <<< ((15 - j).toUInt64 <<< 3))
      j := j + 1
    y := mul (y.xor { hi, lo }) h
  return y

/-- GHASH_H over `data` zero-padded to whole blocks, continuing from `acc`. -/
def ghashPadded (h : Elem) (acc : Elem) (data : @& ByteArray) : Elem :=
  ghashPaddedSpan h acc data (ByteSpan.whole data)

@[inline] private def pushU32BE (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

/-- Zero-copy `GCTR` over `(data, rawSpan)` writing directly into one pre-sized `ByteArray` (0 per-block allocations). -/
def gctrSpan (k : @& Key) (icb : Block) (data : @& ByteArray) (rawSpan : @& ByteSpan) : ByteArray := Id.run do
  let s := ByteSpan.ofOffLen data rawSpan.off rawSpan.len
  let len := s.len
  let mut out := ByteArray.emptyWithCapacity len.toNat
  let mut c0 := icb.s0; let mut c1 := icb.s1; let mut c2 := icb.s2; let mut c3 := icb.s3
  let mut off : USize := 0
  while 16 ≤ len - off do
    let ks := encryptBlock k { s0 := c0, s1 := c1, s2 := c2, s3 := c3 }
    out := pushU32BE out (s.getU32BE data off ^^^ ks.s0)
    out := pushU32BE out (s.getU32BE data (off + 4) ^^^ ks.s1)
    out := pushU32BE out (s.getU32BE data (off + 8) ^^^ ks.s2)
    out := pushU32BE out (s.getU32BE data (off + 12) ^^^ ks.s3)
    c3 := c3 + 1
    off := off + 16
  let rem := len - off
  if rem != 0 then
    let ks := encryptBlock k { s0 := c0, s1 := c1, s2 := c2, s3 := c3 }
    let mut j : USize := 0
    while j < rem do
      out := out.push (s.getU8 data (off + j) ^^^ ks.byteAt j)
      j := j + 1
  return out

/-- GCTR from the counter block `icb` (the last word incremented mod 2³²). -/
def gctr (k : @& Key) (icb : Block) (data : @& ByteArray) : ByteArray :=
  gctrSpan k icb data (ByteSpan.whole data)

@[inline] private def lengths (aadLen ctLen : USize) : Elem :=
  { hi := aadLen.toUInt64 <<< 3, lo := ctLen.toUInt64 <<< 3 }

@[inline] private def tagElemSpan (k : @& Key) (h : Elem) (j0 : Block)
    (aad : @& ByteArray) (aadSpan : @& ByteSpan)
    (ct : @& ByteArray) (ctSpan : @& ByteSpan) : Elem :=
  let s := ghashPaddedSpan h (ghashPaddedSpan h default aad aadSpan) ct ctSpan
  let s := mul (s.xor (lengths aadSpan.len ctSpan.len)) h
  let ej0 := Elem.ofBlock (encryptBlock k j0)
  s.xor ej0

/-- Equal-length byte strings compared without an early exit. -/
def constantTimeEqual (a b : @& ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let sa := ByteSpan.whole a
  let sb := ByteSpan.whole b
  let n := sa.len
  let mut diff : UInt8 := 0
  let mut i : USize := 0
  while i < n do
    diff := diff ||| (sa.getU8 a i ^^^ sb.getU8 b i)
    i := i + 1
  return diff == 0

/-- Constant-time 16-byte tag verification against a borrowed `ByteSpan` (0 heap allocations). -/
@[inline] private def constantTimeTagEqSpan (expected : Elem) (b : @& ByteArray) (tagSpan : @& ByteSpan) : Bool :=
  if tagSpan.len != 16 then false
  else
    let gotHi := tagSpan.getU64BE b 0
    let gotLo := tagSpan.getU64BE b 8
    ((expected.hi ^^^ gotHi) ||| (expected.lo ^^^ gotLo)) == 0

structure SealedBox where
  nonce : ByteArray
  ciphertext : ByteArray
  tag : ByteArray

/-- CryptoKit's `combined`: nonce ‖ ciphertext ‖ tag; none unless the nonce is 12 bytes. -/
def SealedBox.combined (b : SealedBox) : Option ByteArray :=
  if b.nonce.size == nonceSize then some (b.nonce ++ b.ciphertext ++ b.tag) else none

/-- `AES.GCM.SealedBox(combined:)`. -/
def SealedBox.ofCombined (b : ByteArray) : Except Error SealedBox :=
  if b.size < nonceSize + tagSize then .error .incorrectParameterSize
  else .ok { nonce := b.extract 0 nonceSize, ciphertext := b.extract nonceSize (b.size - tagSize),
             tag := b.extract (b.size - tagSize) b.size }

private def setupSpan (key : @& ByteArray) (nonce : @& ByteArray) (nonceSpan : @& ByteSpan) :
    Except Error (Key × Elem × Block) := do
  let some k := expand key | throw .incorrectKeySize
  let ns := ByteSpan.ofOffLen nonce nonceSpan.off nonceSpan.len
  unless ns.len.toNat ≥ nonceSize do throw .incorrectParameterSize
  let h := Elem.ofBlock (encryptBlock k default)
  let j0 :=
    if ns.len == 12 then
      { s0 := ns.getU32BE nonce 0, s1 := ns.getU32BE nonce 4, s2 := ns.getU32BE nonce 8, s3 := 1 }
    else
      blockOfElem (mul ((ghashPaddedSpan h default nonce ns).xor { hi := 0, lo := ns.len.toUInt64 <<< 3 }) h)
  return (k, h, j0)

/-- `AES.GCM.seal(_:using:nonce:authenticating:)` with the nonce given. -/
def «seal» (key plaintext nonce : ByteArray) (aad : ByteArray := .empty) : Except Error SealedBox := do
  let (k, h, j0) ← setupSpan key nonce (ByteSpan.whole nonce)
  let ct := gctr k { j0 with s3 := j0.s3 + 1 } plaintext
  let tag := (tagElemSpan k h j0 aad (ByteSpan.whole aad) ct (ByteSpan.whole ct)).toBytes
  return { nonce, ciphertext := ct, tag }

/-- `AES.GCM.seal` with a fresh random nonce (CryptoKit's default). -/
def sealRandom (key plaintext : ByteArray) (aad : ByteArray := .empty) : IO (Except Error SealedBox) := do
  return «seal» key plaintext (← IO.getRandomBytes nonceSize.toUSize) aad

/-- `AES.GCM.open(_:using:authenticating:)`: the tag is checked before anything is decrypted. -/
def «open» (key : ByteArray) (box : SealedBox) (aad : ByteArray := .empty) : Except Error ByteArray := do
  let (k, h, j0) ← setupSpan key box.nonce (ByteSpan.whole box.nonce)
  unless box.tag.size == tagSize do throw .authenticationFailure
  let expected := tagElemSpan k h j0 aad (ByteSpan.whole aad) box.ciphertext (ByteSpan.whole box.ciphertext)
  unless constantTimeTagEqSpan expected box.tag (ByteSpan.whole box.tag) do throw .authenticationFailure
  return gctr k { j0 with s3 := j0.s3 + 1 } box.ciphertext

/-- `open` of a `combined` box (verifies the tag and decrypts directly from borrowed spans without intermediate `SealedBox` slices). -/
def openCombined (key combined : ByteArray) (aad : ByteArray := .empty) : Except Error ByteArray := do
  if combined.size < nonceSize + tagSize then throw .incorrectParameterSize
  let whole := ByteSpan.whole combined
  let nSpan := whole.take 12
  let ctLen : USize := whole.len - 28
  let ctSpan := whole.slice 12 ctLen
  let tSpan := whole.slice (12 + ctLen) 16
  let (k, h, j0) ← setupSpan key combined nSpan
  let expected := tagElemSpan k h j0 aad (ByteSpan.whole aad) combined ctSpan
  unless constantTimeTagEqSpan expected combined tSpan do throw .authenticationFailure
  return gctrSpan k { j0 with s3 := j0.s3 + 1 } combined ctSpan

end Winnow.AESGCM
