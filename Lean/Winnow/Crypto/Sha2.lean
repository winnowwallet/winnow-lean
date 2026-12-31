import Secp.Sha256
import SecpCt.Sha256Words
import Winnow.Bytes

/-! # SHA-256 (from the secp256k1 oracle library), SHA-512, HMAC, PBKDF2 (FIPS 180-4, RFC 2104, RFC 8018)

Replaces CryptoKit's `SHA256`/`SHA512`/`HMAC` and CommonCrypto's `CCKeyDerivationPBKDF`. -/

namespace Winnow

def sha256 (b : ByteArray) : ByteArray := Secp.Sha256.hash b
def sha256d (b : ByteArray) : ByteArray := sha256 (sha256 b)
/-- BIP340 tagged hash: `sha256(sha256(tag) ‖ sha256(tag) ‖ msg)`. -/
def taggedHash (tag : String) (msg : ByteArray) : ByteArray :=
  let t := sha256 tag.toUTF8
  sha256 (t ++ t ++ msg)

namespace Sha256Span

@[inline] private def compressWords (s : Secp.Sha256.State)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : Secp.Sha256.State :=
  let (a, b, c, d, e, f, g, h) :=
    SecpCt.Sha256.rounds0 s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) :=
    SecpCt.Sha256.rounds1 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) :=
    SecpCt.Sha256.rounds2 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15) :=
    SecpCt.Sha256.schedule w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  let (a, b, c, d, e, f, g, h) :=
    SecpCt.Sha256.rounds3 a b c d e f g h w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15
  ⟨s.h0 + a, s.h1 + b, s.h2 + c, s.h3 + d, s.h4 + e, s.h5 + f, s.h6 + g, s.h7 + h⟩

@[inline] private def tailByte (b : @& ByteArray) (s : @& ByteSpan) (off rem idx : USize) : UInt8 :=
  if idx < rem then s.getU8 b (off + idx)
  else if idx == rem then 0x80
  else 0

@[inline] private def tailWord (b : @& ByteArray) (s : @& ByteSpan) (off rem wordIdx : USize) : UInt32 :=
  let base := wordIdx <<< 2
  if base + 4 ≤ rem then s.getU32BE b (off + base)
  else if rem < base then 0
  else
    let b0 := (tailByte b s off rem (base + 0)).toUInt32
    let b1 := (tailByte b s off rem (base + 1)).toUInt32
    let b2 := (tailByte b s off rem (base + 2)).toUInt32
    let b3 := (tailByte b s off rem (base + 3)).toUInt32
    (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

/-- Computes the unboxed 8-word SHA-256 digest state over `(b, rawSpan)` with 0 heap allocations. -/
def hashState (b : @& ByteArray) (rawSpan : @& ByteSpan) : Secp.Sha256.State := Id.run do
  let s := ByteSpan.ofOffLen b rawSpan.off rawSpan.len
  let len := s.len
  let bits : UInt64 := len.toUInt64 <<< 3
  let mut st := Secp.Sha256.H0
  let mut off : USize := 0
  while 64 ≤ len - off do
    st := compressWords st
      (s.getU32BE b (off + 0))  (s.getU32BE b (off + 4))  (s.getU32BE b (off + 8))  (s.getU32BE b (off + 12))
      (s.getU32BE b (off + 16)) (s.getU32BE b (off + 20)) (s.getU32BE b (off + 24)) (s.getU32BE b (off + 28))
      (s.getU32BE b (off + 32)) (s.getU32BE b (off + 36)) (s.getU32BE b (off + 40)) (s.getU32BE b (off + 44))
      (s.getU32BE b (off + 48)) (s.getU32BE b (off + 52)) (s.getU32BE b (off + 56)) (s.getU32BE b (off + 60))
    off := off + 64
  let rem := len - off
  let lenHi := (bits >>> 32).toUInt32
  let lenLo := bits.toUInt32
  if rem < 56 then
    return compressWords st
      (tailWord b s off rem 0)  (tailWord b s off rem 1)  (tailWord b s off rem 2)  (tailWord b s off rem 3)
      (tailWord b s off rem 4)  (tailWord b s off rem 5)  (tailWord b s off rem 6)  (tailWord b s off rem 7)
      (tailWord b s off rem 8)  (tailWord b s off rem 9)  (tailWord b s off rem 10) (tailWord b s off rem 11)
      (tailWord b s off rem 12) (tailWord b s off rem 13) lenHi lenLo
  else
    let st1 := compressWords st
      (tailWord b s off rem 0)  (tailWord b s off rem 1)  (tailWord b s off rem 2)  (tailWord b s off rem 3)
      (tailWord b s off rem 4)  (tailWord b s off rem 5)  (tailWord b s off rem 6)  (tailWord b s off rem 7)
      (tailWord b s off rem 8)  (tailWord b s off rem 9)  (tailWord b s off rem 10) (tailWord b s off rem 11)
      (tailWord b s off rem 12) (tailWord b s off rem 13) (tailWord b s off rem 14) (tailWord b s off rem 15)
    return compressWords st1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 lenHi lenLo

/-- Computes the unboxed 8-word SHA256d digest state over `(b, s)` with 0 heap allocations. -/
@[inline] def hashdState (b : @& ByteArray) (s : @& ByteSpan) : Secp.Sha256.State :=
  let st := hashState b s
  compressWords Secp.Sha256.H0 st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 0x80000000 0 0 0 0 0 0 256

end Sha256Span

/-- Zero-copy SHA-256 over a `ByteSpan` (allocates only the 32-byte result). -/
@[inline] def sha256Span (b : @& ByteArray) (s : @& ByteSpan) : ByteArray :=
  (Sha256Span.hashState b s).toBytes

/-- Zero-copy SHA256d over a `ByteSpan` (allocates only the final 32-byte digest). -/
@[inline] def sha256dSpan (b : @& ByteArray) (s : @& ByteSpan) : ByteArray :=
  (Sha256Span.hashdState b s).toBytes

/-- First 4 bytes of `SHA256d(b[s])` as a little-endian `UInt32` (0 heap allocations, for P2P checksums). -/
@[inline] def sha256dChecksumLE (b : @& ByteArray) (s : @& ByteSpan) : UInt32 :=
  let h0 : UInt32 := (Sha256Span.hashdState b s).h0
  let m8 : UInt32 := 0xff
  ((h0 >>> 24) &&& m8) ||| (((h0 >>> 16) &&& m8) <<< 8) |||
  (((h0 >>> 8) &&& m8) <<< 16) ||| ((h0 &&& m8) <<< 24)

namespace Sha512

/-- Unboxed 8-word SHA-512 state (`8 <= maxUnboxFields`, 0 heap allocation across call/loop boundaries). -/
structure State where
  h0 : UInt64
  h1 : UInt64
  h2 : UInt64
  h3 : UInt64
  h4 : UInt64
  h5 : UInt64
  h6 : UInt64
  h7 : UInt64
  deriving BEq, Inhabited

def K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc, 0x3956c25bf348b538,
  0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118, 0xd807aa98a3030242, 0x12835b0145706fbe,
  0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2, 0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235,
  0xc19bf174cf692694, 0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5, 0x983e5152ee66dfab,
  0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4, 0xc6e00bf33da88fc2, 0xd5a79147930aa725,
  0x06ca6351e003826f, 0x142929670a0e6e70, 0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed,
  0x53380d139d95b3df, 0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30, 0xd192e819d6ef5218,
  0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8, 0x19a4c116b8d2d0c8, 0x1e376c085141ab53,
  0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8, 0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373,
  0x682e6ff3d6b2b8a3, 0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b, 0xca273eceea26619c,
  0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178, 0x06f067aa72176fba, 0x0a637dc5a2c898a6,
  0x113f9804bef90dae, 0x1b710b35131c471b, 0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc,
  0x431d67c49c100d4c, 0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

def H0 : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

@[inline] def rotr (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

@[inline] private def pushU64BE (out : ByteArray) (x : UInt64) : ByteArray :=
  out.push (x >>> 56).toUInt8 |>.push (x >>> 48).toUInt8 |>.push (x >>> 40).toUInt8 |>.push (x >>> 32).toUInt8
    |>.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

def State.toBytes (s : State) : ByteArray :=
  pushU64BE (pushU64BE (pushU64BE (pushU64BE (pushU64BE (pushU64BE (pushU64BE
    (pushU64BE (ByteArray.emptyWithCapacity 64) s.h0) s.h1) s.h2) s.h3) s.h4) s.h5) s.h6) s.h7

/-- Compresses one 128-byte SHA-512 block at `off` in registers (16-word sliding schedule + 8-word state, 0 heap allocations). -/
def compress (h : State) (p : @& ByteArray) (off : USize) : State := Id.run do
  let s := ByteSpan.whole p
  let mut w0  := s.getU64BE p (off + 0)
  let mut w1  := s.getU64BE p (off + 8)
  let mut w2  := s.getU64BE p (off + 16)
  let mut w3  := s.getU64BE p (off + 24)
  let mut w4  := s.getU64BE p (off + 32)
  let mut w5  := s.getU64BE p (off + 40)
  let mut w6  := s.getU64BE p (off + 48)
  let mut w7  := s.getU64BE p (off + 56)
  let mut w8  := s.getU64BE p (off + 64)
  let mut w9  := s.getU64BE p (off + 72)
  let mut w10 := s.getU64BE p (off + 80)
  let mut w11 := s.getU64BE p (off + 88)
  let mut w12 := s.getU64BE p (off + 96)
  let mut w13 := s.getU64BE p (off + 104)
  let mut w14 := s.getU64BE p (off + 112)
  let mut w15 := s.getU64BE p (off + 120)
  let mut a := h.h0; let mut b := h.h1; let mut c := h.h2; let mut d := h.h3
  let mut e := h.h4; let mut f := h.h5; let mut g := h.h6; let mut hh := h.h7
  let kArr := K
  let mut t : USize := 0
  while t < 80 do
    let kt := if ht : t.toNat < kArr.size then kArr.uget t ht else 0
    let S1 := rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41
    let ch := (e &&& f) ^^^ ((~~~ e) &&& g)
    let t1 := hh + S1 + ch + kt + w0
    let S0 := rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := S0 + maj
    hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
    if t < 64 then
      let s0 := rotr w1 1 ^^^ rotr w1 8 ^^^ (w1 >>> 7)
      let s1 := rotr w14 19 ^^^ rotr w14 61 ^^^ (w14 >>> 6)
      let wn := w0 + s0 + w9 + s1
      w0 := w1; w1 := w2; w2 := w3; w3 := w4; w4 := w5; w5 := w6; w6 := w7; w7 := w8
      w8 := w9; w9 := w10; w10 := w11; w11 := w12; w12 := w13; w13 := w14; w14 := w15; w15 := wn
    else
      w0 := w1; w1 := w2; w2 := w3; w3 := w4; w4 := w5; w5 := w6; w6 := w7; w7 := w8
      w8 := w9; w9 := w10; w10 := w11; w11 := w12; w12 := w13; w13 := w14; w14 := w15
    t := t + 1
  return ⟨h.h0 + a, h.h1 + b, h.h2 + c, h.h3 + d, h.h4 + e, h.h5 + f, h.h6 + g, h.h7 + hh⟩

def hash (msg : @& ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let padZeros := (239 - (len % 128)) % 128
  let total := len + 1 + padZeros + 16
  let mut p := ByteArray.emptyWithCapacity total
  p := ByteArray.copySlice msg 0 p 0 len false
  p := p.push 0x80
  let mut z : USize := 0
  let zEnd := padZeros.toUSize + 8
  while z < zEnd do
    p := p.push 0
    z := z + 1
  p := pushU64BE p (len * 8).toUInt64
  let mut h := H0
  let blocks := (p.usize) >>> 7
  let mut i : USize := 0
  while i < blocks do
    h := compress h p (i <<< 7)
    i := i + 1
  return h.toBytes

end Sha512

def sha512 (b : ByteArray) : ByteArray := Sha512.hash b

/-- HMAC over a hash with the given block size. -/
def hmac (h : ByteArray → ByteArray) (blockSize : Nat) (key msg : ByteArray) : ByteArray := Id.run do
  let k := if key.size > blockSize then h key else key
  let kSpan := ByteSpan.whole k
  let bsU := blockSize.toUSize
  let mut ipad := ByteArray.emptyWithCapacity (blockSize + msg.size)
  let mut opad := ByteArray.emptyWithCapacity (blockSize + 64)
  let mut i : USize := 0
  while i < bsU do
    let kb : UInt8 := if i < kSpan.len then kSpan.getU8 k i else 0
    ipad := ipad.push (kb ^^^ 0x36)
    opad := opad.push (kb ^^^ 0x5c)
    i := i + 1
  let inner := h (ByteArray.copySlice msg 0 ipad blockSize msg.size false)
  return h (ByteArray.copySlice inner 0 opad blockSize inner.size false)

def hmacSha256 (key msg : ByteArray) : ByteArray := hmac sha256 64 key msg
def hmacSha512 (key msg : ByteArray) : ByteArray := hmac sha512 128 key msg

/-- PBKDF2-HMAC-SHA512 (BIP39 uses 2048 rounds and a 64-byte key). -/
def pbkdf2HmacSha512 (password salt : ByteArray) (rounds : Nat := 2048) (keyLength : Nat := 64) : ByteArray := Id.run do
  let blocks := (keyLength + 63) / 64
  let mut out := ByteArray.emptyWithCapacity (blocks * 64)
  for i in [1:blocks + 1] do
    let mut u := hmacSha512 password (salt ++ u32BE i.toUInt32)
    let mut t := ByteArray.copySlice u 0 (ByteArray.emptyWithCapacity 64) 0 u.size false
    let mut r : USize := 1
    let rEnd := rounds.toUSize
    while r < rEnd do
      u := hmacSha512 password u
      let uSpan := ByteSpan.whole u
      let mut j : USize := 0
      while j < 64 do
        if hj : j.toNat < t.size then
          let tv := t.uget j hj
          let uv := uSpan.getU8 u j
          t := t.uset j (tv ^^^ uv) hj
        j := j + 1
      r := r + 1
    out := out ++ t
  return if out.size == keyLength then out else out.extract 0 keyLength

end Winnow
