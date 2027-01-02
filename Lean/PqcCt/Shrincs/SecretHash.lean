import SecpCt.SecretNonce
import PqcCt.Shrincs.Params

/-! # Secret SHA-256 routing for SHRINCS (`PqcCt.Shrincs.SecretHash`)

Routes all secret-keyed SHRINCS hashes (`PRF`, `PRF_msg_sl`, `PRF_msg_sf`) through
`SecpCt.SecretSha256.compress` (`@[secret]` + `@*`, audited by `lean-bincheck sail-audit --strict`)
so `skSeed` and `skPrf` never pass through plain `Secp.Sha256.compress`.

Each `@[noinline, secret]` helper takes ≤ 5 register arguments (`s` in `arg0`) to guarantee zero
stack-passed arguments and zero unwiped stack spills under ARM64 and x86-64 `sail-audit --strict`. -/

namespace PqcCt.Shrincs.SecretHash

open SecpCt

/-- Write schedule words `w0..w3` into `s` (`s` in `arg0`, 5 GPR args total). -/
@[noinline, secret]
def setWords0_3 (s : @* SecretSha256) (w0 w1 w2 w3 : UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   w0, w1, w2, w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Write schedule words `w4..w7` into `s`. -/
@[noinline, secret]
def setWords4_7 (s : @* SecretSha256) (w4 w5 w6 w7 : UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.w0, s.w1, s.w2, s.w3, w4, w5, w6, w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Write schedule words `w8..w11` into `s`. -/
@[noinline, secret]
def setWords8_11 (s : @* SecretSha256) (w8 w9 w10 w11 : UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, w8, w9, w10, w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Write schedule words `w12..w15` into `s`. -/
@[noinline, secret]
def setWords12_15 (s : @* SecretSha256) (w12 w13 w14 w15 : UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.w0, s.w1, s.w2, s.w3, s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, w12, w13, w14, w15⟩

/-- Load a 16-byte secret HMAC key XOR `pad` into `w0..w3` and fill `w4..w15` with `fillXorPad`. -/
@[noinline, secret]
def setHmacKey0_3 (s : @* SecretSha256) (k0 k1 k2 k3 : UInt32) (pad : @pub UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   k0 ^^^ pad, k1 ^^^ pad, k2 ^^^ pad, k3 ^^^ pad,
   s.w4, s.w5, s.w6, s.w7, s.w8, s.w9, s.w10, s.w11, s.w12, s.w13, s.w14, s.w15⟩

/-- Fill `w4..w15` with the public HMAC padded word `fillXorPad`. -/
@[noinline, secret]
def fillHmacTail (s : @* SecretSha256) (pf : @pub UInt32) : @* SecretSha256 :=
  ⟨s.h0, s.h1, s.h2, s.h3, s.h4, s.h5, s.h6, s.h7,
   s.v0, s.v1, s.v2, s.v3, s.v4, s.v5, s.v6, s.v7,
   s.w0, s.w1, s.w2, s.w3, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf, pf⟩

/-- Declassify the first 4 chaining words (`h0..h3`, 16 bytes) after `SecretSha256.compress`. -/
@[noinline, secret]
def reveal16 (s : @& SecretSha256) : UInt32 × UInt32 × UInt32 × UInt32 :=
  (declassify% "SHRINCS PRF/HMAC 16-byte digest word" s.h0,
   declassify% "SHRINCS PRF/HMAC 16-byte digest word" s.h1,
   declassify% "SHRINCS PRF/HMAC 16-byte digest word" s.h2,
   declassify% "SHRINCS PRF/HMAC 16-byte digest word" s.h3)

/-- Declassify the last 4 chaining words (`h4..h7`, 16 bytes) for HMAC inner → outer handoff. -/
@[noinline, secret]
def revealHi16 (s : @& SecretSha256) : UInt32 × UInt32 × UInt32 × UInt32 :=
  (declassify% "SHRINCS HMAC inner 32-byte digest word" s.h4,
   declassify% "SHRINCS HMAC inner 32-byte digest word" s.h5,
   declassify% "SHRINCS HMAC inner 32-byte digest word" s.h6,
   declassify% "SHRINCS HMAC inner 32-byte digest word" s.h7)

/-- Read a big-endian `UInt32` from `b[off..off+4]` (zero-padded if out of bounds). -/
@[inline] def readBE32 (b : ByteArray) (off : Nat) : UInt32 :=
  let byte (k : Nat) : UInt32 :=
    if h : off + k < b.size then (b[off + k]'h).toUInt32 else 0
  (byte 0 <<< 24) ||| (byte 1 <<< 16) ||| (byte 2 <<< 8) ||| byte 3

private def words4ToBytes16 (w : UInt32 × UInt32 × UInt32 × UInt32) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 16) w.1) w.2.1) w.2.2.1) w.2.2.2

/-- Secret `PRF(mid, skSeed_16, adrs_22)` compressed strictly via `SecpCt.SecretSha256.compress`. -/
def prfFromMid16 (mid : Secp.Sha256.State) (skSeed adrs : ByteArray) : ByteArray :=
  let a0 := readBE32 adrs 0
  let a1 := readBE32 adrs 4
  let a2 := readBE32 adrs 8
  let a3 := readBE32 adrs 12
  let a4 := readBE32 adrs 16
  let aTail := (if h : 20 < adrs.size then (adrs[20]'h).toUInt32 <<< 24 else 0)
           ||| (if h : 21 < adrs.size then (adrs[21]'h).toUInt32 <<< 16 else 0)
  let sk0 := (if h : 0 < skSeed.size then (skSeed[0]'h).toUInt32 <<< 8 else 0)
         ||| (if h : 1 < skSeed.size then (skSeed[1]'h).toUInt32 else 0)
  let w5 := aTail ||| sk0
  let w6 := readBE32 skSeed 2
  let w7 := readBE32 skSeed 6
  let w8 := readBE32 skSeed 10
  let w9 := ((if h : 14 < skSeed.size then (skSeed[14]'h).toUInt32 <<< 24 else 0)
         ||| (if h : 15 < skSeed.size then (skSeed[15]'h).toUInt32 <<< 16 else 0)
         ||| 0x8000)
  let s := SecretSha256.ofState mid
  let s := setWords0_3 s a0 a1 a2 a3
  let s := setWords4_7 s a4 w5 w6 w7
  let s := setWords8_11 s w8 w9 0 0
  let s := setWords12_15 s 0 0 0 0x0330
  let s := SecretSha256.compress s
  words4ToBytes16 (reveal16 s)

/-- Secret HMAC-SHA256 truncated to 16 bytes for a 16-byte `skPrf` padded with `fillByte` (`0x00` or `0xFF`)
to a 64-byte key block. Both ipad and opad secret blocks run through `SecpCt.SecretSha256.compress`. -/
def hmacSha256Trunc16 (skPrf : ByteArray) (fillByte : UInt8) (msg : ByteArray) : ByteArray :=
  let k0 := readBE32 skPrf 0
  let k1 := readBE32 skPrf 4
  let k2 := readBE32 skPrf 8
  let k3 := readBE32 skPrf 12
  let f := fillByte.toUInt32
  let fill32 := (f <<< 24) ||| (f <<< 16) ||| (f <<< 8) ||| f
  -- Inner hash: H((key ⊕ ipad) || msg)
  let si := SecretSha256.ofState Secp.Sha256.H0
  let si := setHmacKey0_3 si k0 k1 k2 k3 0x36363636
  let si := fillHmacTail si (fill32 ^^^ 0x36363636)
  let si := SecretSha256.compress si
  let innerTail := msg ++ SecpCt.Sha256.padTail (64 + msg.size)
  let si := SecretSha256.absorb innerTail 0 (innerTail.size / 64) si
  let ihLo := reveal16 si
  let ihHi := revealHi16 si
  -- Outer hash: H((key ⊕ opad) || inner_digest)
  let so := SecretSha256.ofState Secp.Sha256.H0
  let so := setHmacKey0_3 so k0 k1 k2 k3 0x5c5c5c5c
  let so := fillHmacTail so (fill32 ^^^ 0x5c5c5c5c)
  let so := SecretSha256.compress so
  let so := setWords0_3 so ihLo.1 ihLo.2.1 ihLo.2.2.1 ihLo.2.2.2
  let so := setWords4_7 so ihHi.1 ihHi.2.1 ihHi.2.2.1 ihHi.2.2.2
  let so := setWords8_11 so 0x80000000 0 0 0
  let so := setWords12_15 so 0 0 0 0x0300
  let so := SecretSha256.compress so
  words4ToBytes16 (reveal16 so)

end PqcCt.Shrincs.SecretHash
