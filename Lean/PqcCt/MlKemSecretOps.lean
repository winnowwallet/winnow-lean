import PqcCt.KeccakWords
import PqcCt.MlKemParams

/-! # Secret scalar kernels & `SecretBuffer` primitives for ML-KEM-768 (`PqcCt.MlKemSecretOps`)

Every secret coefficient (`s`, `e`, `y`, `e₁`, `e₂`, `u`, `v`, `m'`, `r'`, `c'`, `K'`, `K̄`) lives
exclusively in `@[secret]` `UInt64` cells or fixed-capacity `@* SecretBuffer` slabs.

All `@[noinline, secret]` kernels operate purely on scalar machine integers (`Int16`, `Int32`,
`UInt8`, `UInt16`, `UInt64`, `@pub USize`) — zero `Nat`, zero hardware division, zero
secret-dependent branches, and zero secret-indexed memory accesses. -/

namespace PqcCt.MlKem768

/-- Compact 64-byte FIPS 203 ML-KEM-768 secret key seed `(d, z)` held at rest in `@[secret]` words. -/
@[secret]
structure SecretSeed where
  d0 : UInt64
  d1 : UInt64
  d2 : UInt64
  d3 : UInt64
  z0 : UInt64
  z1 : UInt64
  z2 : UInt64
  z3 : UInt64

/-- Constant-time 32-byte secret key/message/shared-secret block (`4 × UInt64`). -/
@[secret]
structure SecretKey32 where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64

namespace SecretBuf

/-! ## `SecretBuffer` Little-Endian `Int16` Accessors (`@pub` Byte Offset) -/

@[inline, secret]
def loadI16 (b : @& SecretBuffer) (off : @pub USize) : Int16 :=
  let lo : UInt16 := (SecretBuffer.uget b off).toUInt16
  let hi : UInt16 := (SecretBuffer.uget b (off + 1)).toUInt16
  (lo ||| (hi <<< 8)).toInt16

@[inline, secret]
def storeI16 (b : @* SecretBuffer) (off : @pub USize) (v : Int16) : @* SecretBuffer :=
  let u : UInt16 := v.toUInt16
  let b := SecretBuffer.uset b off u.toUInt8
  SecretBuffer.uset b (off + 1) (u >>> 8).toUInt8

/-! ## Pure Scalar `@[noinline, secret]` Arithmetic Kernels -/

/-- Constant-time signed Montgomery reduction on a secret `Int32`. -/
@[noinline, secret]
def sMontReduce (a : Int32) : Int16 :=
  let t : Int16 := a.toInt16 * (-3327 : Int16)
  ((a - t.toInt32 * (3329 : Int32)) >>> (16 : Int32)).toInt16

/-- Constant-time signed Barrett reduction on a secret `Int16`. -/
@[noinline, secret]
def sBarrettReduce (a : Int16) : Int16 :=
  let t : Int32 := ((20159 : Int32) * a.toInt32 + ((1 : Int32) <<< (25 : Int32))) >>> (26 : Int32)
  a - (t * (3329 : Int32)).toInt16

/-- Constant-time canonical reduction to `[0, 3328]`. -/
@[noinline, secret]
def sCanonQ (a : Int16) : Int16 :=
  let r := sBarrettReduce a
  let r1 := r + ((r >>> (15 : Int16)) &&& (3329 : Int16))
  let d := r1 - (3329 : Int16)
  d + ((d >>> (15 : Int16)) &&& (3329 : Int16))

/-- Constant-time division-free `Compress_1` (`0` or `1`). -/
@[noinline, secret]
def sCompress1 (x : Int16) : UInt8 :=
  let u : UInt64 := (sCanonQ x).toUInt16.toUInt64
  let qd : UInt64 := (((u <<< 1) + 1664) * (1290168 : UInt64)) >>> 32
  (qd &&& 1).toUInt8

/-- Constant-time division-free `Compress_4` (`0..15`). -/
@[noinline, secret]
def sCompress4 (x : Int16) : UInt16 :=
  let u : UInt64 := (sCanonQ x).toUInt16.toUInt64
  let qd : UInt64 := (((u <<< 4) + 1664) * (1290168 : UInt64)) >>> 32
  (qd &&& 0xF).toUInt16

/-- Constant-time division-free `Compress_10` (`0..1023`). -/
@[noinline, secret]
def sCompress10 (x : Int16) : UInt16 :=
  let u : UInt64 := (sCanonQ x).toUInt16.toUInt64
  let qd : UInt64 := (((u <<< 10) + 1664) * (1290168 : UInt64)) >>> 32
  (qd &&& 0x3FF).toUInt16

/-! ## `@[noinline, secret]` `SecretBuffer` Polynomial Kernels -/

/-- Constant-time Cooley-Tukey butterfly at public byte offsets `(offU, offV)`. -/
@[noinline, secret]
def sNttButterfly (b : @* SecretBuffer) (offU offV : @pub USize) (zeta : @pub Int16) : @* SecretBuffer :=
  let u := loadI16 b offU
  let v := loadI16 b offV
  let t := sMontReduce (zeta.toInt32 * v.toInt32)
  let b := storeI16 b offV (u - t)
  storeI16 b offU (u + t)

/-- Constant-time Gentleman-Sande inverse butterfly at public byte offsets `(offU, offV)`. -/
@[noinline, secret]
def sInvNttButterfly (b : @* SecretBuffer) (offU offV : @pub USize) (zeta : @pub Int16) : @* SecretBuffer :=
  let u := loadI16 b offU
  let v := loadI16 b offV
  let sum := sBarrettReduce (u + v)
  let diff := sMontReduce (zeta.toInt32 * (v - u).toInt32)
  let b := storeI16 b offU sum
  storeI16 b offV diff

/-- Constant-time scalar multiply by `f` in Montgomery domain at public byte offset `off`. -/
@[noinline, secret]
def sScaleMont (b : @* SecretBuffer) (off : @pub USize) (f : @pub Int16) : @* SecretBuffer :=
  let v := loadI16 b off
  storeI16 b off (sMontReduce (v.toInt32 * f.toInt32))

/-- Constant-time add of `a[off]` into `acc[off]`. -/
@[noinline, secret]
def sAddCoeff (acc : @* SecretBuffer) (a : @& SecretBuffer) (off : @pub USize) : @* SecretBuffer :=
  storeI16 acc off (loadI16 acc off + loadI16 a off)

/-- Constant-time subtract of `a[off]` from `acc[off]`. -/
@[noinline, secret]
def sSubCoeff (acc : @* SecretBuffer) (a : @& SecretBuffer) (off : @pub USize) : @* SecretBuffer :=
  storeI16 acc off (loadI16 acc off - loadI16 a off)

/-- Constant-time `basemul` accumulation `(acc0, acc1) + (a0+a1·X)(b0+b1·X) mod (X²-ζ)` (public `a`). -/
@[noinline, secret]
def sBaseMulAccPub (acc : @* SecretBuffer) (a0 a1 zeta : @pub Int16)
    (b : @& SecretBuffer) (off : @pub USize) : @* SecretBuffer :=
  let b0 := loadI16 b off
  let b1 := loadI16 b (off + 2)
  let r0 := sMontReduce ((sMontReduce (a1.toInt32 * b1.toInt32)).toInt32 * zeta.toInt32) +
            sMontReduce (a0.toInt32 * b0.toInt32)
  let r1 := sMontReduce (a0.toInt32 * b1.toInt32) +
            sMontReduce (a1.toInt32 * b0.toInt32)
  let acc := storeI16 acc off (loadI16 acc off + r0)
  storeI16 acc (off + 2) (loadI16 acc (off + 2) + r1)

/-- Constant-time `basemul` accumulation where both `a` and `b` are secret `SecretBuffer`s. -/
@[noinline, secret]
def sBaseMulAccSec (acc : @* SecretBuffer) (a b : @& SecretBuffer)
    (off : @pub USize) (zeta : @pub Int16) : @* SecretBuffer :=
  let a0 := loadI16 a off
  let a1 := loadI16 a (off + 2)
  let b0 := loadI16 b off
  let b1 := loadI16 b (off + 2)
  let r0 := sMontReduce ((sMontReduce (a1.toInt32 * b1.toInt32)).toInt32 * zeta.toInt32) +
            sMontReduce (a0.toInt32 * b0.toInt32)
  let r1 := sMontReduce (a0.toInt32 * b1.toInt32) +
            sMontReduce (a1.toInt32 * b0.toInt32)
  let acc := storeI16 acc off (loadI16 acc off + r0)
  storeI16 acc (off + 2) (loadI16 acc (off + 2) + r1)

/-- Constant-time conditional byte selection (`a` if `eqBit == 1`, `b` if `eqBit == 0`). -/
@[noinline, secret]
def sSelectByte (eqBit : UInt64) (a b : UInt8) : UInt8 :=
  (CT.select64 (CT.mask64 eqBit) a.toUInt64 b.toUInt64).toUInt8

/-- Constant-time selection and explicit declassification of one final shared-secret byte. -/
@[noinline, secret]
def sSelectDeclassifyByte (eqBit : UInt64) (kTrue kFalse : @& SecretBuffer) (i : @pub USize) : UInt8 :=
  let a := SecretBuffer.uget kTrue i
  let b := SecretBuffer.uget kFalse i
  declassify% "ML-KEM-768 final shared secret byte after constant-time FO selection"
    (sSelectByte eqBit a b)

/-- Explicit declassification of one byte from a `SecretBuffer` (public `ek`, `ct`, or `Encaps` ss). -/
@[noinline, secret]
def sRevealByte (b : @& SecretBuffer) (i : @pub USize) : UInt8 :=
  declassify% "ML-KEM-768 explicit public output byte" (SecretBuffer.uget b i)

/-- Write a public byte at a public offset into a `SecretBuffer`. -/
@[noinline, secret]
def setPublicByte (b : @* SecretBuffer) (i : @pub USize) (v : @pub UInt8) : @* SecretBuffer :=
  SecretBuffer.uset b i v

/-- Store a public `Int16` at a public byte offset into a `SecretBuffer`. -/
@[noinline, secret]
def storePublicI16 (b : @* SecretBuffer) (off : @pub USize) (v : @pub Int16) : @* SecretBuffer :=
  storeI16 b off v

/-- Read a secret byte at a public offset (returns secret `UInt8`, stays in `@[secret]` context). -/
@[noinline, secret]
def readSecretByte (b : @& SecretBuffer) (i : @pub USize) : UInt8 :=
  SecretBuffer.uget b i

/-- Copy a secret byte from `src[srcOff]` to `dst[dstOff]` without leaking it. -/
@[noinline, secret]
def copySecretByte (src : @& SecretBuffer) (srcOff : @pub USize)
    (dst : @* SecretBuffer) (dstOff : @pub USize) : @* SecretBuffer :=
  SecretBuffer.uset dst dstOff (SecretBuffer.uget src srcOff)

/-- Read a little-endian 64-bit secret word at public offset `off`. -/
@[noinline, secret]
def readSecretU64 (b : @& SecretBuffer) (off : @pub USize) : UInt64 :=
  (SecretBuffer.uget b off).toUInt64
  ||| ((SecretBuffer.uget b (off + 1)).toUInt64 <<< 8)
  ||| ((SecretBuffer.uget b (off + 2)).toUInt64 <<< 16)
  ||| ((SecretBuffer.uget b (off + 3)).toUInt64 <<< 24)
  ||| ((SecretBuffer.uget b (off + 4)).toUInt64 <<< 32)
  ||| ((SecretBuffer.uget b (off + 5)).toUInt64 <<< 40)
  ||| ((SecretBuffer.uget b (off + 6)).toUInt64 <<< 48)
  ||| ((SecretBuffer.uget b (off + 7)).toUInt64 <<< 56)

@[inline, secret]
private def putSecretU64 (buf : @* SecretBuffer) (off : @pub USize) (w : UInt64) : @* SecretBuffer :=
  let buf := SecretBuffer.uset buf off w.toUInt8
  let buf := SecretBuffer.uset buf (off + 1) (w >>> 8).toUInt8
  let buf := SecretBuffer.uset buf (off + 2) (w >>> 16).toUInt8
  let buf := SecretBuffer.uset buf (off + 3) (w >>> 24).toUInt8
  let buf := SecretBuffer.uset buf (off + 4) (w >>> 32).toUInt8
  let buf := SecretBuffer.uset buf (off + 5) (w >>> 40).toUInt8
  let buf := SecretBuffer.uset buf (off + 6) (w >>> 48).toUInt8
  SecretBuffer.uset buf (off + 7) (w >>> 56).toUInt8

/-- Write 4 little-endian `UInt64` secret words into a 32-byte `SecretBuffer` at byte offset `0`. -/
@[noinline, secret]
def sWriteWords4 (b : @* SecretBuffer) (w0 w1 w2 w3 : UInt64) : @* SecretBuffer :=
  putSecretU64 (putSecretU64 (putSecretU64 (putSecretU64 b 0 w0) 8 w1) 16 w2) 24 w3

@[inline, secret]
private def putCbd2Byte (buf : @* SecretBuffer) (bOff : @pub USize) (byte : UInt8) : @* SecretBuffer :=
  let t : UInt32 := byte.toUInt32
  let d : UInt32 := (t &&& (0x55 : UInt32)) + ((t >>> (1 : UInt32)) &&& (0x55 : UInt32))
  let c0 := (d &&& (0x3 : UInt32)).toUInt16.toInt16 - ((d >>> (2 : UInt32)) &&& (0x3 : UInt32)).toUInt16.toInt16
  let c1 := ((d >>> (4 : UInt32)) &&& (0x3 : UInt32)).toUInt16.toInt16 - ((d >>> (6 : UInt32)) &&& (0x3 : UInt32)).toUInt16.toInt16
  storeI16 (storeI16 buf bOff c0) (bOff + 2) c1

/-- Constant-time CBD₂ unpacking of 1 secret lane (8 bytes → 16 coefficients) at public byte offset `off`. -/
@[noinline, secret]
def sCbd2Lane (p : @* SecretBuffer) (off : @pub USize) (lane : UInt64) : @* SecretBuffer :=
  let p := putCbd2Byte p off lane.toUInt8
  let p := putCbd2Byte p (off + 4) (lane >>> 8).toUInt8
  let p := putCbd2Byte p (off + 8) (lane >>> 16).toUInt8
  let p := putCbd2Byte p (off + 12) (lane >>> 24).toUInt8
  let p := putCbd2Byte p (off + 16) (lane >>> 32).toUInt8
  let p := putCbd2Byte p (off + 20) (lane >>> 40).toUInt8
  let p := putCbd2Byte p (off + 24) (lane >>> 48).toUInt8
  putCbd2Byte p (off + 28) (lane >>> 56).toUInt8

/-- Constant-time `Decompress_1` of one secret byte from `msgBuf[mIdx]` into 8 coefficients at `p[pOff]`. -/
@[noinline, secret]
def sFromMsgByte (msgBuf : @& SecretBuffer) (mIdx : @pub USize)
    (p : @* SecretBuffer) (pOff : @pub USize) : @* SecretBuffer :=
  let byte := SecretBuffer.uget msgBuf mIdx
  let p := storeI16 p pOff ((CT.mask64 ((byte &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 2) ((CT.mask64 (((byte >>> 1) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 4) ((CT.mask64 (((byte >>> 2) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 6) ((CT.mask64 (((byte >>> 3) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 8) ((CT.mask64 (((byte >>> 4) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 10) ((CT.mask64 (((byte >>> 5) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  let p := storeI16 p (pOff + 12) ((CT.mask64 (((byte >>> 6) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))
  storeI16 p (pOff + 14) ((CT.mask64 (((byte >>> 7) &&& 1).toUInt64)).toUInt16.toInt16 &&& (1665 : Int16))

/-- Constant-time `Compress_1` of 8 coefficients at `p[pOff]` into `msgBuf[mIdx]`. -/
@[noinline, secret]
def sToMsgByte (p : @& SecretBuffer) (pOff : @pub USize)
    (msgBuf : @* SecretBuffer) (mIdx : @pub USize) : @* SecretBuffer :=
  let v :=
    (sCompress1 (loadI16 p pOff))
    ||| (sCompress1 (loadI16 p (pOff + 2)) <<< 1)
    ||| (sCompress1 (loadI16 p (pOff + 4)) <<< 2)
    ||| (sCompress1 (loadI16 p (pOff + 6)) <<< 3)
    ||| (sCompress1 (loadI16 p (pOff + 8)) <<< 4)
    ||| (sCompress1 (loadI16 p (pOff + 10)) <<< 5)
    ||| (sCompress1 (loadI16 p (pOff + 12)) <<< 6)
    ||| (sCompress1 (loadI16 p (pOff + 14)) <<< 7)
  SecretBuffer.uset msgBuf mIdx v

/-- Constant-time pack of 4 `Compress_10` coefficients at `p[pOff]` into 5 bytes at `out[oOff]`. -/
@[noinline, secret]
def sPackCompress10 (out : @* SecretBuffer) (oOff : @pub USize)
    (p : @& SecretBuffer) (pOff : @pub USize) : @* SecretBuffer :=
  let t0 := sCompress10 (loadI16 p pOff)
  let t1 := sCompress10 (loadI16 p (pOff + 2))
  let t2 := sCompress10 (loadI16 p (pOff + 4))
  let t3 := sCompress10 (loadI16 p (pOff + 6))
  let out := SecretBuffer.uset out oOff t0.toUInt8
  let out := SecretBuffer.uset out (oOff + 1) ((t0 >>> 8) ||| (t1 <<< 2)).toUInt8
  let out := SecretBuffer.uset out (oOff + 2) ((t1 >>> 6) ||| (t2 <<< 4)).toUInt8
  let out := SecretBuffer.uset out (oOff + 3) ((t2 >>> 4) ||| (t3 <<< 6)).toUInt8
  SecretBuffer.uset out (oOff + 4) (t3 >>> 2).toUInt8

/-- Constant-time pack of 2 `Compress_4` coefficients at `p[pOff]` into 1 byte at `out[oOff]`. -/
@[noinline, secret]
def sPackCompress4 (out : @* SecretBuffer) (oOff : @pub USize)
    (p : @& SecretBuffer) (pOff : @pub USize) : @* SecretBuffer :=
  let t0 := sCompress4 (loadI16 p pOff)
  let t1 := sCompress4 (loadI16 p (pOff + 2))
  SecretBuffer.uset out oOff (t0 ||| (t1 <<< 4)).toUInt8

/-- Constant-time pack of 2 canonical coefficients (`ByteEncode_12`) at `p[pOff]` into 3 bytes at `out[oOff]`. -/
@[noinline, secret]
def sPackBytes12 (out : @* SecretBuffer) (oOff : @pub USize)
    (p : @& SecretBuffer) (pOff : @pub USize) : @* SecretBuffer :=
  let t0 := (sCanonQ (loadI16 p pOff)).toUInt16
  let t1 := (sCanonQ (loadI16 p (pOff + 2))).toUInt16
  let out := SecretBuffer.uset out oOff t0.toUInt8
  let out := SecretBuffer.uset out (oOff + 1) ((t0 >>> 8) ||| (t1 <<< 4)).toUInt8
  SecretBuffer.uset out (oOff + 2) (t1 >>> 4).toUInt8

/-- Constant-time unpack of 3 bytes (`ByteDecode_12`) at `src[sOff]` into 2 coefficients at `dst[dOff]`. -/
@[noinline, secret]
def sUnpackBytes12 (src : @& SecretBuffer) (sOff : @pub USize)
    (dst : @* SecretBuffer) (dOff : @pub USize) : @* SecretBuffer :=
  let b0 := (SecretBuffer.uget src sOff).toUInt16
  let b1 := (SecretBuffer.uget src (sOff + 1)).toUInt16
  let b2 := (SecretBuffer.uget src (sOff + 2)).toUInt16
  let dst := storeI16 dst dOff (b0 ||| ((b1 &&& 0x0F) <<< 8)).toInt16
  storeI16 dst (dOff + 2) ((b1 >>> 4) ||| (b2 <<< 4)).toInt16

/-- Constant-time pack + declassify 2 canonical coefficients for public `ek` serialization. -/
@[noinline, secret]
def sRevealBytes12 (p : @& SecretBuffer) (pOff : @pub USize) : UInt8 × UInt8 × UInt8 :=
  let t0 := (sCanonQ (loadI16 p pOff)).toUInt16
  let t1 := (sCanonQ (loadI16 p (pOff + 2))).toUInt16
  (declassify% "ML-KEM-768 public encapsulation key t-hat" t0.toUInt8,
   declassify% "ML-KEM-768 public encapsulation key t-hat" ((t0 >>> 8) ||| (t1 <<< 4)).toUInt8,
   declassify% "ML-KEM-768 public encapsulation key t-hat" (t1 >>> 4).toUInt8)

end SecretBuf

end PqcCt.MlKem768
