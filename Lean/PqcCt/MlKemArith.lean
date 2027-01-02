import PqcCt.KeccakWords
import PqcCt.MlKemParams

/-! # ML-KEM-768 constant-time modular arithmetic, NTT, CBD, and serialization (`PqcCt.MlKemArith`)

All modular reductions use signed Montgomery multiplication (`montgomeryReduce`), signed Barrett
reduction (`barrettReduce`), and branchless conditional add/subtract (`caddq`/`csubq`) with zero
hardware divisions (`udiv`/`urem`/`sdiv`/`srem`) and zero `Nat` arithmetic in coefficients.

Compression (`compressD`) uses exact fixed-point multiply-shift (`M = 1290168`, `shift = 32`),
which equals `⌊(x · 2^d + 1664) / 3329⌋ mod 2^d` for every `x ∈ [0, 3328]` and `d ∈ {1, 4, 5, 10, 11}`.

`PqcCt/MlKemProofs.lean` proves Montgomery, Barrett, `caddq`/`csubq`, `compressD`, and NTT/InvNTT
butterfly correctness with `0 sorry`. -/

namespace PqcCt.MlKem768

/-! ## Core Signed Reductions (Zero Division) -/

/-- Signed Montgomery reduction: given `a ∈ [-q·2^15, q·2^15)`, computes `r ≡ a · 2^(-16) (mod q)`
with `|r| < q`. Uses `QINV = -3327` (`3329 · (-3327) ≡ 1 mod 2^16`). -/
@[inline] def montgomeryReduce (a : Int32) : Int16 :=
  let t : Int16 := a.toInt16 * qInvI16
  ((a - t.toInt32 * qI32) >>> (16 : Int32)).toInt16

/-- Signed Montgomery multiplication of two 16-bit signed residues: `a · b · 2^(-16) mod q`. -/
@[inline] def fqmul (a b : Int16) : Int16 :=
  montgomeryReduce (a.toInt32 * b.toInt32)

/-- Signed Barrett reduction: computes `r ≡ a (mod q)` with `r ∈ [-1664, 1664]` for all `a : Int16`. -/
@[inline] def barrettReduce (a : Int16) : Int16 :=
  let t : Int32 := (barrettV * a.toInt32 + ((1 : Int32) <<< (25 : Int32))) >>> (26 : Int32)
  a - (t * qI32).toInt16

/-- Branchless add `q` if `a < 0`: maps `[-q, q - 1]` to `[0, q - 1]`. -/
@[inline] def caddq (a : Int16) : Int16 :=
  a + ((a >>> (15 : Int16)) &&& qI16)

/-- Branchless subtract `q` if `a ≥ q`: maps `[0, 2q - 1]` to `[0, q - 1]`. -/
@[inline] def csubq (a : Int16) : Int16 :=
  let d := a - qI16
  d + ((d >>> (15 : Int16)) &&& qI16)

/-- Canonicalize any `Int16` to `[0, q - 1]` without branches or division. -/
@[inline] def canonQ (a : Int16) : Int16 :=
  csubq (caddq (barrettReduce a))

/-- Division-free FIPS 203 `Compress_d(x)` for `x ∈ [0, q - 1]` and `d ∈ {1, 4, 5, 10, 11}`. -/
@[inline] def compressD (x : UInt16) (d : UInt64) : UInt16 :=
  let num : UInt64 := (x.toUInt64 <<< d) + 1664
  let qd : UInt64 := (num * compressMul) >>> 32
  let mask : UInt64 := ((1 : UInt64) <<< d) - 1
  (qd &&& mask).toUInt16

/-- Division-free FIPS 203 `Decompress_d(y)` for `y ∈ [0, 2^d - 1]` and `d ∈ {1, 4, 5, 10, 11}`. -/
@[inline] def decompressD (y : UInt16) (d : UInt64) : Int16 :=
  let num : UInt64 := y.toUInt64 * qU64 + ((1 : UInt64) <<< (d - 1))
  (num >>> d).toUInt16.toInt16

/-! ## Polynomial Type and Helpers (`Array Int16` of length 256) -/

abbrev Poly := Array Int16

def Poly.zero : Poly := Array.replicate 256 (0 : Int16)

@[inline] def Poly.get (p : Poly) (i : Nat) : Int16 :=
  if h : i < p.size then p[i]'h else 0

@[inline] def Poly.set (p : Poly) (i : Nat) (v : Int16) : Poly :=
  if h : i < p.size then Array.set p i v h else p

/-- Apply `barrettReduce` to all 256 coefficients. -/
def Poly.reduce (p : Poly) : Poly := Id.run do
  let mut r := p
  for i in [0:256] do
    r := r.set i (barrettReduce (r.get i))
  return r

/-- Apply `canonQ` to all 256 coefficients, returning values in `[0, 3328]`. -/
def Poly.canon (p : Poly) : Poly := Id.run do
  let mut r := p
  for i in [0:256] do
    r := r.set i (canonQ (r.get i))
  return r

/-- Coefficientwise addition (unreduced). -/
def Poly.add (a b : Poly) : Poly := Id.run do
  let mut r := Poly.zero
  for i in [0:256] do
    r := r.set i (a.get i + b.get i)
  return r

/-- Coefficientwise subtraction (unreduced). -/
def Poly.sub (a b : Poly) : Poly := Id.run do
  let mut r := Poly.zero
  for i in [0:256] do
    r := r.set i (a.get i - b.get i)
  return r

/-! ## NTT, InvNTT, and Base-Case Multiplication (FIPS 203 Algorithms 9–12) -/

/-- Forward Cooley-Tukey NTT in-place using signed Montgomery twiddles `zetasMont`.
Input coefficients in standard form; output coefficients in bit-reversed NTT domain. -/
def ntt (p : Poly) : Poly := Id.run do
  let mut r := p
  let mut k := 1
  let mut len := 128
  while len ≥ 2 do
    let mut start := 0
    while start < 256 do
      let zeta := zetaMont k
      k := k + 1
      for j in [start : start + len] do
        let t := fqmul zeta (r.get (j + len))
        let u := r.get j
        r := r.set (j + len) (u - t)
        r := r.set j (u + t)
      start := start + 2 * len
    len := len / 2
  return r

/-- Inverse Gentleman-Sande NTT in-place using signed Montgomery twiddles `zetasMont`.
Multiplies out by `invNttF = 1441` (`128⁻¹ · R² mod q`) so the output carries one factor of `R = 2^16`. -/
def invNtt (p : Poly) : Poly := Id.run do
  let mut r := p
  let mut k := 127
  let mut len := 2
  while len ≤ 128 do
    let mut start := 0
    while start < 256 do
      let zeta := zetaMont k
      k := k - 1
      for j in [start : start + len] do
        let u := r.get j
        let v := r.get (j + len)
        r := r.set j (barrettReduce (u + v))
        r := r.set (j + len) (fqmul zeta (v - u))
      start := start + 2 * len
    len := len * 2
  for j in [0:256] do
    r := r.set j (fqmul (r.get j) invNttF)
  return r

/-- Convert every coefficient from standard form to Montgomery form (`a · 2^16 mod q`) via `fqmul a 1353`. -/
def Poly.toMont (p : Poly) : Poly := Id.run do
  let f : Int16 := 1353 -- 2^32 mod 3329 = 1353
  let mut r := p
  for i in [0:256] do
    r := r.set i (fqmul (r.get i) f)
  return r

/-- Single degree-1 polynomial product modulo `X^2 - zeta` in Montgomery form (`basemul`). -/
@[inline] def basemul (a0 a1 b0 b1 zeta : Int16) : Int16 × Int16 :=
  let r0 := fqmul (fqmul a1 b1) zeta + fqmul a0 b0
  let r1 := fqmul a0 b1 + fqmul a1 b0
  (r0, r1)

/-- Pointwise multiplication of two NTT-domain polynomials (outputs `a ∘ b · R⁻¹ mod q`). -/
def polyBaseMulMont (a b : Poly) : Poly := Id.run do
  let mut r := Poly.zero
  for i in [0:64] do
    let zeta := zetaMont (64 + i)
    let j0 := 4 * i
    let (r0, r1) := basemul (a.get j0) (a.get (j0 + 1)) (b.get j0) (b.get (j0 + 1)) zeta
    let (r2, r3) := basemul (a.get (j0 + 2)) (a.get (j0 + 3)) (b.get (j0 + 2)) (b.get (j0 + 3)) (-zeta)
    r := r.set j0 r0
    r := r.set (j0 + 1) r1
    r := r.set (j0 + 2) r2
    r := r.set (j0 + 3) r3
  return r

/-! ## Sampling: `SampleNTT` (Streaming `A-hat[i][j]`) and `SamplePolyCBD_2` -/

/-- FIPS 203 Algorithm 7 `SampleNTT`: streams `SHAKE128(ρ || j || i)` one 168-byte block at a time
and fills a single 256-coefficient polynomial in NTT domain (zero 4.5 KiB matrix retained). -/
def sampleNTT (rho : ByteArray) (j i : UInt8) : Poly := Id.run do
  let mut xof := Keccak.ShakeState.init128.absorb rho
  xof := xof.absorb (ByteArray.mk #[j, i])
  xof := xof.finalize
  let mut p := Poly.zero
  let mut ctr := 0
  while ctr < 256 do
    let (blk, nextXof) := xof.squeezeBlock
    xof := nextXof
    let mut pos := 0
    while ctr < 256 && pos + 3 ≤ blk.size do
      let b0 := (if h : pos < blk.size then blk[pos]'h else 0).toUInt16
      let b1 := (if h : pos + 1 < blk.size then blk[pos + 1]'h else 0).toUInt16
      let b2 := (if h : pos + 2 < blk.size then blk[pos + 2]'h else 0).toUInt16
      let d1 := b0 ||| ((b1 &&& 0x0F) <<< 8)
      let d2 := (b1 >>> 4) ||| (b2 <<< 4)
      if d1 < 3329 then
        p := p.set ctr d1.toInt16
        ctr := ctr + 1
      if d2 < 3329 && ctr < 256 then
        p := p.set ctr d2.toInt16
        ctr := ctr + 1
      pos := pos + 3
  return p

/-- FIPS 203 Algorithm 8 `SamplePolyCBD_2` on a 128-byte byte array. -/
def sampleCbd2 (bytes : ByteArray) : Poly := Id.run do
  let mut p := Poly.zero
  for i in [0:32] do
    let b0 := (if h : 4 * i < bytes.size then bytes[4 * i]'h else 0).toUInt32
    let b1 := (if h : 4 * i + 1 < bytes.size then bytes[4 * i + 1]'h else 0).toUInt32
    let b2 := (if h : 4 * i + 2 < bytes.size then bytes[4 * i + 2]'h else 0).toUInt32
    let b3 := (if h : 4 * i + 3 < bytes.size then bytes[4 * i + 3]'h else 0).toUInt32
    let t : UInt32 := b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24)
    let mut d : UInt32 := t &&& 0x55555555
    d := d + ((t >>> 1) &&& 0x55555555)
    for j in [0:8] do
      let a := ((d >>> (4 * j).toUInt32) &&& 0x3).toUInt16.toInt16
      let b := ((d >>> (4 * j + 2).toUInt32) &&& 0x3).toUInt16.toInt16
      p := p.set (8 * i + j) (a - b)
  return p

/-! ## FIPS 203 Byte Encoding & Decoding (`d = 1, 4, 10, 12`) -/

/-- `ByteEncode_12`: packs 256 canonical coefficients (`[0, 3328]`) into 384 bytes. -/
def polyToBytes12 (p : Poly) : ByteArray := Id.run do
  let pc := p.canon
  let mut out := ByteArray.emptyWithCapacity 384
  for i in [0:128] do
    let t0 := (pc.get (2 * i)).toUInt16
    let t1 := (pc.get (2 * i + 1)).toUInt16
    out := out.push t0.toUInt8
    out := out.push (((t0 >>> 8) ||| (t1 <<< 4)).toUInt8)
    out := out.push ((t1 >>> 4).toUInt8)
  return out

/-- `ByteDecode_12`: unpacks 384 bytes into 256 coefficients in `[0, 4095]`. -/
def polyFromBytes12 (b : ByteArray) (off : Nat := 0) : Poly := Id.run do
  let mut p := Poly.zero
  for i in [0:128] do
    let b0 := (if h : off + 3 * i < b.size then b[off + 3 * i]'h else 0).toUInt16
    let b1 := (if h : off + 3 * i + 1 < b.size then b[off + 3 * i + 1]'h else 0).toUInt16
    let b2 := (if h : off + 3 * i + 2 < b.size then b[off + 3 * i + 2]'h else 0).toUInt16
    p := p.set (2 * i) (b0 ||| ((b1 &&& 0x0F) <<< 8)).toInt16
    p := p.set (2 * i + 1) ((b1 >>> 4) ||| (b2 <<< 4)).toInt16
  return p

/-- Check FIPS 203 §7.2 modulus check on a 384-byte `ByteEncode_12` block: every coeff `< 3329`. -/
def checkBytes12ModQ (b : ByteArray) (off : Nat := 0) : Bool := Id.run do
  if off + 384 > b.size then return false
  for i in [0:128] do
    let b0 := (if h : off + 3 * i < b.size then b[off + 3 * i]'h else 0).toUInt16
    let b1 := (if h : off + 3 * i + 1 < b.size then b[off + 3 * i + 1]'h else 0).toUInt16
    let b2 := (if h : off + 3 * i + 2 < b.size then b[off + 3 * i + 2]'h else 0).toUInt16
    let c0 := b0 ||| ((b1 &&& 0x0F) <<< 8)
    let c1 := (b1 >>> 4) ||| (b2 <<< 4)
    if c0 ≥ 3329 || c1 ≥ 3329 then return false
  return true

/-- `Compress_10` + `ByteEncode_10`: packs 256 coefficients into 320 bytes. -/
def polyCompress10 (p : Poly) : ByteArray := Id.run do
  let pc := p.canon
  let mut out := ByteArray.emptyWithCapacity 320
  for i in [0:64] do
    let t0 := compressD (pc.get (4 * i)).toUInt16 10
    let t1 := compressD (pc.get (4 * i + 1)).toUInt16 10
    let t2 := compressD (pc.get (4 * i + 2)).toUInt16 10
    let t3 := compressD (pc.get (4 * i + 3)).toUInt16 10
    out := out.push t0.toUInt8
    out := out.push ((t0 >>> 8) ||| (t1 <<< 2)).toUInt8
    out := out.push ((t1 >>> 6) ||| (t2 <<< 4)).toUInt8
    out := out.push ((t2 >>> 4) ||| (t3 <<< 6)).toUInt8
    out := out.push (t3 >>> 2).toUInt8
  return out

/-- `ByteDecode_10` + `Decompress_10`: unpacks 320 bytes into 256 coefficients. -/
def polyDecompress10 (b : ByteArray) (off : Nat := 0) : Poly := Id.run do
  let mut p := Poly.zero
  for i in [0:64] do
    let b0 := (if h : off + 5 * i < b.size then b[off + 5 * i]'h else 0).toUInt16
    let b1 := (if h : off + 5 * i + 1 < b.size then b[off + 5 * i + 1]'h else 0).toUInt16
    let b2 := (if h : off + 5 * i + 2 < b.size then b[off + 5 * i + 2]'h else 0).toUInt16
    let b3 := (if h : off + 5 * i + 3 < b.size then b[off + 5 * i + 3]'h else 0).toUInt16
    let b4 := (if h : off + 5 * i + 4 < b.size then b[off + 5 * i + 4]'h else 0).toUInt16
    let t0 := (b0 ||| (b1 <<< 8)) &&& 0x3FF
    let t1 := ((b1 >>> 2) ||| (b2 <<< 6)) &&& 0x3FF
    let t2 := ((b2 >>> 4) ||| (b3 <<< 4)) &&& 0x3FF
    let t3 := ((b3 >>> 6) ||| (b4 <<< 2)) &&& 0x3FF
    p := p.set (4 * i) (decompressD t0 10)
    p := p.set (4 * i + 1) (decompressD t1 10)
    p := p.set (4 * i + 2) (decompressD t2 10)
    p := p.set (4 * i + 3) (decompressD t3 10)
  return p

/-- `Compress_4` + `ByteEncode_4`: packs 256 coefficients into 128 bytes. -/
def polyCompress4 (p : Poly) : ByteArray := Id.run do
  let pc := p.canon
  let mut out := ByteArray.emptyWithCapacity 128
  for i in [0:128] do
    let t0 := compressD (pc.get (2 * i)).toUInt16 4
    let t1 := compressD (pc.get (2 * i + 1)).toUInt16 4
    out := out.push (t0 ||| (t1 <<< 4)).toUInt8
  return out

/-- `ByteDecode_4` + `Decompress_4`: unpacks 128 bytes into 256 coefficients. -/
def polyDecompress4 (b : ByteArray) (off : Nat := 0) : Poly := Id.run do
  let mut p := Poly.zero
  for i in [0:128] do
    let bi := (if h : off + i < b.size then b[off + i]'h else 0).toUInt16
    p := p.set (2 * i) (decompressD (bi &&& 0x0F) 4)
    p := p.set (2 * i + 1) (decompressD (bi >>> 4) 4)
  return p

/-- `Compress_1` + `ByteEncode_1`: packs 256 coefficients into 32 message bytes. -/
def polyToMsg (p : Poly) : ByteArray := Id.run do
  let pc := p.canon
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    let mut byte : UInt8 := 0
    for j in [0:8] do
      let bit := compressD (pc.get (8 * i + j)).toUInt16 1
      byte := byte ||| (bit.toUInt8 <<< j.toUInt8)
    out := out.push byte
  return out

/-- `ByteDecode_1` + `Decompress_1`: unpacks 32 message bytes into 256 coefficients (`0` or `1665`). -/
def polyFromMsg (msg : ByteArray) : Poly := Id.run do
  let mut p := Poly.zero
  for i in [0:32] do
    let byte := if h : i < msg.size then msg[i]'h else 0
    for j in [0:8] do
      let bit : UInt64 := ((byte >>> j.toUInt8) &&& 1).toUInt64
      let mask : Int16 := (CT.mask64 bit).toUInt16.toInt16
      p := p.set (8 * i + j) (mask &&& (1665 : Int16))
  return p

end PqcCt.MlKem768
