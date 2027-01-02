import PqcCt.Keccak
import PqcCt.MlKemArith
import PqcCt.MlKemSecretOps

/-! # FIPS 203 ML-KEM-768 secret-buffer implementation (`PqcCt.MlKemSecret`)

Implements `ML-KEM-768` (`KeyGen`, `Encaps`, `Decaps` from 64-byte `(d, z)` seed or 2400-byte `dk`):
- Compact **64-byte `(d, z)` seed** at rest; `s-hat` and scratch polynomials are expanded strictly
  into fixed-capacity `@* SecretBuffer` slabs and zeroized before return.
- Public matrix **`A-hat`** (`3 × 3` polynomials) is **streamed one polynomial at a time** from
  `SHAKE128(ρ || j || i)` — never storing 4.5 KiB.
- Secret PRF (`PRF_2`), `G(d || k)`, `G(m' || h)`, and `J(z || c)` execute inside `@[secret]`
  `SecretKeccak` cells.
- **Constant-time Fujisaki-Okamoto implicit rejection**: re-encrypted `c'` stays in a 1088-byte
  `@* SecretBuffer`, compared via `SecretBuffer.ctEq`, and `K` is selected against `J(z || c)` via
  `CT.select64` before the final 32-byte `declassify%`. -/

namespace PqcCt.MlKem768

/-! ## `SecretBuffer` Polynomial Drivers -/

private def sbNtt (b : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := b
  let mut idx := 1
  let mut len := 128
  while len ≥ 2 do
    let mut start := 0
    while start < 256 do
      let zeta := zetaMont idx
      idx := idx + 1
      for j in [start : start + len] do
        r := SecretBuf.sNttButterfly r (2 * j).toUSize (2 * (j + len)).toUSize zeta
      start := start + 2 * len
    len := len / 2
  return r

private def sbInvNtt (b : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := b
  let mut idx := 127
  let mut len := 2
  while len ≤ 128 do
    let mut start := 0
    while start < 256 do
      let zeta := zetaMont idx
      idx := idx - 1
      for j in [start : start + len] do
        r := SecretBuf.sInvNttButterfly r (2 * j).toUSize (2 * (j + len)).toUSize zeta
      start := start + 2 * len
    len := len * 2
  for j in [0:256] do
    r := SecretBuf.sScaleMont r (2 * j).toUSize invNttF
  return r

private def sbToMont (b : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := b
  for j in [0:256] do
    r := SecretBuf.sScaleMont r (2 * j).toUSize (1353 : Int16)
  return r

private def sbAdd (acc : @* SecretBuffer) (a : @& SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := acc
  for j in [0:256] do
    r := SecretBuf.sAddCoeff r a (2 * j).toUSize
  return r

private def sbSub (acc : @* SecretBuffer) (a : @& SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := acc
  for j in [0:256] do
    r := SecretBuf.sSubCoeff r a (2 * j).toUSize
  return r

private def sbBaseMulAccPub (acc : @* SecretBuffer) (a : @& Poly) (b : @& SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := acc
  for i in [0:64] do
    let zeta := zetaMont (64 + i)
    let j0 := 4 * i
    r := SecretBuf.sBaseMulAccPub r (a.get j0) (a.get (j0 + 1)) zeta b (2 * j0).toUSize
    r := SecretBuf.sBaseMulAccPub r (a.get (j0 + 2)) (a.get (j0 + 3)) (-zeta) b (2 * (j0 + 2)).toUSize
  return r

private def sbBaseMulAccSec (acc : @* SecretBuffer) (a b : @& SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := acc
  for i in [0:64] do
    let zeta := zetaMont (64 + i)
    let j0 := 4 * i
    r := SecretBuf.sBaseMulAccSec r a b (2 * j0).toUSize zeta
    r := SecretBuf.sBaseMulAccSec r a b (2 * (j0 + 2)).toUSize (-zeta)
  return r

/-- Sample secret `PRF_2(σ, nonce)` polynomial directly into a 512-byte `@* SecretBuffer`. -/
private def sbSampleCbd2 (s0 s1 s2 s3 : UInt64) (nonce : UInt8) (p : @* SecretBuffer) :
    @* SecretBuffer := Id.run do
  let st := SecretKeccak.prf2State s0 s1 s2 s3 nonce
  let mut r := p
  for i in [0:16] do
    let lane := SecretKeccak.getLane st i.toUSize
    r := SecretBuf.sCbd2Lane r (32 * i).toUSize lane
  let _ := SecretBuffer.wipe st
  return r

/-- Copy a public `Poly` into a 512-byte `SecretBuffer`. -/
private def sbFromPublicPoly (p : @& Poly) (dst : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := dst
  for j in [0:256] do
    r := SecretBuf.storePublicI16 r (2 * j).toUSize (p.get j)
  return r

/-- Copy public bytes into a `SecretBuffer` starting at offset `dstOff`. -/
private def sbCopyPublicBytes (src : @& ByteArray) (dst : @* SecretBuffer) (dstOff : Nat := 0) :
    @* SecretBuffer := Id.run do
  let mut r := dst
  for hi : i in [0:src.size] do
    r := SecretBuf.setPublicByte r (dstOff + i).toUSize (src[i]'hi.upper)
  return r

/-- Reveal 384 bytes of a `SecretBuffer` as `ByteEncode_12` (ONLY for public `ek` serialization). -/
private def sbRevealPoly12 (p : @& SecretBuffer) (dst : ByteArray) : ByteArray := Id.run do
  let mut out := dst
  for i in [0:128] do
    let (b0, b1, b2) := SecretBuf.sRevealBytes12 p (4 * i).toUSize
    out := out.push b0 |>.push b1 |>.push b2
  return out

private def sbFromMsg (msgBuf : @& SecretBuffer) (p : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := p
  for i in [0:32] do
    r := SecretBuf.sFromMsgByte msgBuf i.toUSize r (16 * i).toUSize
  return r

private def sbToMsg (p : @& SecretBuffer) (msgBuf : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let mut r := msgBuf
  for i in [0:32] do
    r := SecretBuf.sToMsgByte p (16 * i).toUSize r i.toUSize
  return r

private def sbWriteCompress10 (ctBuf : @* SecretBuffer) (off : Nat) (p : @& SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := ctBuf
  for i in [0:64] do
    r := SecretBuf.sPackCompress10 r (off + 5 * i).toUSize p (8 * i).toUSize
  return r

private def sbWriteCompress4 (ctBuf : @* SecretBuffer) (off : Nat) (p : @& SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := ctBuf
  for i in [0:128] do
    r := SecretBuf.sPackCompress4 r (off + i).toUSize p (4 * i).toUSize
  return r

private def sbWriteBytes12 (dst : @* SecretBuffer) (off : Nat) (p : @& SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := dst
  for i in [0:128] do
    r := SecretBuf.sPackBytes12 r (off + 3 * i).toUSize p (4 * i).toUSize
  return r

private def sbReadBytes12 (src : @& SecretBuffer) (off : Nat) (dst : @* SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut r := dst
  for i in [0:128] do
    r := SecretBuf.sUnpackBytes12 src (off + 3 * i).toUSize r (4 * i).toUSize
  return r

private def sbReveal32 (src : @& SecretBuffer) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    out := out.push (SecretBuf.sRevealByte src i.toUSize)
  return out

private def sbRevealCt (src : @& SecretBuffer) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity ctSize
  for i in [0:ctSize] do
    out := out.push (SecretBuf.sRevealByte src i.toUSize)
  return out

private def hashGFromSecretBuf (mBuf : @& SecretBuffer) (h : @& ByteArray) :
    @* SecretBuffer := Id.run do
  let mut s := SecretKeccak.zero ()
  for i in [0:4] do
    let w := SecretBuf.readSecretU64 mBuf (8 * i).toUSize
    s := SecretKeccak.xorLane s i.toUSize w
  s := SecretKeccak.absorbPublicBytes h 32 72 s
  return SecretKeccak.finalize 64 72 0x06 s

private def hashJFromSecretBuf (zBuf : @& SecretBuffer) (zOff : Nat) (ct : @& ByteArray) :
    @* SecretBuffer := Id.run do
  let mut s := SecretKeccak.zero ()
  for i in [0:4] do
    let w := SecretBuf.readSecretU64 zBuf (zOff + 8 * i).toUSize
    s := SecretKeccak.xorLane s i.toUSize w
  s := SecretKeccak.absorbPublicBytes ct 32 136 s
  let pos := (32 + ct.size) % 136
  return SecretKeccak.finalize pos 136 0x1F s

private def sbWriteKeccakFirst4 (s : @& SecretBuffer) (dst : @* SecretBuffer) : @* SecretBuffer :=
  SecretBuf.sWriteWords4 dst
    (SecretKeccak.getLane s 0)
    (SecretKeccak.getLane s 1)
    (SecretKeccak.getLane s 2)
    (SecretKeccak.getLane s 3)

/-! ## Secret K-PKE Internal Operations (Streamed `A-hat`) -/

private def kpkeEncryptSecret (ek : @& ByteArray) (msgBuf : @& SecretBuffer)
    (r0 r1 r2 r3 : UInt64) (ctBuf : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let rho := ek.extract 1152 1184
  let y0 := sbNtt (sbSampleCbd2 r0 r1 r2 r3 0 (SecretBuffer.alloc 512))
  let y1 := sbNtt (sbSampleCbd2 r0 r1 r2 r3 1 (SecretBuffer.alloc 512))
  let y2 := sbNtt (sbSampleCbd2 r0 r1 r2 r3 2 (SecretBuffer.alloc 512))
  let mut out := ctBuf
  -- u[i] = InvNTT(sum_j A-hat[j][i] * y[j]) + e1[i] (streams A-hat^T one poly at a time!)
  for i in [0:3] do
    let mut u := SecretBuffer.alloc 512
    u := sbBaseMulAccPub u (sampleNTT rho i.toUInt8 0) y0
    u := sbBaseMulAccPub u (sampleNTT rho i.toUInt8 1) y1
    u := sbBaseMulAccPub u (sampleNTT rho i.toUInt8 2) y2
    u := sbInvNtt u
    let e1 := sbSampleCbd2 r0 r1 r2 r3 (3 + i).toUInt8 (SecretBuffer.alloc 512)
    u := sbAdd u e1
    discard <| SecretBuffer.wipe e1
    out := sbWriteCompress10 out (i * 320) u
    discard <| SecretBuffer.wipe u
  -- v = InvNTT(t-hat^T * y) + e2 + Decompress_1(m)
  let mut v := SecretBuffer.alloc 512
  v := sbBaseMulAccPub v (polyFromBytes12 ek 0) y0
  v := sbBaseMulAccPub v (polyFromBytes12 ek 384) y1
  v := sbBaseMulAccPub v (polyFromBytes12 ek 768) y2
  v := sbInvNtt v
  let e2 := sbSampleCbd2 r0 r1 r2 r3 6 (SecretBuffer.alloc 512)
  v := sbAdd v e2
  let mp := sbFromMsg msgBuf (SecretBuffer.alloc 512)
  v := sbAdd v mp
  out := sbWriteCompress4 out 960 v
  discard <| SecretBuffer.wipe mp
  discard <| SecretBuffer.wipe e2
  discard <| SecretBuffer.wipe v
  discard <| SecretBuffer.wipe y0
  discard <| SecretBuffer.wipe y1
  discard <| SecretBuffer.wipe y2
  return out

private def kpkeDecryptSecret (s0 s1 s2 : @& SecretBuffer) (ct : @& ByteArray)
    (msgBuf : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let u0 := sbNtt (sbFromPublicPoly (polyDecompress10 ct 0) (SecretBuffer.alloc 512))
  let u1 := sbNtt (sbFromPublicPoly (polyDecompress10 ct 320) (SecretBuffer.alloc 512))
  let u2 := sbNtt (sbFromPublicPoly (polyDecompress10 ct 640) (SecretBuffer.alloc 512))
  let mut acc := SecretBuffer.alloc 512
  acc := sbBaseMulAccSec acc s0 u0
  acc := sbBaseMulAccSec acc s1 u1
  acc := sbBaseMulAccSec acc s2 u2
  acc := sbInvNtt acc
  let v := sbFromPublicPoly (polyDecompress4 ct 960) (SecretBuffer.alloc 512)
  let mp := sbSub v acc
  let out := sbToMsg mp msgBuf
  discard <| SecretBuffer.wipe mp
  discard <| SecretBuffer.wipe acc
  discard <| SecretBuffer.wipe u0
  discard <| SecretBuffer.wipe u1
  discard <| SecretBuffer.wipe u2
  return out

/-! ## Top-Level FIPS 203 ML-KEM-768 Public API -/

/-- Validate a candidate FIPS 203 ML-KEM-768 encapsulation key (`ek`, 1184 bytes, modulus check §7.2). -/
def checkEncapsulationKey (ek : @& ByteArray) : Bool :=
  ek.size == ekSize &&
  checkBytes12ModQ ek 0 &&
  checkBytes12ModQ ek 384 &&
  checkBytes12ModQ ek 768

/-- Validate a candidate FIPS 203 ML-KEM-768 ciphertext (`ct`, 1088 bytes). -/
def checkCiphertext (ct : @& ByteArray) : Bool :=
  ct.size == ctSize

/-- Derive public encapsulation key `ek` (1184 bytes) and `dk` (2400 bytes, inside `@* SecretBuffer`)
from a 64-byte seed `(d, z)` using streamed `A-hat` and `SecretKeccak`. -/
def keygen (seed64 : @& ByteArray) : Option (ByteArray × @* SecretBuffer) := Id.run do
  if seed64.size != seedSize then return none
  let d0 := Keccak.readLE64 seed64 0
  let d1 := Keccak.readLE64 seed64 8
  let d2 := Keccak.readLE64 seed64 16
  let d3 := Keccak.readLE64 seed64 24
  let z0 := Keccak.readLE64 seed64 32
  let z1 := Keccak.readLE64 seed64 40
  let z2 := Keccak.readLE64 seed64 48
  let z3 := Keccak.readLE64 seed64 56
  let gs := SecretKeccak.hashGSeedByte d0 d1 d2 d3 3
  let rho := SecretKeccak.words4ToBytes (gs.1, gs.2.1, gs.2.2.1, gs.2.2.2.1)
  let sig0 := gs.2.2.2.2.1
  let sig1 := gs.2.2.2.2.2.1
  let sig2 := gs.2.2.2.2.2.2.1
  let sig3 := gs.2.2.2.2.2.2.2
  let s0 := sbNtt (sbSampleCbd2 sig0 sig1 sig2 sig3 0 (SecretBuffer.alloc 512))
  let s1 := sbNtt (sbSampleCbd2 sig0 sig1 sig2 sig3 1 (SecretBuffer.alloc 512))
  let s2 := sbNtt (sbSampleCbd2 sig0 sig1 sig2 sig3 2 (SecretBuffer.alloc 512))
  let mut ek := ByteArray.emptyWithCapacity ekSize
  for i in [0:3] do
    let mut t := SecretBuffer.alloc 512
    t := sbBaseMulAccPub t (sampleNTT rho 0 i.toUInt8) s0
    t := sbBaseMulAccPub t (sampleNTT rho 1 i.toUInt8) s1
    t := sbBaseMulAccPub t (sampleNTT rho 2 i.toUInt8) s2
    t := sbToMont t
    let e := sbNtt (sbSampleCbd2 sig0 sig1 sig2 sig3 (3 + i).toUInt8 (SecretBuffer.alloc 512))
    t := sbAdd t e
    discard <| SecretBuffer.wipe e
    ek := sbRevealPoly12 t ek
    discard <| SecretBuffer.wipe t
  ek := ek ++ rho
  let h := Keccak.sha3_256 ek
  let mut dk := SecretBuffer.alloc dkSize.toUSize
  dk := sbWriteBytes12 dk 0 s0
  dk := sbWriteBytes12 dk 384 s1
  dk := sbWriteBytes12 dk 768 s2
  discard <| SecretBuffer.wipe s0
  discard <| SecretBuffer.wipe s1
  discard <| SecretBuffer.wipe s2
  dk := sbCopyPublicBytes ek dk 1152
  dk := sbCopyPublicBytes h dk 2336
  let zBuf := SecretBuf.sWriteWords4 (SecretBuffer.alloc 32) z0 z1 z2 z3
  for i in [0:32] do
    dk := SecretBuf.copySecretByte zBuf i.toUSize dk (2368 + i).toUSize
  discard <| SecretBuffer.wipe zBuf
  return some (ek, dk)

/-- FIPS 203 ML-KEM-768 `Encaps(ek, m)`: validates `ek` (length + modulus check), returns `(ct, ss)`. -/
def encaps (ek m : @& ByteArray) : Option (ByteArray × ByteArray) := Id.run do
  if !checkEncapsulationKey ek || m.size != 32 then return none
  let h := Keccak.sha3_256 ek
  let mBuf := sbCopyPublicBytes m (SecretBuffer.alloc 32) 0
  let g := hashGFromSecretBuf mBuf h
  let kBuf := sbWriteKeccakFirst4 g (SecretBuffer.alloc 32)
  let r0 := SecretKeccak.getLane g 4
  let r1 := SecretKeccak.getLane g 5
  let r2 := SecretKeccak.getLane g 6
  let r3 := SecretKeccak.getLane g 7
  let _ := SecretBuffer.wipe g
  let ctBuf := kpkeEncryptSecret ek mBuf r0 r1 r2 r3 (SecretBuffer.alloc ctSize.toUSize)
  let ct := sbRevealCt ctBuf
  let ss := sbReveal32 kBuf
  discard <| SecretBuffer.wipe ctBuf
  discard <| SecretBuffer.wipe kBuf
  discard <| SecretBuffer.wipe mBuf
  return some (ct, ss)

/-- FIPS 203 ML-KEM-768 `Decaps(dk, ct)` with constant-time Fujisaki-Okamoto implicit rejection. -/
def decapsWithDk (dk : @& SecretBuffer) (ct : @& ByteArray) : Option ByteArray := Id.run do
  if dk.size.toNat != dkSize || !checkCiphertext ct then return none
  let mut ek := ByteArray.emptyWithCapacity ekSize
  for i in [0:ekSize] do
    ek := ek.push (SecretBuf.sRevealByte dk (1152 + i).toUSize)
  let mut h := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    h := h.push (SecretBuf.sRevealByte dk (2336 + i).toUSize)
  let s0 := sbReadBytes12 dk 0 (SecretBuffer.alloc 512)
  let s1 := sbReadBytes12 dk 384 (SecretBuffer.alloc 512)
  let s2 := sbReadBytes12 dk 768 (SecretBuffer.alloc 512)
  let mBuf := kpkeDecryptSecret s0 s1 s2 ct (SecretBuffer.alloc 32)
  discard <| SecretBuffer.wipe s0
  discard <| SecretBuffer.wipe s1
  discard <| SecretBuffer.wipe s2
  let g := hashGFromSecretBuf mBuf h
  let kTrue := sbWriteKeccakFirst4 g (SecretBuffer.alloc 32)
  let r0 := SecretKeccak.getLane g 4
  let r1 := SecretKeccak.getLane g 5
  let r2 := SecretKeccak.getLane g 6
  let r3 := SecretKeccak.getLane g 7
  let _ := SecretBuffer.wipe g
  let j := hashJFromSecretBuf dk 2368 ct
  let kFalse := sbWriteKeccakFirst4 j (SecretBuffer.alloc 32)
  let _ := SecretBuffer.wipe j
  let cPrime := kpkeEncryptSecret ek mBuf r0 r1 r2 r3 (SecretBuffer.alloc ctSize.toUSize)
  discard <| SecretBuffer.wipe mBuf
  let ctBuf := sbCopyPublicBytes ct (SecretBuffer.alloc ctSize.toUSize) 0
  let eqBit := SecretBuffer.ctEq ctBuf cPrime
  discard <| SecretBuffer.wipe ctBuf
  discard <| SecretBuffer.wipe cPrime
  let mut ss := ByteArray.emptyWithCapacity 32
  for i in [0:32] do
    ss := ss.push (SecretBuf.sSelectDeclassifyByte eqBit kTrue kFalse i.toUSize)
  discard <| SecretBuffer.wipe kTrue
  discard <| SecretBuffer.wipe kFalse
  return some ss

/-- Decapsulate directly from the compact 64-byte `(d, z)` seed at rest, expanding `dk` only into
ephemeral `@* SecretBuffer` memory and zeroizing immediately afterward. -/
def decapsFromSeed (seed64 ct : @& ByteArray) : Option ByteArray := Id.run do
  let some (_, dk) := keygen seed64 | return none
  let res := decapsWithDk dk ct
  discard <| SecretBuffer.wipe dk
  return res

end PqcCt.MlKem768
