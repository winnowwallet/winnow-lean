import PqcCt.KeccakSecret

/-! # Secret sponge wrappers for FIPS 202 (`PqcCt.Keccak`)

Higher-level helpers over the 200-byte `@* SecretBuffer` Keccak-f[1600] permutation.
All secret inputs enter via `xorLanes0_3` / `xorLane`; public inputs enter via `xorLanePublic`. -/

namespace PqcCt.SecretKeccak

/-- XOR a public byte array into a secret Keccak state buffer starting at byte offset `startPos`. -/
def absorbPublicBytes (data : @& ByteArray) (startPos rateBytes : Nat) (s : @* SecretBuffer) :
    @* SecretBuffer := Id.run do
  let mut st := s
  let mut pos := startPos
  for hi : i in [0:data.size] do
    let b := data[i]'hi.upper
    let lane := (pos / 8).toUSize
    let shift := ((pos % 8) * 8).toUInt64
    st := xorLanePublic st lane (b.toUInt64 <<< shift)
    pos := pos + 1
    if pos == rateBytes then
      st := permute st
      pos := 0
  return st

/-- Finalize a secret Keccak state buffer after `pos` bytes absorbed in the current block. -/
def finalize (pos rateBytes : Nat) (domainSep : UInt8) (s : @* SecretBuffer) : @* SecretBuffer :=
  let lane0 := (pos / 8).toUSize
  let shift0 := ((pos % 8) * 8).toUInt64
  let st := xorLanePublic s lane0 (domainSep.toUInt64 <<< shift0)
  let lastPos := rateBytes - 1
  let lane1 := (lastPos / 8).toUSize
  let shift1 := ((lastPos % 8) * 8).toUInt64
  permute (xorLanePublic st lane1 ((0x80 : UInt64) <<< shift1))

/-- Pack 4 `UInt64` words (little-endian) into a 32-byte `ByteArray`. -/
@[inline] def words4ToBytes (w : UInt64 × UInt64 × UInt64 × UInt64) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 32
  let out := Keccak.pushLE64 out w.1
  let out := Keccak.pushLE64 out w.2.1
  let out := Keccak.pushLE64 out w.2.2.1
  Keccak.pushLE64 out w.2.2.2

/-- Pack 8 `UInt64` words (little-endian) into a 64-byte `ByteArray`. -/
@[inline] def words8ToBytes (w : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) : ByteArray :=
  let out := ByteArray.emptyWithCapacity 64
  let out := Keccak.pushLE64 out w.1
  let out := Keccak.pushLE64 out w.2.1
  let out := Keccak.pushLE64 out w.2.2.1
  let out := Keccak.pushLE64 out w.2.2.2.1
  let out := Keccak.pushLE64 out w.2.2.2.2.1
  let out := Keccak.pushLE64 out w.2.2.2.2.2.1
  let out := Keccak.pushLE64 out w.2.2.2.2.2.2.1
  Keccak.pushLE64 out w.2.2.2.2.2.2.2

/-- FIPS 203 `G(w0..w3 || k)` = `SHA3-512(d_32 || k)` on a 200-byte `SecretBuffer`. -/
def hashGSeedByte (w0 w1 w2 w3 : UInt64) (k : UInt8) :
    UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let s := zero ()
  let s := xorLanes0_3 s w0 w1 w2 w3
  let s := xorLanePublic s 4 k.toUInt64
  let s := finalize 33 72 0x06 s
  let out := (revealLane s 0, revealLane s 1, revealLane s 2, revealLane s 3,
              revealLane s 4, revealLane s 5, revealLane s 6, revealLane s 7)
  let _ := SecretBuffer.wipe s
  out

/-- Compute `SHA3-256` on a 32-byte secret input (4 `UInt64` lanes) for testing/self-check. -/
def sha3_256_lanes4 (w0 w1 w2 w3 : UInt64) : ByteArray :=
  let s := zero ()
  let s := xorLanes0_3 s w0 w1 w2 w3
  let s := finalize 32 136 0x06 s
  let out := words4ToBytes (revealLane s 0, revealLane s 1, revealLane s 2, revealLane s 3)
  let _ := SecretBuffer.wipe s
  out

/-- Compute `SHA3-512` on a 32-byte secret input (4 `UInt64` lanes) for testing/self-check. -/
def sha3_512_lanes4 (w0 w1 w2 w3 : UInt64) : ByteArray :=
  let s := zero ()
  let s := xorLanes0_3 s w0 w1 w2 w3
  let s := finalize 32 72 0x06 s
  let out := words8ToBytes (revealLane s 0, revealLane s 1, revealLane s 2, revealLane s 3,
                            revealLane s 4, revealLane s 5, revealLane s 6, revealLane s 7)
  let _ := SecretBuffer.wipe s
  out

/-- Compute `SHAKE256(σ_32 || n, 128)` (FIPS 203 `PRF_2`), returning the secret 200-byte state buffer. -/
def prf2State (s0 s1 s2 s3 : UInt64) (n : UInt8) : @* SecretBuffer :=
  let s := zero ()
  let s := xorLanes0_3 s s0 s1 s2 s3
  let s := xorLanePublic s 4 n.toUInt64
  finalize 33 136 0x1F s

end PqcCt.SecretKeccak
