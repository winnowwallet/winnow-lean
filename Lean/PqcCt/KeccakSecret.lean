import PqcCt.KeccakSteps

/-! # Secret Keccak-f[1600] 24-round permutation (`PqcCt.KeccakSecret`)

Drives the spill-free row/column `@[noinline, secret]` kernels from `PqcCt.KeccakSteps` over a
200-byte `@* SecretBuffer`, wiping the 40-byte `θ` scratch buffer and intermediate 200-byte buffer
before return. -/

namespace PqcCt.SecretKeccak

private def roundOnce (s : @* SecretBuffer) (cBuf tmp : @* SecretBuffer) (rc : UInt64) :
    @* SecretBuffer × @* SecretBuffer × @* SecretBuffer :=
  let cBuf := thetaColOff s cBuf 0 40 80 120 160 0
  let cBuf := thetaColOff s cBuf 8 48 88 128 168 8
  let cBuf := thetaColOff s cBuf 16 56 96 136 176 16
  let cBuf := thetaColOff s cBuf 24 64 104 144 184 24
  let cBuf := thetaColOff s cBuf 32 72 112 152 192 32
  let s := thetaXorColOff cBuf s 0 40 80 120 160 32 8
  let s := thetaXorColOff cBuf s 8 48 88 128 168 0 16
  let s := thetaXorColOff cBuf s 16 56 96 136 176 8 24
  let s := thetaXorColOff cBuf s 24 64 104 144 184 16 32
  let s := thetaXorColOff cBuf s 32 72 112 152 192 24 0
  let tmp := rhoPiChiRow0 s tmp rc
  let tmp := rhoPiChiRow1 s tmp
  let tmp := rhoPiChiRow2 s tmp
  let tmp := rhoPiChiRow3 s tmp
  let tmp := rhoPiChiRow4 s tmp
  -- Swap `tmp` into `s`
  (tmp, cBuf, s)

/-- Full 24-round FIPS 202 `Keccak-f[1600]` permutation on a uniquely owned 200-byte `SecretBuffer`. -/
def permute (s : @* SecretBuffer) : @* SecretBuffer := Id.run do
  let rcs : Array UInt64 := #[
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
  ]
  let mut cur := s
  let mut cBuf := SecretBuffer.alloc 40
  let mut tmp := SecretBuffer.alloc stateBytes
  for i in [0:24] do
    let rc := if h : i < rcs.size then rcs[i]'h else 0
    let (nextCur, nextC, nextTmp) := roundOnce cur cBuf tmp rc
    cur := nextCur
    cBuf := nextC
    tmp := nextTmp
  let _ := SecretBuffer.wipe cBuf
  let _ := SecretBuffer.wipe tmp
  return cur

end PqcCt.SecretKeccak
