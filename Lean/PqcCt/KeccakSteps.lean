import PqcCt.KeccakWords

/-! # Spill-free Keccak-f[1600] kernels over `SecretBuffer` (`PqcCt.KeccakSteps`)

Every secret Keccak state lives in a fixed 200-byte `@* SecretBuffer` (25 little-endian `UInt64`
lanes `a_{x+5y}`). Splitting each round into small row-wise `@[noinline, secret]` kernels keeps
live register pressure to ≤ 8 GPRs, guaranteeing **zero unwiped stack spills** on both ARM64 and
x86-64 under `lean-bincheck sail-audit --strict` — with zero `secret scrub` wrapper needed.

`PqcCt/KeccakProofs.lean` proves the scalar `chiRow` / `thetaCol` / `round` kernels match pure
`Keccak.round` lane-for-lane. -/

namespace PqcCt

namespace SecretKeccak

/-- Size of a Keccak-f[1600] state in bytes (25 lanes × 8 bytes). -/
def stateBytes : USize := 200

/-- Allocate a zeroed 200-byte secret Keccak state buffer. -/
@[inline]
def zero (_u : Unit) : @* SecretBuffer :=
  SecretBuffer.alloc stateBytes

/-! ## Little-Endian Lane Accessors (`@pub` Byte Offsets) -/

@[inline, secret]
def loadLane (b : @& SecretBuffer) (off : @pub USize) : UInt64 :=
  (SecretBuffer.uget b off).toUInt64
  ||| ((SecretBuffer.uget b (off + 1)).toUInt64 <<< 8)
  ||| ((SecretBuffer.uget b (off + 2)).toUInt64 <<< 16)
  ||| ((SecretBuffer.uget b (off + 3)).toUInt64 <<< 24)
  ||| ((SecretBuffer.uget b (off + 4)).toUInt64 <<< 32)
  ||| ((SecretBuffer.uget b (off + 5)).toUInt64 <<< 40)
  ||| ((SecretBuffer.uget b (off + 6)).toUInt64 <<< 48)
  ||| ((SecretBuffer.uget b (off + 7)).toUInt64 <<< 56)

@[inline, secret]
def storeLane (b : @* SecretBuffer) (off : @pub USize) (w : UInt64) : @* SecretBuffer :=
  let b := SecretBuffer.uset b off w.toUInt8
  let b := SecretBuffer.uset b (off + 1) (w >>> 8).toUInt8
  let b := SecretBuffer.uset b (off + 2) (w >>> 16).toUInt8
  let b := SecretBuffer.uset b (off + 3) (w >>> 24).toUInt8
  let b := SecretBuffer.uset b (off + 4) (w >>> 32).toUInt8
  let b := SecretBuffer.uset b (off + 5) (w >>> 40).toUInt8
  let b := SecretBuffer.uset b (off + 6) (w >>> 48).toUInt8
  SecretBuffer.uset b (off + 7) (w >>> 56).toUInt8

/-- XOR a secret 64-bit word `w` into lane at public byte offset `off`. -/
@[noinline, secret]
def xorLaneOff (b : @* SecretBuffer) (off : @pub USize) (w : UInt64) : @* SecretBuffer :=
  let v := loadLane b off ^^^ w
  storeLane b off v

/-- XOR a secret 64-bit word `w` into lane `idx` (`0..24`). -/
@[inline]
def xorLane (b : @* SecretBuffer) (idx : @pub USize) (w : UInt64) : @* SecretBuffer :=
  xorLaneOff b (idx * 8) w

/-- XOR a public 64-bit word `w` into lane `idx` (`0..24`). -/
@[noinline, secret]
def xorLanePublic (b : @* SecretBuffer) (idx : @pub USize) (w : @pub UInt64) : @* SecretBuffer :=
  let off : @pub USize := idx * 8
  storeLane b off (loadLane b off ^^^ w)

/-- Read secret lane `idx` (`0..24`) as a secret `UInt64`. -/
@[noinline, secret]
def getLane (b : @& SecretBuffer) (idx : @pub USize) : UInt64 :=
  loadLane b (idx * 8)

/-- XOR four secret 64-bit words (32 bytes) into lanes 0..3. -/
@[noinline, secret]
def xorLanes0_3 (b : @* SecretBuffer) (w0 w1 w2 w3 : UInt64) : @* SecretBuffer :=
  let b := storeLane b 0 (loadLane b 0 ^^^ w0)
  let b := storeLane b 8 (loadLane b 8 ^^^ w1)
  let b := storeLane b 16 (loadLane b 16 ^^^ w2)
  storeLane b 24 (loadLane b 24 ^^^ w3)

/-- Reveal one secret byte at public offset `off` (explicit declassified output only). -/
@[noinline, secret]
def revealByte (b : @& SecretBuffer) (off : @pub USize) : UInt8 :=
  declassify% "keccak explicit output digest byte" (SecretBuffer.uget b off)

/-- Reveal one secret lane (8 bytes) at public lane index `idx` (explicit declassified output only). -/
@[noinline, secret]
def revealLane (b : @& SecretBuffer) (idx : @pub USize) : UInt64 :=
  declassify% "keccak explicit output digest lane" (loadLane b (idx * 8))

/-! ## Low-Register Round Kernels (≤ 8 Live GPRs Each, Zero Stack Spills) -/

local macro "sRotl(" x:term "," n:num ")" : term =>
  `((($x) <<< $n) ||| (($x) >>> (64 - $n)))

/-- XOR `s[off0]` through `s[off4]` into `cBuf[cOff]`. -/
@[noinline, secret]
def thetaColOff (s : @& SecretBuffer) (cBuf : @* SecretBuffer)
    (o0 o1 o2 o3 o4 cOff : @pub USize) : @* SecretBuffer :=
  let c := loadLane s o0 ^^^ loadLane s o1 ^^^ loadLane s o2 ^^^ loadLane s o3 ^^^ loadLane s o4
  storeLane cBuf cOff c

/-- Compute `d = cBuf[xm1Off] ⊕ rotl(cBuf[xp1Off], 1)` and XOR into `s[o0..o4]`. -/
@[noinline, secret]
def thetaXorColOff (cBuf : @& SecretBuffer) (s : @* SecretBuffer)
    (o0 o1 o2 o3 o4 xm1Off xp1Off : @pub USize) : @* SecretBuffer :=
  let cNext := loadLane cBuf xp1Off
  let d := loadLane cBuf xm1Off ^^^ sRotl(cNext, 1)
  let s := storeLane s o0 (loadLane s o0 ^^^ d)
  let s := storeLane s o1 (loadLane s o1 ^^^ d)
  let s := storeLane s o2 (loadLane s o2 ^^^ d)
  let s := storeLane s o3 (loadLane s o3 ^^^ d)
  storeLane s o4 (loadLane s o4 ^^^ d)

/-- Pure scalar χ transformation on one 5-lane row `(b0..b4)` with optional ι round constant `rc`
(non-zero only on row 0). -/
@[noinline, secret]
def chiRowWords (b0 b1 b2 b3 b4 : UInt64) (rc : @pub UInt64)
    (out : @* SecretBuffer) (rowOff : @pub USize) : @* SecretBuffer :=
  let out := storeLane out rowOff ((b0 ^^^ ((~~~b1) &&& b2)) ^^^ rc)
  let out := storeLane out (rowOff + 8) (b1 ^^^ ((~~~b2) &&& b3))
  let out := storeLane out (rowOff + 16) (b2 ^^^ ((~~~b3) &&& b4))
  let out := storeLane out (rowOff + 24) (b3 ^^^ ((~~~b4) &&& b0))
  storeLane out (rowOff + 32) (b4 ^^^ ((~~~b0) &&& b1))

/-- Fused ρ+π+χ+ι for row 0 (`dst[0..4]`) reading directly from `s`. -/
@[noinline, secret]
def rhoPiChiRow0 (s : @& SecretBuffer) (out : @* SecretBuffer) (rc : @pub UInt64) : @* SecretBuffer :=
  let b0 := loadLane s 0
  let b1 := sRotl(loadLane s 48, 44)   -- a6
  let b2 := sRotl(loadLane s 96, 43)   -- a12
  let b3 := sRotl(loadLane s 144, 21)  -- a18
  let b4 := sRotl(loadLane s 192, 14)  -- a24
  chiRowWords b0 b1 b2 b3 b4 rc out 0

/-- Fused ρ+π+χ for row 1 (`dst[5..9]`). -/
@[noinline, secret]
def rhoPiChiRow1 (s : @& SecretBuffer) (out : @* SecretBuffer) : @* SecretBuffer :=
  let b0 := sRotl(loadLane s 24, 28)   -- a3
  let b1 := sRotl(loadLane s 72, 20)   -- a9
  let b2 := sRotl(loadLane s 80, 3)    -- a10
  let b3 := sRotl(loadLane s 128, 45)  -- a16
  let b4 := sRotl(loadLane s 176, 61)  -- a22
  chiRowWords b0 b1 b2 b3 b4 0 out 40

/-- Fused ρ+π+χ for row 2 (`dst[10..14]`). -/
@[noinline, secret]
def rhoPiChiRow2 (s : @& SecretBuffer) (out : @* SecretBuffer) : @* SecretBuffer :=
  let b0 := sRotl(loadLane s 8, 1)     -- a1
  let b1 := sRotl(loadLane s 56, 6)    -- a7
  let b2 := sRotl(loadLane s 104, 25)  -- a13
  let b3 := sRotl(loadLane s 152, 8)   -- a19
  let b4 := sRotl(loadLane s 160, 18)  -- a20
  chiRowWords b0 b1 b2 b3 b4 0 out 80

/-- Fused ρ+π+χ for row 3 (`dst[15..19]`). -/
@[noinline, secret]
def rhoPiChiRow3 (s : @& SecretBuffer) (out : @* SecretBuffer) : @* SecretBuffer :=
  let b0 := sRotl(loadLane s 32, 27)   -- a4
  let b1 := sRotl(loadLane s 40, 36)   -- a5
  let b2 := sRotl(loadLane s 88, 10)   -- a11
  let b3 := sRotl(loadLane s 136, 15)  -- a17
  let b4 := sRotl(loadLane s 184, 56)  -- a23
  chiRowWords b0 b1 b2 b3 b4 0 out 120

/-- Fused ρ+π+χ for row 4 (`dst[20..24]`). -/
@[noinline, secret]
def rhoPiChiRow4 (s : @& SecretBuffer) (out : @* SecretBuffer) : @* SecretBuffer :=
  let b0 := sRotl(loadLane s 16, 62)   -- a2
  let b1 := sRotl(loadLane s 64, 55)   -- a8
  let b2 := sRotl(loadLane s 112, 39)  -- a14
  let b3 := sRotl(loadLane s 120, 41)  -- a15
  let b4 := sRotl(loadLane s 168, 2)   -- a21
  chiRowWords b0 b1 b2 b3 b4 0 out 160

/-- Copy one 64-bit lane from `src` to `dst` at public byte offset `off`. -/
@[noinline, secret]
def copyLane (src : @& SecretBuffer) (dst : @* SecretBuffer) (off : @pub USize) : @* SecretBuffer :=
  storeLane dst off (loadLane src off)

end SecretKeccak

end PqcCt
