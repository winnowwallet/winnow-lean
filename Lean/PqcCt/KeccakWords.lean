/-! # FIPS 202 Keccak-f[1600], SHA-3, and SHAKE on 64-bit machine words (`PqcCt.KeccakWords`)

Pure machine-word implementation of the 24-round `Keccak-f[1600]` permutation (zero `Nat` arithmetic
in the round function, zero divisions, zero secret-dependent branches or table lookups), plus the
public sponge APIs for `SHA3-256`, `SHA3-512`, `SHAKE128`, and `SHAKE256` (including incremental
XOF `ShakeState` used by ML-KEM-768 to stream `A-hat` one polynomial at a time).

`PqcCt/KeccakSteps.lean` executes these exact round functions on a `@[secret]` 25-lane state cell,
and `PqcCt/KeccakProofs.lean` proves lane-for-lane equivalence. -/

namespace PqcCt.Keccak

/-- Rotate a 64-bit word left by `n` bits (`1 ≤ n ≤ 63`). -/
@[inline] def rotl (x : UInt64) (n : UInt64) : UInt64 :=
  (x <<< n) ||| (x >>> (64 - n))

/-- Pure 25-lane (1600-bit) Keccak state, indexed `a_{x + 5y}`. -/
structure State where
  a0  : UInt64
  a1  : UInt64
  a2  : UInt64
  a3  : UInt64
  a4  : UInt64
  a5  : UInt64
  a6  : UInt64
  a7  : UInt64
  a8  : UInt64
  a9  : UInt64
  a10 : UInt64
  a11 : UInt64
  a12 : UInt64
  a13 : UInt64
  a14 : UInt64
  a15 : UInt64
  a16 : UInt64
  a17 : UInt64
  a18 : UInt64
  a19 : UInt64
  a20 : UInt64
  a21 : UInt64
  a22 : UInt64
  a23 : UInt64
  a24 : UInt64
  deriving DecidableEq, Repr, Inhabited

/-- All-zero Keccak state. -/
def State.zero : State :=
  ⟨0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 0, 0,  0, 0, 0, 0, 0⟩

/-- Read lane `i` (`0 ≤ i < 25`, returns `0` otherwise). -/
@[inline] def State.get (s : State) (i : Nat) : UInt64 :=
  match i with
  | 0  => s.a0  | 1  => s.a1  | 2  => s.a2  | 3  => s.a3  | 4  => s.a4
  | 5  => s.a5  | 6  => s.a6  | 7  => s.a7  | 8  => s.a8  | 9  => s.a9
  | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14
  | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19
  | 20 => s.a20 | 21 => s.a21 | 22 => s.a22 | 23 => s.a23 | 24 => s.a24
  | _  => 0

/-- XOR `w` into lane `i` (`0 ≤ i < 25`). -/
@[inline] def State.xorLane (s : State) (i : Nat) (w : UInt64) : State :=
  match i with
  | 0  => { s with a0  := s.a0  ^^^ w } | 1  => { s with a1  := s.a1  ^^^ w }
  | 2  => { s with a2  := s.a2  ^^^ w } | 3  => { s with a3  := s.a3  ^^^ w }
  | 4  => { s with a4  := s.a4  ^^^ w } | 5  => { s with a5  := s.a5  ^^^ w }
  | 6  => { s with a6  := s.a6  ^^^ w } | 7  => { s with a7  := s.a7  ^^^ w }
  | 8  => { s with a8  := s.a8  ^^^ w } | 9  => { s with a9  := s.a9  ^^^ w }
  | 10 => { s with a10 := s.a10 ^^^ w } | 11 => { s with a11 := s.a11 ^^^ w }
  | 12 => { s with a12 := s.a12 ^^^ w } | 13 => { s with a13 := s.a13 ^^^ w }
  | 14 => { s with a14 := s.a14 ^^^ w } | 15 => { s with a15 := s.a15 ^^^ w }
  | 16 => { s with a16 := s.a16 ^^^ w } | 17 => { s with a17 := s.a17 ^^^ w }
  | 18 => { s with a18 := s.a18 ^^^ w } | 19 => { s with a19 := s.a19 ^^^ w }
  | 20 => { s with a20 := s.a20 ^^^ w } | 21 => { s with a21 := s.a21 ^^^ w }
  | 22 => { s with a22 := s.a22 ^^^ w } | 23 => { s with a23 := s.a23 ^^^ w }
  | 24 => { s with a24 := s.a24 ^^^ w } | _  => s

/-- One FIPS 202 `Keccak-f[1600]` round (θ, ρ, π, χ, ι) with round constant `rc`. -/
@[inline] def round (s : State) (rc : UInt64) : State :=
  let c0 := s.a0 ^^^ s.a5  ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
  let c1 := s.a1 ^^^ s.a6  ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
  let c2 := s.a2 ^^^ s.a7  ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
  let c3 := s.a3 ^^^ s.a8  ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
  let c4 := s.a4 ^^^ s.a9  ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
  let d0 := c4 ^^^ rotl c1 1
  let d1 := c0 ^^^ rotl c2 1
  let d2 := c1 ^^^ rotl c3 1
  let d3 := c2 ^^^ rotl c4 1
  let d4 := c3 ^^^ rotl c0 1
  let t0  := s.a0  ^^^ d0; let t1  := s.a1  ^^^ d1; let t2  := s.a2  ^^^ d2; let t3  := s.a3  ^^^ d3; let t4  := s.a4  ^^^ d4
  let t5  := s.a5  ^^^ d0; let t6  := s.a6  ^^^ d1; let t7  := s.a7  ^^^ d2; let t8  := s.a8  ^^^ d3; let t9  := s.a9  ^^^ d4
  let t10 := s.a10 ^^^ d0; let t11 := s.a11 ^^^ d1; let t12 := s.a12 ^^^ d2; let t13 := s.a13 ^^^ d3; let t14 := s.a14 ^^^ d4
  let t15 := s.a15 ^^^ d0; let t16 := s.a16 ^^^ d1; let t17 := s.a17 ^^^ d2; let t18 := s.a18 ^^^ d3; let t19 := s.a19 ^^^ d4
  let t20 := s.a20 ^^^ d0; let t21 := s.a21 ^^^ d1; let t22 := s.a22 ^^^ d2; let t23 := s.a23 ^^^ d3; let t24 := s.a24 ^^^ d4
  -- ρ and π combined (FIPS 202 §3.2.2–3.2.3)
  let b0  := t0;            let b10 := rotl t1  1;  let b20 := rotl t2  62; let b5  := rotl t3  28; let b15 := rotl t4  27
  let b16 := rotl t5  36;   let b1  := rotl t6  44; let b11 := rotl t7  6;  let b21 := rotl t8  55; let b6  := rotl t9  20
  let b7  := rotl t10 3;    let b17 := rotl t11 10; let b2  := rotl t12 43; let b12 := rotl t13 25; let b22 := rotl t14 39
  let b23 := rotl t15 41;   let b8  := rotl t16 45; let b18 := rotl t17 15; let b3  := rotl t18 21; let b13 := rotl t19 8
  let b14 := rotl t20 18;   let b24 := rotl t21 2;  let b9  := rotl t22 61; let b19 := rotl t23 56; let b4  := rotl t24 14
  -- χ and ι (FIPS 202 §3.2.4–3.2.5)
  { a0  := (b0  ^^^ ((~~~b1)  &&& b2))  ^^^ rc
    a1  := b1  ^^^ ((~~~b2)  &&& b3)
    a2  := b2  ^^^ ((~~~b3)  &&& b4)
    a3  := b3  ^^^ ((~~~b4)  &&& b0)
    a4  := b4  ^^^ ((~~~b0)  &&& b1)
    a5  := b5  ^^^ ((~~~b6)  &&& b7)
    a6  := b6  ^^^ ((~~~b7)  &&& b8)
    a7  := b7  ^^^ ((~~~b8)  &&& b9)
    a8  := b8  ^^^ ((~~~b9)  &&& b5)
    a9  := b9  ^^^ ((~~~b5)  &&& b6)
    a10 := b10 ^^^ ((~~~b11) &&& b12)
    a11 := b11 ^^^ ((~~~b12) &&& b13)
    a12 := b12 ^^^ ((~~~b13) &&& b14)
    a13 := b13 ^^^ ((~~~b14) &&& b10)
    a14 := b14 ^^^ ((~~~b10) &&& b11)
    a15 := b15 ^^^ ((~~~b16) &&& b17)
    a16 := b16 ^^^ ((~~~b17) &&& b18)
    a17 := b17 ^^^ ((~~~b18) &&& b19)
    a18 := b18 ^^^ ((~~~b19) &&& b15)
    a19 := b19 ^^^ ((~~~b15) &&& b16)
    a20 := b20 ^^^ ((~~~b21) &&& b22)
    a21 := b21 ^^^ ((~~~b22) &&& b23)
    a22 := b22 ^^^ ((~~~b23) &&& b24)
    a23 := b23 ^^^ ((~~~b24) &&& b20)
    a24 := b24 ^^^ ((~~~b20) &&& b21) }

/-- Rounds 0–3. -/
@[inline] def rounds0 (s : State) : State :=
  round (round (round (round s
    0x0000000000000001) 0x0000000000008082) 0x800000000000808a) 0x8000000080008000

/-- Rounds 4–7. -/
@[inline] def rounds1 (s : State) : State :=
  round (round (round (round s
    0x000000000000808b) 0x0000000080000001) 0x8000000080008081) 0x8000000000008009

/-- Rounds 8–11. -/
@[inline] def rounds2 (s : State) : State :=
  round (round (round (round s
    0x000000000000008a) 0x0000000000000088) 0x0000000080008009) 0x000000008000000a

/-- Rounds 12–15. -/
@[inline] def rounds3 (s : State) : State :=
  round (round (round (round s
    0x000000008000808b) 0x800000000000008b) 0x8000000000008089) 0x8000000000008003

/-- Rounds 16–19. -/
@[inline] def rounds4 (s : State) : State :=
  round (round (round (round s
    0x8000000000008002) 0x8000000000000080) 0x000000000000800a) 0x800000008000000a

/-- Rounds 20–23. -/
@[inline] def rounds5 (s : State) : State :=
  round (round (round (round s
    0x8000000080008081) 0x8000000000008080) 0x0000000080000001) 0x8000000080008008

/-- Full 24-round `Keccak-f[1600]` permutation. -/
def permute (s : State) : State :=
  rounds5 (rounds4 (rounds3 (rounds2 (rounds1 (rounds0 s)))))

/-! ## Public Byte Serialization and Sponge Construction (FIPS 202) -/

/-- Read a little-endian `UInt64` from `b[off..off+8]` (zero-padded if past `b.size`). -/
@[inline] def readLE64 (b : ByteArray) (off : Nat) : UInt64 :=
  if h : off + 8 ≤ b.size then
    (b[off]'(by omega)).toUInt64
    ||| ((b[off + 1]'(by omega)).toUInt64 <<< 8)
    ||| ((b[off + 2]'(by omega)).toUInt64 <<< 16)
    ||| ((b[off + 3]'(by omega)).toUInt64 <<< 24)
    ||| ((b[off + 4]'(by omega)).toUInt64 <<< 32)
    ||| ((b[off + 5]'(by omega)).toUInt64 <<< 40)
    ||| ((b[off + 6]'(by omega)).toUInt64 <<< 48)
    ||| ((b[off + 7]'(by omega)).toUInt64 <<< 56)
  else
    let byte (k : Nat) : UInt64 :=
      if hk : off + k < b.size then (b[off + k]'hk).toUInt64 else 0
    byte 0 ||| (byte 1 <<< 8) ||| (byte 2 <<< 16) ||| (byte 3 <<< 24)
    ||| (byte 4 <<< 32) ||| (byte 5 <<< 40) ||| (byte 6 <<< 48) ||| (byte 7 <<< 56)

/-- Append a `UInt64` in little-endian byte order. -/
@[inline] def pushLE64 (out : ByteArray) (w : UInt64) : ByteArray :=
  out.push w.toUInt8
    |>.push (w >>> 8).toUInt8
    |>.push (w >>> 16).toUInt8
    |>.push (w >>> 24).toUInt8
    |>.push (w >>> 32).toUInt8
    |>.push (w >>> 40).toUInt8
    |>.push (w >>> 48).toUInt8
    |>.push (w >>> 56).toUInt8

/-- XOR `rateBytes` (multiple of 8, `≤ 200`) from `msg` at offset `off` into `s`. -/
def xorBlock (s : State) (msg : ByteArray) (off rateBytes : Nat) : State := Id.run do
  let mut st := s
  let lanes := rateBytes / 8
  for i in [0:lanes] do
    st := st.xorLane i (readLE64 msg (off + 8 * i))
  return st

/-- XOR a single byte `v` at byte index `pos` (`0 ≤ pos < 200`) into `s`. -/
@[inline] def xorByte (s : State) (pos : Nat) (v : UInt8) : State :=
  let lane := pos / 8
  let shift := ((pos % 8) * 8).toUInt64
  s.xorLane lane (v.toUInt64 <<< shift)

/-- Extract `outLen` bytes from `s` (assuming `outLen ≤ 200`). -/
def extractBytes (s : State) (outLen : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity outLen
  for i in [0:outLen] do
    let w := s.get (i / 8)
    let shift := ((i % 8) * 8).toUInt64
    out := out.push (w >>> shift).toUInt8
  return out

/-- Full absorb + domain-separated `pad10*1` + squeeze sponge for public inputs. -/
def sponge (rateBytes : Nat) (domainSep : UInt8) (msg : ByteArray) (outLen : Nat) : ByteArray := Id.run do
  let mut st := State.zero
  let mut off := 0
  while off + rateBytes ≤ msg.size do
    st := permute (xorBlock st msg off rateBytes)
    off := off + rateBytes
  let rem := msg.size - off
  for i in [0:rem] do
    if h : off + i < msg.size then
      st := xorByte st i (msg[off + i]'h)
  st := xorByte st rem domainSep
  st := xorByte st (rateBytes - 1) 0x80
  st := permute st
  let mut out := ByteArray.emptyWithCapacity outLen
  let mut remaining := outLen
  while remaining > 0 do
    let take := min remaining rateBytes
    out := out ++ extractBytes st take
    remaining := remaining - take
    if remaining > 0 then
      st := permute st
  return out

/-- FIPS 202 `SHA3-256` (rate 136B, domain `0x06`, 32B digest). -/
def sha3_256 (msg : ByteArray) : ByteArray := sponge 136 0x06 msg 32

/-- FIPS 202 `SHA3-512` (rate 72B, domain `0x06`, 64B digest). -/
def sha3_512 (msg : ByteArray) : ByteArray := sponge 72 0x06 msg 64

/-- FIPS 202 `SHAKE128` (rate 168B, domain `0x1F`, arbitrary `outLen`). -/
def shake128 (msg : ByteArray) (outLen : Nat) : ByteArray := sponge 168 0x1F msg outLen

/-- FIPS 202 `SHAKE256` (rate 136B, domain `0x1F`, arbitrary `outLen`). -/
def shake256 (msg : ByteArray) (outLen : Nat) : ByteArray := sponge 136 0x1F msg outLen

/-! ## Streaming XOF State (for ML-KEM-768 `SampleNTT` matrix streaming) -/

/-- Incremental SHAKE128/SHAKE256 XOF state (public inputs only). -/
structure ShakeState where
  st : State
  rateBytes : Nat
  pos : Nat
  finalized : Bool

/-- Initialize a streaming `SHAKE128` state (rate 168 bytes). -/
def ShakeState.init128 : ShakeState :=
  { st := State.zero, rateBytes := 168, pos := 0, finalized := false }

/-- Initialize a streaming `SHAKE256` state (rate 136 bytes). -/
def ShakeState.init256 : ShakeState :=
  { st := State.zero, rateBytes := 136, pos := 0, finalized := false }

/-- Absorb bytes into an unfinalized `ShakeState`. -/
def ShakeState.absorb (xof : ShakeState) (data : ByteArray) : ShakeState := Id.run do
  let mut st := xof.st
  let mut pos := xof.pos
  let rate := xof.rateBytes
  for hi : i in [0:data.size] do
    let b := data[i]'hi.upper
    st := xorByte st pos b
    pos := pos + 1
    if pos == rate then
      st := permute st
      pos := 0
  return { xof with st, pos }

/-- Finalize absorbing with SHAKE domain separator `0x1F` and `pad10*1`. -/
def ShakeState.finalize (xof : ShakeState) : ShakeState :=
  if xof.finalized then xof
  else
    let st := xorByte xof.st xof.pos 0x1F
    let st := xorByte st (xof.rateBytes - 1) 0x80
    let st := permute st
    { xof with st, pos := 0, finalized := true }

/-- Squeeze one full rate block (`168` bytes for `SHAKE128`, `136` bytes for `SHAKE256`). -/
def ShakeState.squeezeBlock (xof : ShakeState) : ByteArray × ShakeState :=
  let xof := if xof.finalized then xof else xof.finalize
  let block := extractBytes xof.st xof.rateBytes
  (block, { xof with st := permute xof.st, pos := 0 })

end PqcCt.Keccak
