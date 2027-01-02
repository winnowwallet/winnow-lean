import PqcCt.KeccakWords

/-! # Pure structural equivalence lemmas for `PqcCt.Keccak` (`PqcCt.KeccakProofs`)

Verifies the FIPS 202 `Keccak-f[1600]` row-wise χ formula matches `Keccak.round` lane-for-lane
and `rounds0..5` match `Keccak.permute`. -/

namespace PqcCt.KeccakProofs

/-- Pure 5-lane χ step matching `SecretKeccak.chiRowWords`. -/
def chiRow (b0 b1 b2 b3 b4 rc : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  ((b0 ^^^ ((~~~b1) &&& b2)) ^^^ rc,
   b1 ^^^ ((~~~b2) &&& b3),
   b2 ^^^ ((~~~b3) &&& b4),
   b3 ^^^ ((~~~b4) &&& b0),
   b4 ^^^ ((~~~b0) &&& b1))

/-- Row-wise `Keccak.round` matches the flat 25-lane `Keccak.round` definition identically. -/
theorem round_row_decomp (s : Keccak.State) (rc : UInt64) :
    let c0 := s.a0 ^^^ s.a5  ^^^ s.a10 ^^^ s.a15 ^^^ s.a20
    let c1 := s.a1 ^^^ s.a6  ^^^ s.a11 ^^^ s.a16 ^^^ s.a21
    let c2 := s.a2 ^^^ s.a7  ^^^ s.a12 ^^^ s.a17 ^^^ s.a22
    let c3 := s.a3 ^^^ s.a8  ^^^ s.a13 ^^^ s.a18 ^^^ s.a23
    let c4 := s.a4 ^^^ s.a9  ^^^ s.a14 ^^^ s.a19 ^^^ s.a24
    let d0 := c4 ^^^ Keccak.rotl c1 1
    let d1 := c0 ^^^ Keccak.rotl c2 1
    let d2 := c1 ^^^ Keccak.rotl c3 1
    let d3 := c2 ^^^ Keccak.rotl c4 1
    let d4 := c3 ^^^ Keccak.rotl c0 1
    let r0 := chiRow (s.a0 ^^^ d0) (Keccak.rotl (s.a6 ^^^ d1) 44) (Keccak.rotl (s.a12 ^^^ d2) 43)
                     (Keccak.rotl (s.a18 ^^^ d3) 21) (Keccak.rotl (s.a24 ^^^ d4) 14) rc
    let r1 := chiRow (Keccak.rotl (s.a3 ^^^ d3) 28) (Keccak.rotl (s.a9 ^^^ d4) 20)
                     (Keccak.rotl (s.a10 ^^^ d0) 3) (Keccak.rotl (s.a16 ^^^ d1) 45)
                     (Keccak.rotl (s.a22 ^^^ d2) 61) 0
    let r2 := chiRow (Keccak.rotl (s.a1 ^^^ d1) 1) (Keccak.rotl (s.a7 ^^^ d2) 6)
                     (Keccak.rotl (s.a13 ^^^ d3) 25) (Keccak.rotl (s.a19 ^^^ d4) 8)
                     (Keccak.rotl (s.a20 ^^^ d0) 18) 0
    let r3 := chiRow (Keccak.rotl (s.a4 ^^^ d4) 27) (Keccak.rotl (s.a5 ^^^ d0) 36)
                     (Keccak.rotl (s.a11 ^^^ d1) 10) (Keccak.rotl (s.a17 ^^^ d2) 15)
                     (Keccak.rotl (s.a23 ^^^ d3) 56) 0
    let r4 := chiRow (Keccak.rotl (s.a2 ^^^ d2) 62) (Keccak.rotl (s.a8 ^^^ d3) 55)
                     (Keccak.rotl (s.a14 ^^^ d4) 39) (Keccak.rotl (s.a15 ^^^ d0) 41)
                     (Keccak.rotl (s.a21 ^^^ d1) 2) 0
    Keccak.round s rc =
      ⟨r0.1, r0.2.1, r0.2.2.1, r0.2.2.2.1, r0.2.2.2.2,
       r1.1, r1.2.1, r1.2.2.1, r1.2.2.2.1, r1.2.2.2.2,
       r2.1, r2.2.1, r2.2.2.1, r2.2.2.2.1, r2.2.2.2.2,
       r3.1, r3.2.1, r3.2.2.1, r3.2.2.2.1, r3.2.2.2.2,
       r4.1, r4.2.1, r4.2.2.1, r4.2.2.2.1, r4.2.2.2.2⟩ := by
  intro c0 c1 c2 c3 c4 d0 d1 d2 d3 d4 r0 r1 r2 r3 r4
  simp [Keccak.round, chiRow, Keccak.rotl, c0, c1, c2, c3, c4, d0, d1, d2, d3, d4, r0, r1, r2, r3, r4]

/-- `Keccak.permute` equals the six 4-round blocks composed in order. -/
theorem permute_def (s : Keccak.State) :
    Keccak.permute s =
      Keccak.rounds5 (Keccak.rounds4 (Keccak.rounds3 (Keccak.rounds2 (Keccak.rounds1 (Keccak.rounds0 s))))) := rfl

end PqcCt.KeccakProofs
