import WinnowAsm.FieldMatch
import WinnowAsm.Generated.SiloFeaddDecomp
import WinnowAsm.Generated.SiloFesubDecomp

/-! # The field code under silo-os's flags, aimed at arm64, held to the source

The same two statements as `WinnowAsm/FieldMatch.lean`, about other machine code: `SecpCt.Field` compiled the way
silo-os's `build-bare` compiles Lean's C on a host that is not x86-64 Linux (Lean's own clang, `-O2 -DNDEBUG`,
not position-independent), aimed at arm64. No enclave runs this code: the image an enclave attests to is
x86-64 and CI builds it by another route. The statements about that image are in `X64/` (README.md). -/

open VDec.IR VDec.Extract VDec.High Arm64

namespace WinnowAsm.Silo

open WinnowAsm.Generated.SiloFeaddDecomp in
/-- The arithmetic block of `Fe.add` as Silo's flags compile it stores exactly the four words of
`SecpCt.Fe.add a b`. -/
theorem feadd_block_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat)
    (a b : SecpCt.Fe) (p : BitVec 64) :
    feaddMonadicHighFuelBlk4 symAddr allocaBase (fuel + 1)
        b.a0.toBitVec a.a0.toBitVec b.a1.toBitVec a.a1.toBitVec
        b.a2.toBitVec a.a2.toBitVec b.a3.toBitVec a.a3.toBitVec p
      = storeFe p (SecpCt.Fe.add a b) := by
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩ := b
  simp only [feaddMonadicHighFuelBlk4]
  apply storeFe_of_words <;>
    (try vdec_fuse
     simp only [SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select,
       SecpCt.Fe.c]
     bv_decide)

open WinnowAsm.Generated.SiloFesubDecomp in
/-- The arithmetic block of `Fe.sub` as Silo's flags compile it stores exactly the four words of
`SecpCt.Fe.sub a b`. -/
theorem fesub_block_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat)
    (a b : SecpCt.Fe) (p : BitVec 64) :
    fesubMonadicHighFuelBlk4 symAddr allocaBase (fuel + 1)
        a.a0.toBitVec b.a0.toBitVec b.a1.toBitVec a.a1.toBitVec
        b.a2.toBitVec a.a2.toBitVec b.a3.toBitVec a.a3.toBitVec p
      = storeFe p (SecpCt.Fe.sub a b) := by
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩ := b
  simp only [fesubMonadicHighFuelBlk4]
  apply storeFe_of_words <;>
    (try vdec_fuse
     simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
     bv_decide)

end WinnowAsm.Silo

#print axioms WinnowAsm.Silo.feadd_block_eq
#print axioms WinnowAsm.Silo.fesub_block_eq
