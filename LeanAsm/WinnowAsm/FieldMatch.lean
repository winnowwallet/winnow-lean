import WinnowAsm.Generated.FeaddDecomp
import WinnowAsm.Generated.FesubDecomp
import SecpCt.Field
import Std.Tactic.BVDecide

open VDec.IR VDec.Extract VDec.High Arm64

namespace WinnowAsm

/-- Writing a field element's four words into the object at `p`, as the compiled code does: two 16-byte stores
at offsets 8 and 24 (after Lean's 8-byte object header), then `p` returned. -/
def storeFe (p : BitVec 64) (r : SecpCt.Fe) : MProg (List Val) := do
  MProg.store (p + 0x8#64) (leBytes64 r.a0.toBitVec ++ leBytes64 r.a1.toBitVec)
  MProg.store (p + 0x18#64) (leBytes64 r.a2.toBitVec ++ leBytes64 r.a3.toBitVec)
  pure [.i64 p]

/-- Two programs that store four words and return `p` are the same program when the words are the same. -/
theorem storeFe_of_words (p w0 w1 w2 w3 : BitVec 64) (r : SecpCt.Fe)
    (h0 : w0 = r.a0.toBitVec) (h1 : w1 = r.a1.toBitVec) (h2 : w2 = r.a2.toBitVec) (h3 : w3 = r.a3.toBitVec) :
    (do
      MProg.store (p + 0x8#64) (leBytes64 w0 ++ leBytes64 w1)
      MProg.store (p + 0x18#64) (leBytes64 w2 ++ leBytes64 w3)
      pure [.i64 p] : MProg (List Val)) = storeFe p r := by
  subst h0 h1 h2 h3; rfl

open WinnowAsm.Generated.FeaddDecomp in
/-- The arithmetic block of the compiled `Fe.add` (57 instructions, lifted from the machine code) stores
exactly the four words of `SecpCt.Fe.add a b`. -/
theorem feadd_block_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat)
    (a b : SecpCt.Fe) (p : BitVec 64) :
    feaddMonadicHighFuelBlk5 symAddr allocaBase (fuel + 1)
        b.a0.toBitVec a.a0.toBitVec b.a1.toBitVec a.a1.toBitVec
        b.a2.toBitVec a.a2.toBitVec b.a3.toBitVec a.a3.toBitVec p
      = storeFe p (SecpCt.Fe.add a b) := by
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩ := b
  simp only [feaddMonadicHighFuelBlk5]
  apply storeFe_of_words <;>
    (vdec_fuse
     simp only [SecpCt.Fe.add, SecpCt.Fe.canon, SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select,
       SecpCt.Fe.c]
     bv_decide)

open WinnowAsm.Generated.FesubDecomp in
/-- The arithmetic block of the compiled `Fe.sub`, lifted from the machine code, stores exactly the four words
of `SecpCt.Fe.sub a b`. -/
theorem fesub_block_eq (symAddr : SymId → BitVec 64) (allocaBase : AllocaId → BitVec 64) (fuel : Nat)
    (a b : SecpCt.Fe) (p : BitVec 64) :
    fesubMonadicHighFuelBlk5 symAddr allocaBase (fuel + 1)
        a.a0.toBitVec b.a0.toBitVec b.a1.toBitVec a.a1.toBitVec
        b.a2.toBitVec a.a2.toBitVec b.a3.toBitVec a.a3.toBitVec p
      = storeFe p (SecpCt.Fe.sub a b) := by
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩, ⟨a3⟩⟩ := a
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩, ⟨b3⟩⟩ := b
  simp only [fesubMonadicHighFuelBlk5]
  apply storeFe_of_words <;>
    (try vdec_fuse
     simp only [SecpCt.Fe.sub, SecpCt.sbb, SecpCt.borrowOf, SecpCt.mask, SecpCt.Fe.c]
     bv_decide)

end WinnowAsm

#print axioms WinnowAsm.feadd_block_eq
#print axioms WinnowAsm.fesub_block_eq
