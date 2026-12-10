import SecpCt.Field

namespace Hardened

@[extern "lean_secpct_barrier_u64"]
def ctBarrier (x : UInt64) : UInt64 := x

@[inline] def ctMask (bit : UInt64) : UInt64 := (0 : UInt64) - ctBarrier bit

def feCtEq (a b : @& SecpCt.Fe) : UInt64 :=
  let d := (a.a0 ^^^ b.a0) ||| (a.a1 ^^^ b.a1) ||| (a.a2 ^^^ b.a2) ||| (a.a3 ^^^ b.a3)
  SecpCt.nonzero (ctBarrier d) ^^^ (1 : UInt64)

def feAddHardened (a : @& SecpCt.Fe) (b : SecpCt.Fe) : SecpCt.Fe :=
  let (s0, k) := SecpCt.adc a.a0 b.a0 0
  let (s1, k) := SecpCt.adc a.a1 b.a1 k
  let (s2, k) := SecpCt.adc a.a2 b.a2 k
  let (s3, k) := SecpCt.adc a.a3 b.a3 k
  let (s0, k) := SecpCt.adc s0 (SecpCt.Fe.c &&& ctMask k) 0
  let (s1, k) := SecpCt.adc s1 0 k
  let (s2, k) := SecpCt.adc s2 0 k
  let (s3, _) := SecpCt.adc s3 0 k
  let (v0, k) := SecpCt.adc s0 SecpCt.Fe.c 0
  let (v1, k) := SecpCt.adc s1 0 k
  let (v2, k) := SecpCt.adc s2 0 k
  let (v3, k) := SecpCt.adc s3 0 k
  let m := ctMask k
  ⟨SecpCt.select m v0 s0, SecpCt.select m v1 s1, SecpCt.select m v2 s2, SecpCt.select m v3 s3⟩

@[extern "lean_secpct_wipe_fe"]
def feWipe (_x : SecpCt.Fe) : Unit := ()

end Hardened
