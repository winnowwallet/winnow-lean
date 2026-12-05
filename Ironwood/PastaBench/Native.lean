import PastaBench.Run

/-! # The same routines in C, timed beside the Lean ones

`native/pasta_native.c` holds the field multiplication, the FFT, the two scalar multiplications and the bucket
method again, formula for formula, on flat memory with the compiler's 128-bit integers. This file calls them,
holds each to its Lean counterpart, and then times it: what is left of the difference once Lean has the
processor's widening multiply (`PastaCt.mulHi`) is what Lean's allocation, loops and arrays cost.

Only `zcash-bench-native` imports this. `PastaBench.run`, which the app calls, does not, so no build of the app
meets the C. -/

namespace PastaBench.Native
open PastaBench PastaCt

@[extern "pasta_fp_mul_c"] opaque fpMul (a b : @& Fe) : Fe
@[extern "pasta_fq_mul_c"] opaque fqMul (a b : @& Fe) : Fe
@[extern "pasta_fp_mul_loop"] opaque fpMulLoop (x y : @& ByteArray) (n : UInt64) : UInt64
@[extern "pasta_fp_add_loop"] opaque fpAddLoop (x y : @& ByteArray) (n : UInt64) : UInt64
@[extern "pasta_fp_fft"] opaque fpFft (a w : @& ByteArray) (logN : UInt32) : ByteArray
@[extern "pasta_vesta_mul_var"] opaque vestaMulVar (k p : @& ByteArray) : ByteArray
@[extern "pasta_vesta_ladder"] opaque vestaLadder (k p b3 : @& ByteArray) : ByteArray
@[extern "pasta_vesta_msm"] opaque vestaMsm (bases scalars : @& ByteArray) (c : UInt32) : ByteArray

/-- `out` with the four words of `a` appended, least significant first: how an element crosses to C. -/
def pushFe (out : ByteArray) (a : Fe) : ByteArray :=
  pushWordLE (pushWordLE (pushWordLE (pushWordLE out a.a0) a.a1) a.a2) a.a3

def feBytes (a : Fe) : ByteArray := pushFe ByteArray.empty a
def fesBytes (a : Array Fe) : ByteArray := a.foldl pushFe ByteArray.empty
def affBytes (p : Aff) : ByteArray := pushFe (pushFe ByteArray.empty p.x) p.y
def affsBytes (ps : Array Aff) : ByteArray := ps.foldl (fun out p => pushFe (pushFe out p.x) p.y) ByteArray.empty

def feAt (b : ByteArray) (offset : Nat) : Fe :=
  ⟨wordAtLE b offset, wordAtLE b (offset + 8), wordAtLE b (offset + 16), wordAtLE b (offset + 24)⟩

def fesOf (b : ByteArray) : Array Fe := (Array.range (b.size / 32)).map fun i => feAt b (i * 32)
def jacOf (b : ByteArray) : Jac := ⟨feAt b 0, feAt b 32, feAt b 64⟩
def projOf (b : ByteArray) : Proj := ⟨feAt b 0, feAt b 32, feAt b 64⟩

def check (say : String → IO Unit) : IO Bool := do
  let mut ok := true
  ok := (← checkMul say "Fp, C called from Lean" Fp.modulus Fp.r2 fpMul 20000) && ok
  ok := (← checkMul say "Fq, C called from Lean" Fq.modulus Fq.r2 fqMul 20000) && ok
  let x := Fp.ofNatM 0x1234567890abcdef1234567890abcdef
  let y := Fp.ofNatM (Fp.modulus - 12345)
  let mut a := x
  let mut s := x
  for _ in [0:100000] do
    a := Fp.mul a y
    s := Fp.add s y
  ok := (← expect say "100,000 multiplications in a row in C end where Lean's do"
    (fpMulLoop (feBytes x) (feBytes y) 100000 == a.a0)) && ok
  ok := (← expect say "100,000 additions in a row in C end where Lean's do"
    (fpAddLoop (feBytes x) (feBytes y) 100000 == s.a0)) && ok
  for logN in [4, 11, 14] do
    let c := (draws (0x50 + logN.toUInt64) Fp.modulus (1 <<< logN)).map Fp.ofNatM
    let w := omega logN
    let got := fesOf (fpFft (fesBytes c) (feBytes w) logN.toUInt32)
    ok := (← expect say s!"the FFT in C of 2^{logN} coefficients equals Lean's" (got == fft c w logN)) && ok
  let some g2 := (Jac.mulNat 0xDEADBEEF12345 generator).toAff? | return false
  let ks := (draws 0x99 Fp.modulus 12).push 0 |>.push 1 |>.push (Fp.modulus - 1)
  let mut same := true
  for k in ks do
    let got := (jacOf (vestaMulVar (feBytes (Fe.ofNat k)) (affBytes g2))).toAff?
    if got != (Jac.mulNat k g2).toAff? then same := false
  ok := (← expect say "double-and-add in C equals Lean's on 15 scalars" same) && ok
  let mut sameLadder := true
  for k in ks do
    let got := (projOf (vestaLadder (feBytes (Fe.ofNat k)) (affBytes g2) (feBytes Proj.b3))).toAff?
    if got != (Proj.mulCt (Fe.ofNat k) (Proj.ofAff g2)).toAff? then sameLadder := false
  ok := (← expect say "the ladder in C equals Lean's on 15 scalars" sameLadder) && ok
  let bases := someBases 2048
  let scalars := (draws 0xC0FFEE Fp.modulus 2048).map Fe.ofNat
  let want := (msm bases scalars 8).toAff?
  let bb := affsBytes bases
  let sb := fesBytes scalars
  for c in [4, 7, 8, 9, 10, 11] do
    let got := (jacOf (vestaMsm bb sb c.toUInt32)).toAff?
    ok := (← expect say s!"the bucket method in C (window {c}) equals Lean's on 2,048 points" (want.isSome && got == want)) && ok
  return ok

/-- The checks, then the timings of the C; each line goes to `say`. False if a check failed. -/
def run (quick : Bool) (say : String → IO Unit) : IO Bool := do
  let mut warm := Fp.one
  for _ in [0:(if quick then 1000000 else 15000000)] do
    warm := Fp.mul32 warm Fp.r2
  if warm.isZero then say "warm-up reached zero"
  if !(← check say) then
    say "A check failed: no timing is reported."
    return false

  say "\nField, in C:"
  let x := Fp.ofNatM 0x1234567890abcdef1234567890abcdef
  let y := Fp.ofNatM (Fp.modulus - 12345)
  let n := if quick then 2000000 else 20000000
  let _ ← timeField say "Fp multiply, C called from Lean" fpMul x y n
  let _ ← timeField say "Fq multiply, C called from Lean" fqMul x y n
  let xb := feBytes x
  let yb := feBytes y
  let (mulNs, mulEnd) ← best 3 (do let v ← opaqueIO xb; pure (fpMulLoop v yb n.toUInt64))
  let mulNs10 := mulNs * 10 / n
  say s!"     Fp multiply, in a row in C: {mulNs10 / 10}.{mulNs10 % 10} ns  (end {mulEnd % 1000})"
  let (addNs, addEnd) ← best 3 (do let v ← opaqueIO xb; pure (fpAddLoop v yb n.toUInt64))
  let addNs10 := addNs * 10 / n
  say s!"     Fp add, in a row in C: {addNs10 / 10}.{addNs10 % 10} ns  (end {addEnd % 1000})"

  say "\nScanning, in C:"
  let some g2 := (Jac.mulNat 0xDEADBEEF12345 generator).toAff? | return false
  let gb := affBytes g2
  let b3 := feBytes Proj.b3
  let kb := feBytes (Fe.ofNat (draw 0xFEED Fp.modulus).2)
  let (ladderNs, _) ← best (if quick then 5 else 40) (do let p ← opaqueIO gb; pure (vestaLadder kb p b3))
  say s!"     constant-time ladder, 256 bits: {fmt ladderNs}"

  say "\nMulti-scalar multiplication on Vesta, 2,048 points, full-size scalars, in C:"
  let bb := affsBytes (someBases 2048)
  let sb := fesBytes ((draws 0xC0FFEE Fp.modulus 2048).map Fe.ofNat)
  let mut msmNs := 0
  for c in (if quick then [8] else [7, 8, 9, 10, 11]) do
    let (ns, r) ← best (if quick then 1 else 5) (do let s ← opaqueIO sb; pure (vestaMsm bb s c.toUInt32))
    say s!"     window {c}: {fmt ns}  (end {(jacOf r).x.a0 % 1000})"
    if msmNs == 0 || ns < msmNs then msmNs := ns

  say "\nFFT over Fp, in C:"
  let b11 := fesBytes ((draws 0x11 Fp.modulus 2048).map Fp.ofNatM)
  let b14 := fesBytes ((draws 0x14 Fp.modulus 16384).map Fp.ofNatM)
  let w11 := feBytes (omega 11)
  let w14 := feBytes (omega 14)
  let (fft11Ns, _) ← best (if quick then 2 else 20) (do let v ← opaqueIO b11; pure (fpFft v w11 11))
  say s!"     2^11 points: {fmt fft11Ns}"
  let (fft14Ns, _) ← best (if quick then 2 else 20) (do let v ← opaqueIO b14; pure (fpFft v w14 14))
  say s!"     2^14 points: {fmt fft14Ns}"

  say "\nVariable-time scalar multiplication, in C:"
  let knb := feBytes (Fe.ofNat (draw 0xF01D Fp.modulus).2)
  let (varNs, _) ← best (if quick then 5 else 40) (do let p ← opaqueIO gb; pure (vestaMulVar knb p))
  say s!"     double-and-add, 255 bits: {fmt varNs}"

  let msms := 55; let folds := 4096; let ffts := 50
  let proofNs := msms * msmNs + folds * varNs + ffts * fft14Ns
  say "\nThe same projection for one two-action proof on one core, from the C's figures:"
  say s!"     {msms} MSMs: {fmt (msms * msmNs)};  {folds} generator folds: {fmt (folds * varNs)};  {ffts} FFTs of 2^14: {fmt (ffts * fft14Ns)}"
  say s!"     => about {proofNs / 1000000000}.{proofNs % 1000000000 / 10000000} s, at {mulNs10 / 10}.{mulNs10 % 10} ns a field multiplication"
  return true

end PastaBench.Native
