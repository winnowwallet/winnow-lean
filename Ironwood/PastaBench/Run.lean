import PastaBench.Field
import PastaBench.Curve
import PastaBench.Fft

/-! # The benchmark itself: what the Pasta arithmetic costs once compiled

Stage I0 of the plan: the figures that decide whether a Halo 2 prover and block scanning written in Lean are
fast enough to go on with, and which limb layout the proofs will be about.

Every routine is checked against a slower, plainer one before it is timed, so a fast wrong answer cannot
pass. `run` is called by the `zcash-bench` executable and by the app's Debug hook, so a phone prints the same
lines a Mac does. -/

namespace PastaBench

/-- A fixed stream of numbers below `m` (SplitMix64, four words a draw), so runs compare. -/
def draw (seed : UInt64) (m : Nat) : UInt64 × Nat := Id.run do
  let mut s := seed
  let mut n : Nat := 0
  for _ in [0:4] do
    s := s + 0x9E3779B97F4A7C15
    let mut z := s
    z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
    z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
    z := z ^^^ (z >>> 31)
    n := (n <<< 64) + z.toNat
  (s, n % m)

def draws (seed : UInt64) (m : Nat) (count : Nat) : Array Nat := Id.run do
  let mut s := seed
  let mut out := Array.mkEmpty count
  for _ in [0:count] do
    let (s', n) := draw s m
    s := s'
    out := out.push n
  out

/-- Keeps the compiler from working a timed value out ahead of the clock. -/
@[noinline] def opaqueIO (x : α) : IO α := pure x

def fmt (ns : Nat) : String :=
  if ns < 10000 then s!"{ns} ns"
  else if ns < 10000000 then s!"{ns / 1000}.{(ns % 1000) / 100} µs"
  else s!"{ns / 1000000}.{(ns % 1000000) / 100000} ms"

/-- The least of `reps` timings of `act`, in nanoseconds, with the last result. -/
def best (reps : Nat) (act : IO α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let mut r ← act
  let mut least := (← IO.monoNanosNow) - t0
  for _ in [1:reps] do
    let t0 ← IO.monoNanosNow
    r ← act
    let d := (← IO.monoNanosNow) - t0
    if d < least then least := d
  return (least, r)

/-! ## Checks -/

def checkMul (say : String → IO Unit) (name : String) (m : Nat) (r2 : Fe) (mul : Fe → Fe → Fe) (cases : Nat) : IO Bool := do
  let mut seed : UInt64 := 0x1234
  for i in [0:cases] do
    let (s1, a) := draw seed m
    let (s2, b) := draw s1 m
    seed := s2
    let a := if i == 0 then 0 else if i == 1 then 1 else if i == 2 then m - 1 else a
    let b := if i == 3 then m - 1 else b
    let am := mul (Fe.ofNat a) r2
    let bm := mul (Fe.ofNat b) r2
    let got := (mul (mul am bm) (Fe.ofNat 1)).toNat
    if got != a * b % m then
      say s!"FAIL {name}: case {i}: {a} * {b}: got {got}, want {a * b % m}"
      return false
  say s!"ok   {name}: {cases} products equal Nat's"
  return true

def checkAddSub (say : String → IO Unit) (name : String) (m : Nat) (add sub : Fe → Fe → Fe) (cases : Nat) : IO Bool := do
  let mut seed : UInt64 := 0x5678
  for i in [0:cases] do
    let (s1, a) := draw seed m
    let (s2, b) := draw s1 m
    seed := s2
    let a := if i == 0 then 0 else if i == 1 then m - 1 else a
    let b := if i == 1 then m - 1 else b
    if (add (Fe.ofNat a) (Fe.ofNat b)).toNat != (a + b) % m then
      say s!"FAIL {name}: add case {i}"; return false
    if (sub (Fe.ofNat a) (Fe.ofNat b)).toNat != (a + m - b) % m then
      say s!"FAIL {name}: sub case {i}"; return false
  say s!"ok   {name}: {cases} sums and differences equal Nat's"
  return true

def expect (say : String → IO Unit) (what : String) (ok : Bool) : IO Bool := do
  say s!"{if ok then "ok  " else "FAIL"} {what}"
  return ok

def checkCurve (say : String → IO Unit) : IO Bool := do
  let mut ok := true
  ok := (← expect say "the generator (−1, 2) is on Vesta" (onCurve generator)) && ok
  ok := (← expect say "p times the generator is the point at infinity" (Jac.mulNat Fp.modulus generator).isIdentity) && ok
  ok := (← expect say "(p − 1) times the generator is its negative"
    ((Jac.mulNat (Fp.modulus - 1) generator).toAff? == some ⟨generator.x, Fq.neg generator.y⟩)) && ok
  -- the ladder with complete formulas against double-and-add in Jacobian coordinates
  let ks := draws 0x99 Fp.modulus 12
  let mut same := true
  let mut sameVar := true
  for k in ks.push 0 |>.push 1 |>.push (Fp.modulus - 1) do
    let a := (Proj.mulCt (Fe.ofNat k) (Proj.ofAff generator)).toAff?
    let b := (Jac.mulNat k generator).toAff?
    let c := (Jac.mul (Fe.ofNat k) generator).toAff?
    if a != b then same := false
    if c != b then sameVar := false
    if let some p := a then
      if !onCurve p then same := false
  ok := (← expect say "the constant-time ladder equals double-and-add on 15 scalars" same) && ok
  ok := (← expect say "variable-time Jac.mul equals Jac.mulNat on 15 scalars" sameVar) && ok
  -- square roots and decompression
  let mut roots := true
  for a in draws 0x77 Fq.modulus 50 do
    let x := Fq.ofNatM a
    let sq := Fq.mul x x
    match Fq.sqrt? sq with
    | some r => if !(r == x || r == Fq.neg x) then roots := false
    | none => roots := false
  -- 5 generates the whole multiplicative group, so it is not a square
  if (Fq.sqrt? (Fq.ofNatM 5)).isSome then roots := false
  ok := (← expect say "50 square roots are right, and 5 has none" roots) && ok
  let some p3 := (Jac.mulNat 3 generator).toAff? | return false
  let odd := Fq.toNatM p3.y % 2 == 1
  ok := (← expect say "a point comes back from its x and the parity of y" (decompress? p3.x odd == some p3)) && ok
  return ok

/-- `count` points: 1·G, 2·G, … in affine form. -/
def someBases (count : Nat) : Array Aff := Id.run do
  let mut out := Array.mkEmpty count
  let mut acc := Jac.identity
  for _ in [0:count] do
    acc := acc.addMixed generator
    match acc.toAff? with
    | some p => out := out.push p
    | none => pure ()
  out

def checkMsm (say : String → IO Unit) : IO Bool := do
  let n := 40
  let bases := someBases n
  let ks := draws 0xABC Fp.modulus n
  -- the last scalars are edges
  let ks := ks.set! 0 0 |>.set! 1 1 |>.set! 2 (Fp.modulus - 1)
  let mut naive := Jac.identity
  for i in [0:n] do
    naive := naive.add' (Jac.mulNat ks[i]! bases[i]!)
  let mut ok := true
  for c in [4, 7, 8, 9] do
    let got := msm bases (ks.map Fe.ofNat) c
    ok := (← expect say s!"the bucket method (window {c}) equals {n} separate multiplications" (got.toAff? == naive.toAff?)) && ok
  return ok

def checkFft (say : String → IO Unit) : IO Bool := do
  let mut ok := true
  let a := (draws 0x42 Fp.modulus 16).map Fp.ofNatM
  let w := omega 4
  let vals := fft a w 4
  let mut same := true
  let mut x := Fp.one
  for i in [0:16] do
    if vals[i]! != evalAt a x then same := false
    x := Fp.mul x w
  ok := (← expect say "the FFT of 16 coefficients equals Horner's rule at each power of the root" same) && ok
  let b := (draws 0x43 Fp.modulus 2048).map Fp.ofNatM
  ok := (← expect say "the inverse FFT undoes the FFT on 2,048 coefficients" (ifft (fft b (omega 11) 11) (omega 11) 11 == b)) && ok
  return ok

/-! ## Timings -/

/-- `n` chained uses of a field operation; nanoseconds each, in tenths. -/
def timeField (say : String → IO Unit) (name : String) (op : Fe → Fe → Fe) (x y : Fe) (n : Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let mut a := x
  for _ in [0:n] do
    a := op a y
  let t1 ← IO.monoNanosNow
  let ns10 := (t1 - t0) * 10 / n
  say s!"     {name}: {ns10 / 10}.{ns10 % 10} ns  (end {a.a0 % 1000})"
  return ns10

/-- As `timeField` with the running value passed second. A compiled field operation writes its result into the
cell of its second argument when nothing else holds that cell, and allocates a new one otherwise; its first
argument is only read. So this is the operation without an allocation, and `timeField` is it with one. -/
def timeFieldInPlace (say : String → IO Unit) (name : String) (op : Fe → Fe → Fe) (x y : Fe) (n : Nat) : IO Nat := do
  let t0 ← IO.monoNanosNow
  let mut a := x
  for _ in [0:n] do
    a := op y a
  let t1 ← IO.monoNanosNow
  let ns10 := (t1 - t0) * 10 / n
  say s!"     {name}: {ns10 / 10}.{ns10 % 10} ns  (end {a.a0 % 1000})"
  return ns10

/-- The checks, then the timings; each line goes to `say`. False if a check failed (and then nothing is timed).
`quick` shortens every timing, for a smoke test. -/
def run (quick : Bool) (say : String → IO Unit) : IO Bool := do
  -- a second of work first, so the clock is not started on a core that is still waking
  let mut warm := Fp.one
  for _ in [0:(if quick then 1000000 else 15000000)] do
    warm := Fp.mul32 warm Fp.r2
  if warm.isZero then say "warm-up reached zero"
  let cores := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let mut ok := true
  ok := (← checkMul say "Fp, 64-bit limbs" Fp.modulus Fp.r2 Fp.mul64 20000) && ok
  ok := (← checkMul say "Fp, 32-bit limbs" Fp.modulus Fp.r2 Fp.mul32 20000) && ok
  ok := (← checkMul say "Fq, 64-bit limbs" Fq.modulus Fq.r2 Fq.mul64 20000) && ok
  ok := (← checkMul say "Fq, 32-bit limbs" Fq.modulus Fq.r2 Fq.mul32 20000) && ok
  ok := (← checkMul say "Fp, wide multiply" Fp.modulus Fp.r2 Fp.mulW 20000) && ok
  ok := (← checkMul say "Fq, wide multiply" Fq.modulus Fq.r2 Fq.mulW 20000) && ok
  ok := (← checkMul say "Fp, wide multiply-add" Fp.modulus Fp.r2 Fp.mulX 20000) && ok
  ok := (← checkMul say "Fq, wide multiply-add" Fq.modulus Fq.r2 Fq.mulX 20000) && ok
  ok := (← checkMul say "Fp, as used below" Fp.modulus Fp.r2 Fp.mul 20000) && ok
  ok := (← checkMul say "Fq, as used below" Fq.modulus Fq.r2 Fq.mul 20000) && ok
  ok := (← checkAddSub say "Fp" Fp.modulus Fp.add Fp.sub 20000) && ok
  ok := (← checkAddSub say "Fq" Fq.modulus Fq.add Fq.sub 20000) && ok
  ok := (← checkCurve say) && ok
  ok := (← checkMsm say) && ok
  ok := (← checkFft say) && ok
  if !ok then
    say "A check failed: no timing is reported."
    return false

  say s!"\nThis device reports {cores} cores."
  say "\nField (one operation, with the call and the result's allocation):"
  let x := Fp.ofNatM 0x1234567890abcdef1234567890abcdef
  let y := Fp.ofNatM (Fp.modulus - 12345)
  let n := if quick then 2000000 else 20000000
  let m64 ← timeField say "Fp multiply, 64-bit limbs" Fp.mul64 x y n
  let m32 ← timeField say "Fp multiply, 32-bit limbs" Fp.mul32 x y n
  let _ ← timeField say "Fq multiply, 64-bit limbs" Fq.mul64 x y n
  let _ ← timeField say "Fq multiply, 32-bit limbs" Fq.mul32 x y n
  let mW ← timeField say "Fp multiply, wide multiply    " Fp.mulW x y n
  let _ ← timeField say "Fq multiply, wide multiply    " Fq.mulW x y n
  let mX ← timeField say "Fp multiply, wide multiply-add" Fp.mulX x y n
  let _ ← timeField say "Fq multiply, wide multiply-add" Fq.mulX x y n
  let mulNs10 ← timeField say "Fp multiply, as used below    " Fp.mul x y n
  let _ ← timeField say "Fq multiply, as used below    " Fq.mul x y n
  let addNs ← timeField say "Fp add                   " Fp.add x y n
  let addIn ← timeFieldInPlace say "Fp add, in place              " Fp.add x y n
  let _ ← timeFieldInPlace say "Fp multiply, 32-bit, in place " Fp.mul32 x y n
  let _ ← timeFieldInPlace say "Fp multiply, wide, in place   " Fp.mulX x y n
  let _ ← timeField say "Fp subtract              " Fp.sub x y n
  let (invNs, _) ← best 200 (do let v ← opaqueIO x; pure (Fq.inv v))
  say s!"     Fq inverse: {fmt invNs}"
  let (sqrtNs, _) ← best 200 (do let v ← opaqueIO (Fq.mul x x); pure (Fq.sqrt? v))
  say s!"     Fq square root: {fmt sqrtNs}"

  say "\nVesta (one operation):"
  let g := generator
  let some g2 := (Jac.mulNat 0xDEADBEEF12345 g).toAff? | return false
  let reps := if quick then 20000 else 200000
  let (dblNs, _) ← best 3 (do
    let mut p := Jac.ofAff (← opaqueIO g2)
    for _ in [0:reps] do p := p.double
    pure p)
  say s!"     Jacobian doubling: {fmt (dblNs / reps)}"
  let (maddNs, _) ← best 3 (do
    let mut p := Jac.ofAff (← opaqueIO g2)
    for _ in [0:reps] do p := p.addMixed g
    pure p)
  say s!"     Jacobian + affine: {fmt (maddNs / reps)}"
  let (caddNs, _) ← best 3 (do
    let mut p := Proj.ofAff (← opaqueIO g2)
    let q := Proj.ofAff g
    for _ in [0:reps] do p := q.add' p
    pure p)
  say s!"     complete addition: {fmt (caddNs / reps)}"

  say "\nScanning (what one Ironwood action costs to try, less the two hashes and 52 bytes of ChaCha20):"
  let k := Fe.ofNat (draw 0xFEED Fp.modulus).2
  let (ladderNs, _) ← best (if quick then 5 else 40) (do
    let p ← opaqueIO g2
    pure (Proj.mulCt k (Proj.ofAff p)))
  say s!"     constant-time ladder, 256 bits: {fmt ladderNs}"
  let odd := Fq.toNatM g2.y % 2 == 1
  let (decNs, _) ← best 200 (do let v ← opaqueIO g2.x; pure (decompress? v odd))
  say s!"     decompressing the point: {fmt decNs}"
  let (affNs, _) ← best 200 (do let v ← opaqueIO (Proj.ofAff g2); pure v.toAff?)
  say s!"     back to affine: {fmt affNs}"
  let trialNs := ladderNs + decNs + affNs
  say s!"     => about {1000000000 / trialNs} trial decryptions a second on one core"
  -- every core at once, since a phone's cores are not alike and scanning will use them all
  let each := if quick then 4 else 30
  let t0 ← IO.monoNanosNow
  let scanners ← (List.range cores).mapM fun i =>
    IO.asTask (prio := .dedicated) (do
      let p ← opaqueIO g2
      let mut last : UInt64 := i.toUInt64
      for _ in [0:each] do
        match decompress? p.x odd with
        | some q => match (Proj.mulCt k (Proj.ofAff q)).toAff? with
          | some r => last := last ^^^ r.x.a0
          | none => pure ()
        | none => pure ()
      pure last)
  for t in scanners do
    let _ ← IO.ofExcept (← IO.wait t)
  let wall := (← IO.monoNanosNow) - t0
  let allCores := cores * each * 1000000000 / wall
  say s!"     => about {allCores} a second on all {cores} cores at once"

  say "\nMulti-scalar multiplication on Vesta, 2,048 points, full-size scalars:"
  let bases := someBases 2048
  let scalars := (draws 0xC0FFEE Fp.modulus 2048).map Fe.ofNat
  let mut msmNs := 0
  for c in (if quick then [8] else [7, 8, 9, 10]) do
    let (ns, r) ← best (if quick then 1 else 3) (do
      let s ← opaqueIO scalars
      pure (msm bases s c))
    say s!"     window {c}: {fmt ns}  (end {r.x.a0 % 1000})"
    if msmNs == 0 || ns < msmNs then msmNs := ns

  say "\nFFT over Fp:"
  let c11 := (draws 0x11 Fp.modulus 2048).map Fp.ofNatM
  let c14 := (draws 0x14 Fp.modulus 16384).map Fp.ofNatM
  let (fft11Ns, _) ← best (if quick then 2 else 10) (do let v ← opaqueIO c11; pure (fft v (omega 11) 11))
  say s!"     2^11 points: {fmt fft11Ns}"
  let (fft14Ns, _) ← best (if quick then 2 else 10) (do let v ← opaqueIO c14; pure (fft v (omega 14) 14))
  say s!"     2^14 points: {fmt fft14Ns}"

  say "\nVariable-time scalar multiplication (what folding the commitment generators does):"
  let kn := Fe.ofNat (draw 0xF01D Fp.modulus).2
  let (varNs, _) ← best (if quick then 5 else 40) (do let p ← opaqueIO g2; pure (Jac.mul kn p))
  say s!"     double-and-add, 255 bits: {fmt varNs}"

  say "\nThreads (the same multi-scalar multiplication on each of several dedicated threads at once):"
  for threads in (if quick then [2] else [2, 4, cores]).eraseDups do
    let t0 ← IO.monoNanosNow
    let tasks ← (List.range threads).mapM fun i =>
      IO.asTask (prio := .dedicated) (do
        let s ← opaqueIO (scalars.set! 0 (Fe.ofNat (i + 1)))
        pure (msm bases s 8).x.a0)
    for t in tasks do
      let _ ← IO.ofExcept (← IO.wait t)
    let wall := (← IO.monoNanosNow) - t0
    say s!"     {threads} at once: {fmt wall} for all, against {fmt msmNs} for one alone  (speed-up {threads * msmNs * 10 / wall / 10}.{threads * msmNs * 10 / wall % 10})"

  -- The operation counts are estimates from reading halo2_proofs and the Action circuit's shape (k = 11,
  -- extended domain 2^14), not measurements; the quotient's own arithmetic is left out because nothing here
  -- measures it. They turn the figures above into an order of magnitude, no more.
  let msms := 55; let folds := 4096; let ffts := 50
  let proofNs := msms * msmNs + folds * varNs + ffts * fft14Ns
  say "\nProjection for one two-action proof on one core (estimated counts; the quotient's arithmetic not included):"
  say s!"     {msms} MSMs: {fmt (msms * msmNs)};  {folds} generator folds: {fmt (folds * varNs)};  {ffts} FFTs of 2^14: {fmt (ffts * fft14Ns)}"
  say s!"     => about {proofNs / 1000000000}.{proofNs % 1000000000 / 100000000} s, at {mulNs10 / 10}.{mulNs10 % 10} ns a field multiplication"

  -- the figures that answer the questions this is run for, together at the end, where one picture of the
  -- screen takes them all
  let t (ns10 : Nat) : String := s!"{ns10 / 10}.{ns10 % 10}"
  say "\nIn short:"
  say s!"     multiply {t m32} ns on 32-bit limbs, {t m64} on 64-bit, {t mW} wide, {t mX} wide with the add"
  say s!"     add {t addNs} ns, {t addIn} in place; {cores} cores"
  say s!"     ladder {fmt ladderNs}; MSM of 2,048 {fmt msmNs}; FFT of 2^14 {fmt fft14Ns}; double-and-add {fmt varNs}"
  say s!"     {1000000000 / trialNs} trial decryptions a second on one core, {allCores} on all"
  say s!"     a two-action proof projected at {proofNs / 1000000000}.{proofNs % 1000000000 / 100000000} s on one core"
  return true

end PastaBench
