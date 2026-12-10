import Winnow

/-! # pqsb-gpu: the first test of a PQSB try, written once in Lean and run on a graphics processor

An experiment, not part of the wallet. The question: can the search of `Winnow/Pqsb/Search.lean` run on a Mac's
or a phone's graphics processor without a line of shader written by hand?

**The kernel is Lean.** `Kernel.bit` says what a try computes (the first word of two double SHA-256 digests,
their difference, the table's bit for it) against a small set of operations on 32-bit words (`Words`). The
operations are given twice. Run as numbers (`Eval`), the kernel is a Lean function, and is held here to the
search's own `Job.passes`. Run as text (`Emit`), every operation writes a line of Metal Shading Language, and
what comes out is the shader. One definition, so the two cannot drift apart.

**What is not Lean.** Something has to hand the shader and two buffers to Metal and read the answer. Here that
is `scripts/pqsb-gpu-host.swift`, about ninety lines that know nothing of SHA-256 or of locks. In the app it
would be a few calls in LeanNative's native shell.

**The graphics processor only proposes.** It answers with the locktimes whose table bit is set, in order;
each is then tested exactly by `Task.solves`, the function the processor's search uses, and the spend is the
first that passes. So the spend is the same transaction, whoever proposed it.

    pqsb-gpu [--seconds N] [--level 64|72|80|88] [--no-cpu] [--work DIR] [--host FILE]

checks the kernel against the search, measures tries a second, and with `--level` spends a lock with tags of
that level made from `pqsb-bench`'s seed, and compares with the processor's search unless `--no-cpu`. -/

open Winnow Winnow.Pqsb

namespace Gpu

/-- What a kernel may do with 32-bit words: nothing but this. `m` is how it is run, `w` what a word is there. -/
class Words (m : Type → Type) (w : outParam Type) where
  lit : UInt32 → w
  add : w → w → m w
  sub : w → w → m w
  and : w → w → m w
  or : w → w → m w
  xor : w → w → m w
  not : w → m w
  /-- Shifts by less than 32. -/
  shr : w → w → m w
  shl : w → w → m w
  /-- The table's byte at an index. -/
  table : w → m w

namespace Kernel
variable {m : Type → Type} {w : Type} [Monad m] [Words m w] [Inhabited w]

@[inline] def lit (n : UInt32) : w := Words.lit m n

def rotr (x : w) (n : UInt32) : m w := do
  Words.or (← Words.shr x (lit (m := m) n)) (← Words.shl x (lit (m := m) (32 - n)))

def xor3 (a b c : w) : m w := do Words.xor (← Words.xor a b) c

def bigS0 (a : w) : m w := do xor3 (← rotr a 2) (← rotr a 13) (← rotr a 22)
def bigS1 (e : w) : m w := do xor3 (← rotr e 6) (← rotr e 11) (← rotr e 25)
def smallS0 (x : w) : m w := do xor3 (← rotr x 7) (← rotr x 18) (← Words.shr x (lit (m := m) 3))
def smallS1 (x : w) : m w := do xor3 (← rotr x 17) (← rotr x 19) (← Words.shr x (lit (m := m) 10))
def ch (e f g : w) : m w := do Words.xor (← Words.and e f) (← Words.and (← Words.not e) g)
def maj (a b c : w) : m w := do xor3 (← Words.and a b) (← Words.and a c) (← Words.and b c)

/-- SHA-256's compression function (FIPS 180-4, 6.2.2): the eight words of the state after one block of
sixteen. -/
def compress (state block : Array w) : m (Array w) := do
  let mut ws := block
  let mut s := state
  for i in [0:64] do
    if i ≥ 16 then
      let x ← Words.add ws[i - 16]! (← smallS0 ws[i - 15]!)
      let y ← Words.add ws[i - 7]! (← smallS1 ws[i - 2]!)
      ws := ws.push (← Words.add x y)
    let t ← Words.add s[7]! (← bigS1 s[4]!)
    let t ← Words.add t (← ch s[4]! s[5]! s[6]!)
    let t ← Words.add t (lit (m := m) Secp.Sha256.K.toArray[i]!)
    let t1 ← Words.add t ws[i]!
    let t2 ← Words.add (← bigS0 s[0]!) (← maj s[0]! s[1]! s[2]!)
    s := #[← Words.add t1 t2, s[0]!, s[1]!, s[2]!, ← Words.add s[3]! t1, s[4]!, s[5]!, s[6]!]
  let mut out := #[]
  for i in [0:8] do out := out.push (← Words.add state[i]! s[i]!)
  return out

/-- SHA-256's first state. -/
def iv : Array w :=
  #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19].map (lit (m := m))

/-- The words a tail is handed over as: see `tailWords`. -/
def tailSize : Nat := 75

/-- The first word of the double SHA-256 of a preimage with `locktime` in it: `Search.Tail.top`, for the tail
whose words begin at `at_` of `p`. Whether the tail has a second block is known when the kernel is written. -/
def top (p : Array w) (at_ : Nat) (two : Bool) (locktime : w) : m w := do
  let l := lit (m := m)
  -- the locktime's four bytes, lowest first, read as a big-endian word
  let v ← Words.or (← Words.shl locktime (l 24)) (← Words.shl (← Words.and locktime (l 0xff00)) (l 8))
  let v ← Words.or v (← Words.and (← Words.shr locktime (l 8)) (l 0xff00))
  let v ← Words.or v (← Words.shr locktime (l 24))
  let hi ← Words.shr v p[at_ + 56]!
  let lo ← Words.and (← Words.shl v p[at_ + 57]!) p[at_ + 58]!
  let mut block := #[]
  for i in [0:16] do
    let x ← Words.or p[at_ + 8 + i]! (← Words.and hi p[at_ + 24 + i]!)
    block := block.push (← Words.or x (← Words.and lo p[at_ + 40 + i]!))
  let mut s ← compress (p.extract at_ (at_ + 8)) block
  if two then s ← compress s (p.extract (at_ + 59) (at_ + 75))
  let last ← compress (iv (m := m)) (s ++ #[l 0x80000000, l 0, l 0, l 0, l 0, l 0, l 0, l 256])
  return last[0]!

/-- A try: 1 when the table has the bit for the two digests of `locktime`, else 0. `Search.Job.passes` on
`Tail.top` of each tail. -/
def bit (p : Array w) (twoOne twoZero : Bool) (locktime : w) : m w := do
  let l := lit (m := m)
  let z1 ← top p 0 twoOne locktime
  let z0 ← top p tailSize twoZero locktime
  let x ← Words.shr (← Words.sub z1 z0) (l 12)
  let byte ← Words.table (← Words.shr x (l 3))
  Words.and (← Words.shr byte (← Words.and x (l 7))) (l 1)

end Kernel

/-! ## Run as numbers -/

/-- The kernel as a Lean function: a word is a `UInt32`, and the table is at hand. -/
abbrev Eval := ReaderT ByteArray Id

instance : Words Eval UInt32 where
  lit n := n
  add a b := pure (a + b)
  sub a b := pure (a - b)
  and a b := pure (a &&& b)
  or a b := pure (a ||| b)
  xor a b := pure (a ^^^ b)
  not a := pure (~~~ a)
  shr a b := pure (a >>> b)
  shl a b := pure (a <<< b)
  table x := do return ((← read).get! x.toNat).toUInt32

/-! ## Run as text -/

/-- The kernel as a writer of Metal Shading Language: a word is a name or a number, and every operation
writes the line that gives its result a name. -/
abbrev Emit := StateM (Array String)

def line (expression : String) : Emit String := do
  let name := s!"t{(← get).size}"
  modify (·.push s!"    uint {name} = {expression};")
  return name

instance : Words Emit String where
  lit n := s!"{n}u"
  add a b := line s!"{a} + {b}"
  sub a b := line s!"{a} - {b}"
  and a b := line s!"{a} & {b}"
  or a b := line s!"{a} | {b}"
  xor a b := line s!"{a} ^ {b}"
  not a := line s!"~{a}"
  shr a b := line s!"{a} >> {b}"
  shl a b := line s!"{a} << {b}"
  table x := line s!"(uint)T[{x}]"

/-! ## A job, as the kernel takes it -/

/-- A tail as 75 words: the state before (8), the block with the locktime's bytes zero (16), which words of
it take the high and the low part of the locktime (16 and 16, all ones or zero), how far the high part is
shifted right, the low part left, and whether there is a low part; then the second block (16). -/
def tailWords (t : Search.Tail) : Array UInt32 :=
  let m := t.mid
  let b (x : Sha256Words.Block) : Array UInt32 :=
    #[x.w0, x.w1, x.w2, x.w3, x.w4, x.w5, x.w6, x.w7, x.w8, x.w9, x.w10, x.w11, x.w12, x.w13, x.w14, x.w15]
  let ones (i : UInt32) : Array UInt32 := (Array.range 16).map fun k => if k.toUInt32 == i then 0xffffffff else 0
  #[m.h0, m.h1, m.h2, m.h3, m.h4, m.h5, m.h6, m.h7] ++ b t.first ++ ones t.word ++ ones (t.word + 1) ++
    #[t.shift, (32 - t.shift) % 32, if t.shift == 0 then 0 else 0xffffffff] ++ b t.second

def jobWords (job : Search.Job) : Array UInt32 := tailWords job.one ++ tailWords job.zero

/-- The kernel run as numbers on one locktime. -/
def passes (job : Search.Job) (words : Array UInt32) (locktime : UInt32) : Bool :=
  Id.run ((Kernel.bit (m := Eval) words job.one.two job.zero.two locktime).run job.near) == 1

/-- The shader of a job's shape: each thread tries 32 locktimes and writes the 32 bits. -/
def shader (twoOne twoZero : Bool) : String :=
  let names := (Array.range (2 * Kernel.tailSize)).map fun i => s!"p{i}"
  let (result, lines) := (Kernel.bit (m := Emit) names twoOne twoZero "locktime").run #[]
  let loads := names.mapIdx fun i n => s!"  uint {n} = P[{i}];"
  "\n".intercalate <|
    ["// Written by Lean/PqsbGpu.lean from Gpu.Kernel.bit. Not to be edited.",
     "#include <metal_stdlib>",
     "using namespace metal;",
     "kernel void scan(device const uint *P [[buffer(0)]], device const uchar *T [[buffer(1)]],",
     "                 device uint *out [[buffer(2)]], constant uint &start [[buffer(3)]],",
     "                 uint id [[thread_position_in_grid]]) {"] ++
    loads.toList ++
    ["  uint mask = 0;",
     "  for (uint k = 0; k < 32; k++) {",
     "    uint locktime = start + id * 32 + k;"] ++
    lines.toList ++
    [s!"    mask |= {result} << k;",
     "  }",
     "  out[id] = mask;",
     "}", ""]

/-! ## The host -/

def u32s (words : Array UInt32) : ByteArray :=
  words.foldl (fun out x => out ++ u32LE x) (ByteArray.emptyWithCapacity (4 * words.size))

structure Host where
  child : IO.Process.Child { stdin := .piped, stdout := .piped, stderr := .inherit }
  work : System.FilePath

def readExactly (h : IO.FS.Handle) (size : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity size
  while out.size < size do
    let more ← h.read (size - out.size).toUSize
    if more.isEmpty then throw (IO.userError "the host stopped answering")
    out := out ++ more
  return out

def Host.say (host : Host) (text : String) : IO Unit := do
  host.child.stdin.putStr (text ++ "\n")
  host.child.stdin.flush

/-- Hands the host a job. -/
def Host.load (host : Host) (job : Search.Job) : IO Unit := do
  IO.FS.writeBinFile (host.work / "params.bin") (u32s (jobWords job))
  IO.FS.writeBinFile (host.work / "table.bin") job.near
  host.say s!"params {host.work / "params.bin"}"
  host.say s!"table {host.work / "table.bin"}"

/-- The locktimes among `count` from `start` whose bit the kernel set, in order: `Search.scanChunk`, on the
graphics processor. -/
def Host.run (host : Host) (start : UInt32) (count : Nat) : IO (Array UInt32) := do
  host.say s!"run {start} {count}"
  let head ← readExactly host.child.stdout 4
  let n := (head.get! 0).toNat ||| (head.get! 1).toNat <<< 8 ||| (head.get! 2).toNat <<< 16 ||| (head.get! 3).toNat <<< 24
  let body ← readExactly host.child.stdout (4 * n)
  return (Array.range n).map fun i =>
    (body.get! (4 * i)).toUInt32 ||| (body.get! (4 * i + 1)).toUInt32 <<< 8 |||
      (body.get! (4 * i + 2)).toUInt32 <<< 16 ||| (body.get! (4 * i + 3)).toUInt32 <<< 24

/-- Writes the shader, builds the host if it is not built, and starts it. -/
def Host.start (work : System.FilePath) (hostSource : System.FilePath) (twoOne twoZero : Bool) : IO Host := do
  IO.FS.createDirAll work
  IO.FS.writeFile (work / "kernel.metal") (shader twoOne twoZero)
  let binary := work / "pqsb-gpu-host"
  let built ← IO.Process.output { cmd := "swiftc", args := #["-O", hostSource.toString, "-o", binary.toString] }
  if built.exitCode != 0 then throw (IO.userError s!"the host does not build: {built.stderr}")
  let child ← IO.Process.spawn {
    cmd := binary.toString, args := #[(work / "kernel.metal").toString]
    stdin := .piped, stdout := .piped, stderr := .inherit }
  return { child, work }

end Gpu

def valueOf (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

def grouped (n : Nat) : String :=
  let digits := (toString n).toList.reverse
  let rec go : List Char → List Char
    | a :: b :: c :: d :: rest => a :: b :: c :: ',' :: go (d :: rest)
    | short => short
  String.ofList (go digits).reverse

def decimal (x : Float) (places : Nat := 1) : String :=
  let scale := 10 ^ places
  let n := (x * scale.toFloat).round.toUInt64.toNat
  let frac := toString (n % scale)
  s!"{n / scale}.{String.ofList (List.replicate (places - frac.length) '0')}{frac}"

def lasting (seconds : Float) : String :=
  if seconds < 120 then s!"{decimal seconds 2} s"
  else if seconds < 7200 then s!"{decimal (seconds / 60)} min"
  else s!"{decimal (seconds / 3600)} hours"

/-- The first of `hits` that is a solution, tested on `threads` threads: the hits are cut into runs in order,
each run finds its first, and the answer is the first run's that has one. -/
def firstSolution (task : Search.Task) (job : Search.Job) (sequence : UInt32) (hits : Array UInt32) (threads : Nat) :
    Option UInt32 :=
  let per := hits.size / threads + 1
  let runs := (List.range threads).map fun k =>
    Task.spawn fun _ => (hits.extract (k * per) ((k + 1) * per)).find? fun locktime => task.solves job sequence locktime
  runs.findSome? Task.get

def main (args : List String) : IO UInt32 := do
  let seconds := ((valueOf args "--seconds").bind String.toNat?).getD 5
  let work : System.FilePath := (valueOf args "--work").getD ".lake/pqsb-gpu"
  let hostSource : System.FilePath := (valueOf args "--host").getD "../scripts/pqsb-gpu-host.swift"
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let job := Tags.Search.sampleJob
  let words := Gpu.jobWords job

  -- 1. The kernel, run as numbers, against the search's own test.
  let mut differ := 0
  let mut set := 0
  for i in [0:200000] do
    let locktime := firstLocktime + (i * 2654435761).toUInt32
    let ours := Gpu.passes job words locktime
    if ours then set := set + 1
    if ours != job.passes (job.one.top locktime) (job.zero.top locktime) then differ := differ + 1
  IO.println s!"kernel as a Lean function against Job.passes: 200,000 locktimes, {set} pass, {differ} differ"
  if differ != 0 then return 1

  -- 2. The same kernel as a shader, against the search's scan.
  let host ← Gpu.Host.start work hostSource job.one.two job.zero.two
  host.load job
  let source ← IO.FS.readFile (work / "kernel.metal")
  IO.println s!"shader written: {grouped (source.splitOn "\n").length} lines, {grouped source.length} bytes"
  let mut wrong := 0
  let mut seen := 0
  for start in [firstLocktime, firstLocktime + 0x12345600, 0xffff8000, 0, 0x7fffff00, 3141592653] do
    let theirs ← host.run start Search.chunk
    let ours := Search.scanChunk job start Search.chunk
    seen := seen + ours.size
    if theirs != ours then wrong := wrong + 1
  IO.println s!"shader against scanChunk: 6 chunks of 65,536 (one across the end of the numbers), {seen} hits, {wrong} chunks differ"
  if wrong != 0 then return 1

  -- 3. How fast.
  let piece := 1 <<< 28
  let mut tried := 0
  let mut hits := 0
  let mut start := firstLocktime
  discard <| host.run start (1 <<< 22)  -- the first run pays for what Metal sets up
  let began2 ← IO.monoNanosNow
  while (← IO.monoNanosNow) - began2 < seconds * 1000000000 do
    hits := hits + (← host.run start piece).size
    tried := tried + piece
    start := start + piece.toUInt32
  let took := ((← IO.monoNanosNow) - began2).toFloat / 1e9
  let rate := tried.toFloat / took
  IO.println s!"graphics processor: {grouped rate.toUInt64.toNat} tries a second ({grouped tried} tries in {decimal took 2} s, one in {tried / (max hits 1)} goes on to the exact test)"
  IO.println "  at that rate, before the exact tests, on average:"
  for level in Level.all do
    let log2 := (Tags.logTries level).toFloat / 100
    IO.println s!"    level {level.bits}: 2^{decimal log2 2} tries, {lasting (Float.pow 2 log2 / rate)}"

  -- 4. A whole spend.
  if let some level := ((valueOf args "--level").bind String.toNat?).bind Level.ofBits? then
    let coin := (valueOf args "--coin").getD "pqsb-bench"
    let template : Template := {
      outpoint := { txid := sha256 coin.toUTF8, vout := 0 }
      amount := 100000
      output := { value := 97000, scriptPubKey := ByteArray.mk #[0x51, 0x20] ++ sha256 (coin ++ " output").toUTF8 } }
    let made : Option (Tags.Secrets × Search.Task) := do
      let secrets ← Tags.generate (sha256 "pqsb-bench lock".toUTF8) level
      let lock ← secrets.lock
      pure (secrets, Tags.Search.task secrets lock template)
    let some (secrets, task) := made | return 1
    let near := Search.nearTable task.scalars task.firstLength
    let began ← IO.monoNanosNow
    let mut found : Option (UInt32 × UInt32) := none
    let mut onGpu := 0
    let mut onCpu := 0
    let mut tested := 0
    let step := 1 <<< 26
    for sequence in [0:16] do
      if found.isSome then break
      let some job := Search.Job.make task.script task.starts task.template near sequence.toUInt32
        | IO.println "no job"; return 1
      host.load job
      for k in [0:locktimesPerJob / step] do
        let t0 ← IO.monoNanosNow
        let proposed ← host.run (firstLocktime + (k * step).toUInt32) step
        let t1 ← IO.monoNanosNow
        let solution := firstSolution task job sequence.toUInt32 proposed cores
        let t2 ← IO.monoNanosNow
        onGpu := onGpu + (t1 - t0)
        onCpu := onCpu + (t2 - t1)
        tested := tested + proposed.size
        if let some locktime := solution then
          found := some (sequence.toUInt32, locktime)
          break
    let took := ((← IO.monoNanosNow) - began).toFloat / 1e9
    let some (sequence, locktime) := found | IO.println "nothing found in 16 jobs"; return 1
    let tries := sequence.toNat * locktimesPerJob + (locktime - firstLocktime).toNat + 1
    IO.println s!"level {level.bits} of the lock with tags, graphics processor proposing: the spend is try {grouped tries} (2^{decimal (Float.log2 tries.toFloat) 2}), job {sequence}, locktime {locktime}"
    IO.println s!"  found in {lasting took}: {decimal (onGpu.toFloat / 1e9) 2} s in the graphics processor's runs, {decimal (onCpu.toFloat / 1e9) 2} s in {grouped tested} exact tests on {cores} threads"
    match Tags.sign secrets template sequence locktime with
    | .ok tx => IO.println s!"  signed and checked by the interpreter: {TransactionBuilder.vsize tx} vB"
    | .error failure => IO.println s!"  NOT signed: {failure.describe}"; return 1
    if !args.contains "--no-cpu" then
      let began ← IO.monoNanosNow
      let outcome ← Search.searchWith task (← IO.mkRef { next := 0 }) cores (← IO.CancelToken.new)
      let cpu := ((← IO.monoNanosNow) - began).toFloat / 1e9
      match outcome with
      | .found j l =>
        IO.println s!"  the processor's search on {cores} threads: job {j}, locktime {l}, in {lasting cpu}: {if j == sequence && l == locktime then "the same spend" else "A DIFFERENT SPEND"}"
        if j != sequence || l != locktime then return 1
      | other => IO.println s!"  the processor's search: {reprStr other}"; return 1
  host.say "quit"
  return 0
