import Winnow.Pqsb.Sha256Words
import Winnow.Pqsb.Spend

/-! # The signer's search: what one try hashes, and the threads that try

A PQSB lock (the paper is *Practical Quantum Safe Bitcoin*, Espresso Systems, 2026-12-04) is spent by trying
one transaction after another until its digests pass the script's tests: at level 80 about four thousand
million of them. `Spend.lean` says which transaction is the spend, the first solution in a fixed order, and
`searchReference` finds it by hashing every transaction whole. This file finds the same one fast.

**A try.** The transactions of a job differ only in their locktime, the last thing a BIP143 preimage holds
before the hash type (`SighashBIP143.preimageAll`), so everything before the block the locktime lies in is
hashed once (`Tail`), and a try is that block, the block of padding after it when there is one, and the
second SHA-256.

A try is decided at the first position of the script, the one whose test is hardest to pass. It reads two
digests, `z1` and `z0`, and passes when `2·(z0 − z1)` lies close to one of the lock's secret numbers or its
negation; put the other way, when `z1 − z0` lies in one of 316 short ranges, four for each number. A table of
the first twenty bits of every difference in those ranges (`Job.near`, 131,072 bytes) refuses all but about
one try in a thousand from the first word of each digest. What it lets through is tested exactly, first at
the first position (`Lookup.matchAt`) and then as a whole transaction, by the very function the plain search
uses (`solveTx`, or `Tags.solveTx` for a lock with tags: `Task.whole`): the table and the lookup only ever spare work, and a transaction is a solution here exactly
when it is one there.

**The threads.** The tries are cut into chunks of 65,536 locktimes, numbered through the jobs: chunk `g` is
locktimes `g mod 8192` of job `g / 8192`. Threads take the chunks in order, each scans its chunk to the end,
and a chunk reports its first solution. When a chunk has one, no chunk after it is handed out, the chunks
before it are finished, and the answer is the solution of the lowest chunk that has one: the first solution
in the order, whatever the number of threads and wherever the search was taken up again. `Progress.cursor`
is the first chunk not yet finished; a search started again from a cursor it once reported finds the same
transaction.

Nothing here is constant-time, and a search cannot be: which tries go on depends on the secret numbers. -/

namespace Winnow
namespace Pqsb
namespace Search
open Secp.Sha256 (State)
open Sha256Words

/-- The end of one preimage, cut where a try begins: the hash state before the block that holds the locktime,
that block with the locktime's four bytes zero, where in it they lie, and the block after it when the
padding does not fit in the first. -/
structure Tail where
  mid : State
  first : Block
  /-- The word of `first` the locktime begins in. -/
  word : UInt32
  /-- How far into that word it begins, in bits: 0, 8, 16 or 24. -/
  shift : UInt32
  second : Block
  two : Bool

/-- The tail of a preimage that ends with a locktime and a hash type, four bytes each, as
`SighashBIP143.preimageAll` writes it: whatever locktime it holds is left out. `none` for fewer than eight
bytes, and for a locktime that lies across two blocks, which no script of a lock built here gives its
strictest position. -/
def Tail.ofPreimage (preimage : ByteArray) : Option Tail := do
  guard (preimage.size ≥ 8)
  let at_ := preimage.size - 8
  let inBlock := at_ % 64
  guard (inBlock ≤ 60)
  let zeroed := preimage.extract 0 at_ ++ ⟨#[0, 0, 0, 0]⟩ ++ preimage.extract (at_ + 4) preimage.size
  let padded := Secp.Sha256.pad zeroed
  let from_ := at_ - inBlock
  let blocks := (padded.size - from_) / 64
  guard (blocks == 1 || blocks == 2)
  return {
    mid := stateBefore padded from_
    first := Block.ofBytes padded from_
    word := (inBlock / 4).toUInt32
    shift := (8 * (inBlock % 4)).toUInt32
    second := Block.ofBytes padded (from_ + 64)
    two := blocks == 2 }

/-- Word `i` of the block with the locktime in it: `hi` belongs to word `q` and `lo` to the word after. -/
@[inline] def patch (q hi lo i w : UInt32) : UInt32 :=
  if q == i then w ||| hi else if q + 1 == i then w ||| lo else w

set_option maxRecDepth 16384 in
/-- The double SHA-256 of the preimage with `locktime` in it, handed to `use` as a state whose eight words
are its 32 bytes. Everything is written into the caller, `use` included, so that a caller who wants one word
of the digest never has the state made. Three compressions in one function need the deeper recursion, here
and in the two functions made from it. -/
@[inline] def Tail.digestWith {α : Type} (t : Tail) (locktime : UInt32) (use : State → α) : α :=
  -- The locktime is written lowest byte first; `v` is those four bytes read as a big-endian word.
  let v : UInt32 := locktime <<< (24 : UInt32) ||| (locktime &&& (0xff00 : UInt32)) <<< (8 : UInt32) |||
    (locktime >>> (8 : UInt32) &&& (0xff00 : UInt32)) ||| locktime >>> (24 : UInt32)
  let hi : UInt32 := v >>> t.shift
  let lo : UInt32 := if t.shift == 0 then 0 else v <<< (32 - t.shift)
  let q := t.word
  let m := t.mid
  let f := t.first
  let s := compress m.h0 m.h1 m.h2 m.h3 m.h4 m.h5 m.h6 m.h7
    (patch q hi lo 0 f.w0) (patch q hi lo 1 f.w1) (patch q hi lo 2 f.w2) (patch q hi lo 3 f.w3)
    (patch q hi lo 4 f.w4) (patch q hi lo 5 f.w5) (patch q hi lo 6 f.w6) (patch q hi lo 7 f.w7)
    (patch q hi lo 8 f.w8) (patch q hi lo 9 f.w9) (patch q hi lo 10 f.w10) (patch q hi lo 11 f.w11)
    (patch q hi lo 12 f.w12) (patch q hi lo 13 f.w13) (patch q hi lo 14 f.w14) (patch q hi lo 15 f.w15)
  if t.two then use (Inline.hashState (Inline.compressBlock s t.second)) else use (Inline.hashState s)

set_option maxRecDepth 16384 in
/-- The double SHA-256 of the preimage with `locktime` in it. -/
def Tail.digest (t : Tail) (locktime : UInt32) : State := t.digestWith locktime fun s => s

set_option maxRecDepth 16384 in
/-- The first word of that digest, and nothing allocated on the way: what a try reads. -/
def Tail.top (t : Tail) (locktime : UInt32) : UInt32 := t.digestWith locktime fun s => s.h0

/-- How many bits of a difference the table is looked up by. -/
def tableBits : Nat := 20

/-- The tries of one sequence number at the first position: the tails of its two digests, and the table
that says which differences could lie in one of the lock's ranges, a bit for each value of their first
twenty bits. -/
structure Job where
  one : Tail
  zero : Tail
  near : ByteArray

/-- Whether two digests go on to the exact test, from the first word of each: the table's bit for the first
twenty bits of `z1 − z0`, as the first words alone give them. -/
@[inline] def Job.passes (job : Job) (z1 z0 : UInt32) : Bool :=
  let x := ((z1 - z0) >>> 12).toNat
  if h : x / 8 < job.near.size then job.near[x / 8] &&& (1 <<< (x % 8).toUInt8) != 0 else false

/-- The table of a lock whose first position asks for `length` bytes.

A try passes with the sign `e` when `d = 2·(z0 − z1)` is within the position's distance of `−e·s`. So
`w = z1 − z0`, which is `−d/2` modulo the order, is within half that distance of `−c/2` for `c` one of `s`
and `−s`, where the half of an odd number is the half of it and the order: two ranges for each `c`, half the
order apart.

What a try has is not `w` but the difference of the digests' first words. The words below can borrow one
from it, and taking a difference modulo the order instead of modulo 2^256 moves it by the little the order
is short of 2^256, either way: the first twenty bits a range's numbers show are theirs, the one below, or
one of the two above. Every one of those is set, so the table never refuses a try that passes. -/
def nearTable (scalars : Array Nat) (length : Nat) : ByteArray := Id.run do
  let buckets := 1 <<< tableBits
  let radius := (bounds length).2 / 2 + 1
  let half := (order + 1) / 2
  let mut table := ByteArray.mk (Array.replicate (buckets / 8) 0)
  for s in scalars do
    for c in [s % order, (order - s) % order] do
      let middle := (order - c) * half % order
      for centre in [middle, (middle + order - half) % order] do
        let low := ((centre + order - radius) % order) >>> (256 - tableBits)
        let high := ((centre + radius) % order) >>> (256 - tableBits)
        let first := (low + buckets - 1) % buckets
        for step in [0:(high + 2 + buckets - first) % buckets + 1] do
          let x := (first + step) % buckets
          if h : x / 8 < table.size then table := table.set (x / 8) (table[x / 8] ||| (1 <<< (x % 8).toUInt8))
  return table

/-- The job of one sequence number of a spend: the tails of the first position's two digests, which are the
whole script's and the one for what follows the first OP_CODESEPARATOR, and the lock's table. `none` if a
locktime lies across two blocks, which the preimages of a lock's script do not give. -/
def Job.make (script : ByteArray) (starts : Array Nat) (template : Template) (near : ByteArray) (job : UInt32) : Option Job := do
  let tx := template.tx job 0
  let tailAt (i : Nat) : Option Tail := do
    Tail.ofPreimage (← SighashBIP143.preimageAll tx 0 (script.extract (← starts[i]?) script.size) template.amount)
  return { one := ← tailAt 0, zero := ← tailAt 1, near }

/-- `scanChunk`'s loop: `left` more locktimes from `locktime`, the hits so far in `hits`. A function that
calls itself last, with the locktime a number in a register: a try allocates nothing, and a hit one slot. -/
def scanFrom (job : Job) (locktime : UInt32) (left : Nat) (hits : Array UInt32) : Array UInt32 :=
  match left with
  | 0 => hits
  | left + 1 =>
    scanFrom job (locktime + 1) left
      (if job.passes (job.one.top locktime) (job.zero.top locktime) then hits.push locktime else hits)

/-- The locktimes among `count` from `start` whose digests pass the table, in order. -/
def scanChunk (job : Job) (start : UInt32) (count : Nat) : Array UInt32 := scanFrom job start count #[]

/-! ## The search -/

/-- The locktimes a thread tries between two looks at whether it should stop. -/
def chunk : Nat := 1 <<< 16

/-- The chunks of one job. -/
def chunksPerJob : Nat := locktimesPerJob / chunk

/-- Every chunk there is: past the last, a lock would have no spend, which at any level this wallet builds
is not a thing that happens. -/
def allChunks : Nat := jobs * chunksPerJob

/-- What does not change through a search, of either layout of a lock: the lock's numbers and the length its
first position asks, the spend but for its two numbers, the script and where its digests begin, and the test
of a whole transaction as the layout's plain search makes it. -/
structure Task where
  scalars : Array Nat
  firstLength : Nat
  template : Template
  script : ByteArray
  starts : Array Nat
  lookup : Lookup
  whole : Transaction → Bool

/-- The task of a lock with pins. -/
def Task.make (secrets : Secrets) (lock : Lock) (template : Template) : Task :=
  let script := lock.script
  let starts := lock.codeStarts
  { scalars := secrets.scalars, firstLength := secrets.level.firstLength, template, script, starts
    lookup := Lookup.ofScalars secrets.scalars
    whole := fun tx => (solveTx secrets script starts tx template.amount).isSome }

/-- Whether the transaction of `job` and `locktime` is a solution: the first position by the lookup, on the
digests the tails give, then the whole transaction as the plain search tests it. -/
def Task.solves (task : Task) (job : Job) (sequence locktime : UInt32) : Bool :=
  let z1 := Secp.fromBE (job.one.digest locktime).toBytes
  let z0 := Secp.fromBE (job.zero.digest locktime).toBytes
  (task.lookup.matchAt task.firstLength z1 z0).isSome && task.whole (task.template.tx sequence locktime)

/-- The first solution among the locktimes of chunk `g`, if it has one. -/
def Task.scan (task : Task) (job : Job) (g : Nat) : Option UInt32 :=
  let start := firstLocktime + (g % chunksPerJob * chunk).toUInt32
  (scanChunk job start chunk).find? fun locktime => task.solves job (g / chunksPerJob).toUInt32 locktime

/-- What the threads of a search share. -/
structure Shared where
  /-- The next chunk to hand out. -/
  next : Nat
  /-- The chunks being scanned. -/
  running : List Nat := []
  /-- The lowest chunk found to have a solution, and the solution's locktime. -/
  found : Option (Nat × UInt32) := none
  /-- The chunks finished since the search began. -/
  finished : Nat := 0

/-- How far a search is. -/
structure Progress where
  /-- The transactions tried since the search began. -/
  tried : Nat
  /-- The first chunk not finished: every chunk before it was scanned to its end and has no solution. -/
  cursor : Nat
  deriving BEq, Repr, Inhabited

def Shared.progress (shared : Shared) : Progress :=
  { tried := shared.finished * chunk, cursor := shared.running.foldl min shared.next }

/-- How a search ended. -/
inductive Outcome where
  /-- The spend is the transaction of this job and locktime. -/
  | found (job locktime : UInt32)
  /-- Stopped before a solution; `cursor` is where to take it up again. -/
  | stopped (cursor : Nat)
  /-- Every chunk up to the limit was scanned and none has a solution. -/
  | nothing
  deriving BEq, Repr, Inhabited

/-- One thread: takes the next chunk while there is one before the limit and before the lowest solution,
scans it whole, and reports. The table is the thread's own: built here, and looked at by nobody else. -/
def work (task : Task) (shared : IO.Ref Shared) (stop : IO.CancelToken) (limit : Nat) : IO Unit := do
  let near := nearTable task.scalars task.firstLength
  let mut current : Option (Nat × Job) := none
  while !(← stop.isSet) do
    let taken ← shared.modifyGet fun st =>
      let past := st.next ≥ limit || (match st.found with | some (lowest, _) => st.next > lowest | none => false)
      if past then (none, st) else (some st.next, { st with next := st.next + 1, running := st.next :: st.running })
    let some g := taken | break
    let sequence := g / chunksPerJob
    let job ← match current with
      | some (made, job) => if made == sequence then pure (some job) else pure (Job.make task.script task.starts task.template near sequence.toUInt32)
      | none => pure (Job.make task.script task.starts task.template near sequence.toUInt32)
    let solution := job.bind fun job => task.scan job g
    current := job.map fun job => (sequence, job)
    shared.modify fun st =>
      let found := match solution, st.found with
        | some locktime, some (lowest, _) => if g < lowest then some (g, locktime) else st.found
        | some locktime, none => some (g, locktime)
        | none, kept => kept
      { st with running := st.running.erase g, finished := st.finished + 1, found }

/-- Searches from chunk `cursor` on `threads` threads of their own, until a solution, `stop`, or `limit`.
`shared` is where the threads keep count: whoever shows progress reads it meanwhile (`Shared.progress`). -/
def searchWith (task : Task) (shared : IO.Ref Shared) (threads : Nat) (stop : IO.CancelToken)
    (limit : Nat := allChunks) : IO Outcome := do
  let workers ← (List.range (max 1 threads)).mapM fun _ => IO.asTask (prio := .dedicated) (work task shared stop limit)
  for w in workers do discard <| IO.ofExcept (← IO.wait w)
  let st ← shared.get
  match st.found with
  | some (g, locktime) => return .found (g / chunksPerJob).toUInt32 locktime
  | none => return if st.next ≥ limit && st.running.isEmpty then .nothing else .stopped st.progress.cursor

/-- The spend of a lock, searched for from chunk `cursor`. -/
def search (secrets : Secrets) (lock : Lock) (template : Template) (threads : Nat) (stop : IO.CancelToken)
    (cursor : Nat := 0) (limit : Nat := allChunks) : IO Outcome := do
  searchWith (Task.make secrets lock template) (← IO.mkRef { next := cursor }) threads stop limit

/-! ## How fast -/

/-- `size` bytes that look like nothing in particular, the same every time: a counter hashed. -/
def filler (label : String) (size : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (size + 32)
  let mut i := 0
  while out.size < size do
    out := out ++ Secp.Sha256.hash (label.toUTF8 ++ u32LE i.toUInt32)
    i := i + 1
  return out.extract 0 size

/-- A job to measure with: the first job of a lock of level 80 made from a fixed seed, spending a made-up
coin. What a try costs does not depend on the lock or the coin. -/
def Job.sample : Job :=
  let fallback : Job :=
    let tail : Tail := { mid := Secp.Sha256.H0, first := default, word := 0, shift := 0, second := default, two := false }
    { one := tail, zero := tail, near := ByteArray.mk (Array.replicate (1 <<< (tableBits - 3)) 0) }
  (do
    let secrets ← generate (Secp.Sha256.hash "winnow pqsb sample".toUTF8) .l80
    let lock ← secrets.lock
    let template : Template := {
      outpoint := { txid := filler "winnow pqsb sample coin" 32, vout := 0 }
      amount := 100000
      output := { value := 98000, scriptPubKey := ByteArray.mk #[0x51, 0x20] ++ filler "winnow pqsb sample output" 32 } }
    Job.make lock.script lock.codeStarts template (nearTable secrets.scalars secrets.level.firstLength) 0).getD fallback

/-- Tries a second on `threads` threads of their own over about `milliseconds`, on the job `sample` makes:
what this machine does, measured, for whoever has to say how long a level takes here. Each thread tries its
own locktimes and counts them; the tries of all are divided by the time until the last one stopped. -/
def calibrateOn (sample : Unit → Job) (threads : Nat) (milliseconds : Nat) : IO Float := do
  let stop ← IO.CancelToken.new
  let began ← IO.monoNanosNow
  let workers ← (List.range threads).mapM fun k => IO.asTask (prio := .dedicated) do
    let job := sample ()
    let mut tried := 0
    let mut passed := 0
    let mut locktime : UInt32 := k.toUInt32 * 0x4000000
    while !(← stop.isSet) do
      passed := passed + (scanChunk job locktime chunk).size
      tried := tried + chunk
      locktime := locktime + chunk.toUInt32
    return (tried, passed)
  IO.sleep (min milliseconds 0xFFFFFFFF).toUInt32
  stop.set
  let mut tried := 0
  for w in workers do
    let (t, _) ← IO.ofExcept (← IO.wait w)
    tried := tried + t
  let seconds := ((← IO.monoNanosNow) - began).toFloat / 1e9
  return if seconds > 0 then tried.toFloat / seconds else 0

/-- `calibrateOn` for the lock with pins, on `Job.sample`. -/
def calibrate (threads : Nat) (milliseconds : Nat) : IO Float := calibrateOn (fun _ => Job.sample) threads milliseconds

end Search
end Pqsb
end Winnow
