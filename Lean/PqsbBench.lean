import Winnow

/-! # pqsb-bench: how many tries a second the PQSB signer's search makes here

Not a test: a measurement, for the question a lock's level comes down to. Spending a lock takes a number of
tries that depends on its level alone, and each try is five SHA-256 compressions and a look in a table
(`Winnow/Pqsb/Search.lean`), so the time a level takes on a machine is that number over the tries the
machine makes in a second.

    pqsb-bench [--seconds N] [--threads A,B,…] [--level 64|72|80|88 [--layout pins|tags] [--coin TEXT]]

prints the compressions a second of the search's SHA-256 beside those of `Secp/Sha256.lean`, the tries a second
at each number of threads (by default one, and one for every core), and what each level would take at the
best of those rates. With `--level` it then spends a lock of that level, made from a fixed seed, on the most
threads named: the whole search as the wallet runs it, the spend signed and checked, with the tries it took
and the time (`--coin` names another coin, and so another search; `--layout tags` spends a lock with tags, the
default a lock with pins). Both layouts are measured: the lock with pins (9 positions, 79 commitments, 4 pins),
whose try is five compressions, and the lock with tags over groups (8 positions, 113 commitments, 3 tags,
`Winnow/Pqsb/TagScript.lean`), whose try is four. The tries of a level are the paper's figures; a search is a run
of independent tries, so the time is an average: half the searches end within seven tenths of it, and one in
twenty takes three times as long. -/

open Winnow Winnow.Pqsb

/-- The value after `flag` among the arguments. -/
def valueOf (args : List String) (flag : String) : Option String :=
  match args.dropWhile (· != flag) with
  | _ :: v :: _ => some v
  | _ => none

/-- A count with its thousands apart. -/
def grouped (n : Nat) : String :=
  let digits := (toString n).toList.reverse
  let rec go : List Char → List Char
    | a :: b :: c :: d :: rest => a :: b :: c :: ',' :: go (d :: rest)
    | short => short
  String.ofList (go digits).reverse

/-- A number to `places` decimal places (one or two). -/
def decimal (x : Float) (places : Nat := 1) : String :=
  let scale := 10 ^ places
  let n := (x * scale.toFloat).round.toUInt64.toNat
  let frac := toString (n % scale)
  s!"{n / scale}.{String.ofList (List.replicate (places - frac.length) '0')}{frac}"

/-- A length of time in the unit that suits it. -/
def lasting (seconds : Float) : String :=
  let one (x : Float) : String := decimal x
  if seconds < 1 then "under a second"
  else if seconds < 120 then s!"{one seconds} s"
  else if seconds < 7200 then s!"{one (seconds / 60)} min"
  else if seconds < 172800 then s!"{one (seconds / 3600)} hours"
  else s!"{one (seconds / 86400)} days"

/-- Compressions a second over `milliseconds`: `step` chained on its own result, counted in blocks of 4,096. -/
def compressions (milliseconds : Nat) (step : Secp.Sha256.State → Secp.Sha256.State) : IO Float := do
  let began ← IO.monoNanosNow
  let mut state := Secp.Sha256.H0
  let mut done := 0
  while (← IO.monoNanosNow) - began < milliseconds * 1000000 do
    for _ in [0:4096] do state := step state
    done := done + 4096
  let seconds := ((← IO.monoNanosNow) - began).toFloat / 1e9
  -- the result is used, so that the loop is not dropped
  return if state.h0 == 0 && seconds == 0 then 0 else done.toFloat / seconds

/-- The paper's expected tries for each level of the lock with pins, as powers of two. -/
def levels : List (Nat × Float) := [(64, 15.79), (72, 23.79), (80, 31.79), (88, 39.79)]

/-- The paper's expected tries for each level of the lock with tags over groups. -/
def tagLevels : List (Nat × Float) := Level.all.map fun level => (level.bits, (Tags.logTries level).toFloat / 100)

/-- The tries a second of one layout at each number of threads, and what each level takes at the best. -/
def measureLayout (name : String) (threads : List Nat) (seconds : Nat) (calibrate : Nat → Nat → IO Float)
    (levels : List (Nat × Float)) : IO Float := do
  IO.println s!"  the lock with {name}:"
  let mut best := 0.0
  for n in threads do
    if n == 0 then continue
    let rate ← calibrate n (seconds * 1000)
    IO.println s!"    {n} thread{if n == 1 then "" else "s"}: {grouped rate.toUInt64.toNat} tries a second ({grouped (rate / n.toFloat).toUInt64.toNat} a thread)"
    if rate > best then best := rate
  if best > 0 then
    IO.println "    at the best of these, on average:"
    for (level, log2) in levels do
      IO.println s!"      level {level}: 2^{decimal log2 2} tries, {lasting (Float.pow 2 log2 / best)}"
  return best

def main (args : List String) : IO UInt32 := do
  let seconds := ((valueOf args "--seconds").bind String.toNat?).getD 3
  let cores := (System.Platform.Internal.getHardwareConcurrency ()).toNat
  let threads := match valueOf args "--threads" with
    | some list => (list.splitOn ",").filterMap String.toNat?
    | none => if cores > 1 then [1, cores] else [1]
  IO.println s!"pqsb-bench: {cores} hardware threads, {seconds} s a measurement"
  let block := Search.filler "pqsb-bench block" 64
  let words := Sha256Words.Block.ofBytes block 0
  let ours ← compressions 1000 fun s => Sha256Words.compressBlock s words
  let theirs ← compressions 1000 fun s => Secp.Sha256.compress s block 0
  IO.println s!"  SHA-256 compressions a second, one thread: {grouped ours.toUInt64.toNat} in the search's form, {grouped theirs.toUInt64.toNat} in Secp/Sha256.lean's"
  let pins ← measureLayout "pins" threads seconds Search.calibrate levels
  let tags ← measureLayout "tags" threads seconds Tags.Search.calibrate tagLevels
  if pins > 0 && tags > 0 then
    IO.println s!"  a try of the lock with tags against one of the lock with pins: {decimal (tags / pins) 2} times the rate"
  if let some level := ((valueOf args "--level").bind String.toNat?).bind Level.ofBits? then
    let coin := (valueOf args "--coin").getD "pqsb-bench"
    let tagged := valueOf args "--layout" == some "tags"
    let template : Template := {
      outpoint := { txid := sha256 coin.toUTF8, vout := 0 }
      amount := 100000
      output := { value := 97000, scriptPubKey := ByteArray.mk #[0x51, 0x20] ++ sha256 (coin ++ " output").toUTF8 } }
    let most := threads.foldl max 1
    let shared ← IO.mkRef ({ next := 0 } : Search.Shared)
    let seed := sha256 "pqsb-bench lock".toUTF8
    -- the layout's task, and how it signs what the search finds
    let made : Option (Search.Task × (UInt32 → UInt32 → Except String Transaction)) :=
      if tagged then do
        let secrets ← Tags.generate seed level
        let lock ← secrets.lock
        pure (Tags.Search.task secrets lock template, fun job locktime =>
          (Tags.sign secrets template job locktime).mapError (·.describe))
      else do
        let secrets ← generate seed level
        let lock ← secrets.lock
        pure (Search.Task.make secrets lock template, fun job locktime =>
          (sign secrets template job locktime).mapError (·.describe))
    let some (task, signed) := made | return 1
    let name := s!"level {level.bits} of the lock with {if tagged then "tags" else "pins"}"
    let began ← IO.monoNanosNow
    let outcome ← Search.searchWith task shared most (← IO.CancelToken.new)
    let seconds := ((← IO.monoNanosNow) - began).toFloat / 1e9
    match outcome with
    | .found job locktime =>
      let tries := job.toNat * locktimesPerJob + (locktime - firstLocktime).toNat + 1
      IO.println s!"  {name} on {most} threads: the spend is try {grouped tries} (2^{decimal (Float.log2 tries.toFloat) 2}), found in {lasting seconds} ({decimal seconds 1} s), {grouped (← shared.get).progress.tried} tries made"
      match signed job locktime with
      | .ok tx => IO.println s!"    signed and checked: {TransactionBuilder.vsize tx} vB, job {job}, locktime {locktime}"
      | .error failure => IO.println s!"    NOT signed: {failure}"; return 1
    | other => IO.println s!"  {name}: {reprStr other}"; return 1
  return 0
