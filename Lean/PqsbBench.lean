import Winnow

/-! # pqsb-bench: how many tries a second the PQSB signer's search makes here

Not a test: a measurement, for the question a lock's level comes down to. Spending a lock takes a number of
tries that depends on its level alone, and each try is five SHA-256 compressions and a look in a table
(`Winnow/Pqsb/Search.lean`), so the time a level takes on a machine is that number over the tries the
machine makes in a second.

    pqsb-bench [--seconds N] [--threads A,B,…] [--level 64|72|80|88 [--coin TEXT]]

prints the compressions a second of the search's SHA-256 beside those of `Secp/Sha256.lean`, the tries a second
at each number of threads (by default one, and one for every core), and what each level would take at the
best of those rates. With `--level` it then spends a lock of that level, made from a fixed seed, on the most
threads named: the whole search as the wallet runs it, the spend signed and checked, with the tries it took
and the time (`--coin` names another coin, and so another search). The tries of a level are the paper's figure for the lock with pins (9 positions, 79
commitments, 4 pins); a search is a run of independent tries, so the time is an average: half the searches end
within seven tenths of it, and one in twenty takes three times as long. -/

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
  let mut best := 0.0
  for n in threads do
    if n == 0 then continue
    let rate ← Search.calibrate n (seconds * 1000)
    IO.println s!"  {n} thread{if n == 1 then "" else "s"}: {grouped rate.toUInt64.toNat} tries a second ({grouped (rate / n.toFloat).toUInt64.toNat} a thread)"
    if rate > best then best := rate
  if best > 0 then
    IO.println "  at the best of these, on average:"
    for (level, log2) in levels do
      IO.println s!"    level {level}: 2^{decimal log2 2} tries, {lasting (Float.pow 2 log2 / best)}"
  if let some level := ((valueOf args "--level").bind String.toNat?).bind Level.ofBits? then
    let coin := (valueOf args "--coin").getD "pqsb-bench"
    let some secrets := generate (sha256 "pqsb-bench lock".toUTF8) level | return 1
    let some lock := secrets.lock | return 1
    let template : Template := {
      outpoint := { txid := sha256 coin.toUTF8, vout := 0 }
      amount := 100000
      output := { value := 97000, scriptPubKey := ByteArray.mk #[0x51, 0x20] ++ sha256 (coin ++ " output").toUTF8 } }
    let most := threads.foldl max 1
    let shared ← IO.mkRef ({ next := 0 } : Search.Shared)
    let began ← IO.monoNanosNow
    let outcome ← Search.searchWith (Search.Task.make secrets lock template) shared most (← IO.CancelToken.new)
    let seconds := ((← IO.monoNanosNow) - began).toFloat / 1e9
    match outcome with
    | .found job locktime =>
      let tries := job.toNat * locktimesPerJob + (locktime - firstLocktime).toNat + 1
      IO.println s!"  level {level.bits} on {most} threads: the spend is try {grouped tries} (2^{decimal (Float.log2 tries.toFloat) 2}), found in {lasting seconds} ({decimal seconds 1} s), {grouped (← shared.get).progress.tried} tries made"
      match sign secrets template job locktime with
      | .ok signed => IO.println s!"    signed and checked: {TransactionBuilder.vsize signed} vB, job {job}, locktime {locktime}"
      | .error failure => IO.println s!"    NOT signed: {failure.describe}"; return 1
    | other => IO.println s!"  level {level.bits}: {reprStr other}"; return 1
  return 0
