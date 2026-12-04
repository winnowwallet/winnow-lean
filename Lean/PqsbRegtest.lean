import Winnow
import Lean.Data.Json
import TestKit.Check
import TestKit.Regtest

/-! # PQSB locks against Bitcoin Core, on regtest

pqsb-test holds the lock's script and interpreter to two spends mined on mainnet, at levels 80 and 88. Those
are someone else's spends. Here the wallet's own are put to Bitcoin Core: a lock made from a seed, at level 64
and at level 72, paid by Core's wallet, searched for on this machine's threads, signed and checked by this
wallet's interpreter, and then judged by the node:

* the lock's address is one Core reads the same script from, as a version 0 script hash;
* `testmempoolaccept`, under Core's default relay policy, takes the spend, and gives it the size and fee this
  wallet worked out before the search;
* the same witness on a transaction that pays one satoshi less is refused by Core's script check;
* sent and mined, the spend confirms and the lock's coin is gone from Core's coin set.

So a script and witness of this wallet's making pass Core's consensus and policy both, with T of 58 and of 57
bytes at the first position (mainnet has 56 and 55).

Needs bitcoind and bitcoin-cli (`TestKit.Regtest.findTool`). Run from `Lean/`; `scripts/ci-regtest pqsb` runs
it against the pinned release. Regtest only: it makes its own chain and its coins are worth nothing. -/

open Winnow Winnow.Pqsb Lean TestKit
open TestKit.Regtest (Node startNode btc)
open Tx (BitcoinNetwork)

initialize nodeRef : IO.Ref (Option Node) ← IO.mkRef none

def node : IO Node := do
  let some n ← nodeRef.get | throw (IO.userError "no node")
  return n

def bank := "bank"

def cli (args : Array String) (wallet : Bool := false) : IO String := do
  let n ← node
  if wallet then n.wallet args bank else n.cli args

def cliJson (args : Array String) (wallet : Bool := false) : IO Json := do
  match Json.parse (← cli args wallet) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"json {args}: {e}")

def jstr (j : Json) (k : String) : IO String := match j.getObjValAs? String k with
  | .ok s => pure s | .error e => throw (IO.userError s!"{k}: {e}")

def hexOf (s : String) : IO ByteArray := match Wire.dataOfHex? s with
  | some b => pure b | none => throw (IO.userError s!"hex {s}")

def mine (blocks : Nat) : IO Unit := do
  discard <| cli #["generatetoaddress", toString blocks, ← cli #["getnewaddress", "", "bech32m"] true]

/-- Core's verdict on a transaction for its mempool: whether it is allowed, and the row it answered with. -/
def mempoolVerdict (tx : Transaction) : IO (Bool × Json) := do
  let verdict ← cliJson #["testmempoolaccept", (Json.arr #[.str (hex (tx.serialized true))]).compress]
  match verdict with
  | .arr #[row] => return ((row.getObjValAs? Bool "allowed").toOption == some true, row)
  | _ => return (false, verdict)

/-- A lock of `level` made from a seed, paid by Core, spent to Core. -/
def lockAndSpend (level : Level) (threads : Nat) : TM Unit := do
  let name := s!"level {level.bits}"
  -- A regtest seed, written here on purpose: it has never locked anything of worth and must never do so.
  let seed := sha256 s!"winnow pqsb-regtest lock {level.bits}".toUTF8
  let some secrets := generate seed level | throw s!"{name}: no secrets"
  check s!"{name}: the secrets are fit to lock a coin" (checkSetup secrets)
  let some lock := secrets.lock | throw s!"{name}: no lock"
  let some address := AddressDecoder.address lock.scriptPubKey .regtest | throw s!"{name}: no address"
  let info ← cliJson #["validateaddress", address]
  check s!"{name}: Core reads the lock's script from its address, a version 0 script hash"
    ((info.getObjValAs? Bool "isvalid").toOption == some true && (info.getObjValAs? Bool "iswitness").toOption == some true &&
      (info.getObjValAs? Nat "witness_version").toOption == some 0 &&
      (info.getObjValAs? String "scriptPubKey").toOption == some (hex lock.scriptPubKey) &&
      (info.getObjValAs? String "witness_program").toOption == some (hex lock.program)) info.compress
  let decoded ← cliJson #["decodescript", hex lock.script]
  check s!"{name}: Core gives the script the same script hash address"
    ((decoded.getObjVal? "segwit").toOption.bind (·.getObjValAs? String "address" |>.toOption) == some address)
  -- The deposit: 200,000 sats from Core's wallet.
  let funded ← cli #["sendtoaddress", address, btc 200_000] true
  let raw ← jstr (← cliJson #["gettransaction", funded] true) "hex"
  let funding ← needE s!"{name}: the funding transaction" (·.name) (Transaction.decode (← hexOf raw))
  let some vout := funding.outputs.findIdx? (·.scriptPubKey == lock.scriptPubKey) | throw s!"{name}: Core did not pay the lock"
  let some coin := funding.outputs[vout]? | throw s!"{name}: no output"
  check s!"{name}: Core paid the lock 200,000 sats" (coin.value == 200_000 && hex (Winnow.ByteArray.reverse funding.txid) == funded)
  mine 1
  -- The spend: everything to an address of Core's, at 2 sats a virtual byte of the most it can take.
  let destination ← cli #["getnewaddress", "", "bech32m"] true
  let outputScript ← needE s!"{name}: Core's address" (·.name) (AddressDecoder.scriptPubKey destination .regtest)
  let fee := 2 * maxVsize level outputScript.size
  let template : Template := {
    outpoint := { txid := funding.txid, vout := vout.toUInt32 }
    amount := coin.value
    output := { value := coin.value - fee.toInt64, scriptPubKey := outputScript } }
  let started ← IO.monoMsNow
  let outcome ← Search.search secrets lock template threads (← IO.CancelToken.new)
  let .found job locktime := outcome | throw s!"{name}: the search ended with {reprStr outcome}"
  say s!"    {name}: try {job.toNat * locktimesPerJob + (locktime - firstLocktime).toNat + 1} on {threads} threads, {(← IO.monoMsNow) - started} ms"
  let signed ← match sign secrets template job locktime with
    | .ok signed => pure signed
    | .error failure => throw s!"{name}: {failure.describe}"
  check s!"{name}: the spend passes this wallet's own check" true
  let (allowed, row) ← mempoolVerdict signed
  check s!"{name}: Core's mempool accepts the spend under its default policy" allowed row.compress
  let size := TransactionBuilder.vsize signed
  check s!"{name}: Core gives it the size this wallet does, within three bytes of the most allowed for"
    ((row.getObjValAs? Nat "vsize").toOption == some size && size ≤ maxVsize level outputScript.size &&
      size + 3 ≥ maxVsize level outputScript.size) s!"{size}"
  let feeSeen := ((row.getObjVal? "fees").toOption.bind (·.getObjVal? "base" |>.toOption)).map (·.compress)
  check s!"{name}: and the fee, {fee} sats" (feeSeen == some (btc fee)) s!"{feeSeen}"
  -- The same witness on a transaction paying one satoshi less: every digest is another.
  let cheaper := { signed with outputs := signed.outputs.map fun o => { o with value := o.value - 1 } }
  let (taken, why) ← mempoolVerdict cheaper
  let reason := (why.getObjValAs? String "reject-reason").toOption.getD ""
  check s!"{name}: Core refuses the witness on a transaction that pays one satoshi less, at its script check"
    (!taken && (reason.splitOn "script-verify-flag-failed").length > 1) why.compress
  check s!"{name}: and so does this wallet" (checkSpend lock cheaper coin.value).toOption.isNone
  -- Sent and mined.
  let sent ← cli #["sendrawtransaction", hex (signed.serialized true)]
  check s!"{name}: its identifier is the one Core gives it" (sent == hex (Winnow.ByteArray.reverse signed.txid))
  mine 1
  let confirmed ← cliJson #["gettransaction", sent] true
  check s!"{name}: Core's chain confirms it" ((confirmed.getObjValAs? Nat "confirmations").toOption.getD 0 ≥ 1)
  let left ← cli #["gettxout", funded, toString vout]
  check s!"{name}: the lock's coin is spent" (left.trimAscii.toString.isEmpty) left

def main : IO UInt32 := runMain "pqsb-regtest" (progress := true) do
  let dir := s!"/tmp/winnow-pqsb-core-{← IO.monoNanosNow}"
  let n ← startNode dir (filters := false)
  nodeRef.set (some n)
  try
    discard <| cli #["-named", "createwallet", s!"wallet_name={bank}"]
    mine 101
    let threads := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
    runTest "a lock of level 64 with Bitcoin Core" (lockAndSpend .l64 threads)
    runTest "a lock of level 72 with Bitcoin Core" (lockAndSpend .l72 threads)
  finally
    n.stop
    discard <| (IO.FS.removeDirAll dir).toBaseIO
