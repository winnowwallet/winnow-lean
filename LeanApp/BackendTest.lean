import WinnowApp.Real
import WinnowApp.Send
import TestKit.Check
import TestKit.FakeNode
import TestKit.Fixtures
import TestKit.Regtest
import Std.Data.TreeMap.Raw.Basic
open Lean Winnow Winnow.IO Winnow.Net WinnowApp TestKit TestKit.Regtest

/-! `backend-test`: `Backend.realWithMultisig` end to end against a disposable regtest bitcoind, through the
Backend fields only (plus the diagnostics handle for "no loop survives a stop").

The node is TestKit.Regtest's, as io-test's (temp datadir, random free ports, compact-filter
serving) and killed by PID at the end, also on failure. The backend runs with an in-memory key store
and `curlFetch`, the app's settings on the regtest network with the node as the manual peer.

create → start networking → sync to tip → receive address → fund + mine → syncNow → balance and
history → fee rate + preview → send → the node's mempool → mine → confirmed, balance arithmetic →
a second send, fee bump (RBF accepted by the node) → mine → a 2-of-2 multisig account with a test key
(funded, credited by the sync, a spend created, signed by the phone and by the other key in Lean,
combined, finalized, broadcast, confirmed) → a reorg under a send and the account's coin, the send and the coin
back after it → export (carrying the account) → import into a fresh
directory (same balance, the account restored) → stop networking (no loop, no peer, no file change while blocks arrive) → an
interrupted rollback replayed from its marker on the next start → reopen from
disk → delete. Then `peopleFlow`, on two phones of its own: a person saved from a contact card and paid twice,
the review's four warnings, a fake explorer, a fake peer ahead of the wallet. Then `refusalsFlow`, on a phone of its
own: what the wallet refuses (addresses, amounts, fee bumps, the Keychain), each in the words the app shows. One
`ok`/`FAIL` line per check; the exit code is the verdict.

After `flow`, `segwitFlow` on a phone of its own: a SegWit v0 account with a fixed key among its signers,
`wsh(sortedmulti(2, FIXED, the phone, another key))`, joined from the pasted descriptor, with Bitcoin Core
building each payment and signing with the fixed key, and the phone checking, signing and broadcasting. -/

/-- Every `Deps.journal` line of the run: which backend (A, B, C), the event, its fields. -/
initialize journalEvents : IO.Ref (Array (String × String × List (String × String))) ← IO.mkRef #[]

/-! ## The node -/

def TestKit.Regtest.Node.winnowPeers (n : Node) : IO Nat := do
  match ← n.json #["getpeerinfo"] with
  | .arr xs => return (xs.filter fun p => (p.getObjValAs? String "subver").toOption == some "/winnow:0.1/").size
  | _ => return 0

/-! ## The flow -/

def regtestSettings (n : Node) : Settings :=
  { network := .regtest, regtest := { manualPeers := [s!"127.0.0.1:{n.p2p}"] } }

def deps (keys : IO.Ref Keys.InMemorySecrets) (tag : String := "A") : Real.Deps :=
  { keyStore := inMemoryKeyStore keys, fetch := curlFetch "/usr/bin/curl", peerCount := 1,
    journal := fun name fields => journalEvents.modify (·.push (tag, name, fields)) }

/-! ## The journal (test mode's `story-events.jsonl`, captured) -/

def sortedKeys (fields : List (String × String)) : List String := ((fields.map (·.1)).toArray.qsort (· < ·)).toList

def journaled (name : String) : IO (Array (String × List (String × String))) := do
  return (← journalEvents.get).filterMap fun (tag, n, f) => if n == name then some (tag, f) else none

def field (f : List (String × String)) (k : String) : String := (f.lookup k).getD "<missing>"

/-- At least one `name` event, every one of them with exactly `keys`, and one satisfying `ok`. -/
def checkJournal (name : String) (keys : List String) (ok : List (String × String) → Bool := fun _ => true)
    (what : String := "") : IO Unit := do
  let es ← journaled name
  let want := (keys.toArray.qsort (· < ·)).toList
  let shaped := es.all fun (_, f) => sortedKeys f == want
  check s!"journal: {name} {keys}{if what.isEmpty then "" else " — " ++ what}" (!es.isEmpty && shaped && es.any (ok ·.2))
    s!"{es.size} event(s){match es.find? (fun (_, f) => sortedKeys f != want) with
      | some (_, f) => s!", one with {sortedKeys f}" | none => ""}"

/-- A journaled `raw` decodes to the transaction the journal names. -/
def rawIsTxid (raw txid : String) : Bool :=
  match Winnow.ofHex? raw with
  | some bytes => match Transaction.decode bytes with
    | .ok tx => Winnow.displayHex tx.txid == txid
    | .error _ => false
  | none => false

def attempt {α} (x : IO α) : IO (Except String α) := do
  try return .ok (← x) catch e => return .error (toString e)

/-- syncNow until `cond` holds of the snapshot (the loop may hold the pass; syncNow then returns at once). -/
def syncUntil (b : Backend) (ms : Nat) (cond : Status → SyncPhase → Bool) : IO (Status × SyncPhase) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    b.syncNow
    let (s, p) ← b.snapshot
    if cond s p || (← IO.monoMsNow) ≥ deadline then return (s, p)
    IO.sleep 150
  b.snapshot

def history? (s : Status) (txid : String) : Option HistoryItem := s.history.find? (·.txid == txid)

def showPhase : SyncPhase → String
  | .idle => "idle" | .connecting c t => s!"connecting {c}/{t}" | .headers s e => s!"headers {s}/{e}"
  | .filters s t => s!"filters {s}/{t}" | .synced => "synced" | .peerDiscoveryFailed => "peerDiscoveryFailed"


/-! ## A multisig account end to end -/

structure MultisigResult where
  id : String
  balance : Int
  txid : String
  firstAddress : String

/-- `[fp/86'/1'/0']tpub…/<0;1>/*` of a master from 16 repeated bytes (TestKeys), and the master. -/
def testSigner (entropyByte : UInt8) : IO (Keys.HDKey × String) := do
  let m ← master entropyByte
  return (m, ← keyExpression m)

def multisigAccount? (b : Backend) (id : String) : IO (Option MultisigInfo) := do
  return (← b.multisigOverview).accounts.find? (·.id == id)

/-- Create a 2-of-2 with a test key, receive to it, see the coin credited by the sync loop, create the
spend, sign with the phone and with the other key in Lean, combine, finalize and broadcast, confirm. -/
def multisigFlow (n : Node) (a : Backend) (msA : Real.MultisigApp) (mineAddr : String) : IO MultisigResult := do
  let (otherMaster, otherKey) ← testSigner 0xB2
  let phoneKey := (← a.multisigOverview).keyExpression.getD ""
  let members := [([phoneKey], none), ([otherKey], none)]
  let (id, descriptor, _) ← a.createMultisigAccount "Shared" 2 members none
  let account ← match MultisigAccount.parse descriptor .regtest with
    | .ok acc => pure acc
    | .error e => throw (IO.userError s!"account: {e.name}")
  let some info ← multisigAccount? a id | throw (IO.userError "the account is not listed")
  check "multisig: 2 of 2, listed with no coins" (info.policy == some "2 of 2" && info.balance == 0 && info.coins.isEmpty)
  let some address := info.receiveAddress | throw (IO.userError "no receive address")
  check "multisig: the receive address is the descriptor's first" ((account.address 0).toOption == some address && address.startsWith "bcrt1p")
  let again ← a.createMultisigAccount "Shared" 2 members none
  check "multisig: building the same account again returns it" (again.1 == id && (← a.multisigOverview).accounts.length == 1)
  let check1 ← attempt (a.checkMultisigDescriptor descriptor)
  check "multisig: the descriptor checks as 2 of 2 for this phone" (match check1 with
    | .ok c => c.policy == "2 of 2" && c.firstAddress == some address | .error _ => false)
  -- 1. Receive.
  let fundTxid ← n.wallet #["sendtoaddress", address, "0.5"]
  discard <| waitUntil 20_000 (do return (← n.mempool).contains fundTxid)
  n.mine 1 mineAddr
  let fundHeight ← n.height
  n.waitFilterIndex
  let credited ← waitUntil 90_000 (do
    a.syncNow
    return ((← multisigAccount? a id).map (·.balance)) == some 50_000_000)
  let some funded ← multisigAccount? a id | throw (IO.userError "account gone")
  check "multisig: the sync credits the account's coin" (credited && funded.coins.length == 1)
    s!"{funded.balance}, {funded.coins.map (·.line)}"
  check "multisig: the coin row" (funded.coins.any fun c => c.amount == 50_000_000 &&
    (c.line.splitOn s!"receive 0 · block {fundHeight}").length > 1)
  check "multisig: the receive frontier moved past the paid address" (funded.nextReceiveIndex == 1)
  let (sw, _) ← a.snapshot
  check "multisig: the account's coin is not the wallet's" (sw.history.all (·.txid != fundTxid))
  -- 2. Send, From: the account (upstream #259): the review is the PSBT this phone built.
  let dest ← n.wallet #["getnewaddress"]
  let inputs : SendInputs := { destination := dest, amount := "20000000", network := .regtest, accountID := some id }
  let preview ← a.previewSend inputs
  check "send tab: the review names the account" ((preview.account.map fun x => (x.name, x.threshold, x.signerCount)) ==
    some ("Shared", 2, 2) && preview.amount == 20_000_000 && preview.inputCount == 1 &&
    preview.change == some (50_000_000 - 20_000_000 - preview.fee))
  let silent ← attempt (a.previewSend { inputs with destination := "tsp1qqnonsense" })
  check "send tab: no silent payment code from an account" (match silent with
    | .error e => e == Real.silentPaymentUnsupportedText | .ok _ => false)
  -- 3. Sign and continue: this phone's signature, the draft filed (BIP174 v0) and listed on top.
  discard <| a.signAndDraft inputs preview
  let some drafted ← multisigAccount? a id | throw (IO.userError "account gone")
  let some d := drafted.draft | throw (IO.userError "no draft")
  let some screen := d.screen | throw (IO.userError s!"review: {d.reviewError}")
  check "send tab: the draft reviews: pays the node, change back to the account"
    (screen.outputs.length == 2 && screen.outputs.any (fun o => !o.owned && o.address == dest && o.amount == 20_000_000) &&
     screen.outputs.any (·.owned) && screen.inputTotal == 50_000_000 && screen.fee == preview.fee)
  check "send tab: this phone's signature verifies" (screen.signatures == [(false, 1, 2)] && screen.progress.signedHere)
  check "send tab: the shared text is BIP174 v0" (match PSBT.ofBase64 d.psbt with
    | .ok p => p.base64V0.toOption == some d.psbt | .error _ => false)
  let (sd, _) ← a.snapshot
  check "send tab: the draft row on top, 1 of 2" ((sd.payments.head?.map (·.source)) == some (.draft "Shared" "1 of 2"))
  let finalizeEarly ← attempt (a.broadcastDraft id)
  check "multisig: one signature cannot be finalized" (finalizeEarly matches .error _)
  -- the other signer signs its copy in Lean; this phone combines it into the draft
  let record ← Real.record msA id
  let unsigned ← match PSBT.ofBase64 d.psbt with
    | .ok p => pure p
    | .error _ => throw (IO.userError "psbt")
  let tip ← n.height
  let theirs ← match account.sign unsigned otherMaster record.utxos (Real.ownedCoordinates record) tip.toUInt32
      (← IO.getRandomBytes 32) with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"other signer: {e.name}")
  let some theirText := theirs.base64V0.toOption | throw (IO.userError "v0")
  a.adoptDraft id theirText
  let some combined ← multisigAccount? a id | throw (IO.userError "account gone")
  check "multisig: combined, enough signatures verify" (((combined.draft.bind (·.screen)).map (·.progress.complete)) == some true &&
    ((combined.draft.bind (·.screen)).map (·.signatures)) == some [(false, 2, 2)])
  -- 4. Finalize and broadcast.
  let txid ← a.broadcastDraft id
  let inMempool ← waitUntil 20_000 (do return (← n.mempool).contains txid)
  check "multisig: the node's mempool holds the spend" inMempool txid
  let some pending ← multisigAccount? a id | throw (IO.userError "account gone")
  let change := 50_000_000 - 20_000_000 - (screen.fee : Int)
  check "multisig: the change waits as a pending coin" (pending.balance == change &&
    pending.coins.any fun c => (c.line.splitOn "change 0 · pending").length > 1) s!"{pending.balance} vs {change}"
  check "multisig: the draft retired, the spend in flight" (pending.draft.isNone && pending.inFlight == [txid])
  let (sp, _) ← a.snapshot
  check "send tab: the pending spend is one row named with the account" ((sp.payments.filter (·.item.txid == txid)).map
    (fun r => (r.source, r.item.height, r.item.fee)) == [(.account "Shared", 0, some (screen.fee : Int))])
  let again2 ← attempt (a.broadcastDraft id)
  check "multisig: a spent coin cannot be spent again" (again2 matches .error _)
  -- 5. Confirm.
  n.mine 1 mineAddr
  let spendHeight ← n.height
  n.waitFilterIndex
  let confirmed ← waitUntil 90_000 (do
    a.syncNow
    let r ← Real.record msA id
    return r.allUtxos.any fun u => u.spent.any (·.height == some spendHeight.toUInt32))
  let final ← Real.record msA id
  check "multisig: the spent coin is tombstoned at the confirming block" confirmed
  check "multisig: the change confirmed in the same block" (final.utxos.size == 1 &&
    final.utxos.all (·.height == spendHeight.toUInt32) && final.balance.toInt == change)
  let blockHash ← n.cli #["getblockhash", toString spendHeight]
  let blk ← n.json #["getblock", blockHash]
  check "multisig: the node's block holds the spend" ((blk.getObjValAs? (List String) "tx").toOption.any (·.contains txid))
  let (sc, _) ← a.snapshot
  check "send tab: confirmed in place, one row" ((sc.payments.filter (·.item.txid == txid)).map (fun r => (r.source, r.item.height)) ==
    [(.account "Shared", spendHeight)])
  -- 6. The wallet pays the account: one row, a transfer.
  let some to := (account.address 1).toOption | throw (IO.userError "address 1")
  let tIn : SendInputs := { destination := to, amount := "1000000", network := .regtest }
  let tp ← a.previewSend tIn
  let moved := (← a.sendPayment tIn tp).txid
  discard <| waitUntil 20_000 (do return (← n.mempool).contains moved)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let landed ← waitUntil 90_000 (do
    a.syncNow
    return ((← multisigAccount? a id).map (·.balance)) == some (change + 1_000_000))
  check "transfer: the account received it" landed
  let (st, _) ← a.snapshot
  let rows := st.payments.filter (·.item.txid == moved)
  check "transfer: one row, wallet to account" (rows.map (·.source) == [.transfer "Wallet" "Shared" 1_000_000])
    s!"{repr (rows.map (·.source))}"
  check "transfer: the row carries the wallet's spend" (rows.all fun r => r.accountID.isNone && r.item.spent > 0)
  check "the headline sums the wallet and the account" (st.accountsBalance ≥ change + 1_000_000)
  return { id, balance := change + 1_000_000, txid, firstAddress := address }

/-- Pair a simulated Ledger (Settings → Security → Hardware wallets and keys), build the 2-of-2 of this phone and it and a 2-of-3 with
another key, the Ledger and a recovery path (the paired Ledger registers each),
verify an address of each on the Ledger, fund both, and spend from each with the phone's and the
Ledger's signatures. The two accounts' ids. -/
def ledgerFlow (n : Node) (a : Backend) (msA : Real.MultisigApp) (device : IO.Ref Ledger.Simulator) (mineAddr : String) :
    IO (Array String) := do
  let (_, otherKey) ← testSigner 0xB2
  let ledgerID ← a.pairLedger "Nano X"
  let o ← a.multisigOverview
  let ledgerKeys := ((o.signers.find? (·.id == ledgerID)).map (·.keys)).getD []
  check "ledger: paired, nothing registered" ((← device.get).registeredNames.isEmpty && ledgerKeys.length == 1)
  let phoneKey := o.keyExpression.getD ""
  let (pair, _, _) ← a.createMultisigAccount "Phone and Ledger" 2 [([phoneKey], none), (ledgerKeys, none)] none
  let (family, _, _) ← a.createMultisigAccount "Family 2-of-3" 2
    [([phoneKey], none), ([otherKey], none), (ledgerKeys, none)] (some (.fewerSigners 1 4320))
  check "ledger: the Ledger approved both accounts by name"
    ((← device.get).registeredNames == #["Phone and Ledger", "Family 2-of-3"])
  let ids := #[pair, family]
  let mut funding : Array (String × MultisigAccount) := #[]
  for id in ids do
    let r ← Real.record msA id
    let account ← match MultisigAccount.parse r.descriptor .regtest with
      | .ok acc => pure acc
      | .error e => throw (IO.userError s!"account: {e.name}")
    check s!"ledger: {r.name} has its registration" (r.ledger.isSome)
    check s!"ledger: {r.name} is {account.threshold} of {account.signers.size}"
      ((account.threshold, account.signers.size) == (if id == pair then (2, 2) else (2, 3)))
    let shown ← a.verifyLedgerAddress id 0
    check s!"ledger: the Ledger shows {r.name}'s first address" ((account.address 0).toOption == some shown) shown
    funding := funding.push (id, account)
  check "ledger: both addresses were on the Ledger's screen" ((← device.get).displayedAddresses.size == 2)
  -- Receive.
  let mut fundTxids : Array String := #[]
  for (_, account) in funding do
    let some address := (account.address 0).toOption | throw (IO.userError "address")
    fundTxids := fundTxids.push (← n.wallet #["sendtoaddress", address, "0.3"])
  discard <| waitUntil 20_000 (do
    let mp ← n.mempool
    return fundTxids.all mp.contains)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let credited ← waitUntil 90_000 (do
    a.syncNow
    let o ← a.multisigOverview
    return ids.all fun id => (o.accounts.find? (·.id == id)).any (·.balance == 30_000_000))
  check "ledger: the sync credits both accounts" credited
  -- Spend from each: the Ledger signs, then the phone, then broadcast.
  let mut spends : Array (String × String) := #[]
  for id in ids do
    let dest ← n.wallet #["getnewaddress"]
    -- the account page's spend, filed as the draft; the Ledger signs it, then the phone (the collection step)
    a.createDraft id dest 10_000_000 2.0 false
    let screenOf : IO MultisigScreen := do
      let some info ← multisigAccount? a id | throw (IO.userError "account gone")
      let some d := info.draft | throw (IO.userError "no draft")
      let some sc := d.screen | throw (IO.userError s!"review: {d.reviewError}")
      return sc
    let s0 ← screenOf
    check s!"ledger {id}: the phone and the Ledger both still sign" (s0.progress.phoneUnsigned && s0.progress.ledgerUnsigned &&
      s0.progress.nextStep.startsWith "Add this phone's signature and the Ledger's")
    a.signDraftWithLedger id
    let s1 ← screenOf
    check s!"ledger {id}: the Ledger's signature verifies" (s1.signatures == [(false, 1, 2)] && !s1.progress.ledgerUnsigned)
    a.signDraft id
    check s!"ledger {id}: complete" (← screenOf).progress.complete
    let txid ← a.broadcastDraft id
    spends := spends.push (id, txid)
  let inMempool ← waitUntil 20_000 (do
    let mp ← n.mempool
    return spends.all fun (_, t) => mp.contains t)
  check "ledger: the node's mempool holds both spends" inMempool
  n.mine 1 mineAddr
  let spendHeight ← n.height
  n.waitFilterIndex
  let confirmed ← waitUntil 90_000 (do
    a.syncNow
    let mut all := true
    for (id, txid) in spends do
      let r ← Real.record msA id
      unless r.allUtxos.any (fun u => u.spent.any (·.height == some spendHeight.toUInt32)) &&
          r.utxos.any (fun u => Winnow.displayHex u.txid == txid && u.height == spendHeight.toUInt32) do all := false
    return all)
  check "ledger: both spends confirmed, the coins tombstoned and the change confirmed" confirmed
  let blk ← n.json #["getblock", ← n.cli #["getblockhash", toString spendHeight]]
  check "ledger: the node's block holds both spends" ((blk.getObjValAs? (List String) "tx").toOption.any fun txs =>
    spends.all fun (_, t) => txs.contains t)
  return ids

/-- BIP352 receiving for one output (k = 0), written from the BIP's receiver side (upstream's
SilentPaymentTestReceiver): A = Σ the inputs' keys, input_hash over the smallest outpoint,
ecdh = (input_hash · b_scan) · A, P = B_spend + t_0·G. The app computed a · B_scan; the two scripts agree
only when its derivation is right. Prevouts come from the node's wallet `w`, which funded the coins. -/
def receiverScript (n : Node) (tx : Json) (scanSecret spendKey : ByteArray) : IO ByteArray := do
  let some vins := (tx.getObjValAs? (Array Json) "vin").toOption | throw (IO.userError "vin")
  let mut keys : Array Keys.Point := #[]
  let mut outpoints : Array ByteArray := #[]
  for v in vins do
    let txid := (v.getObjValAs? String "txid").toOption.getD ""
    let vout := (v.getObjValAs? Nat "vout").toOption.getD 0
    let funding ← n.json #["decoderawtransaction", (← n.json #["-rpcwallet=w", "gettransaction", txid]).getObjValD "hex" |>.getStr? |>.toOption |>.getD ""]
    let some outs := (funding.getObjValAs? (Array Json) "vout").toOption | throw (IO.userError "prevout")
    let script := ((outs[vout]!.getObjValD "scriptPubKey").getObjValAs? String "hex").toOption.getD ""
    let witness := ((v.getObjValAs? (List String) "txinwitness").toOption.getD []).filterMap ofHex?
    let scriptSig := (((v.getObjValD "scriptSig").getObjValAs? String "hex").toOption.bind ofHex?).getD .empty
    let vo := vout.toUInt32
    outpoints := outpoints.push (ByteArray.mk (ofHex? txid).get!.toList.reverse.toArray ++
      ByteArray.mk #[vo.toUInt8, (vo >>> 8).toUInt8, (vo >>> 16).toUInt8, (vo >>> 24).toUInt8])
    if let some key := Keys.SilentPaymentSending.eligiblePublicKey ((ofHex? script).getD .empty) scriptSig witness then
      keys := keys.push (← IO.ofExcept ((Keys.parsePublicKey key).mapError (·.name)))
  let sumA ← IO.ofExcept ((Keys.combine keys.toList).mapError (·.name))
  let smallest := outpoints.foldl (fun m o => if Keys.SilentPaymentSending.bytesLess o m then o else m) outpoints[0]!
  let inputHash := taggedHash "BIP0352/Inputs" (smallest ++ Keys.serializeCompressed sumA)
  let scalar ← IO.ofExcept ((do return (← (← Keys.secretOf inputHash).multiply (← Keys.secretOf scanSecret)).bytes : Keys.PK ByteArray).mapError (·.name))
  let shared ← IO.ofExcept ((Keys.publicMultiply sumA scalar).mapError (·.name))
  let t0 := taggedHash "BIP0352/SharedSecret" (Keys.serializeCompressed shared ++ ByteArray.mk #[0, 0, 0, 0])
  let spend ← IO.ofExcept ((Keys.parsePublicKey spendKey).mapError (·.name))
  let p ← IO.ofExcept (((do Keys.combine [spend, ← Keys.pointOfSecret (← Keys.secretOf t0)] : Keys.PK Keys.Point)).mapError (·.name))
  return ByteArray.mk #[0x51, 0x20] ++ Keys.xonlyBytes p

/-- The test receiver's keys: fixed, so the UI journey can ask for its code and its expected output. -/
def testScanSecret : ByteArray := Secp.toBE32 0x5ca1ab1e
def testSpendSecret : ByteArray := Secp.toBE32 0x5be17

def testReceiverCode : IO String := IO.ofExcept ((do
  let scan ← (Keys.publicKeyOf testScanSecret).mapError (·.name)
  let spend ← (Keys.publicKeyOf testSpendSecret).mapError (·.name)
  let a ← (SilentPaymentAddress.make scan spend "tsp").mapError (·.name)
  a.encoded.mapError (·.name) : Except String String))

def testReceiverScript (n : Node) (tx : Json) : IO ByteArray := do
  receiverScript n tx testScanSecret (← IO.ofExcept ((Keys.publicKeyOf testSpendSecret).mapError (·.name)))

/-- A reorg under a confirmed send and an account's coin (#38, the app's side of what `io-test` checks on the
broadcaster alone): the sync loop's `onReorg` takes `rollBackStores` through the wallet, the account and the
relay, each seen from where a person sees it; the heavier branch leaves both out, and the next block confirms
them again. The account's balance after. -/
def reorgFlow (n : Node) (a : Backend) (dir accountID accountAddress mineAddr : String) : IO Int := do
  let marker := System.FilePath.mk dir / Real.rollbackMarkerName
  let accountBalance : IO (Option Int) := do return (← multisigAccount? a accountID).map (·.balance)
  let unmoved ← accountBalance
  let inputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "2000000", network := .regtest }
  let txid := (← a.sendPayment inputs (← a.previewSend inputs)).txid
  check "reorg: the send reaches the node" (← waitUntil 20_000 (do return (← n.mempool).contains txid))
  let accountCoin : Int := 1_000_000
  let coinTxid ← n.wallet #["sendtoaddress", accountAddress, btc 1_000_000]
  n.mine 1 mineAddr
  let fallen ← n.height
  n.waitFilterIndex
  let credited := unmoved.map (· + accountCoin)
  let (s1, _) ← syncUntil a 60_000 fun s _ => (history? s txid).any (·.height == fallen)
  let seen ← waitUntil 30_000 (do a.syncNow; return (← accountBalance) == credited)
  check "reorg: before it, the send confirmed and the account credited, in one block"
    ((history? s1 txid).any (·.height == fallen) && seen && (← a.rawTransactionHex txid).isNone)
    s!"{(history? s1 txid).map (·.height)}, account {← accountBalance} vs {credited}"
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString fallen]]
  -- the heavier branch leaves both out, so they wait in the node's mempool
  let elsewhere ← n.wallet #["getnewaddress"]
  for _ in [0:2] do discard <| n.cli #["generateblock", elsewhere, "[]"]
  n.waitFilterIndex
  let tip ← n.height
  let (s2, _) ← syncUntil a 60_000 fun s _ => s.nextScanHeight == tip + 1 && (history? s txid).any (·.height == 0)
  check "reorg: the send is unconfirmed again" ((history? s2 txid).any (·.height == 0))
    s!"{(history? s2 txid).map (·.height)}, next scan {s2.nextScanHeight}, tip {tip}, error {s2.lastSyncError}"
  check "reorg: the relay holds the send again" (← a.rawTransactionHex txid).isSome
  let dropped ← waitUntil 10_000 (do a.syncNow; return (← accountBalance) == unmoved)
  check "reorg: the account's coin fell with its block" dropped s!"{← accountBalance} vs {unmoved}"
  check "reorg: the rollback finished, no marker left" (!(← marker.pathExists))
  let waiting ← n.mempool
  check "reorg: both wait in the node's mempool" (waiting.contains txid && waiting.contains coinTxid) s!"{waiting}"
  n.mine 1 mineAddr
  let height ← n.height
  n.waitFilterIndex
  let (s3, _) ← syncUntil a 60_000 fun s _ => (history? s txid).any (·.height == height)
  let back ← waitUntil 30_000 (do a.syncNow; return (← accountBalance) == credited)
  check "reorg: the next block confirms the send and credits the account again"
    ((history? s3 txid).any (·.height == height) && back && (← a.rawTransactionHex txid).isNone)
    s!"{(history? s3 txid).map (·.height)} vs {height}, account {← accountBalance} vs {credited}"
  return (credited.getD 0)

/-- 2b and 2c of the flow (its own definition: the flow's `do` block is at Lean's recursion limit). -/
def routingAndBackground (a : Backend) (envA : Real.Env) (n : Node) (settings : Settings) (mineAddr : String) : IO Unit := do
  -- 2b. Peer routing (upstream #181, #190): Manual with only a Tor gateway never dials the clearnet node;
  -- Direct only and Automatic (no gateway answers here) reach it again.
  let torGateway : Net.PeerEndpoint := { host := "127.0.0.1", port := 9 }
  let torManual : Winnow.IO.PeerGatewayConfiguration := { networks := [.tor], torProxy := some torGateway }
  a.reconnect { settings with peerGatewaySettings := { mode := "manual", manual := torManual } }
  IO.sleep 2_000
  let (sTor, _) ← a.snapshot
  check "Manual Tor only: the clearnet node is never dialled" (sTor.peerCount == 0 && sTor.activeGateways == torManual)
    s!"peers {sTor.peerCount}"
  check "Manual Tor only: Simple mode says private through Tor"
    (PeerRoutingState.current "manual" sTor.activeGateways sTor.discoveringGateways == .overlay true false)
  a.reconnect { settings with peerGatewaySettings := { mode := "direct" } }
  let (sDirect, _) ← syncUntil a 30_000 fun s _ => s.peerCount > 0
  check "Direct only: the node is reached" (sDirect.peerCount > 0 && sDirect.activeGateways == {})
  a.reconnect settings
  let (sAuto, _) ← syncUntil a 30_000 fun s p => s.peerCount > 0 && p == .synced
  check "Automatic with no gateway answering: clearnet, and the banner says so"
    (sAuto.peerCount > 0 && PeerRoutingState.current "automatic" sAuto.activeGateways sAuto.discoveringGateways == .direct true)
  -- 2c. A background check (upstream #192): with the scene in the background, one bounded scan reaches the
  -- node's new tip through the same routing, then nothing keeps running.
  a.stopNetworking
  n.mine 1 mineAddr
  n.waitFilterIndex
  let tip2 ← n.height
  let complete ← a.runBackgroundSync settings
  let (sBg, _) ← a.snapshot
  check "background check: reaches the new tip" (complete && sBg.nextScanHeight == tip2 + 1)
    s!"complete {complete}, next scan {sBg.nextScanHeight}, tip {tip2}"
  check "background check: networking torn down, the check recorded"
    (sBg.peerCount == 0 && sBg.lastCheckedAgo == some "under a minute" &&
     (← waitUntil 5_000 do return (← envA.diagnostics).liveLoops == 0))
  a.startNetworking settings
  check "background check: refused while the scene is active" (!(← a.runBackgroundSync settings))

/-! ## Paying saved people -/

/-- The warnings on the review of `p`, as the Send screen renders them. -/
def reviewWarnings (p : Preview) : List String :=
  let screen := String.intercalate "\n" ((sendReview ({} : Model) p).map fun h => (LeanNative.Html.toWire h).toJson.compress)
  let has (t : String) := (screen.splitOn t).length > 1
  [("inferred", "This destination was inferred from transaction funding"), ("reused", "This address has been saved for reuse"),
   ("fee", "of the amount: sending"), ("syncing", "Your wallet is still syncing")].filterMap fun (name, text) =>
    if has text then some name else none

/-- The addresses a transaction in the node's best block pays. -/
def paidAddresses (n : Node) (txid : String) : IO (List String) := do
  let tx ← n.json #["getrawtransaction", txid, "true", (← n.cli #["getbestblockhash"]).trimAscii.toString]
  let vout := (tx.getObjValAs? (Array Json) "vout").toOption.getD #[]
  return (vout.toList.filterMap fun o => ((o.getObjValD "scriptPubKey").getObjValAs? String "address").toOption)

def personNamed (b : Backend) (name : String) : IO Person := do
  match (← b.records).people.find? (·.name == name) with
  | some p => return p
  | none => throw (IO.userError s!"no person {name}")

/-- A version 1 card, as other wallets hand one out (upstream's, and Winnow's own before issue #94): the
account key as the pay-to key. The app no longer makes one; it still reads one and pays it. Built here from
the descriptor in the phone's backup. -/
def accountKeyCard (b : Backend) (name : String) : IO String := do
  let bundle ← match Winnow.ImportBundle.decode (← b.exportBundle false) with
    | .ok bundle => pure bundle
    | .error _ => throw (IO.userError "accountKeyCard: the backup does not decode")
  let some text := bundle.descriptor | throw (IO.userError "accountKeyCard: the backup has no descriptor")
  let descriptor ← match Winnow.Descriptor.parse text with
    | .ok d => pure d
    | .error e => throw (IO.userError s!"accountKeyCard: {e.name}")
  match ← (WinnowApp.RecordsReal.ownPersonCardOf descriptor .regtest name).run with
  | .ok card => return card.serialized
  | .error _ => throw (IO.userError "accountKeyCard: no card")

/-- A card per person between two phones (issue #94). Bob makes a card for Alice alone; Alice saves it and
pays it twice. Bob's wallet finds both payments through the node's filters, names them as Alice's without
being told, and spends them. The addresses she paid are none Bob's account key derives, and
Bob's backup carries the card. -/
def cardFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let phone (name : String) : IO Backend := do
    let (b, _) ← Backend.realWithEnv (deps (← IO.mkRef ({} : Keys.InMemorySecrets)) name)
    let home := s!"{dir}/{name}/BTCSwift/regtest"
    IO.FS.createDirAll home
    discard <| b.openWallet .regtest home
    b.startNetworking settings
    discard <| b.createWallet .regtest home
    return b
  let bob ← phone "CardBob"
  let alice ← phone "CardAlice"
  discard <| n.wallet #["sendtoaddress", ← alice.receiveAddress false, "1.0"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (funded, _) ← syncUntil alice 60_000 fun s p => s.balance == 100_000_000 && p == .synced
  check "card: Alice is funded" (funded.balance == 100_000_000) s!"{funded.balance}"
  -- Bob's card for Alice
  check "card: before it is made, Alice has none" !(← bob.hasPersonCard none "Alice")
  let (card, records) ← bob.personCard none "Alice" "Bob"
  let has (text part : String) := (text.splitOn part).length > 1
  check "card: a code under Bob's name, with no tweak and no account key in it"
    (has card "\"payTo\":\"twinnowcard1p" && !has card "tweak" && has card "\"name\":\"Bob\"" && has card "\"version\":3" &&
     !has card "tpub") card
  check "card: Alice is Bob's contact, with a card" ((records.people.any fun p => p.name == "Alice" && p.hasCard) &&
    (← bob.hasPersonCard none "Alice"))
  check "card: asked again, the same card" ((← bob.personCard none "Alice" "Bob").1 == card)
  checkJournal "card.issued" ["card", "personID"] (fun f => field f "card" == "0")
  -- Alice saves it and pays it twice
  let read ← alice.parsePaste card
  check "card: Alice's phone reads Bob and a fresh address each payment" (read.name == some "Bob" && read.payTo == some true)
  -- a card is paid through its person, who counts its payments: Send does not take its code as a destination
  let cardCode := ((PersonCard.decode card).toOption.bind (·.payTo)).getD ""
  let lone ← attempt (alice.previewSend { destination := cardCode, amount := "300000", network := .regtest })
  check "card: Send refuses the card's code typed as a destination, and says to save it as a recipient"
    (cardCode.startsWith "twinnowcard1p" && (match lone with
      | .error e => e == Wallet.cardCodeInSendText | .ok _ => false))
  -- the two keys out of a 0.9.12 card (these are Vectors/card-keys-vectors.json's), without their tweak
  let loneKeys ← attempt (alice.previewSend { destination := "twinnowcard1qq2rgvjvxx2cw6lypf0a7fg2djgcns5jqz5l7a37mvlkjr35vcpfn7qctm6tjq6hp23kshua0sagxxazl8u8g3ss6z4tmk0p6s35ecgnc0utn7hv2", amount := "300000", network := .regtest })
  check "card: Send refuses the two keys of a 0.9.12 card on their own, and says to paste the card"
    (match loneKeys with | .error e => e == Wallet.cardAddressAloneText | .ok _ => false)
  discard <| alice.addPerson "Bob" (some card) none none none
  let bobID := (← personNamed alice "Bob").id
  let payBob : SendInputs := { personID := some bobID, amount := "300000", network := .regtest }
  let first ← alice.previewSend payBob
  check "card: the review names Bob, and has no warning" ((first.recipient.map (·.name)) == some "Bob" && reviewWarnings first == [])
    s!"{reviewWarnings first}"
  let paidOnce := (← alice.sendPayment payBob first).txid
  let second ← alice.previewSend payBob
  check "card: the next payment goes to another address" (second.destination != first.destination &&
    (← personNamed alice "Bob").nextPaymentIndex == 1)
  let paidTwice := (← alice.sendPayment payBob second).txid
  -- neither address is one Bob's account key derives (what a version 1 card carried)
  let sharedScripts : Array ByteArray := match PersonCard.decode (← accountKeyCard bob "Bob") with
    | .ok shared => ((shared.payTo.bind fun t => (PersonPayTo.ofDescriptor t .regtest).toOption).bind
        fun payTo => (payTo.scripts 200 .regtest).toOption).getD #[]
    | .error _ => #[]
  let paidScripts := [first.destination, second.destination].filterMap fun a => (AddressDecoder.scriptPubKey a .regtest).toOption
  check "card: Bob's account key derives neither address Alice paid"
    (sharedScripts.size == 200 && paidScripts.length == 2 && paidScripts.all fun script => !sharedScripts.contains script)
  let mined ← waitUntil 20_000 (do let mp ← n.mempool; return mp.contains paidOnce && mp.contains paidTwice)
  check "card: both payments reach the node" mined
  n.mine 1 mineAddr
  n.waitFilterIndex
  check "card: the chain shows the two addresses"
    ((← paidAddresses n paidOnce).contains first.destination && (← paidAddresses n paidTwice).contains second.destination)
  -- Bob's wallet finds them, and knows whose they are
  let (atBob, _) ← syncUntil bob 60_000 fun s _ => s.balance == 600_000
  check "card: Bob's wallet finds both payments, as two coins" (atBob.balance == 600_000 && atBob.utxoCount == 2)
    s!"{atBob.balance} sat, {atBob.utxoCount} coin(s)"
  let aliceAtBob := (← personNamed bob "Alice").id
  let senders := (← bob.records).senderByTxid
  check "card: both are named as Alice's, without Bob labelling either"
    (senders.lookup paidOnce == some aliceAtBob && senders.lookup paidTwice == some aliceAtBob) s!"{senders}"
  -- and spends them
  let toNode : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "550000", network := .regtest }
  let review ← bob.previewSend toNode
  let spent := (← bob.sendPayment toNode review).txid
  check "card: the node takes Bob's spend of the card's coins" (← waitUntil 20_000 (do return (← n.mempool).contains spent))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (after, _) ← syncUntil bob 60_000 fun s p => (history? s spent).any (·.height > 0) && p == .synced
  check "card: confirmed, Bob holds what the payment and its fee left"
    (after.balance == 600_000 - 550_000 - review.fee && (history? after spent).any (·.height > 0)) s!"{after.balance}"
  -- a payer that reads no card, an exchange say: Bob gives them Alice's ordinary address, and the node, which
  -- knows nothing of cards, pays it
  let plain ← bob.personAddress none "Alice"
  let third ← alice.previewSend payBob
  check "address: Alice's ordinary address is the one her own phone would pay next"
    (plain.startsWith "bcrt1p" && plain == third.destination && plain != first.destination && plain != second.destination) plain
  let fromOutside := (← n.wallet #["sendtoaddress", plain, "0.002"]).trimAscii.toString
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (credited, _) ← syncUntil bob 60_000 fun s _ => s.balance == after.balance + 200_000
  check "address: paid by the node, Bob's wallet finds it" (credited.balance == after.balance + 200_000) s!"{credited.balance}"
  check "address: and names it as Alice's, without Bob labelling it"
    ((← bob.records).senderByTxid.lookup fromOutside == some aliceAtBob) fromOutside
  check "address: once paid, Alice's ordinary address is another" ((← bob.personAddress none "Alice") != plain)
  check "address: a person Bob made no card for has none" ((← attempt (bob.personAddress none "Nobody")).toOption.isNone)
  -- the backup carries the card
  check "card: Bob's backup is version 4, with the card and its spend key" (match ImportBundle.decode (← bob.exportBundle true) with
    | .ok bundle => bundle.version == 4 && bundle.cards.size == 1 && bundle.cards.all (·.spendKey.isSome)
    | .error _ => false)
  check "card: Alice, who issued none, still writes version 2" (match ImportBundle.decode (← alice.exportBundle false) with
    | .ok bundle => bundle.version == 2 && bundle.cards.isEmpty
    | .error _ => false)
  bob.stopNetworking
  alice.stopNetworking

/-- A phone restored from a backup made before its cards (issue #94). Bob backs up with his phrase and then
makes twenty-three cards. Alice is handed two of them, the sixth and the twenty-third, and pays both; the
node pays an ordinary address of Bob's in the same block. A new phone has only the old backup. Its scan
forward watches the twenty cards the wallet could have made, and finds the payment to the sixth; the search
then looks further, and finds the payment to the twenty-third in a block the scan had already passed, which
is applied a second time and counted once. Twenty cards past the last one paid stay recorded, so the next
card it makes has an index nobody was handed. -/
def cardRestoreFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let phone (name : String) : IO (Backend × String) := do
    let (b, _) ← Backend.realWithEnv (deps (← IO.mkRef ({} : Keys.InMemorySecrets)) name)
    let home := s!"{dir}/{name}/BTCSwift/regtest"
    IO.FS.createDirAll home
    discard <| b.openWallet .regtest home
    b.startNetworking settings
    return (b, home)
  let (bob, bobHome) ← phone "RestoreBob"
  discard <| bob.createWallet .regtest bobHome
  let (alice, aliceHome) ← phone "RestoreAlice"
  discard <| alice.createWallet .regtest aliceHome
  discard <| n.wallet #["sendtoaddress", ← alice.receiveAddress false, "1.0"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (funded, _) ← syncUntil alice 60_000 fun s p => s.balance == 100_000_000 && p == .synced
  check "restore: Alice is funded" (funded.balance == 100_000_000) s!"{funded.balance}"
  discard <| syncUntil bob 60_000 fun _ p => p == .synced
  -- the backup, before any card
  let backup ← bob.exportBundle true
  check "restore: the backup has the phrase and no card" (match ImportBundle.decode backup with
    | .ok bundle => bundle.version == 2 && bundle.cards.isEmpty && bundle.mnemonic.isSome
    | .error _ => false)
  -- twenty-three cards made after it
  let mut cards : Array String := #[]
  for k in [0:23] do
    cards := cards.push (← bob.personCard none s!"Person {k}" "Bob").1
  check "restore: twenty-three cards, no two alike" (cards.size == 23 && (Std.HashSet.ofArray cards).size == 23)
  -- Alice pays the sixth and the twenty-third; the node pays an ordinary address in the same block
  let mut paid : Array String := #[]
  for (k, amount) in [(5, "200000"), (22, "300000")] do
    let name := s!"Bob, card {k}"
    discard <| alice.addPerson name (some (cards[k]?.getD "")) none none none
    let pay : SendInputs := { personID := some (← personNamed alice name).id, amount, network := .regtest }
    let review ← alice.previewSend pay
    paid := paid.push (← alice.sendPayment pay review).txid
  let ordinary ← n.wallet #["sendtoaddress", ← bob.receiveAddress false, "0.004"]
  check "restore: the three payments reach the node"
    (← waitUntil 20_000 (do let mp ← n.mempool; return paid.all mp.contains && mp.contains ordinary))
  n.mine 1 mineAddr
  n.mine 3 mineAddr
  n.waitFilterIndex
  let (atBob, _) ← syncUntil bob 60_000 fun s p => s.balance == 900_000 && p == .synced
  check "restore: the phone that made the cards holds all three" (atBob.balance == 900_000 && atBob.utxoCount == 3)
    s!"{atBob.balance} sat, {atBob.utxoCount} coin(s)"
  bob.stopNetworking
  -- the new phone, from the old backup
  let (restored, restoredHome) ← phone "RestoreBobNew"
  discard <| restored.importBundle .regtest restoredHome backup
  checkJournal "cards.restoreBegun" ["cards", "fromHeight"] (fun f => field f "cards" == "20")
    "the twenty cards it could have made are recorded before the scan"
  let (found, _) ← syncUntil restored 90_000 fun s p => s.balance == 900_000 && p == .synced
  check "restore: it finds the payment to a card past the twenty, in a block its scan had passed"
    (found.balance == 900_000 && found.utxoCount == 3) s!"{found.balance} sat, {found.utxoCount} coin(s)"
  check "restore: each payment is in its history once"
    ((paid.push ordinary).all fun txid => (found.history.filter (·.txid == txid)).length == 1)
    s!"{found.history.map (·.txid)}"
  -- card 5 paid: six more; card 22 paid: seventeen more; then a round that records none
  discard <| syncUntil restored 30_000 fun _ _ => false
  checkJournal "cards.restored" ["cards", "fromHeight", "rounds"]
    (fun f => field f "rounds" == "2" && field f "cards" == "43") "two rounds, forty-three cards"
  let ended := (← journaled "cards.restored").size
  discard <| syncUntil restored 2_000 fun _ _ => false
  check "restore: the search ends once" ((← journaled "cards.restored").size == ended) s!"{ended}"
  -- the next card is one nobody was handed
  let (next, _) ← restored.personCard none "Zed" "Bob"
  check "restore: its next card is none of the twenty-three" (!cards.contains next)
  checkJournal "card.issued" ["card", "personID"] (fun f => field f "card" == "43") "the next card is index 43"
  check "restore: its backup now carries the cards, the restored ones in both forms" (match ImportBundle.decode (← restored.exportBundle true) with
    | .ok bundle => bundle.version == 4 && bundle.cards.size == 44 && bundle.cards.all (·.spendKey.isSome) &&
        (bundle.cards.filter (·.plainToo)).size == 43
    | .error _ => false)
  -- and it spends what it found
  let toNode : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "850000", network := .regtest }
  let review ← restored.previewSend toNode
  let spent := (← restored.sendPayment toNode review).txid
  check "restore: the node takes its spend of all three coins"
    (← waitUntil 20_000 (do return (← n.mempool).contains spent))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (after, _) ← syncUntil restored 60_000 fun s p => (history? s spent).any (·.height > 0) && p == .synced
  check "restore: confirmed, it holds what the payment and its fee left"
    (after.balance == 900_000 - 850_000 - review.fee) s!"{after.balance}"
  -- a backup without the phrase restores a wallet that cannot derive a card, and is left as it is
  let (watching, watchingHome) ← phone "RestoreWatching"
  let begun := (← journaled "cards.restoreBegun").size
  discard <| watching.importBundle .regtest watchingHome (← alice.exportBundle false)
  check "restore: a backup without the phrase begins no search"
    ((← journaled "cards.restoreBegun").size == begun && (← journaled "cards.restoreSkipped").isEmpty)
  watching.stopNetworking
  restored.stopNetworking
  alice.stopNetworking

/-- Alice saves Bob from the card his phone made, pays him twice and he finds both payments, at two addresses;
someone inferred from a payment's funding is paid with the warning that it is unverified, from the wallet's own
record and from a fake explorer's answer; a saved address warns of reuse and is reused; a large fee warns; a
peer ahead of the wallet makes a payment warn that the wallet is still syncing. -/
def peopleFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keysBob ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (bob, _) ← Backend.realWithEnv (deps keysBob "Bob")
  let dirBob := s!"{dir}/Bob/BTCSwift/regtest"
  IO.FS.createDirAll dirBob
  discard <| bob.openWallet .regtest dirBob
  bob.startNetworking settings
  discard <| bob.createWallet .regtest dirBob
  let card ← accountKeyCard bob "Bob"
  -- the explorer Alice's phone reaches: answers one transaction's funding, and nothing else goes to it
  let explorerAnswer ← IO.mkRef ""
  let explorerAsked ← IO.mkRef (#[] : Array String)
  let keysAlice ← IO.mkRef ({} : Keys.InMemorySecrets)
  let aliceDeps := deps keysAlice "Alice"
  let fetch : HttpFetch := fun req => do
    if req.url.startsWith "https://explorer.test/" then
      explorerAsked.modify (·.push req.url)
      return .response 200 none (← explorerAnswer.get).toUTF8
    aliceDeps.fetch req
  let (alice, _) ← Backend.realWithEnv { aliceDeps with fetch }
  let dirAlice := s!"{dir}/Alice/BTCSwift/regtest"
  IO.FS.createDirAll dirAlice
  discard <| alice.openWallet .regtest dirAlice
  alice.startNetworking settings
  discard <| alice.createWallet .regtest dirAlice
  -- Frank's wallet holds one coin at a key hash, which spending reveals (a taproot key spend would not)
  discard <| n.cli #["createwallet", "frank"]
  let frankAddress := (← n.cli #["-rpcwallet=frank", "getnewaddress", "", "bech32"]).trimAscii.toString
  discard <| n.wallet #["sendtoaddress", frankAddress, "2.0"]
  n.mine 1 mineAddr
  let fundTxid := (← n.cli #["-rpcwallet=frank", "sendtoaddress", ← alice.receiveAddress false, "1.0"]).trimAscii.toString
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (funded, _) ← syncUntil alice 60_000 fun s p => s.balance == 100_000_000 && p == .synced
  check "people: Alice is funded" (funded.balance == 100_000_000) s!"{funded.balance}"
  -- Bob, from his card: every payment derives a fresh address, so nothing on the review warns
  check "people: Bob's card can be paid at fresh addresses" ((← alice.parsePaste card).payTo == some true)
  discard <| alice.addPerson "Bob" (some card) none none none
  let bobID := (← personNamed alice "Bob").id
  let payBob : SendInputs := { personID := some bobID, amount := "300000", network := .regtest }
  let first ← alice.previewSend payBob
  check "people: the review names Bob, and has no warning" ((first.recipient.map (·.name)) == some "Bob" && reviewWarnings first == [])
    s!"{reviewWarnings first}"
  check "people: a second look shows the same address" ((← alice.previewSend payBob).destination == first.destination)
  let forged ← attempt (alice.sendPayment payBob { first with fee := first.fee + 1 })
  check "people: a refused payment" (forged matches .error _)
  check "people: a refused payment leaves his address unused" ((← alice.previewSend payBob).destination == first.destination)
  let paidOnce := (← alice.sendPayment payBob first).txid
  check "people: paying Bob moves him to his next address" ((← personNamed alice "Bob").nextPaymentIndex == 1)
  let second ← alice.previewSend payBob
  check "people: the next payment goes to a different address" (second.destination != first.destination) second.destination
  let paidTwice := (← alice.sendPayment payBob second).txid
  check "people: and that moves him on again" ((← personNamed alice "Bob").nextPaymentIndex == 2)
  checkJournal "person.paid" ["name", "paymentIndex", "txid"]
    (fun f => field f "name" == "Bob" && field f "paymentIndex" == "1" && field f "txid" == paidTwice) "the second payment"
  let mined ← waitUntil 20_000 (do let mp ← n.mempool; return mp.contains paidOnce && mp.contains paidTwice)
  check "people: both payments reach the node" mined
  n.mine 1 mineAddr
  n.waitFilterIndex
  check "people: the chain shows the first address" ((← paidAddresses n paidOnce).contains first.destination)
  check "people: the chain shows the second address" ((← paidAddresses n paidTwice).contains second.destination)
  let (atBob, _) ← syncUntil bob 60_000 fun s _ => s.balance == 600_000
  check "people: Bob's own wallet finds both payments, as two coins" (atBob.balance == 600_000 && atBob.utxoCount == 2)
    s!"{atBob.balance} sat, {atBob.utxoCount} coin(s)"
  -- Frank funded Alice's wallet: the record of that payment is all that says this address is his
  let (s, _) ← syncUntil alice 60_000 fun s p => (history? s paidTwice).any (·.height > 0) && p == .synced
  let funding := ((history? s fundTxid).map (·.fundingAddresses)).getD []
  check "people: the funding payment shows where it came from" (funding == [frankAddress]) s!"{funding}"
  discard <| alice.addPerson "Frank" (some frankAddress) (some .localFunding) none (some fundTxid)
  check "people: Frank is labelled as that payment's sender"
    ((← alice.records).senderByTxid.any fun (t, id) => t == fundTxid && !id.isEmpty)
  let payFrank : SendInputs := { personID := some (← personNamed alice "Frank").id, amount := "200000", network := .regtest }
  let frank ← alice.previewSend payFrank
  check "people: Frank's address warns that it is inferred, and that it is reused"
    (frank.destination == frankAddress && reviewWarnings frank == ["inferred", "reused"]) s!"{reviewWarnings frank}"
  discard <| alice.sendPayment payFrank frank
  check "people: an address saved for reuse is not moved past" ((← alice.previewSend payFrank).destination == frankAddress)
  -- Erin paid Alice too: saved as that payment's sender, her address from the explorer's answer
  let erinTxid ← n.wallet #["sendtoaddress", ← alice.receiveAddress true, "0.1"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  discard <| syncUntil alice 60_000 fun s _ => (history? s erinTxid).any (·.height > 0)
  let erinAddress ← n.wallet #["getnewaddress"]
  explorerAnswer.set s!"\{\"txid\":\"{erinTxid}\",\"vin\":[\{\"prevout\":\{\"scriptpubkey_address\":\"{erinAddress}\"}}]}"
  let found ← alice.lookupSender erinTxid "https://explorer.test/api"
  check "people: the explorer's answer" (found == [erinAddress]) s!"{found}"
  check "people: asked the explorer for that transaction" ((← explorerAsked.get) == #[s!"https://explorer.test/api/tx/{erinTxid}"])
    s!"{← explorerAsked.get}"
  checkJournal "sender.lookupOnline" ["txid", "explorer"] (fun f => field f "txid" == erinTxid && field f "explorer" == "explorer.test")
  discard <| alice.addPerson "Erin" none none none (some erinTxid)
  let erinID := (← personNamed alice "Erin").id
  discard <| alice.attachDestination erinID erinAddress .explorerFunding (some "explorer.test")
  check "people: Erin's destination is from the explorer" ((← personNamed alice "Erin").provenance == some .explorerFunding)
  let erin ← alice.previewSend { personID := some erinID, amount := "200000", network := .regtest }
  check "people: Erin's address warns that it is inferred, and that it is reused"
    (erin.destination == erinAddress && reviewWarnings erin == ["inferred", "reused"]) s!"{reviewWarnings erin}"
  -- Carol gave Alice an address herself: linkable, not unverified
  let carolAddress ← n.wallet #["getnewaddress"]
  discard <| alice.addPerson "Carol" (some carolAddress) none none none
  let carol ← alice.previewSend { personID := some (← personNamed alice "Carol").id, amount := "200000", network := .regtest }
  check "people: an address someone gave warns only of reuse" (reviewWarnings carol == ["reused"]) s!"{reviewWarnings carol}"
  -- a fee large for the amount, on a payment to a typed address
  let small ← alice.previewSend { destination := carolAddress, amount := "1000", network := .regtest }
  check "people: a fee over half the amount warns" (small.fee * 2 ≥ 1000 && reviewWarnings small == ["fee"])
    s!"fee {small.fee}, {reviewWarnings small}"
  let large ← alice.previewSend { destination := carolAddress, amount := "1000000", network := .regtest }
  check "people: a fee small for the amount does not" (reviewWarnings large == []) s!"{reviewWarnings large}"
  -- a peer advertises blocks the wallet has no headers for, and never sends them; the real node, which the
  -- pool remembers, goes off the network so that this peer holds the one seat
  let ahead ← fakeNode Winnow.Net.NetworkParams.regtest (startHeight := ((← n.height) + 100).toInt32)
  alice.stopNetworking
  discard <| n.cli #["setnetworkactive", "false"]
  alice.startNetworking { settings with regtest := { manualPeers := [s!"{ahead.host}:{ahead.port}"] } }
  let behind ← waitUntil 20_000 (do return (← alice.snapshot).2 matches .headers ..)
  check "people: a peer ahead of the wallet puts it behind on headers" behind (showPhase (← alice.snapshot).2)
  let lagging ← alice.previewSend { destination := carolAddress, amount := "1000000", network := .regtest }
  check "people: a payment while headers are behind warns" (lagging.locktimeLagsTip && reviewWarnings lagging == ["syncing"])
    s!"{reviewWarnings lagging}"
  alice.stopNetworking
  discard <| n.cli #["setnetworkactive", "true"]
  alice.startNetworking settings
  let (_, caughtUp) ← syncUntil alice 60_000 fun _ p => p == .synced
  check "people: caught up, the warning is gone" (caughtUp == .synced) (showPhase caughtUp)
  let synced ← alice.previewSend { destination := carolAddress, amount := "1000000", network := .regtest }
  check "people: no warning once synced" (reviewWarnings synced == []) s!"{reviewWarnings synced}"

/-! ## What the wallet refuses, in the words the app shows (#69) -/

/-- A key store over `inner` that refuses, while `failure` holds an error, the way the device's Keychain does
when it is locked, the unlock is cancelled or not confirmed, or its item is damaged; `upgradeFailure` the
same for the protection upgrade that opening a wallet asks for. -/
def refusingKeyStore (inner : Keys.KeyStore IO) (failure upgradeFailure : IO.Ref (Option Keys.KeyStoreError)) :
    Keys.KeyStore IO :=
  { inner with
    load := fun id => do
      if let some e ← failure.get then throw e
      inner.load id
    upgradeProtection := fun id => do
      if let some e ← upgradeFailure.get then throw e
      inner.upgradeProtection id }

/-- `x` fails, with exactly `text`. -/
def refusedWith {α} (what : String) (x : IO α) (text : String) : IO Unit := do
  match ← attempt x with
  | .ok _ => check what false "accepted"
  | .error e => check what (e == text) e

/-- `num / den` to two places, half to even (the exact value; the app rounds the double's shortest decimal). -/
def twoPlaces (num den : Nat) : String :=
  let q := num * 100 / den
  let r := num * 100 % den
  let cents := if 2 * r > den then q + 1 else if 2 * r < den then q else if q % 2 == 0 then q else q + 1
  s!"{cents / 100}.{if cents % 100 < 10 then "0" else ""}{cents % 100}"

/-- A transaction in the node's mempool: its fee in sats and its vsize. -/
def mempoolFee (n : Node) (txid : String) : IO (Nat × Nat) := do
  let entry ← n.json #["getmempoolentry", txid]
  let some (.num base) := (entry.getObjValD "fees").getObjVal? "base" |>.toOption | throw (IO.userError s!"no fee for {txid}")
  let sats := (base.mantissa * 100_000_000).toNat / 10 ^ base.exponent
  return (sats, (entry.getObjValAs? Nat "vsize").toOption.getD 0)

/-- A phone of its own (Rae), funded with two coins, and what it refuses: no coins yet; an address that is none,
another network's, a future witness version's and a witness-v1 program of the wrong length; a dust payment
and more than it holds. Then three sends the node takes (one without change, one at 2.351 sat/vB, one that
spends that one's change and keeps 400 sats of change) and the fee bumps the wallet refuses: a payment it
received, the one without change, a rate not above the current one, a rate past the maximum, a send whose
change is spent, and a bump its change cannot pay. Then the Keychain locked, cancelled, not confirmed,
failing, its item damaged or of an unknown version, and emptied: a send and the recovery phrase each show
the key store's text, and a protection upgrade that fails on opening is journaled as Swift describes it. -/
def refusalsFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let failure ← IO.mkRef (none : Option Keys.KeyStoreError)
  let upgradeFailure ← IO.mkRef (none : Option Keys.KeyStoreError)
  let raeDeps : Real.Deps := { deps secrets "Rae" with keyStore := refusingKeyStore (inMemoryKeyStore secrets) failure upgradeFailure }
  let (rae, _) ← Backend.realWithEnv raeDeps
  let dirRae := s!"{dir}/Rae/BTCSwift/regtest"
  IO.FS.createDirAll dirRae
  discard <| rae.openWallet .regtest dirRae
  rae.startNetworking settings
  let raeID ← rae.createWallet .regtest dirRae
  let dest := (← n.wallet #["getnewaddress", "", "bech32m"]).trimAscii.toString
  let pay (amount : Nat) (override : String := "") : SendInputs :=
    { destination := dest, amount := toString amount, override, network := .regtest }
  refusedWith "refused: no coins yet" (rae.previewSend (pay 10_000)) "There are no spendable coins."
  let addr ← rae.receiveAddress false
  let fundTxid := (← n.wallet #["sendtoaddress", addr, "0.5"]).trimAscii.toString
  discard <| n.wallet #["sendtoaddress", addr, "0.2"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (funded, _) ← syncUntil rae 60_000 fun s p => s.balance == 70_000_000 && s.utxoCount == 2 && p == .synced
  check "refusals: Rae holds two coins" (funded.balance == 70_000_000 && funded.utxoCount == 2) s!"{funded.balance}"
  -- addresses
  let program (size : Nat) := ByteArray.mk (Array.replicate size 0x01)
  let some v2 := (SegwitAddress.encode "bcrt" 2 (program 32)).toOption | throw (IO.userError "witness v2 address")
  let some v1Short := (SegwitAddress.encode "bcrt" 1 (program 20)).toOption | throw (IO.userError "witness v1 address")
  let to (address : String) : SendInputs := { pay 10_000 with destination := address }
  refusedWith "refused: an address that is none" (rae.previewSend (to "hello"))
    "That address is invalid or unsupported by Winnow."
  refusedWith "refused: a mainnet address on regtest" (rae.previewSend (to "bc1qar0srrr7xfkvy5l643lydnw9re59gtzzwf5mdq"))
    "That address belongs to a different Bitcoin network."
  refusedWith "refused: a future witness version" (rae.previewSend (to v2))
    "That address uses future Bitcoin witness version 2. Winnow cannot safely send to it before the output type is activated."
  refusedWith "refused: a witness-v1 program of 20 bytes" (rae.previewSend (to v1Short))
    "That address uses an unsupported witness-v1 program length (20 bytes)."
  refusedWith "refused: a dust payment" (rae.previewSend (pay 100)) "The 100-sat payment is below the 330-sat relay minimum."
  -- C, without change: the 0.5 coin less its one-input fee with change and 130 sats (under the 330-sat dust)
  let probe ← rae.previewSend (pay 49_000_000)
  let rate := probe.feeRateMilli / 1000
  -- both coins (key-path inputs of 66 witness bytes) to one P2TR output, no change: 169 vbytes
  let bothVSize := (4 * (4 + 1 + 2 * 41 + 1 + 43 + 4) + 2 + 2 * 66 + 3) / 4
  refusedWith "refused: more than the wallet holds" (rae.previewSend (pay 70_000_000))
    s!"Insufficient funds: 70000000 sats are available, but {70_000_000 + bothVSize * rate} sats are required."
  let noChange := pay (50_000_000 - probe.fee - 130)
  let pC ← rae.previewSend noChange
  check "refusals: C has no change" (pC.change.isNone && pC.inputCount == 1) s!"{pC.change}"
  let txC := (← rae.sendPayment noChange pC).txid
  -- A, at 2.351 sat/vB from the 0.2 coin: 363 sats over 154 vbytes, 2.357…, which shows as 2.36
  let payA := pay 10_000_000 "2.351"
  let pA ← rae.previewSend payA
  let txA := (← rae.sendPayment payA pA).txid
  check "refusals: the node holds C and A" (← waitUntil 20_000 (do let mp ← n.mempool; return mp.contains txC && mp.contains txA))
  refusedWith "refused bump: a payment the wallet received" (rae.previewFeeBump fundTxid 10_000)
    "This transaction is no longer pending or was created before fee-bump metadata was available."
  refusedWith "refused bump: a send without change" (rae.previewFeeBump txC 10_000)
    "This transaction has no change output to reduce for a same-input fee bump."
  let (feeA, vsizeA) ← mempoolFee n txA
  refusedWith "refused bump: a rate not above the current one" (rae.previewFeeBump txA 2_000)
    s!"Choose a fee rate above {twoPlaces feeA vsizeA} sat/vB (requested 2.00 sat/vB)."
  refusedWith "refused bump: past the maximum rate" (rae.previewFeeBump txA 20_000_000)
    "Invalid replacement fee rate: 20000.0 sat/vB."
  -- the Keychain refuses: a send and the recovery phrase say why
  let changeA := pA.change.getD 0
  let small := pay 1_000_000
  let keychainRefusals : List (String × Keys.KeyStoreError × String) := [
    ("locked", .keychain Keys.errSecInteractionNotAllowed,
      "The wallet key can only be unlocked while Winnow is on screen and the device is unlocked."),
    ("unlock cancelled", .keychain Keys.errSecUserCanceled, "Unlocking the wallet key was cancelled."),
    ("unlock not confirmed", .keychain Keys.errSecAuthFailed,
      "The device did not confirm it was you, so the wallet key stays locked."),
    ("failing with another status", .keychain (-34018), "The device could not reach the protected wallet key (keychain status -34018)."),
    ("item damaged", .malformedSecret, "The protected wallet key is damaged or has an unsupported format."),
    ("item of an unknown version", .unsupportedSecretVersion "account/9",
      "This wallet key uses an unsupported format version. Keep the key and open it with compatible wallet software.")]
  for (what, e, text) in keychainRefusals do
    failure.set (some e)
    let p ← rae.previewSend small
    refusedWith s!"Keychain {what}: the send" (rae.sendPayment small p) text
    refusedWith s!"Keychain {what}: the recovery phrase" rae.revealMnemonic text
  failure.set none
  let kept ← secrets.get
  secrets.set {}
  let p ← rae.previewSend small
  let missing := s!"The protected key for wallet {raeID} is missing from this device."
  refusedWith "Keychain emptied: the send" (rae.sendPayment small p) missing
  refusedWith "Keychain emptied: the recovery phrase" rae.revealMnemonic missing
  secrets.set kept
  check "Keychain back: the recovery phrase reads" ((← rae.revealMnemonic).length == 12)
  let (unsent, _) ← rae.snapshot
  check "refusals: no send went out while the Keychain refused" (unsent.balance == changeA) s!"{unsent.balance}, {changeA}"
  -- B spends A's change and keeps 400 sats of change
  let probeB ← rae.previewSend (pay (changeA - 5_000))
  let payB := pay (changeA - probeB.fee - 400)
  let pB ← rae.previewSend payB
  check "refusals: B keeps 400 sats of change" (pB.change == some 400 && pB.inputCount == 1) s!"{pB.change}"
  let txB := (← rae.sendPayment payB pB).txid
  check "refusals: the node holds B" (← waitUntil 20_000 (do return (← n.mempool).contains txB))
  refusedWith "refused bump: a send whose change is spent" (rae.previewFeeBump txA 10_000)
    "This transaction's change has already been spent by another pending transaction."
  -- at 20 sat/vB B's change cannot stay, and without it B (one P2TR output less) needs more than it can give
  let (feeB, vsizeB) ← mempoolFee n txB
  refusedWith "refused bump: more than the change can pay" (rae.previewFeeBump txB 20_000)
    s!"The available change can pay at most {feeB + 400} sats in fees; this bump needs {(vsizeB - 43) * 20} sats."
  -- a protection upgrade that fails when the wallet opens is journaled in Swift's words
  let upgrades : List (Keys.KeyStoreError × String) := [
    (.notFound raeID, s!"notFound(walletID: \"{raeID}\")"),
    (.alreadyExists "a\"b", "alreadyExists(walletID: \"a\\\"b\")"),
    (.malformedSecret, "malformedSecret"),
    (.unsupportedSecretVersion "account/9\n", "unsupportedSecretVersion(\"account/9\\n\")"),
    (.keychain Keys.errSecInteractionNotAllowed, "keychain(-25308)")]
  for (e, described) in upgrades do
    upgradeFailure.set (some e)
    let tag := s!"Rae opens: {described}"
    let (reopened, _) ← Backend.realWithEnv { raeDeps with journal := fun name fields => journalEvents.modify (·.push (tag, name, fields)) }
    let boot ← reopened.openWallet .regtest dirRae
    let events := (← journalEvents.get).filterMap fun (t, name, f) =>
      if t == tag && name == "keychain.protectionUpgradeFailed" then some f else none
    check s!"upgrade fails: {described}, and the wallet opens" (boot matches .opened _)
    check s!"upgrade fails: journaled as {described}"
      (events.size == 1 && events.all fun f => field f "walletID" == raeID && field f "error" == described)
      s!"{events}"
  upgradeFailure.set none

/-! ## Repairing the peer list -/

/-- The endpoints `peers.json` holds; none while there is no file. -/
def rememberedPeers (file : System.FilePath) : IO (Array PeerEndpoint) := do
  if !(← file.pathExists) then return #[]
  return ((PersistedPeers.decode (← IO.FS.readBinFile file)).getD #[]).map (·.endpoint)

/-- Connected to exactly `peer`, within `ms`. -/
def connectedTo (b : Backend) (peer : PeerEndpoint) (ms : Nat) : IO Bool :=
  waitUntil ms (do return ((← b.connectedPeers).map (·.endpoint)) == [peer.description])

/-- Mine a block and sync to it. -/
def syncsToNewBlock (n : Node) (b : Backend) (mineAddr : String) : IO Bool := do
  n.mine 1 mineAddr
  n.waitFilterIndex
  let tip ← n.height
  let (s, p) ← syncUntil b 60_000 fun s p => s.tipHeight == tip && s.nextScanHeight == tip + 1 && p == .synced
  return s.tipHeight == tip && p == .synced

/-- Settings → Reset peers, on a running stack and on a stopped one: a peer the pool learned (one it remembers
but nobody configured) is forgotten with `peers.json`, the manual peer is dialled again, the rebuilt pool is told
to avoid the peers connected before (`avoidOnReset`), and the wallet syncs the next block. -/
def resetPeersFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (r, env) ← Backend.realWithEnv (deps keys "Reset")
  let dirR := s!"{dir}/Reset/BTCSwift/regtest"
  IO.FS.createDirAll dirR
  discard <| r.openWallet .regtest dirR
  r.startNetworking settings
  discard <| r.createWallet .regtest dirR
  let node : PeerEndpoint := { host := "127.0.0.1", port := n.p2p }
  let peersFile := System.FilePath.mk dirR / "peers.json"
  check "reset peers: connected to the manual peer" (← connectedTo r node 30_000)
  check "reset peers: the manual peer is remembered" (← waitUntil 10_000 (do return (← rememberedPeers peersFile).contains node))
  -- a peer learned some other time (nothing listens on port 1): the pool remembers it, nobody configured it
  let learned : PeerEndpoint := { host := "127.0.0.1", port := 1 }
  let withLearned := PersistedPeers.encode #[{ endpoint := node, source := .manual }, { endpoint := learned, source := .persisted }]
  r.stopNetworking
  IO.FS.writeBinFile peersFile withLearned
  r.startNetworking settings
  check "reset peers: back on the manual peer, the learned one remembered too"
    ((← connectedTo r node 30_000) && (← rememberedPeers peersFile).contains learned)
  -- 1. on a running stack
  let before := (← r.connectedPeers).map (·.endpoint)
  r.resetPeers
  let avoided := match (← env.get).stack with
    | some s => s.pool.avoidOnReset.toList.map (·.description)
    | none => []
  check "reset peers (running): the rebuilt pool avoids the peers it had" (avoided == before && !before.isEmpty)
    s!"{avoided} vs {before}"
  check "reset peers (running): the manual peer survives, and is dialled again" (← connectedTo r node 30_000)
  let relearned ← waitUntil 10_000 (do return (← rememberedPeers peersFile) == #[node])
  check "reset peers (running): peers.json forgot the learned peer, and remembers only the manual one" relearned
    s!"{(← rememberedPeers peersFile).map (·.description)}"
  check "reset peers (running): the wallet syncs the next block" (← syncsToNewBlock n r mineAddr)
  -- 2. on a stopped stack
  r.stopNetworking
  IO.FS.writeBinFile peersFile withLearned
  r.resetPeers
  check "reset peers (stopped): peers.json is gone" (!(← peersFile.pathExists))
  let d ← env.diagnostics
  check "reset peers (stopped): nothing is started, nothing to avoid"
    (!d.hasStack && !d.active && (← env.get).peersToAvoid.isEmpty) s!"{repr d}"
  r.startNetworking settings
  check "reset peers (stopped): started again, the manual peer is dialled" (← connectedTo r node 30_000)
  check "reset peers (stopped): peers.json remembers only the manual peer"
    (← waitUntil 10_000 (do return (← rememberedPeers peersFile) == #[node])) s!"{(← rememberedPeers peersFile).map (·.description)}"
  check "reset peers (stopped): the wallet syncs the next block" (← syncsToNewBlock n r mineAddr)
  check "reset peers: journaled each time" (((← journaled "peers.reset").filter (·.1 == "Reset")).size == 2)
  r.stopNetworking

/-- Settings → Reset peers when `peers.json` cannot be removed (here a directory stands in its place): the reset
fails with a sentence for Settings, the system's reason without the file's path, and is not journaled; networking
comes back up on the peers it had, so the manual peer is dialled again and the wallet syncs the next block. With
networking stopped the same failure is reported and starts nothing. -/
def resetPeersFailureFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (r, env) ← Backend.realWithEnv (deps keys "ResetFails")
  let dirR := s!"{dir}/ResetFails/BTCSwift/regtest"
  IO.FS.createDirAll dirR
  discard <| r.openWallet .regtest dirR
  r.startNetworking settings
  discard <| r.createWallet .regtest dirR
  let node : PeerEndpoint := { host := "127.0.0.1", port := n.p2p }
  check "reset fails: connected to the manual peer" (← connectedTo r node 30_000)
  let peersFile := System.FilePath.mk dirR / "peers.json"
  r.stopNetworking
  if ← peersFile.pathExists then IO.FS.removeFile peersFile
  IO.FS.createDirAll (peersFile / "kept")
  r.startNetworking settings
  check "reset fails: connected, with a directory where peers.json goes" (← connectedTo r node 30_000)
  let told (shown : Option String) : Bool := match shown with
    | some t => t.startsWith "Winnow could not forget its saved peers: " && t.endsWith ". It keeps using them." &&
        !t.contains '\n' && (t.splitOn dirR).length == 1
    | none => false
  let attempt : IO (Option String) := do try r.resetPeers; pure none catch e => pure (some (toString e))
  -- 1. on a running stack
  let shown ← attempt
  check "reset fails (running): Settings is told why, in a sentence" (told shown) s!"{shown}"
  let d ← env.diagnostics
  check "reset fails (running): networking is back up" (d.hasStack && d.active) s!"{repr d}"
  check "reset fails (running): the manual peer is dialled again" (← connectedTo r node 30_000)
  check "reset fails (running): the wallet syncs the next block, no error on Home"
    ((← syncsToNewBlock n r mineAddr) && (← r.snapshot).1.lastSyncError.isNone) s!"{(← r.snapshot).1.lastSyncError}"
  -- 2. on a stopped stack
  r.stopNetworking
  let shownStopped ← attempt
  check "reset fails (stopped): Settings is told why" (told shownStopped) s!"{shownStopped}"
  IO.sleep 1_500
  let d ← env.diagnostics
  check "reset fails (stopped): nothing is started" (!d.hasStack && !d.active && d.liveLoops == 0) s!"{repr d}"
  check "reset fails: never journaled as a reset" (((← journaled "peers.reset").filter (·.1 == "ResetFails")).isEmpty)
  IO.FS.removeDirAll peersFile

/-- The Retry button after peer discovery fails: with the node off the network a start finds no peer
(`peerDiscoveryFailed`, where Home shows Retry); with it back, Retry connects at once, long before the pool's
own 30-second monitor would, and the wallet syncs. Under Automatic routing Retry rebuilds the stack
(`reconnect`); under Direct it asks the running pool to dial again. With networking stopped (the app in the
background) Retry starts nothing under either: Automatic's rebuild leaves it stopped. -/
def retryPeersFlow (dir : String) (n : Node) : IO Unit := do
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (t, env) ← Backend.realWithEnv (deps keys "Retry")
  let dirT := s!"{dir}/Retry/BTCSwift/regtest"
  IO.FS.createDirAll dirT
  discard <| t.openWallet .regtest dirT
  discard <| t.createWallet .regtest dirT
  let node : PeerEndpoint := { host := "127.0.0.1", port := n.p2p }
  for (routing, settings) in [("Automatic", regtestSettings n),
      ("Direct", { regtestSettings n with peerGatewaySettings := { mode := "direct" } })] do
    discard <| n.cli #["setnetworkactive", "false"]
    t.startNetworking settings
    let failed ← waitUntil 30_000 (do return (← t.snapshot).2 == .peerDiscoveryFailed)
    check s!"retry ({routing}): with the node off the network, peer discovery fails" failed (showPhase (← t.snapshot).2)
    discard <| n.cli #["setnetworkactive", "true"]
    t.retryPeers
    check s!"retry ({routing}): Retry connects at once" (← connectedTo t node 10_000)
      s!"{(← t.connectedPeers).map (·.endpoint)}, {showPhase (← t.snapshot).2}"
    check s!"retry ({routing}): the wallet syncs the next block" (← syncsToNewBlock n t mineAddr)
    t.stopNetworking
    let quiet ← waitUntil 5_000 (do return (← env.diagnostics).liveLoops == 0)
    t.retryPeers
    -- long enough for a phase tick, had Retry started anything
    IO.sleep 1_500
    let d ← env.diagnostics
    check s!"retry ({routing}): with networking stopped, Retry starts nothing"
      (quiet && !d.hasStack && !d.active && d.liveLoops == 0 && (← t.connectedPeers).isEmpty) s!"{repr d}"

/-! ## Payments whose transaction this phone does not hold -/

/-- `wallet.json` with these receipts' transactions gone, as a wallet from before they were stored has them. -/
def dropPaymentDetails (path : System.FilePath) (txids : List String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let bare (e : Json) : Json := match e with
    | .obj kvs =>
      if txids.contains ((e.getObjValAs? String "txid").toOption.getD "") then
        .obj ((kvs.erase "rawTransaction").erase "fundingScripts")
      else e
    | e => e
  let history := ((j.getObjValAs? (Array Json) "history").toOption.getD #[]).map bare
  IO.FS.writeFile path (j.setObjVal! "history" (.arr history)).compress

/-- `broadcast.json` without this payment: a phone that never relayed it. -/
def dropRelayed (path : System.FilePath) (txid : String) : IO Unit := do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let key := hex (ofDisplayHex! txid)
  let kept := match j.getObjValD "transactions" with
    | .obj kvs => .obj (kvs.erase key)
    | other => other
  IO.FS.writeFile path (j.setObjVal! "transactions" kept).compress

def bare (s : Status) (txid : String) : Bool :=
  (history? s txid).any fun h => h.outputs.isNone && h.fundingAddresses.isEmpty

/-- Old payments, as a phone that never stored their transactions opens them: Core pays the wallet from a key
hash and from a script hash (wrapped segwit), the sync sees where each came from; the wallet then sends two
payments the node holds unconfirmed. With the four transactions dropped from `wallet.json` (and one payment from
`broadcast.json`), opening a payment loads it: not without networking; from the relay queue while unconfirmed;
"not available" when neither the queue nor a block has it; from its block through the filters; and a transaction
for another payment is refused. Each one loaded is the row the sync first made, and stays on disk. -/
def oldPaymentFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (a, _) ← Backend.realWithEnv (deps keys "Old")
  let dirOld := s!"{dir}/Old/BTCSwift/regtest"
  IO.FS.createDirAll dirOld
  discard <| a.openWallet .regtest dirOld
  a.startNetworking settings
  discard <| a.createWallet .regtest dirOld
  -- one Core wallet with a coin at a key hash, one with a coin at a script hash; each pays the phone
  let payer (name kind : String) : IO String := do
    discard <| n.cli #["createwallet", name]
    let address := (← n.cli #[s!"-rpcwallet={name}", "getnewaddress", "", kind]).trimAscii.toString
    discard <| n.wallet #["sendtoaddress", address, "2.0"]
    return address
  let pkhAddress ← payer "pkhPayer" "legacy"
  let shAddress ← payer "shPayer" "p2sh-segwit"
  n.mine 1 mineAddr
  let pay (name amount : String) (fresh : Bool) : IO String := do
    return (← n.cli #[s!"-rpcwallet={name}", "sendtoaddress", ← a.receiveAddress fresh, amount]).trimAscii.toString
  let pkhTxid ← pay "pkhPayer" "1.0" false
  let shTxid ← pay "shPayer" "0.5" true
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (got, _) ← syncUntil a 60_000 fun s p => s.balance == 150_000_000 && p == .synced
  check "old payments: paid from a key hash and a script hash" (got.balance == 150_000_000) s!"{got.balance}"
  check "old payments: a key-hash payment shows its sender's address"
    (((history? got pkhTxid).map (·.fundingAddresses)) == some [pkhAddress]) s!"{(history? got pkhTxid).map (·.fundingAddresses)}"
  check "old payments: a script-hash payment shows its sender's address"
    (((history? got shTxid).map (·.fundingAddresses)) == some [shAddress]) s!"{(history? got shTxid).map (·.fundingAddresses)}"
  -- two payments the node holds and no block has taken
  let send (amount : String) : IO String := do
    let inputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount, network := .regtest }
    return (← a.sendPayment inputs (← a.previewSend inputs)).txid
  let queued ← send "10000000"
  let unrelayed ← send "5000000"
  check "old payments: both sends reach the node"
    (← waitUntil 20_000 (do let mp ← n.mempool; return mp.contains queued && mp.contains unrelayed))
  let (before, _) ← a.snapshot
  a.stopNetworking
  -- the phone loses the four transactions, and forgets it relayed one of the sends
  let walletFile := System.FilePath.mk dirOld / "wallet.json"
  dropPaymentDetails walletFile [pkhTxid, shTxid, queued, unrelayed]
  dropRelayed (System.FilePath.mk dirOld / "broadcast.json") unrelayed
  let (b, envB) ← Backend.realWithEnv (deps keys "Old")
  discard <| b.openWallet .regtest dirOld
  let (opened, _) ← b.snapshot
  check "old payments: opened without their transactions"
    ([pkhTxid, shTxid, queued, unrelayed].all (bare opened)) s!"{opened.history.map (·.txid)}"
  b.loadPaymentDetails pkhTxid
  check "old payments: without networking, opening a payment loads nothing" (bare (← b.snapshot).1 pkhTxid)
  b.startNetworking settings
  discard <| syncUntil b 60_000 fun _ p => p == .synced
  let (synced, _) ← b.snapshot
  check "old payments: a sync does not bring them back" ([pkhTxid, shTxid, queued, unrelayed].all (bare synced))
  -- unconfirmed: from the relay queue, or nowhere
  b.loadPaymentDetails queued
  let (s1, _) ← b.snapshot
  check "old payments: an unconfirmed send loads from the relay queue"
    ((history? s1 queued).any (·.outputs.isSome) && history? s1 queued == history? before queued)
  let missing ← attempt (b.loadPaymentDetails unrelayed)
  check "old payments: an unconfirmed send the queue does not hold is not available"
    (match missing with | .error e => e == Real.AppError.paymentDetailsUnavailable.text | .ok _ => false)
    (match missing with | .error e => e | .ok _ => "loaded")
  -- confirmed: from the block, through the filters
  b.loadPaymentDetails pkhTxid
  let (s2, _) ← b.snapshot
  check "old payments: a key-hash payment loads from its block, its sender's address with it"
    (history? s2 pkhTxid == history? before pkhTxid && ((history? s2 pkhTxid).map (·.fundingAddresses)) == some [pkhAddress])
    s!"{(history? s2 pkhTxid).map (·.fundingAddresses)}"
  -- another payment's transaction is refused, and nothing is written
  let height := ((history? s2 pkhTxid).map (·.height)).getD 0
  let blockHash := (← n.cli #["getblockhash", toString height]).trimAscii.toString
  let pkhTx ← match Winnow.ofHex? (← n.cli #["getrawtransaction", pkhTxid, "false", blockHash]).trimAscii.toString with
    | some raw => IO.ofExcept ((Transaction.decode raw).mapError (·.name))
    | none => throw (IO.userError "getrawtransaction gave no hex")
  let some w := (← envB.get).wallet | throw (IO.userError "no wallet")
  let onDisk ← IO.FS.readBinFile walletFile
  let wrong ← attempt (envB.walletWrite (← envB.get).walletSerial "test.remember" (w.rememberTransaction (ofDisplayHex! shTxid) pkhTx))
  check "old payments: another payment's transaction is refused, in a payment's words"
    (match wrong with
     | .error e => e == "The transaction received for this payment has a different transaction ID, so it was not saved." &&
         e == WalletError.paymentDetailsMismatch.description
     | .ok _ => false)
    (match wrong with | .error e => e | .ok _ => "stored")
  check "old payments: the refused transaction is not kept"
    (bare (← b.snapshot).1 shTxid && onDisk == (← IO.FS.readBinFile walletFile))
  b.loadPaymentDetails shTxid
  let (s3, _) ← b.snapshot
  check "old payments: a script-hash payment loads from its block, its sender's address with it"
    (history? s3 shTxid == history? before shTxid && ((history? s3 shTxid).map (·.fundingAddresses)) == some [shAddress])
    s!"{(history? s3 shTxid).map (·.fundingAddresses)}"
  -- the payment nothing held: its block brings it
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (s4, _) ← syncUntil b 60_000 fun s _ => (history? s unrelayed).any (·.height > 0)
  check "old payments: once confirmed, the payment nothing held has its transaction"
    ((history? s4 unrelayed).any fun h => h.height > 0 && h.outputs.isSome)
  b.stopNetworking
  let (c, _) ← Backend.realWithEnv (deps keys "Old")
  discard <| c.openWallet .regtest dirOld
  let (reopened, _) ← c.snapshot
  check "old payments: what was loaded is on disk"
    ([pkhTxid, shTxid, queued, unrelayed].all (fun t => (history? reopened t).any (·.outputs.isSome)) &&
     ((history? reopened shTxid).map (·.fundingAddresses)) == some [shAddress])

/-- A phone's network directory copied whole (wallet, headers, peers). -/
partial def copyDirectory (src dst : System.FilePath) : IO Unit := do
  IO.FS.createDirAll dst
  for e in ← src.readDir do
    if ← e.path.isDir then copyDirectory e.path (dst / e.fileName)
    else IO.FS.writeBinFile (dst / e.fileName) (← IO.FS.readBinFile e.path)

def readIfThere (p : System.FilePath) : IO (Option ByteArray) := do
  if ← p.pathExists then return some (← IO.FS.readBinFile p) else return none

/-- The wallet changes while an old payment's transaction is on its way (`Deps.paymentFetched` is the moment it
has arrived, before `loadPaymentDetails` writes it). The phone sends a payment that confirms, and its transaction
is dropped from `wallet.json`; four phones restored from those files each open the payment, and as its
transaction arrives the phone goes to the background, imports another wallet's backup, imports its own wallet's
backup again (the same wallet ID, a new wallet), or erases its wallet and makes a new one. Each time the answer is
dropped without an error and `wallet.json` gains nothing; the new wallet shows nothing of the old payment, and
after the trip to the background, opening the payment again loads it. Two more phones try the change once the
check has passed and before the write (`Deps.paymentChecked`): the background, and the phone's own backup again.
Neither lands (finishes, or writes the wallet file) in two seconds; the payment loads, then the change goes
ahead. -/
def paymentRaceFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let arrived ← IO.mkRef (pure () : IO Unit)
  let checked ← IO.mkRef (pure () : IO Unit)
  let racing : Real.Deps := { deps keys "Race" with paymentFetched := fun _ => do (← arrived.get)
                                                    paymentChecked := fun _ => do (← checked.get) }
  let phone (name : String) : String := s!"{dir}/{name}/BTCSwift/regtest"
  -- the phone pays from a coin Core sent it, and the payment confirms
  let (a, _) ← Backend.realWithEnv racing
  IO.FS.createDirAll (phone "Race")
  discard <| a.openWallet .regtest (phone "Race")
  a.startNetworking settings
  discard <| a.createWallet .regtest (phone "Race")
  discard <| n.wallet #["sendtoaddress", ← a.receiveAddress false, "1.0"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  discard <| syncUntil a 60_000 fun s p => s.balance == 100_000_000 && p == .synced
  let inputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "10000000", network := .regtest }
  let sent := (← a.sendPayment inputs (← a.previewSend inputs)).txid
  check "payment race: the send reaches the node" (← waitUntil 20_000 (do return (← n.mempool).contains sent))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (paid, _) ← syncUntil a 60_000 fun s p => (history? s sent).any (·.height > 0) && p == .synced
  check "payment race: the send confirms" ((history? paid sent).any fun h => h.height > 0 && h.outputs.isSome)
  let ownBackup ← a.exportBundle true
  a.stopNetworking
  -- another wallet's backup, its recovery phrase included
  let (o, _) ← Backend.realWithEnv (deps keys "Other")
  IO.FS.createDirAll (phone "Other")
  discard <| o.openWallet .regtest (phone "Other")
  o.startNetworking settings
  let otherID ← o.createWallet .regtest (phone "Other")
  let otherBackup ← o.exportBundle true
  o.stopNetworking
  dropPaymentDetails (System.FilePath.mk (phone "Race") / "wallet.json") [sent]
  let startSynced (b : Backend) (env : Real.Env) : IO Status := do
    discard <| waitUntil 10_000 (do return !(← env.diagnostics).syncing)
    let before := (← env.diagnostics).syncPasses
    b.startNetworking settings
    let lastRef ← IO.mkRef ({} : Status)
    let ok ← waitUntil 60_000 (every := 100) do
      let d ← env.diagnostics
      let (s, p) ← b.snapshot
      lastRef.set s
      -- Let `startSyncLoop`'s initial `syncOnce` finish (`syncPasses > before && !syncing`) before opening a
      -- payment, so `f.transaction` never collides with `f.beginRequest` ("Finishing sync...").
      if d.syncPasses > before && !d.syncing && !s.syncing then
        if p == .synced then return true
        b.syncNow
      return false
    unless ok do throw (IO.userError s!"payment race: wallet did not sync (passes={(← env.diagnostics).syncPasses})")
    lastRef.get
  -- one phone per race, from the same files: `change` runs as the transaction arrives
  let race (name : String) (change : Backend → String → IO Unit) : IO (Backend × Real.Env × Status) := do
    let home := phone name
    copyDirectory (phone "Race") home
    let (b, env) ← Backend.realWithEnv racing
    discard <| b.openWallet .regtest home
    let opened ← startSynced b env
    check s!"payment race, {name}: the payment opens without its transaction" (bare opened sent)
    let file := System.FilePath.mk home / "wallet.json"
    let changed ← IO.mkRef (none : Option (Option ByteArray))
    arrived.set do
      change b home
      changed.set (some (← readIfThere file))
    let loaded ← attempt (b.loadPaymentDetails sent)
    arrived.set (pure ())
    let after ← readIfThere file
    let (s, _) ← b.snapshot
    let changed ← changed.get
    check s!"payment race, {name}: the wallet changed as the transaction arrived" changed.isSome
    check s!"payment race, {name}: the late answer is dropped without an error" (loaded matches .ok _)
      (match loaded with | .error e => e | .ok _ => "")
    check s!"payment race, {name}: wallet.json gains nothing" (changed == some after)
    return (b, env, s)
  -- the same, but `change` is tried once the check has passed and before the write: it must wait for the write
  let between (name : String) (change : Backend → String → IO Unit) : IO (Backend × Status) := do
    let home := phone name
    copyDirectory (phone "Race") home
    let (b, env) ← Backend.realWithEnv racing
    discard <| b.openWallet .regtest home
    let opened ← startSynced b env
    check s!"payment race, {name}: the payment opens without its transaction" (bare opened sent)
    let file := System.FilePath.mk home / "wallet.json"
    let pending ← IO.mkRef (none : Option (Task (Except IO.Error Unit)))
    let landed ← IO.mkRef false
    checked.set do
      let before ← readIfThere file
      let t ← IO.asTask (change b home) (prio := .dedicated)
      pending.set (some t)
      -- two seconds for the change to land: to finish, or to write the wallet file
      landed.set (← waitUntil 2_000 (do return (← IO.hasFinished t) || (← readIfThere file) != before))
    let loaded ← attempt (b.loadPaymentDetails sent)
    checked.set (pure ())
    let finished ← match ← pending.get with
      | some t => do let r ← IO.wait t; pure (r.toBool, match r with | .error e => toString e | .ok _ => "")
      | none => pure (false, "never tried")
    check s!"payment race, {name}: the change tried between the check and the write waits for the write"
      (finished.2 != "never tried" && !(← landed.get))
    check s!"payment race, {name}: the payment loads" (loaded matches .ok _) (match loaded with | .error e => e | .ok _ => "")
    check s!"payment race, {name}: then the change goes ahead" finished.1 finished.2
    let (s, _) ← b.snapshot
    return (b, s)
  -- the phone goes to the background: the same wallet, a new generation
  let (b, env, s) ← race "Background" fun b _ => b.stopNetworking
  check "payment race, Background: the payment is still without its transaction" (bare s sent)
  discard <| startSynced b env
  b.loadPaymentDetails sent
  let (back, _) ← b.snapshot
  check "payment race, Background: back from the background, opening the payment loads it"
    (history? back sent == history? paid sent) s!"{(history? back sent).map (·.outputs.isSome)}"
  b.stopNetworking
  -- another wallet's backup imported over this one
  let imported ← IO.mkRef ""
  let (b, _, s) ← race "Another" fun b home => do imported.set (← b.importBundle .regtest home otherBackup).1
  check "payment race, Another: the other wallet is open" ((← imported.get) == otherID) (← imported.get)
  check "payment race, Another: it shows nothing of the old payment" (history? s sent).isNone
  b.stopNetworking
  -- this wallet's own backup imported again: the same wallet ID, but not the wallet that asked
  let (b, _, s) ← race "Same" fun b home => discard <| b.importBundle .regtest home ownBackup
  check "payment race, Same: the imported wallet shows the payment as its backup has it"
    (history? s sent == history? paid sent) s!"{(history? s sent).map (·.outputs.isSome)}"
  b.stopNetworking
  -- the phone goes to the background between the check and the write: the payment loads first
  let (b, s) ← between "BackgroundBetween" fun b _ => b.stopNetworking
  check "payment race, BackgroundBetween: the payment has its transaction"
    (history? s sent == history? paid sent) s!"{(history? s sent).map (·.outputs.isSome)}"
  b.stopNetworking
  -- this wallet's own backup imported between the check and the write: the import's file comes after the write
  let (b, s) ← between "SameBetween" fun b home => discard <| b.importBundle .regtest home ownBackup
  check "payment race, SameBetween: the imported wallet shows the payment as its backup has it"
    (history? s sent == history? paid sent) s!"{(history? s sent).map (·.outputs.isSome)}"
  b.stopNetworking
  -- erased, and a new wallet made
  let (b, _, s) ← race "Erased" fun b home => do
    b.deleteWallet
    b.startNetworking settings
    discard <| b.createWallet .regtest home
    -- the new wallet's own sync writes its file too (the scan height, as its first pass ends). It is stopped
    -- and its pass in flight let finish, so that what the file gains from here on is the late answer's or
    -- nobody's; without this the check below failed once in CI on a write that was the new wallet's own
    b.stopNetworking
    discard <| waitUntil 10_000 (do return !(← b.snapshot).1.syncing)
  check "payment race, Erased: the new wallet shows nothing of the old payment" (history? s sent).isNone
  b.stopNetworking

/-! ## A SegWit v0 account whose payments Bitcoin Core builds -/

/-- A BTC amount (8 decimals) as exact sats. -/
def satsOfJson (j : Json) : IO Nat := do
  let .num n := j | throw (IO.userError "amount")
  unless n.exponent ≤ 8 && n.mantissa ≥ 0 do throw (IO.userError "amount precision")
  return (n.mantissa * 10 ^ (8 - n.exponent)).toNat

/-- A blank Core wallet holding `descriptor`, receive and change, twenty addresses of each (the node keeps a
key pool of one). -/
def coreDescriptorWallet (n : Node) (name descriptor : String) (privateKeys : Bool) : IO Unit := do
  discard <| n.cli #["-named", "createwallet", s!"wallet_name={name}", "blank=true", s!"disable_private_keys={!privateKeys}"]
  let checksum := ((← n.json #["getdescriptorinfo", descriptor]).getObjValAs? String "checksum").toOption.getD ""
  let request := Json.arr #[Json.mkObj [("desc", .str s!"{descriptor}#{checksum}"), ("active", .bool true),
    ("timestamp", .str "now"), ("range", Json.arr #[(0 : Nat), (19 : Nat)])]]
  let result ← n.walletJson #["importdescriptors", request.compress] name
  let imported := match result with
    | .arr rows => rows.all fun row => (row.getObjValAs? Bool "success").toOption == some true
    | _ => false
  unless imported do throw (IO.userError s!"Core did not import the descriptor into {name}: {result.compress}")

/-- `wsh(sortedmulti(2, FIXED, the phone, another key))` on a phone of its own. FIXED is one public key whose
private half is in a Bitcoin Core wallet, where a key service's would be in the service; a second Core wallet
with no private key builds the payment, as whoever runs the account's node does. The phone joins from the
pasted descriptor, shows the address Core derives, finds the coin through the node's filters, checks the PSBT
Core built and signed (the fee is Core's), adds its signature and broadcasts; the node's chain confirms. -/
def segwitFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (phone, _, ms) ← Backend.realWithMultisig (deps secrets "Wsh")
  let home := s!"{dir}/Wsh/BTCSwift/regtest"
  IO.FS.createDirAll home
  discard <| phone.openWallet .regtest home
  phone.startNetworking settings
  discard <| phone.createWallet .regtest home
  let phoneKey := (← phone.multisigOverview).keyExpression.getD ""
  let (_, otherKey) ← testSigner 0xB2
  -- a regtest key, written here on purpose: it has never held anything and must never be used for anything else
  let fixedSecret := sha256 "winnow backend-test fixed key".toUTF8
  let some fixedPublic := (Keys.publicKeyOf fixedSecret).toOption | throw (IO.userError "the fixed key")
  let wif := Base58Check.encode ((ByteArray.mk #[0xEF] ++ fixedSecret).push 0x01)
  let descriptorWith (fixed : String) := s!"wsh(sortedmulti(2,{fixed},{phoneKey},{otherKey}))"
  let descriptor := descriptorWith (hex fixedPublic)
  coreDescriptorWallet n "wsh-watch" descriptor (privateKeys := false)
  coreDescriptorWallet n "wsh-service" (descriptorWith wif) (privateKeys := true)
  -- 1. Join from the pasted descriptor.
  let checked ← attempt (phone.checkMultisigDescriptor descriptor)
  check "segwit account: the pasted descriptor checks as 2 of 3 for this phone" (match checked with
    | .ok c => c.policy == "2 of 3" && c.recovery.isNone && c.warning.isNone | .error _ => false)
  let (id, _) ← phone.addMultisigAccount "Exchange" descriptor
  let some joined ← multisigAccount? phone id | throw (IO.userError "the account is not listed")
  check "segwit account: listed as 2 of 3, with no payments built here" (joined.policy == some "2 of 3" && !joined.buildsPayments && joined.balance == 0)
  let some address := joined.receiveAddress | throw (IO.userError "no receive address")
  let single := descriptor.replace "<0;1>" "0"
  let singleChecksum := ((← n.json #["getdescriptorinfo", single]).getObjValAs? String "checksum").toOption.getD ""
  let theirs := match ← n.json #["deriveaddresses", s!"{single}#{singleChecksum}", "[0,0]"] with
    | .arr #[.str a] => some a
    | _ => none
  check "segwit account: the receive address is the one Core derives" (theirs == some address && address.startsWith "bcrt1q") address
  -- 2. Receive: the sync finds the coin through the node's filters.
  discard <| n.wallet #["sendtoaddress", address, "0.4"]
  n.mine 1 mineAddr
  let fundHeight ← n.height
  n.waitFilterIndex
  let credited ← waitUntil 90_000 (do
    phone.syncNow
    return ((← multisigAccount? phone id).map (·.balance)) == some 40_000_000)
  let some funded ← multisigAccount? phone id | throw (IO.userError "account gone")
  check "segwit account: the sync credits the coin" (credited && funded.coins.any fun c =>
    c.amount == 40_000_000 && (c.line.splitOn s!"receive 0 · block {fundHeight}").length > 1) s!"{funded.balance}, {funded.coins.map (·.line)}"
  let refusedSend ← attempt (phone.previewSend
    { destination := ← n.wallet #["getnewaddress"], amount := "1000000", network := .regtest, accountID := some id })
  check "segwit account: Send builds nothing from it" (match refusedSend with
    | .error e => e == Real.paymentsMadeElsewhereText | .ok _ => false)
  -- 3. Core builds the payment and signs it with the fixed key.
  let dest ← n.wallet #["getnewaddress", "", "bech32m"]
  let outputs := Json.arr #[Json.mkObj [(dest, .str "0.10000000")]]
  let options := Json.mkObj [("fee_rate", (2 : Nat)), ("changePosition", (1 : Nat))]
  let built ← n.walletJson #["walletcreatefundedpsbt", "[]", outputs.compress, "0", options.compress] "wsh-watch"
  let coreFee ← satsOfJson ((built.getObjVal? "fee").toOption.getD Json.null)
  let some unsignedText := (built.getObjValAs? String "psbt").toOption | throw (IO.userError "Core's PSBT")
  let processed ← n.walletJson #["walletprocesspsbt", unsignedText, "true", "DEFAULT", "true", "false"] "wsh-service"
  let some coreSigned := (processed.getObjValAs? String "psbt").toOption | throw (IO.userError "Core's signed PSBT")
  -- 4. The phone checks it, signs and broadcasts.
  phone.adoptDraft id coreSigned
  let screen : IO (Option MultisigScreen) := do return ((← multisigAccount? phone id).bind (·.draft)).bind (·.screen)
  let some shown ← screen | throw (IO.userError s!"the draft does not review: {((← multisigAccount? phone id).bind (·.draft)).bind (·.reviewError)}")
  let change := 40_000_000 - 10_000_000 - coreFee
  check "segwit account: the review of Core's PSBT: pays the node, the rest back to the account, Core's fee"
    (shown.outputs.map (fun o => (o.owned, o.amount)) == [(false, 10_000_000), (true, change)] &&
      shown.outputs.any (fun o => o.address == dest) && shown.inputTotal == 40_000_000 && shown.fee == coreFee)
    s!"{shown.outputs.map fun o => (o.owned, o.amount)}, fee {shown.fee} vs {coreFee}"
  check "segwit account: Core's signature with the fixed key verifies: 1 of 2, and this phone's is wanted"
    (shown.signatures == [(false, 1, 2)] && shown.progress.phoneUnsigned && !shown.progress.complete)
  let early ← attempt (phone.broadcastDraft id)
  check "segwit account: one signature cannot be finalized" (early matches .error _)
  phone.signDraft id
  let some signed ← screen | throw (IO.userError "the signed draft does not review")
  check "segwit account: signed here: 2 of 2" (signed.signatures == [(false, 2, 2)] && signed.progress.complete)
  let txid ← phone.broadcastDraft id
  let inMempool ← waitUntil 20_000 (do return (← n.mempool).contains txid)
  check "segwit account: the node's mempool holds the spend" inMempool txid
  let some pending ← multisigAccount? phone id | throw (IO.userError "account gone")
  check "segwit account: the change waits as a pending coin, the draft gone, the spend in flight"
    (pending.balance == change && pending.draft.isNone && pending.inFlight == [txid] &&
      pending.coins.any fun c => (c.line.splitOn "pending").length > 1 && (c.line.splitOn "change").length > 1)
    s!"{pending.balance} vs {change}, {pending.coins.map (·.line)}"
  -- 5. Confirm.
  n.mine 1 mineAddr
  let spendHeight ← n.height
  n.waitFilterIndex
  let confirmed ← waitUntil 90_000 (do
    phone.syncNow
    let r ← Real.record ms id
    return r.allUtxos.any fun u => u.spent.any (·.height == some spendHeight.toUInt32))
  let final ← Real.record ms id
  check "segwit account: the spend and its change confirmed in the node's block" (confirmed && final.utxos.size == 1 &&
    final.utxos.all (fun u => u.height == spendHeight.toUInt32 && u.chain == .change) && final.balance.toInt == change)
  let theirTx ← n.walletJson #["gettransaction", txid] "wsh-watch"
  check "segwit account: Core's watching wallet has it confirmed too" ((theirTx.getObjValAs? Nat "confirmations").toOption.getD 0 ≥ 1)
  let unspent ← n.walletJson #["listunspent"] "wsh-watch"
  let theirBalance ← match unspent with
    | .arr rows => rows.foldlM (fun total row => do return total + (← satsOfJson ((row.getObjVal? "amount").toOption.getD Json.null))) 0
    | _ => pure 0
  check "segwit account: Core and the phone agree on what the account holds" (theirBalance == change) s!"{theirBalance} vs {change}"
  phone.stopNetworking

/-! ## Two devices of one person (`Real/DeviceSync.lean`)

Device A builds a 2-of-2 and is paid; its iCloud backup is saved; it is closed, and the account is paid again.
Device B, a different wallet under the same Apple Account (one in-memory iCloud and Keychain between them),
syncs to the tip and only then comes to the foreground: its own loop reads A's backup, takes the account with
the first coin, finds the second by scanning the blocks since A's backup itself, and shows the account
watch-only. Then a payment: A starts and signs it, B receives it through A's backup, the other signer's copy is
pasted on B, and A, through B's backup, has both signatures, broadcasts, and the node confirms. -/

def devicesFlow (dir : String) (n : Node) : IO Unit := do
  say "devices: two wallets, one iCloud"
  let mineAddr ← n.wallet #["getnewaddress"]
  let settings := regtestSettings n
  let cloud ← Real.MemoryCloud.new
  let cloudKeys ← Real.memoryCloudKeys
  let boot (tag : String) : IO (Backend × Real.CloudApp) := do
    let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
    let (b, _, app) ← Backend.realWithCloud (deps secrets tag) (store := cloud.store) (keys := cloudKeys)
      (scheduleDelayMs := 50) (devicesIntervalMs := 300)
    let d := s!"{dir}/{tag}/BTCSwift/regtest"
    IO.FS.createDirAll d
    discard <| b.openWallet .regtest d
    b.startNetworking settings
    discard <| b.createWallet .regtest d
    return (b, app)
  let publish (app : Real.CloudApp) : IO Unit :=
    Real.CloudM.toIO <| app.controller.update do
      let bundle ← app.exportedBundle
      return { bundle, appState := some (← app.cloudAppState bundle).encoded }
  -- 1. Device A: the account, its first coin, its backup.
  let (a, appA) ← boot "DevA"
  let (otherMaster, otherKey) ← testSigner 0xB2
  let own := (← a.multisigOverview).keyExpression.getD ""
  let (id, descriptor, _) ← a.createMultisigAccount "Family" 2 [([own], none), ([otherKey], none)] none
  let account ← match MultisigAccount.parse descriptor .regtest with
    | .ok acc => pure acc
    | .error e => throw (IO.userError s!"account: {e.name}")
  let some first := (account.address 0).toOption | throw (IO.userError "address 0")
  let some second := (account.address 1).toOption | throw (IO.userError "address 1")
  let fund1 ← n.wallet #["sendtoaddress", first, "0.5"]
  discard <| waitUntil 20_000 (do return (← n.mempool).contains fund1)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let saved ← n.height
  let credited ← waitUntil 90_000 (do
    a.syncNow
    return ((← multisigAccount? a id).map (·.balance)) == some 50_000_000 && (← a.snapshot).1.nextScanHeight > saved)
  check "devices: the first device sees the account's coin" credited
  publish appA
  check "devices: its backup is saved" ((← a.cloudStatus).statusTitle == "Backed up") (← a.cloudStatus).statusTitle
  check "devices: the saved copy shows neither the descriptor nor a key in the clear" (
    !(← cloud.records.get).any fun b =>
      let text := SwiftJSON.write b.toJV
      (text.splitOn "sortedmulti").length > 1 || (text.splitOn "tpub").length > 1)
  -- 2. A is closed; the account is paid again, three blocks on.
  a.stopNetworking
  let fund2 ← n.wallet #["sendtoaddress", second, "0.25"]
  discard <| waitUntil 20_000 (do return (← n.mempool).contains fund2)
  n.mine 3 mineAddr
  n.waitFilterIndex
  let tip ← n.height
  -- 3. Device B: another wallet. It syncs to the tip before it ever looks at iCloud.
  let (b, appB) ← boot "DevB"
  let (sb, _) ← syncUntil b 90_000 fun s _ => s.nextScanHeight > tip
  check "devices: the second device has synced past the first one's backup" (sb.nextScanHeight > saved + 1) s!"{sb.nextScanHeight} vs {saved}"
  check "devices: before it looks it has no account" ((← b.multisigOverview).accounts.isEmpty && (← b.multisigOverview).arriving.isEmpty)
  -- the foreground: its loop looks at the other device's backup by itself
  b.cloudScene true
  let arrived ← waitUntil 90_000 (do
    b.syncNow
    return ((← multisigAccount? b id).map (·.balance)) == some 75_000_000)
  let overview ← b.multisigOverview
  check "devices: the account arrives on the second device with both coins" arrived
    s!"accounts {overview.accounts.map fun x => (x.name, x.balance)}, arriving {overview.arriving.map fun x => (x.name, x.note)}"
  let some onB ← multisigAccount? b id | throw (IO.userError "the account did not arrive")
  check "devices: the coin paid after the backup was found by this device's own scan"
    (onB.coins.length == 2 && onB.coins.any fun c => c.amount == 25_000_000 && (c.line.splitOn s!"receive 1 · block {saved + 1}").length > 1)
    s!"{onB.coins.map (·.line)}"
  check "devices: the same account and the same next address" (onB.descriptor == descriptor && onB.name == "Family" &&
    onB.nextReceiveIndex == 2 && onB.receiveAddress == (account.address 2).toOption)
  check "devices: watch-only on the device whose wallet is another" onB.watchOnly
  let arriving := (← journaled "multisig.accountArriving").filter (·.1 == "DevB")
  check "devices: it arrived current to the first device's block" (arriving.any fun (_, f) => field f "id" == id && field f "height" == toString saved)
    s!"{arriving.map (·.2)}"
  check "devices: and joined the watched accounts at this device's own" ((← journaled "multisig.accountArrived").any fun (tag, f) =>
    tag == "DevB" && field f "id" == id)
  -- 4. A opens again and catches up by its own scan, as ever.
  a.startNetworking settings
  a.cloudScene true
  let caught ← waitUntil 90_000 (do
    a.syncNow
    return ((← multisigAccount? a id).map (·.balance)) == some 75_000_000)
  check "devices: the first device sees both coins too, and signs for the account" (caught &&
    ((← multisigAccount? a id).map (·.watchOnly)) == some false)
  -- 5. A payment: started and signed on A.
  let dest ← n.wallet #["getnewaddress"]
  a.createDraft id dest 20_000_000 2.0 false
  a.signDraft id
  let reached ← waitUntil 90_000 (do
    a.cloudTick
    return (((← multisigAccount? b id).bind (·.draft)).map (·.signatures)) == some "1 of 2")
  check "devices: a payment awaiting signatures follows to the second device, with the first's signature" reached
    s!"{((← multisigAccount? b id).bind (·.draft)).map fun d => (d.signatures, d.reviewError)}"
  let some draftB := (← multisigAccount? b id).bind (·.draft) | throw (IO.userError "no draft on the second device")
  check "devices: reviewed there from that device's own coins" ((draftB.screen.map fun s =>
    s.outputs.any (fun o => !o.owned && o.address == dest && o.amount == 20_000_000) && s.inputTotal ≥ 20_000_000) == some true)
  check "devices: which cannot sign it" ((draftB.screen.map (·.progress.phoneHolds)) == some false)
  check "devices: nor does its own signature get asked for" (← (do
    match ← attempt (b.signDraft id) with
    | .ok () => return (((← multisigAccount? b id).bind (·.draft)).map (·.signatures)) == some "1 of 2"
    | .error _ => return true))
  -- the other signer's copy is pasted on B
  let recordB ← Real.record appB.multisig id
  let unsigned ← match PSBT.ofBase64 draftB.psbt with
    | .ok p => pure p
    | .error _ => throw (IO.userError "psbt")
  let theirs ← match account.sign unsigned otherMaster recordB.utxos (Real.ownedCoordinates recordB) (← n.height).toUInt32
      (← IO.getRandomBytes 32) with
    | .ok p => pure p
    | .error e => throw (IO.userError s!"other signer: {e.name}")
  let some theirText := theirs.base64V0.toOption | throw (IO.userError "v0")
  b.adoptDraft id theirText
  check "devices: combined on the second device, enough signatures verify there"
    ((((← multisigAccount? b id).bind (·.draft)).bind (·.screen)).map (·.progress.complete) == some true)
  -- …and reach A through B's backup
  let complete ← waitUntil 90_000 (do
    b.cloudTick
    return ((((← multisigAccount? a id).bind (·.draft)).bind (·.screen)).map (·.progress.complete)) == some true)
  check "devices: signatures made on two devices add up on the first" complete
    s!"{((← multisigAccount? a id).bind (·.draft)).map (·.signatures)}"
  let txid ← a.broadcastDraft id
  check "devices: the first device broadcasts, the node's mempool holds the spend" (← waitUntil 20_000 (do return (← n.mempool).contains txid))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let settled ← waitUntil 90_000 (do
    a.syncNow
    b.syncNow
    a.cloudTick
    b.cloudTick
    let onA ← multisigAccount? a id
    let onB ← multisigAccount? b id
    return (onA.map (·.balance)) == (onB.map (·.balance)) && (onA.map (·.draft.isNone)) == some true &&
      (onB.map (·.draft.isNone)) == some true && (onA.map (decide <| ·.balance < 55_000_000)) == some true)
  check "devices: confirmed, both show the same balance and no payment waiting" settled
    s!"A {(← multisigAccount? a id).map fun x => (x.balance, x.draft.isSome)}, B {(← multisigAccount? b id).map fun x => (x.balance, x.draft.isSome)}"
  -- left open, they stay in step: nothing is taken twice, and nothing goes back and forth
  let before ← cloud.saves.get
  for _ in [0:10] do
    a.cloudTick
    b.cloudTick
    IO.sleep 150
  let after ← cloud.saves.get
  for _ in [0:10] do
    a.cloudTick
    b.cloudTick
    IO.sleep 150
  check "devices: in step, the backups stop changing" ((← cloud.saves.get) == after) s!"{before} → {after} → {← cloud.saves.get}"
  a.cloudScene false
  b.cloudScene false
  a.stopNetworking
  b.stopNetworking

/-- An account made while a sync pass is running. A pass scans with the scripts it began with, so a block it
scans after the account exists is scanned without the account's scripts, and the frontier moves past it. The
pass then scans its blocks once more for the scripts it did not have, and the payment is found
(`Deps.syncScriptsChosen` is the moment between choosing the scripts and scanning). -/
def accountDuringPassFlow (dir : String) (n : Node) : IO Unit := do
  say "an account made while a pass runs"
  let mineAddr ← n.wallet #["getnewaddress"]
  let settings := regtestSettings n
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let during ← IO.mkRef (pure () : IO Unit)
  let racing : Real.Deps := { deps secrets "During" with syncScriptsChosen := do (← during.get) }
  let (b, _, _) ← Backend.realWithMultisig racing
  let home := s!"{dir}/During/BTCSwift/regtest"
  IO.FS.createDirAll home
  discard <| b.openWallet .regtest home
  b.startNetworking settings
  discard <| b.createWallet .regtest home
  let atTip ← waitUntil 90_000 (do
    b.syncNow
    let s := (← b.snapshot).1
    return !s.syncing && s.nextScanHeight > (← n.height))
  check "during a pass: the wallet is at the tip, nothing running" atTip
  let (_, otherKey) ← testSigner 0xB2
  let made ← IO.mkRef (none : Option String)
  let before := (← journaled "multisig.rescanned").size
  -- the next pass: once it has chosen its scripts, an account is made and the node confirms a payment to it
  during.set do
    during.set (pure ())
    let own := (← b.multisigOverview).keyExpression.getD ""
    let (id, descriptor, _) ← b.createMultisigAccount "Made mid-pass" 2 [([own], none), ([otherKey], none)] none
    let account ← match MultisigAccount.parse descriptor .regtest with
      | .ok acc => pure acc
      | .error e => throw (IO.userError s!"account: {e.name}")
    let some address := (account.address 0).toOption | throw (IO.userError "address 0")
    let txid ← n.wallet #["sendtoaddress", address, "0.3"]
    discard <| waitUntil 20_000 (do return (← n.mempool).contains txid)
    n.mine 1 mineAddr
    n.waitFilterIndex
    made.set (some id)
  let found ← waitUntil 90_000 (do
    b.syncNow
    match ← made.get with
    | some id => return ((← multisigAccount? b id).map (·.balance)) == some 30_000_000
    | none => return false)
  check "during a pass: a payment confirmed in the pass that did not know the account is found" found
    s!"{(← made.get)} {(← b.multisigOverview).accounts.map (·.balance)} next {(← b.snapshot).1.nextScanHeight} node {← n.height}"
  check "during a pass: by the pass scanning its blocks again for the account's scripts"
    ((← journaled "multisig.rescanned").size > before)
  b.stopNetworking

/-- A 2-of-2 of two wallets kept on one device, on regtest: the account built with both wallets' keys is paid,
a payment from it is signed by the open wallet and then by the other, each by itself, and the node confirms
it. No other device, and no other signer, takes part. -/
def heldKeysFlow (dir : String) (n : Node) : IO Unit := do
  say "held keys: two wallets on one device sign one account's payment, one after the other"
  let mineAddr ← n.wallet #["getnewaddress"]
  let settings := regtestSettings n
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (b, env, _) ← Backend.realWithMultisig (deps secrets "Held")
  let first := s!"{dir}/Held/BTCSwift/regtest"
  IO.FS.createDirAll first
  discard <| b.openWallet .regtest first
  b.startNetworking settings
  let idA ← b.createWallet .regtest first
  let second := Real.slotDir first (← Real.freeSlot first)
  IO.FS.createDirAll second
  discard <| b.openWallet .regtest second
  b.startNetworking settings
  let idB ← b.createWallet .regtest second
  let keyB ← Real.multisigKeyExpression env
  check "held keys: two wallets are kept" ((← b.wallets first).map (·.id) == [idA, idB])
  -- the first wallet, open: an account of the two
  discard <| b.openWallet .regtest first
  b.startNetworking settings
  let keyA ← Real.multisigKeyExpression env
  let (id, descriptor, _) ← b.createMultisigAccount "Both wallets" 2 [([keyA], none), ([keyB], none)] none
  let account ← match MultisigAccount.parse descriptor .regtest with
    | .ok acc => pure acc
    | .error e => throw (IO.userError s!"account: {e.name}")
  let some address := (account.address 0).toOption | throw (IO.userError "address 0")
  let funded ← n.wallet #["sendtoaddress", address, "0.4"]
  discard <| waitUntil 20_000 (do return (← n.mempool).contains funded)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let credited ← waitUntil 90_000 (do
    b.syncNow
    return ((← multisigAccount? b id).map (·.balance)) == some 40_000_000)
  check "held keys: the account is paid, and is not watch-only" (credited && ((← multisigAccount? b id).map (·.watchOnly)) == some false)
    s!"{(← multisigAccount? b id).map fun i => (i.balance, i.watchOnly)}"
  let inputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "1500000", network := .regtest, accountID := some id }
  discard <| b.signAndDraft inputs (← b.previewSend inputs)
  let screen : IO (Option MultisigScreen) := do return ((← multisigAccount? b id).bind (·.draft)).bind (·.screen)
  let held (s : MultisigScreen) := s.heldKeys.map fun k => (k.walletID, k.unsigned)
  check "held keys: the open wallet has signed; the other one kept here has not"
    (((← screen).map fun s => (s.signatures, held s)) == some ([(false, 1, 2)], [(idB, true)]))
    (reprStr ((← screen).map (·.heldKeys)))
  -- the payment goes to the other wallet, which is opened and adds its own signature
  b.handOverDraft id (Real.slotOf second)
  check "held keys: the other wallet opens" ((← b.openWallet .regtest second) matches .opened _)
  b.startNetworking settings
  check "held keys: there, the account has the payment with the first signature"
    (((← screen).map (·.signatures)) == some [(false, 1, 2)])
  b.signDraft id
  check "held keys: the other wallet's own signature completes it" (((← screen).map (·.progress.complete)) == some true)
  let txid ← b.broadcastDraft id
  check "held keys: the node's mempool holds the payment" (← waitUntil 20_000 (do return (← n.mempool).contains txid))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let settled ← waitUntil 90_000 (do
    b.syncNow
    let now ← multisigAccount? b id
    return (now.map (·.draft.isNone)) == some true && (now.map (decide <| ·.balance < 39_000_000)) == some true)
  check "held keys: confirmed, with no payment waiting" settled
  b.stopNetworking

/-- Two wallets on one device, on regtest. The network's chain, scan and peers are in its own directory; every
wallet kept there is scanned for in every pass, so what was paid to the first while the second was open is in
it as it opens; a reorg and a background check reach the wallet that is not open; one whose accounts cannot be
read waits and joins again. Deleting the second leaves the first its coins and its key. -/
def walletsFlow (dir : String) (n : Node) : IO Unit := do
  say "wallets: two on one device"
  let mineAddr ← n.wallet #["getnewaddress"]
  let settings := regtestSettings n
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (b, _, _) ← Backend.realWithMultisig (deps secrets "Two")
  let first := s!"{dir}/Two/BTCSwift/regtest"
  IO.FS.createDirAll first
  discard <| b.openWallet .regtest first
  b.startNetworking settings
  let idA ← b.createWallet .regtest first
  let addressA ← b.receiveAddress false
  let pay (address : String) (sats : Nat) : IO Unit := do
    let txid ← n.wallet #["sendtoaddress", address, btc sats]
    discard <| waitUntil 20_000 (do return (← n.mempool).contains txid)
    n.mine 1 mineAddr
    n.waitFilterIndex
  let balance (expected : Int) : IO Bool :=
    waitUntil 90_000 (do
      b.syncNow
      return (← b.snapshot).1.balance == expected)
  pay addressA 3_000_000
  check "wallets: the first wallet is paid" (← balance 3_000_000)
  -- a second wallet, in a place of its own
  let second := Real.slotDir first (← Real.freeSlot first)
  IO.FS.createDirAll second
  check "wallets: the place beside it is empty" ((← b.openWallet .regtest second) matches .missing)
  b.startNetworking settings
  let idB ← b.createWallet .regtest second
  check "wallets: a second wallet, and both are kept" (idB != idA && (← b.wallets first).map (·.id) == [idA, idB])
    s!"{(← b.wallets first).map (·.id)}"
  check "wallets: the network's scan, chain and peers are in its own directory, none in the second's"
    ((← (System.FilePath.mk first / "filters.json").pathExists) && (← (System.FilePath.mk first / "headers.bin").pathExists) &&
     !(← (System.FilePath.mk second / "filters.json").pathExists) && !(← (System.FilePath.mk second / "headers.bin").pathExists))
  -- while the second is open: it is paid, and so is the first
  let addressB ← b.receiveAddress false
  pay addressB 1_000_000
  pay addressA 2_000_000
  check "wallets: the second wallet sees its own payment and not the first's" (← balance 1_000_000)
    s!"{(← b.snapshot).1.balance}"
  -- the first again: the pass that scanned for the second scanned for it too, so it has its payment as it opens
  let passes := (← journaled "wallet.switched").size
  check "wallets: the first wallet opens" ((← b.openWallet .regtest first) matches .opened _)
  check "wallets: switching kept the network's peers and scan" ((← journaled "wallet.switched").size == passes + 1)
  check "wallets: it already has the payment made while it was not open" ((← b.snapshot).1.balance == 5_000_000)
    s!"{(← b.snapshot).1.balance}"
  b.startNetworking settings
  -- a reorg while the first is open takes the second's coin with its block
  pay addressB 500_000
  let fallen ← n.height
  discard <| waitUntil 60_000 (do b.syncNow; return (← b.snapshot).1.nextScanHeight == fallen + 1)
  discard <| b.openWallet .regtest second
  check "wallets: the second has the payment made while the first was open" ((← b.snapshot).1.balance == 1_500_000)
    s!"{(← b.snapshot).1.balance}"
  discard <| b.openWallet .regtest first
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString fallen]]
  let elsewhere ← n.wallet #["getnewaddress"]
  for _ in [0:2] do discard <| n.cli #["generateblock", elsewhere, "[]"]
  n.waitFilterIndex
  let tip ← n.height
  discard <| waitUntil 60_000 (do b.syncNow; return (← b.snapshot).1.nextScanHeight == tip + 1)
  discard <| b.openWallet .regtest second
  check "wallets: a reorg while the first was open took the second's coin with its block" ((← b.snapshot).1.balance == 1_000_000)
    s!"{(← b.snapshot).1.balance}"
  -- the next block confirms it again; a background check, the first open, finds it for the second
  discard <| b.openWallet .regtest first
  b.stopNetworking
  n.mine 1 mineAddr
  n.waitFilterIndex
  check "wallets: a background check reaches the tip" (← b.runBackgroundSync settings)
  discard <| b.openWallet .regtest second
  check "wallets: …scanning for the wallet that was not open" ((← b.snapshot).1.balance == 1_500_000)
    s!"{(← b.snapshot).1.balance}"
  -- the second's accounts cannot be read: it waits, and the first goes on
  discard <| b.openWallet .regtest first
  b.startNetworking settings
  IO.FS.writeFile (System.FilePath.mk second / "multisig.json") "not an account file"
  discard <| b.openWallet .regtest second
  discard <| b.openWallet .regtest first
  b.startNetworking settings
  pay addressB 200_000
  pay addressA 100_000
  check "wallets: with the second's accounts unreadable, the first still syncs" (← balance 5_100_000)
    s!"{(← b.snapshot).1.balance}"
  checkJournal "sync.walletSetAside" ["walletID", "error"] (fun f => field f "walletID" == idB) "the second is set aside"
  -- its file put right, it joins again and finds what was paid meanwhile
  IO.FS.removeFile (System.FilePath.mk second / "multisig.json")
  discard <| b.openWallet .regtest second
  b.startNetworking settings
  check "wallets: put right, the second catches up with the payment made while it was set aside" (← balance 1_700_000)
    s!"{(← b.snapshot).1.balance}"
  checkJournal "sync.walletJoined" ["walletID", "from", "through"] (fun f => field f "walletID" == idB) "it joined the scan again"
  check "wallets: the first wallet opens" ((← b.openWallet .regtest first) matches .opened _)
  b.startNetworking settings
  check "wallets: and has its own" (← balance 5_100_000) s!"{(← b.snapshot).1.balance}"
  -- the second is deleted; the first still spends
  discard <| b.openWallet .regtest second
  b.deleteWallet
  check "wallets: the second is gone, its place with it"
    (!(← (System.FilePath.mk second).pathExists) && (← b.wallets first).map (·.id) == [idA])
  check "wallets: the first opens again" ((← b.openWallet .regtest first) matches .opened _)
  b.startNetworking settings
  check "wallets: with its coins" (← balance 5_100_000)
  let inputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "1000000", network := .regtest }
  let txid := (← b.sendPayment inputs (← b.previewSend inputs)).txid
  check "wallets: and it still sends" (← waitUntil 20_000 (do return (← n.mempool).contains txid))
  n.mine 1 mineAddr
  n.waitFilterIndex
  b.stopNetworking

/-- A head start from another device: two devices hold one wallet; while the second is off, the first scans
on past a payment and saves its backup; the second, back, takes that state once its chain has the block the
backup names, and its scan begins there instead of going over those blocks again. -/
def headStartFlow (dir : String) (n : Node) : IO Unit := do
  say "head start: one wallet, two devices"
  let mineAddr ← n.wallet #["getnewaddress"]
  let settings := regtestSettings n
  let cloud ← Real.MemoryCloud.new
  let cloudKeys ← Real.memoryCloudKeys
  let boot (tag : String) : IO (Backend × Real.CloudApp × String) := do
    let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
    let (b, _, app) ← Backend.realWithCloud (deps secrets tag) (store := cloud.store) (keys := cloudKeys)
      (scheduleDelayMs := 50) (devicesIntervalMs := 300)
    let d := s!"{dir}/{tag}/BTCSwift/regtest"
    IO.FS.createDirAll d
    discard <| b.openWallet .regtest d
    b.startNetworking settings
    return (b, app, d)
  let publish (app : Real.CloudApp) : IO Unit :=
    Real.CloudM.toIO <| app.controller.update do
      let bundle ← app.exportedBundle
      return { bundle, appState := some (← app.cloudAppState bundle).encoded }
  let synced (b : Backend) : IO Bool := do
    let tip ← n.height
    waitUntil 90_000 (do b.syncNow; return (← b.snapshot).1.nextScanHeight == tip + 1)
  let (a, appA, _) ← boot "HsA"
  discard <| a.createWallet .regtest s!"{dir}/HsA/BTCSwift/regtest"
  let address ← a.receiveAddress false
  discard <| n.wallet #["sendtoaddress", address, "0.3"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  check "head start: the first device is paid" ((← synced a) && (← a.snapshot).1.balance == 30_000_000)
  publish appA
  -- the second device: the same wallet, from the first's backup
  let (b, appB, dB) ← boot "HsB"
  discard <| b.importBundle .regtest dB (← a.exportBundle true)
  check "head start: the second device holds it too" ((← synced b) && (← b.snapshot).1.balance == 30_000_000)
  publish appB
  b.stopNetworking
  -- while the second is off, the first is paid again and scans on
  discard <| n.wallet #["sendtoaddress", address, "0.2"]
  n.mine 1 mineAddr
  n.mine 30 mineAddr
  n.waitFilterIndex
  let tip ← n.height
  check "head start: the first device scans on" ((← synced a) && (← a.snapshot).1.balance == 50_000_000)
  publish appA
  -- the second looks at the other backups, then comes back
  Real.CloudM.toIO appB.follow.round
  b.startNetworking settings
  check "head start: the second device is at the tip with the payment" ((← synced b) && (← b.snapshot).1.balance == 50_000_000)
    s!"{(← b.snapshot).1.balance}"
  let took := (← journaled "sync.headStart").filter (·.1 == "HsB")
  check "head start: it took the first device's state" (took.any fun (_, f) => field f "to" == toString (tip + 1))
    s!"{took.map (·.2)}"
  let jumped := (← journaled "sync.frontierJumped").filter (·.1 == "HsB")
  check "head start: its scan began there" (jumped.any fun (_, f) => field f "to" == toString (tip + 1)) s!"{jumped.map (·.2)}"
  a.stopNetworking
  b.stopNetworking

/-! ## Quantum-safe locks (`Real/Pqsb.lean`) -/

def lockNamed (b : Backend) (id : String) : IO LockInfo := do
  let some l := (← b.locksOverview).locks.find? (·.id == id) | throw (IO.userError s!"no lock {id}")
  return l

/-- syncNow until `cond` holds of the lock, or the time is up; the lock as it then is. -/
def waitLock (b : Backend) (id : String) (ms : Nat) (cond : LockInfo → Bool) : IO LockInfo := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    b.syncNow
    let l ← lockNamed b id
    if cond l || (← IO.monoMsNow) ≥ deadline then return l
    IO.sleep 150
  lockNamed b id

def showLock (l : LockInfo) : String :=
  s!"{reprStr l.phase}, {l.amount} sats, {l.confirmations} confirmations, tried {l.tried}, failure {l.failure}"

/-- A lock made, looked for, paid `amount` by the wallet itself and confirmed: its id and the deposit. -/
def fundedLock (n : Node) (b : Backend) (level amount : Nat) (mineAddr : String) : IO (String × String) := do
  let id ← b.createLock level
  let fresh ← waitLock b id 60_000 (·.phase == .fresh)
  let pay : SendInputs := { destination := fresh.address, amount := toString amount, network := .regtest }
  let deposit := (← b.sendPayment pay (← b.previewSend pay)).txid
  unless ← waitUntil 20_000 (do return (← n.mempool).contains deposit) do throw (IO.userError "the deposit did not reach the node")
  n.mine 1 mineAddr
  n.waitFilterIndex
  let paid ← waitLock b id 60_000 (·.phase == .funded)
  unless paid.phase == .funded do throw (IO.userError s!"the lock is not funded: {showLock paid}")
  return (id, deposit)

/-- Locks through the Backend alone, on a phone of its own: made, looked for, paid once, moved out by a
search on this machine, the spend kept before it is announced and taken by the node; what is refused on the
way; a write that fails at the worst moment; a search interrupted and taken up again; the spend's block and
the deposit's block reorganised away; a lock another wallet paid; an older backup imported over a signed
lock; and a second phone that finds the first one's lock. -/
def pqsbFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (ivy, env, _, locks) ← Backend.realWithLocks (deps secrets "Ivy")
  let dirIvy := s!"{dir}/Ivy/BTCSwift/regtest"
  IO.FS.createDirAll dirIvy
  discard <| ivy.openWallet .regtest dirIvy
  ivy.startNetworking settings
  let ivyID ← ivy.createWallet .regtest dirIvy
  let early ← ivy.exportBundle true
  let addr ← ivy.receiveAddress false
  discard <| n.wallet #["sendtoaddress", addr, "0.05"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (start, _) ← syncUntil ivy 60_000 fun s p => s.balance == 5_000_000 && p == .synced
  check "locks: Ivy holds a coin" (start.balance == 5_000_000) s!"{start.balance}"
  let none' ← ivy.locksOverview
  check "locks: offered on regtest at levels 64, 72 and 80, and none made yet"
    (none'.available && none'.locks.isEmpty && none'.levels.map (·.bits) == [64, 72, 80]) s!"{reprStr none'}"
  check "locks: a wallet with no lock takes a head start" (← env.hooks.multisigHeadStart #[])
  refusedWith "locks refused: a level not offered" (ivy.createLock 88) "A lock of level 88 is not offered here."

  -- 1. Made, looked for, paid, moved out.
  let id ← ivy.createLock 64
  let made ← lockNamed ivy id
  check "locks: a new lock is being looked for, its address not shown" (made.phase == .checking && made.address.isEmpty) (showLock made)
  let fresh ← waitLock ivy id 60_000 (·.phase == .fresh)
  check "locks: looked for from the wallet's first block, it is fresh and has an address"
    (fresh.phase == .fresh && fresh.address.startsWith "bcrt1q" && fresh.minimumAmount == 11_060) (showLock fresh)
  check "locks: a wallet with a lock takes no head start" (!(← env.hooks.multisigHeadStart #[]))
  let pay (amount : Nat) : SendInputs := { destination := fresh.address, amount := toString amount, network := .regtest }
  refusedWith "locks refused: paid less than moving it out may cost" (ivy.previewSend (pay 5_000))
    "A quantum-safe lock of level 64 should be paid at least 11,060 sats: less could cost more to move out than it holds."
  refusedWith "locks refused: a move before the lock is paid" (ivy.previewLockMove id 1 none) "That lock is not one that can be moved out now."
  let reviewed ← ivy.previewSend (pay 200_000)
  let deposit := (← ivy.sendPayment (pay 200_000) reviewed).txid
  check "locks: the deposit reaches the node" (← waitUntil 20_000 (do return (← n.mempool).contains deposit))
  refusedWith "locks refused: a lock paid a second time" (ivy.previewSend (pay 200_000))
    "That address is a quantum-safe lock of this wallet that was already paid, or is not ready to be. A lock is paid once."
  discard <| ivy.addPerson "Lock" (some fresh.address) (some .supplied) none none
  let lockPersonID := (← personNamed ivy "Lock").id
  refusedWith "locks refused: a lock paid a second time via saved recipient"
    (ivy.previewSend { personID := some lockPersonID, amount := "200000", network := .regtest })
    "That address is a quantum-safe lock of this wallet that was already paid, or is not ready to be. A lock is paid once."
  let middle ← ivy.exportBundle true
  n.mine 1 mineAddr
  n.waitFilterIndex
  let paid ← waitLock ivy id 60_000 (·.phase == .funded)
  check "locks: paid by the wallet's own payment and confirmed, the lock is funded"
    (paid.phase == .funded && paid.amount == 200_000 && paid.confirmations == 1 && paid.neededConfirmations == 1) (showLock paid)
  let move ← ivy.previewLockMove id 1 none
  check "locks: the move pays this wallet the coin less a fee, to the address Receive shows"
    (move.amount == 200_000 && move.receives == 200_000 - move.fee && move.fee ≥ 1_073 && !move.resumes &&
      move.destination == (← ivy.receiveAddress false) && move.level == 64) s!"{reprStr move}"
  refusedWith "locks refused: a move other than the one reviewed" (ivy.startLockMove { move with fee := move.fee - 1 })
    "The available coins, fee, or change changed. Review the payment again before signing."
  let before ← n.mempool
  ivy.startLockMove move
  let signed ← waitLock ivy id 120_000 fun l => l.phase == .signed || l.failure.isSome
  check "locks: the search found the spend, and the lock holds it signed" (signed.phase == .signed && signed.spendTxid.length == 64 && signed.receives == move.receives) (showLock signed)
  check "locks: the node's mempool takes the spend" (← waitUntil 20_000 (do return (← n.mempool).contains signed.spendTxid)) s!"{before}"
  let events := (← journalEvents.get).filterMap fun (tag, name, _) => if tag == "Ivy" && (name == "locks.signed" || name == "locks.announced") then some name else none
  check "locks: kept before it was announced" (events.toList.take 2 == ["locks.signed", "locks.announced"]) s!"{events}"
  check "locks: the address the move pays is not shown by Receive again" ((← ivy.receiveAddress false) != move.destination)
  refusedWith "locks refused: a signed lock moved again" (ivy.previewLockMove id 1 none) "That lock is not one that can be moved out now."
  refusedWith "locks refused: a signed lock searched again" (ivy.startLockMove move) "That lock is not one that can be moved out now."
  check "locks: a signed spend is announced again as it is" ((← attempt (ivy.announceLock id)).toOption.isSome)

  -- 2. The spend's block reorganised away, and back.
  n.mine 1 mineAddr
  let fallen ← n.height
  n.waitFilterIndex
  let spent ← waitLock ivy id 60_000 (·.phase == .spent)
  check "locks: a block has the spend" (spent.phase == .spent) (showLock spent)
  let (after, _) ← syncUntil ivy 60_000 fun s p => p == .synced && s.balance == 5_000_000 - reviewed.fee - move.fee
  check "locks: the wallet holds what it had, less the two fees" (after.balance == 5_000_000 - (reviewed.fee : Int) - move.fee)
    s!"{after.balance} against {5_000_000 - (reviewed.fee : Int) - move.fee}"
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString fallen]]
  let elsewhere ← n.wallet #["getnewaddress"]
  for _ in [0:2] do discard <| n.cli #["generateblock", elsewhere, "[]"]
  n.waitFilterIndex
  let again ← waitLock ivy id 60_000 (·.phase == .signed)
  check "locks: its block gone, the lock is signed again, with the same spend" (again.phase == .signed && again.spendTxid == signed.spendTxid) (showLock again)
  n.mine 1 mineAddr
  n.waitFilterIndex
  let back ← waitLock ivy id 60_000 (·.phase == .spent)
  check "locks: the next block has the spend again" (back.phase == .spent) (showLock back)

  -- 3. An older backup imported over the wallet: the lock is where it was, not where the backup had it.
  discard <| ivy.importBundle .regtest dirIvy middle
  let kept ← waitLock ivy id 30_000 (·.phase == .spent)
  check "locks: a backup from before the lock was paid, imported again, does not take the lock back" (kept.phase == .spent && kept.spendTxid == signed.spendTxid) (showLock kept)
  let (reopened, _) ← syncUntil ivy 60_000 fun s p => p == .synced && s.balance == 5_000_000 - reviewed.fee - move.fee
  check "locks: and the wallet syncs to what it held" (reopened.balance == 5_000_000 - (reviewed.fee : Int) - move.fee) s!"{reopened.balance}"

  -- 4. The write of the signed spend fails: nothing is announced, and the search finds the same spend again.
  let (second, _) ← fundedLock n ivy 64 150_000 mineAddr
  let control := s!"{dir}/ivy-faults.json"
  IO.FS.writeFile control "{\"faults\": [{\"id\": \"locks-save-1\", \"point\": \"locks.save\", \"times\": 1}]}"
  Faults.arm (some control)
  let quiet ← n.mempool
  let move2 ← ivy.previewLockMove second 1 none
  ivy.startLockMove move2
  let failed ← waitLock ivy second 120_000 fun l => l.failure.isSome || l.phase == .signed
  check "locks: a spend that cannot be saved is not kept" (failed.phase == .funded && failed.failure.any (·.startsWith "The spend could not be saved, so it was not announced")) (showLock failed)
  IO.sleep 1_500
  check "locks: and not announced" ((← n.mempool) == quiet) s!"{← n.mempool}"
  let resumed ← ivy.previewLockMove second 1 none
  check "locks: the search can be taken up again, for the same output" (resumed.resumes && resumed.destination == move2.destination && resumed.fee == move2.fee)
  ivy.startLockMove resumed
  let saved ← waitLock ivy second 120_000 fun l => l.phase == .signed
  check "locks: and this time the spend is kept and announced" (saved.phase == .signed && (← waitUntil 20_000 (do return (← n.mempool).contains saved.spendTxid))) (showLock saved)
  Faults.arm none

  -- 5. A search interrupted (paused) and taken up again: level 72, on one thread so that it lasts.
  let (third, _) ← fundedLock n ivy 72 150_000 mineAddr
  locks.threads.set (some 1)
  let move3 ← ivy.previewLockMove third 1 none
  ivy.startLockMove move3
  let running ← lockNamed ivy third
  check "locks: a search under way shows as one" (running.phase == .searching || running.phase == .signed) (showLock running)
  discard <| waitUntil 60_000 (do let l ← lockNamed ivy third; return l.tried > 0 || l.phase == .signed)
  ivy.pauseLockMove third
  let stopped ← lockNamed ivy third
  if stopped.phase == .signed then
    check "locks: the search was over before it could be interrupted" true
  else
    check "locks: paused, the lock saves its search checkpoint" (stopped.phase == .funded && stopped.interrupted && stopped.tried > 0) (showLock stopped)
    checkJournal "locks.searchPaused" ["id"] (field · "id" == third)
    locks.threads.set none
    let again3 ← ivy.previewLockMove third 1 none
    check "locks: it resumes for the output it was begun for" (again3.resumes && again3.destination == move3.destination && again3.receives == move3.receives)
    ivy.startLockMove again3
  locks.threads.set none
  let signed3 ← waitLock ivy third 300_000 fun l => l.phase == .signed || l.failure.isSome
  check "locks: the level 72 spend is found, kept and taken by the node"
    (signed3.phase == .signed && (← waitUntil 20_000 (do return (← n.mempool).contains signed3.spendTxid))) (showLock signed3)
  -- a search cancelled is forgotten: another fee can be chosen
  let (fourth, deposit4) ← fundedLock n ivy 72 150_000 mineAddr
  locks.threads.set (some 1)
  let move4 ← ivy.previewLockMove fourth 1 none
  ivy.startLockMove move4
  ivy.cancelLockMove fourth
  locks.threads.set none
  let cancelled ← lockNamed ivy fourth
  if cancelled.phase == .signed then check "locks: the search was over before it could be cancelled" true
  else
    check "locks: cancelled, the lock is funded and remembers no search" (cancelled.phase == .funded && !cancelled.interrupted) (showLock cancelled)
    let dearer ← ivy.previewLockMove fourth 1 (some 9_000)
    check "locks: and another fee can be reviewed" (!dearer.resumes && dearer.fee > move4.fee) s!"{dearer.fee} against {move4.fee}"

  -- 6. The deposit's block reorganised away, and back.
  let depositBlock ← n.height
  discard <| n.cli #["invalidateblock", ← n.cli #["getblockhash", toString depositBlock]]
  for _ in [0:2] do discard <| n.cli #["generateblock", elsewhere, "[]"]
  n.waitFilterIndex
  if cancelled.phase != .signed then
    let unpaid ← waitLock ivy fourth 60_000 (·.phase == .fresh)
    check "locks: its payment's block gone, the lock is not paid" (unpaid.phase == .fresh && unpaid.amount == 0) (showLock unpaid)
    check "locks: the payment waits in the node's mempool" ((← n.mempool).contains deposit4)
    n.mine 1 mineAddr
    n.waitFilterIndex
    let repaid ← waitLock ivy fourth 60_000 (·.phase == .funded)
    check "locks: confirmed again, it is funded again, and still this device's" (repaid.phase == .funded && repaid.amount == 150_000) (showLock repaid)

  -- 7. A lock another wallet paid waits for the person's word.
  let fifth ← ivy.createLock 64
  let fresh5 ← waitLock ivy fifth 60_000 (·.phase == .fresh)
  discard <| n.wallet #["sendtoaddress", fresh5.address, "0.002"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let inherited ← waitLock ivy fifth 60_000 (·.phase == .inherited)
  check "locks: paid by a payment this device did not make, the lock is inherited" (inherited.phase == .inherited && inherited.amount == 200_000) (showLock inherited)
  refusedWith "locks refused: an inherited lock moved out" (ivy.previewLockMove fifth 1 none)
    "This lock was paid by a payment this device did not make. Take it over first."
  ivy.takeOverLock fifth
  check "locks: taken over, it is funded and can be reviewed" ((← lockNamed ivy fifth).phase == .funded && (← attempt (ivy.previewLockMove fifth 1 none)).toOption.isSome)
  ivy.startLockMove (← ivy.previewLockMove fifth 1 none)
  let signed5 ← waitLock ivy fifth 120_000 fun l => l.phase == .signed || l.failure.isSome
  check "locks: and moved out: its spend is signed and with the node, in no block yet"
    (signed5.phase == .signed && (← waitUntil 20_000 (do return (← n.mempool).contains signed5.spendTxid))) (showLock signed5)

  -- 8. Another phone, from a backup older than every lock: it finds the locks by looking for them.
  let late ← ivy.exportBundle true
  let secretsJo ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (jo, _, _, _) ← Backend.realWithLocks (deps secretsJo "Jo")
  let dirJo := s!"{dir}/Jo/BTCSwift/regtest"
  IO.FS.createDirAll dirJo
  discard <| jo.openWallet .regtest dirJo
  jo.startNetworking settings
  discard <| jo.importBundle .regtest dirJo early
  check "locks: a phone restored from a backup older than the locks has none" (← jo.locksOverview).locks.isEmpty
  let watched ← jo.findLocks
  check "locks: it looks for the locks its key gives: five indexes at three levels" (watched == 15) s!"{watched}"
  let found ← waitUntil 90_000 do
    jo.syncNow
    let ls := (← jo.locksOverview).locks
    return ls.any (·.id == fifth) && ls.all (·.phase != .checking)
  let onJo := (← jo.locksOverview).locks
  check "locks: and finds every one that was paid: the spent ones as spent elsewhere, the others as inherited"
    (found && onJo.length == 5 && (onJo.find? (·.id == id)).any (·.phase == .spentElsewhere) &&
      (onJo.find? (·.id == fourth)).any (·.phase == .inherited) && (onJo.find? (·.id == fifth)).any (·.phase == .inherited))
    s!"{onJo.map showLock}"
  check "locks: looking again goes further, past the last one found" ((← jo.findLocks) == 15)
  -- and a phone restored from a backup that has the locks
  let secretsKit ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (kit, _, _, _) ← Backend.realWithLocks (deps secretsKit "Kit")
  let dirKit := s!"{dir}/Kit/BTCSwift/regtest"
  IO.FS.createDirAll dirKit
  discard <| kit.openWallet .regtest dirKit
  kit.startNetworking settings
  let (kitID, _) ← kit.importBundle .regtest dirKit late
  let onKit := (← kit.locksOverview).locks
  check "locks: a backup carries the locks: a signed one arrives signed with its spend, a funded one inherited, a spent one spent"
    ((onKit.find? (·.id == fifth)).any (fun l => l.phase == .signed && l.spendTxid == signed5.spendTxid) &&
      (onKit.find? (·.id == fourth)).any (·.phase == .inherited) && (onKit.find? (·.id == id)).any (·.phase == .spent))
    s!"{onKit.map showLock}"
  refusedWith "locks refused: a restored phone moving a lock out before it is taken over" (kit.previewLockMove fourth 1 none)
    "This lock was paid by a payment this device did not make. Take it over first."
  refusedWith "locks refused: a restored phone signing a lock that is signed" (kit.previewLockMove fifth 1 none)
    "That lock is not one that can be moved out now."
  check "locks: all the restored phone can do with the signed lock is announce its spend again"
    ((← attempt (kit.announceLock fifth)).toOption.isSome)
  jo.stopNetworking
  kit.stopNetworking
  -- a lock file that no longer verifies: nothing is shown or made, the file is left alone, and the wallet's
  -- backup is still made, without the locks
  let kitFile := System.FilePath.mk dirKit / Real.PqsbStore.fileName kitID
  let sealed ← IO.FS.readBinFile kitFile
  IO.FS.writeBinFile kitFile (sealed.set! (sealed.size - 2) (sealed.get! (sealed.size - 2) ^^^ 1))
  discard <| kit.openWallet .regtest dirKit
  let damaged ← kit.locksOverview
  check "locks: a lock file that does not verify shows no lock and says why"
    (damaged.locks.isEmpty && damaged.notice == some Real.PqsbStore.damagedMessage) s!"{damaged.notice}"
  refusedWith "locks refused: a lock made over a file that does not verify" (kit.createLock 64) Real.PqsbStore.damagedMessage
  check "locks: the file is left as it was found" ((← IO.FS.readBinFile kitFile).size == sealed.size)
  let without := ImportBundle.decode (← kit.exportBundle false)
  check "locks: the wallet's backup is still made, without the locks" ((without.toOption.map (·.locks.size)) == some 0)

  -- 9. CPFP child fee bump for a stuck signed lock spend (never re-signing the lock itself).
  let (sixth, _) ← fundedLock n ivy 64 200_000 mineAddr
  let move6 ← ivy.previewLockMove sixth 0 (some 1_000)
  check "locks: custom fee rate override succeeds at 1.00 sat/vB even with higher observed wallet rates"
    (move6.feeRateMilli == 1_000) s!"{reprStr move6}"
  refusedWith "locks refused: custom fee rate override below relay floor" (ivy.previewLockMove sixth 0 (some 500))
    "The fee rate is below what nodes relay."
  ivy.startLockMove move6
  let signed6 ← waitLock ivy sixth 120_000 fun l => l.phase == .signed || l.failure.isSome
  check "locks CPFP: low-fee signed spend enters mempool"
    (signed6.phase == .signed && (← waitUntil 20_000 (do return (← n.mempool).contains signed6.spendTxid))) (showLock signed6)
  refusedWith "locks CPFP refused: non-signed lock" (ivy.previewLockBump fourth 5_000)
    "Only a signed, unconfirmed lock spend can be bumped."
  refusedWith "locks CPFP refused: rate not higher than parent" (ivy.previewLockBump sixth 500)
    "Choose a fee rate above 1.00 sat/vB (requested 0.50 sat/vB)."
  match ← attempt (ivy.previewLockBump sixth 500_000) with
  | .ok _ => check "locks CPFP refused: rate exceeding lock output" false "accepted"
  | .error e =>
      let ok := e.startsWith s!"The lock's output ({satsText signed6.receives}) cannot pay a " &&
        e.endsWith "sats child fee and leave at least 330 sats."
      check "locks CPFP refused: rate exceeding lock output" ok e
  let bump1 ← ivy.previewLockBump sixth 5_000
  check "locks CPFP: preview sizes child and covers package fee rate"
    (bump1.parentTxid == signed6.spendTxid && bump1.parentVsize > 0 && bump1.childVsize == 111 &&
     !bump1.replacesChild && bump1.receives == signed6.receives - bump1.childFee &&
     (bump1.parentFee + bump1.childFee) * 1000 ≥ (bump1.parentVsize + bump1.childVsize) * 5_000) (reprStr bump1)
  refusedWith "locks CPFP refused: tampered review" (ivy.bumpLockFee { bump1 with childFee := bump1.childFee - 1 })
    "The available coins, fee, or change changed. Review the payment again before signing."
  let child1 ← ivy.bumpLockFee bump1
  let afterBump1 ← lockNamed ivy sixth
  check "locks CPFP: signed spend txid is untouched and child tx is in mempool"
    (afterBump1.phase == .signed && afterBump1.spendTxid == signed6.spendTxid &&
     afterBump1.childTxid == some child1 && afterBump1.childReceives == some bump1.receives &&
     afterBump1.effectiveRateMilli ≥ 5_000 &&
     (← waitUntil 20_000 (do return (← n.mempool).contains child1))) (reprStr afterBump1)
  let entry1 ← n.json #["getmempoolentry", child1]
  let depends1 := (entry1.getObjValAs? (Array String) "depends").toOption.getD #[]
  let ancSize1 := (entry1.getObjValAs? Nat "ancestorsize").toOption.getD 0
  check "locks CPFP: Core mempool links child to signed parent with package size"
    (depends1 == #[signed6.spendTxid] && ancSize1 == bump1.parentVsize + bump1.childVsize)
    s!"depends={depends1} ancSize={ancSize1}"
  -- Second CPFP bump replaces child1 via RBF while parent remains identical.
  refusedWith "locks CPFP refused: second bump below current package rate" (ivy.previewLockBump sixth 4_000)
    "Choose a fee rate above 5.00 sat/vB (requested 4.00 sat/vB)."
  let bump2 ← ivy.previewLockBump sixth 12_000
  check "locks CPFP: second preview marks replacesChild and increments fee"
    (bump2.replacesChild && bump2.childFee ≥ bump1.childFee + bump2.childVsize) (reprStr bump2)
  let child2 ← ivy.bumpLockFee bump2
  check "locks CPFP: second child replaces first in mempool while parent stays"
    (child2 != child1 && (← waitUntil 20_000 (do
      let mp ← n.mempool
      return mp.contains signed6.spendTxid && mp.contains child2 && !mp.contains child1))) s!"child1={child1} child2={child2}"
  let balBefore := (← ivy.snapshot).1.balance
  n.mine 1 mineAddr
  n.waitFilterIndex
  let spent6 ← waitLock ivy sixth 60_000 (·.phase == .spent)
  let (after6, _) ← syncUntil ivy 60_000 fun s p => p == .synced && s.balance == balBefore + bump2.receives
  check "locks CPFP: parent and child confirm together, lock is spent, wallet receives net of both fees"
    (spent6.phase == .spent && spent6.spendTxid == signed6.spendTxid && after6.balance == balBefore + bump2.receives)
    s!"phase={reprStr spent6.phase} bal={after6.balance} want={balBefore + bump2.receives}"

  -- 10. Deleted with locks that hold coins, the wallet leaves its lock file; it holds no secret.
  let file := System.FilePath.mk dirIvy / Real.PqsbStore.fileName ivyID
  check "locks: the lock file is the wallet's, in the network's directory" (← file.pathExists) file.toString
  let text ← IO.FS.readFile file
  check "locks: sealed, and with no private key in it"
    (text.startsWith "winnow-store-mac-v1 " && (text.splitOn "tprv").length == 1 && (text.splitOn "xprv").length == 1)
  ivy.stopNetworking
  ivy.deleteWallet
  check "locks: the wallet deleted, the file of its locks that still hold coins stays" (← file.pathExists)

/-- Locks on a chain as tall as a real one. Past block 1,000 a range scan must reach a filter checkpoint (a
multiple of 1,000) or begin at one, and a new wallet's first block and the tip seldom have one between them: the
look through the chain for a new lock is such a scan, and so is the look a lock is owed after the app was
closed. `pqsbFlow`'s chain is under 1,000 blocks, where that rule does not apply; 0.9.34 left a new lock
"Looking through the chain" on Signet for as long as its wallet's blocks held no checkpoint. -/
def tallLocksFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  -- a tip at x,650: a new wallet's first block is at most 500 below the tip, with no thousand between them
  let height ← n.height
  let tall := (height / 1_000 + 1) * 1_000 + 650
  n.mine (tall - height) mineAddr
  n.waitFilterIndex
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (lux, _, _, _) ← Backend.realWithLocks (deps secrets "Lux")
  let dirLux := s!"{dir}/Lux/BTCSwift/regtest"
  IO.FS.createDirAll dirLux
  discard <| lux.openWallet .regtest dirLux
  lux.startNetworking settings
  discard <| lux.createWallet .regtest dirLux
  let addr ← lux.receiveAddress false
  discard <| n.wallet #["sendtoaddress", addr, "0.05"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (start, _) ← syncUntil lux 120_000 fun s p => s.balance == 5_000_000 && p == .synced
  check "tall chain: Lux holds a coin" (start.balance == 5_000_000) s!"{start.balance}"
  let waiting (tag : String) : IO (List String) := do
    return ((← journalEvents.get).filterMap fun (who, name, _) =>
      if who == tag && name == "locks.catchUpWaiting" then some name else none).toList
  let id ← lux.createLock 64
  let fresh ← waitLock lux id 60_000 (·.phase == .fresh)
  check "tall chain: a new lock is looked for and found unused, with no checkpoint between the wallet's first block and the tip"
    (fresh.phase == .fresh && fresh.address.startsWith "bcrt1q") s!"{showLock fresh}, {fresh.checkNote}, tip {← n.height}"
  check "tall chain: and no look was refused on the way" (← waiting "Lux").isEmpty s!"{← waiting "Lux"}"
  let pay : SendInputs := { destination := fresh.address, amount := "150000", network := .regtest }
  let deposit := (← lux.sendPayment pay (← lux.previewSend pay)).txid
  check "tall chain: the deposit reaches the node" (← waitUntil 20_000 (do return (← n.mempool).contains deposit))
  lux.stopNetworking
  -- the app closed over a block: the lock is owed that block, a range of one with no checkpoint in it
  n.mine 1 mineAddr
  n.waitFilterIndex
  let (again, _, _, _) ← Backend.realWithLocks (deps secrets "Lux2")
  discard <| again.openWallet .regtest dirLux
  again.startNetworking settings
  let paid ← waitLock again id 60_000 (·.phase == .funded)
  check "tall chain: opened again a block later, the lock is found paid" (paid.phase == .funded && paid.amount == 150_000) (showLock paid)
  let second ← again.createLock 72
  let fresh2 ← waitLock again second 60_000 (·.phase == .fresh)
  check "tall chain: and a lock made then is looked for too" (fresh2.phase == .fresh) s!"{showLock fresh2}, {fresh2.checkNote}"
  n.mine 1 mineAddr
  n.waitFilterIndex
  discard <| waitLock again id 60_000 (·.confirmations == 2)
  check "tall chain: nothing the reopened app looked for was refused" (← waiting "Lux2").isEmpty s!"{← waiting "Lux2"}"
  again.stopNetworking

/-- What `openWallet` found, for a check's detail. -/
def bootText : BootResult → String
  | .opened id => s!"opened {id}" | .missing => "missing" | .damaged m => s!"damaged: {m}"

/-- A backup names the block its state stands on, and a restore checks it against its own chain: here the
block that confirmed a payment fell after the backup was made, so the restored wallet goes back below it,
holds the payment as unconfirmed rather than in a block this chain does not have, and finds it again where the
chain now confirms it. -/
def anchorFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let phone (name : String) : IO (Backend × String) := do
    let (b, _) ← Backend.realWithEnv (deps (← IO.mkRef ({} : Keys.InMemorySecrets)) name)
    let home := s!"{dir}/{name}/BTCSwift/regtest"
    IO.FS.createDirAll home
    discard <| b.openWallet .regtest home
    b.startNetworking settings
    return (b, home)
  let (a, aHome) ← phone "AnchorA"
  discard <| a.createWallet .regtest aHome
  let txid ← n.wallet #["sendtoaddress", ← a.receiveAddress false, "0.5"]
  n.mine 1 mineAddr
  let fallen ← n.height
  n.waitFilterIndex
  let (paid, _) ← syncUntil a 60_000 fun s p => (history? s txid).any (·.height == fallen) && p == .synced
  check "anchor: the payment confirmed" ((history? paid txid).any (·.height == fallen))
  let backup ← a.exportBundle true
  let named ← n.cli #["getblockhash", toString fallen]
  check "anchor: the backup names the block its state stands on" (match ImportBundle.decode backup with
    | .ok b => b.lastKnownHeight.toNat == fallen && b.lastKnownBlockHash == some named
    | .error _ => false) s!"{(ImportBundle.decode backup).toOption.map (·.lastKnownBlockHash)} vs {named}"
  a.stopNetworking
  -- the block falls; a heavier branch leaves the payment out
  discard <| n.cli #["invalidateblock", named]
  let elsewhere ← n.wallet #["getnewaddress"]
  for _ in [0:2] do discard <| n.cli #["generateblock", elsewhere, "[]"]
  n.waitFilterIndex
  let tip ← n.height
  let (b, bHome) ← phone "AnchorB"
  discard <| b.importBundle .regtest bHome backup
  -- the import's own forward scan leaves the network's scan at the tip before any pass has checked the anchor,
  -- and a pass of the loop it starts can hold `syncNow` off: the wait is for the wallet's own state, as the
  -- waits above and below are, and not for a scan height that is already there
  let (restored, _) ← syncUntil b 60_000 fun s p =>
    s.nextScanHeight == tip + 1 && p == .synced && (history? s txid).all (·.height == 0)
  checkJournal "sync.anchorMismatch" ["fork", "walletID"] (fun f => (field f "fork").toNat?.any (· < fallen))
    "the restore goes back below the fallen block"
  check "anchor: the restored wallet holds no coin from a block this chain does not have"
    (restored.balance == 0 && (history? restored txid).all (·.height == 0))
    s!"{restored.balance} sat, {(history? restored txid).map (·.height)}"
  -- the next block confirms the payment: the restored wallet finds it there
  n.mine 1 mineAddr
  let again ← n.height
  n.waitFilterIndex
  let (found, _) ← syncUntil b 60_000 fun s p => (history? s txid).any (·.height == again) && p == .synced
  check "anchor: it finds the payment where this chain confirms it"
    ((history? found txid).any (·.height == again) && found.balance == 50_000_000)
    s!"{(history? found txid).map (·.height)} vs {again}, {found.balance} sat"
  b.stopNetworking

/-- Writes through a wallet that is erased or replaced while they are on their way (`Deps.walletWriting` is the
moment a sync pass is about to write). A phone with a coin is copied to three phones; on each a block arrives and
`syncNow` scans it, and as the pass is about to write, the wallet is replaced by another wallet's backup (at the
scan height), or erased (at the scan height, and as the block's payment is applied). The pass's writes are
refused: an erased wallet's `wallet.json` does not come back, so the phone started again has no wallet rather
than the erased one again (its watch-only half, which opens without the key), and the replacing wallet stays the
one on disk, with no sync error from the old pass. -/
def oldWalletWritesFlow (dir : String) (n : Node) : IO Unit := do
  let settings := regtestSettings n
  let mineAddr ← n.wallet #["getnewaddress"]
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let writing ← IO.mkRef (none : Option (String × IO Unit))
  let fired ← IO.mkRef false
  -- each phone its own key store, so an erase on one leaves the next its key
  let stale (k : IO.Ref Keys.InMemorySecrets) : Real.Deps := { deps k "Stale" with walletWriting := fun what => do
    if let some (at_, act) ← writing.get then
      if what == at_ then
        writing.set none
        act
        fired.set true }
  let phone (name : String) : String := s!"{dir}/{name}/BTCSwift/regtest"
  -- another wallet's backup, its recovery phrase included
  let (o, _) ← Backend.realWithEnv (deps keys "StaleOther")
  IO.FS.createDirAll (phone "StaleOther")
  discard <| o.openWallet .regtest (phone "StaleOther")
  o.startNetworking settings
  let otherID ← o.createWallet .regtest (phone "StaleOther")
  let otherBackup ← o.exportBundle true
  o.stopNetworking
  -- the phone, with a coin
  let (a, _) ← Backend.realWithEnv (stale keys)
  IO.FS.createDirAll (phone "Stale")
  discard <| a.openWallet .regtest (phone "Stale")
  a.startNetworking settings
  let ownID ← a.createWallet .regtest (phone "Stale")
  discard <| n.wallet #["sendtoaddress", ← a.receiveAddress false, "0.5"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  discard <| syncUntil a 60_000 fun s p => s.balance == 50_000_000 && p == .synced
  a.stopNetworking
  -- one phone per change, from the same files: `change` runs as the pass is about to write `at_`
  let race (name at_ : String) (pay : Bool) (change : Backend → String → IO Unit) :
      IO (Backend × IO.Ref Keys.InMemorySecrets) := do
    let home := phone name
    copyDirectory (phone "Stale") home
    let k ← IO.mkRef (← keys.get)
    let (b, _) ← Backend.realWithEnv (stale k)
    discard <| b.openWallet .regtest home
    b.startNetworking settings
    discard <| syncUntil b 60_000 fun _ p => p == .synced
    fired.set false
    writing.set (some (at_, change b home))
    if pay then discard <| n.wallet #["sendtoaddress", ← b.receiveAddress false, "0.1"]
    n.mine 1 mineAddr
    n.waitFilterIndex
    let changed ← waitUntil 60_000 (do b.syncNow; fired.get)
    writing.set none
    check s!"stale writes, {name}: the wallet changed as the sync pass was about to write ({at_})" changed
    return (b, k)
  -- the same phone started again: its files and its key store
  let reopened (name : String) (k : IO.Ref Keys.InMemorySecrets) : IO BootResult := do
    let (r, _) ← Backend.realWithEnv (stale k)
    r.openWallet .regtest (phone name)
  -- another wallet's backup imported as the pass is about to record its scan height
  let imported ← IO.mkRef ""
  let (b, k) ← race "Replaced" "sync.recordScanHeight" false fun b home => do
    imported.set (← b.importBundle .regtest home otherBackup).1
  check "stale writes, Replaced: the other wallet is open" ((← imported.get) == otherID) (← imported.get)
  let (s, _) ← b.snapshot
  check "stale writes, Replaced: the old pass leaves the new wallet no sync error" s.lastSyncError.isNone
    (s.lastSyncError.getD "")
  b.stopNetworking
  let boot ← reopened "Replaced" k
  check s!"stale writes, Replaced: started again, the phone opens the other wallet, not {ownID}"
    (match boot with | .opened id => id == otherID | _ => false) (bootText boot)
  -- erased as the pass is about to record its scan height, and as it applies a payment
  for (name, at_, pay) in [("Erased", "sync.recordScanHeight", false), ("ErasedMidBlock", "sync.apply", true)] do
    let (b, k) ← race name at_ pay fun b _ => b.deleteWallet
    let (s, _) ← b.snapshot
    check s!"stale writes, {name}: the erased wallet's file does not come back"
      !(← (System.FilePath.mk (phone name) / "wallet.json").pathExists)
    check s!"stale writes, {name}: no sync error after the erase" s.lastSyncError.isNone (s.lastSyncError.getD "")
    b.stopNetworking
    let boot ← reopened name k
    check s!"stale writes, {name}: started again, the phone has no wallet to open (the erased one does not reappear)"
      (boot matches .missing) (bootText boot)

set_option maxRecDepth 4096 in
def flow (dir : String) (n : Node) : IO Unit := do
  say s!"node: bitcoind regtest pid {n.pid}, p2p {n.p2p}"
  discard <| n.cli #["createwallet", "w"]
  let mineAddr ← n.wallet #["getnewaddress"]
  n.mine 101 mineAddr
  n.waitFilterIndex
  let settings := regtestSettings n
  let keysA ← IO.mkRef ({} : Keys.InMemorySecrets)
  -- the phone's Ledger: the simulated device, seeded from 0xC3 (`Tests/Support/TestKeys.swift`'s third master)
  let (ledgerMaster, _) ← testSigner 0xC3
  let device ← IO.mkRef (Ledger.Simulator.new ledgerMaster .regtest)
  let (a, envA, msA) ← Backend.realWithMultisig (deps keysA) (Real.simulatedLedger device)
  let dirA := s!"{dir}/A/BTCSwift/regtest"
  IO.FS.createDirAll dirA
  -- 1. Boot with no wallet, networking, create.
  let boot ← a.openWallet .regtest dirA
  check "openWallet on an empty directory is missing" (boot matches .missing)
  a.startNetworking settings
  let walletID ← a.createWallet .regtest dirA
  let words ← a.revealMnemonic
  check "createWallet stores a wallet with 12 recovery words" (words.length == 12) s!"{words.length} words"
  let walletFile ← (System.FilePath.mk dirA / "wallet.json").pathExists
  check "wallet.json written, secret in the key store" (walletFile && (← keysA.get).size == 1)
  -- upstream 4228c6b: no phrase checklist; a new wallet, and one an earlier build left unfinished, open ready
  let readyBoot ← a.openWallet .regtest dirA
  check "a created wallet opens ready, without a phrase checklist" (readyBoot matches .opened _)
  let legacyFlag := System.FilePath.mk dirA / s!"backup-pending.{walletID}"
  IO.FS.writeFile legacyFlag ""
  let legacyBoot ← a.openWallet .regtest dirA
  check "a legacy unfinished checklist opens ready and is cleared" ((legacyBoot matches .opened _) && !(← legacyFlag.pathExists))
  a.startNetworking settings
  -- 2. Sync to the tip.
  let tip ← n.height
  let (s0, p0) ← syncUntil a 90_000 fun s p => s.tipHeight == tip && s.nextScanHeight == tip + 1 && p == .synced
  check "sync reaches the node's tip" (s0.tipHeight == tip && s0.nextScanHeight == tip + 1)
    s!"tip {s0.tipHeight}/{tip}, next scan {s0.nextScanHeight}, peers {s0.peerCount}, error {s0.lastSyncError}"
  check "phase is synced" (p0 == .synced) (showPhase p0)
  -- Core sends its (bucketed) relay floor as BIP133 feefilter, in sat/kvB: the app's milli-sat/vB.
  check "fee floor from the peer's feefilter" (match s0.feeFloorMilli with | some f => 0 < f && f ≤ 1000 | none => false)
    s!"{s0.feeFloorMilli}"
  routingAndBackground a envA n settings mineAddr
  -- 3. Receive and fund.
  let addr ← a.receiveAddress false
  check "receive address is a regtest taproot address" (addr.startsWith "bcrt1p") addr
  let again ← a.receiveAddress false
  check "the current receive address is peeked, not advanced" (again == addr)
  let fundTxid ← n.wallet #["sendtoaddress", addr, "1.0"]
  n.mine 1 mineAddr
  let fundHeight ← n.height
  n.waitFilterIndex
  let (s1, _) ← syncUntil a 60_000 fun s _ => s.balance == 100_000_000
  check "balance after funding" (s1.balance == 100_000_000 && s1.utxoCount == 1) s!"{s1.balance} sat, {s1.utxoCount} coin(s), error {s1.lastSyncError}"
  let fundRow := history? s1 fundTxid
  check "history has the funding payment, confirmed" (match fundRow with
    | some h => h.height == fundHeight && h.received == 100_000_000 && h.spent == 0
    | none => false) s!"{fundRow.map (·.height)}"
  check "history row carries its decoded outputs" (match fundRow.bind (·.outputs) with
    | some outs => outs.any fun o => o.address == some addr && o.amount == 100_000_000 && o.ownedByWallet
    | none => false)
  let fresh ← a.receiveAddress true
  check "a fresh receive address moves past a used one" (fresh != addr && fresh.startsWith "bcrt1p")
  -- 4. Fee rate and preview.
  let rate ← a.resolveFeeRate 1 none
  check "resolveFeeRate: the medium preset (no observed rates), above the floor" (rate == 5000) s!"{rate} milli-sat/vB"
  let dest ← n.wallet #["getnewaddress"]
  let amount : Nat := 25_000_000
  let inputs : SendInputs := { destination := dest, amount := toString amount, network := .regtest }
  let p ← a.previewSend inputs
  check "previewSend: amount, fee, one input, change" (p.amount == amount && p.fee > 0 && p.inputCount == 1 &&
    p.change == some (100_000_000 - amount - p.fee) && p.feeRateMilli == 5000) s!"fee {p.fee}, change {p.change}"
  check "previewSend: synced, so the locktime does not lag" (!p.locktimeLagsTip)
  -- the node's BIP133 feefilter, as the seat majority of the one configured seat (bitcoind rounds its floor)
  let (sFloor, _) ← a.snapshot
  check "fee floor: the node's feefilter, as the seat majority" (sFloor.feeFloorMilli.any (· > 0)) s!"{sFloor.feeFloorMilli}"
  -- A summary the review never produced is refused.
  let forged ← attempt (a.sendPayment inputs { p with fee := p.fee + 1 })
  check "sendPayment refuses a summary that was not reviewed" (match forged with
    | .error e => e == "The available coins, fee, or change changed. Review the payment again before signing." | _ => false)
  -- 5. Send.
  let txid := (← a.sendPayment inputs p).txid
  let inMempool ← waitUntil 20_000 (do return (← n.mempool).contains txid)
  check "sendPayment: the node's mempool holds the txid" inMempool txid
  let raw ← a.rawTransactionHex txid
  check "rawTransactionHex while pending" raw.isSome
  let (s2, _) ← a.snapshot
  check "pending send in history at height 0" (match history? s2 txid with
    | some h => h.height == 0 && h.fee == some p.fee | none => false)
  n.mine 1 mineAddr
  let sendHeight ← n.height
  n.waitFilterIndex
  let expected : Int := 100_000_000 - amount - p.fee
  let (s3, _) ← syncUntil a 60_000 fun s _ => (history? s txid).any (·.height > 0)
  check "send confirmed in history" ((history? s3 txid).any (·.height == sendHeight)) s!"{(history? s3 txid).map (·.height)}"
  check "balance = previous − amount − fee" (s3.balance == expected) s!"{s3.balance} vs {expected}"
  check "relay entry gone once confirmed" ((← a.rawTransactionHex txid).isNone)
  -- 6. Fee bump an unconfirmed send.
  let dest2 ← n.wallet #["getnewaddress"]
  let inputs2 : SendInputs := { destination := dest2, amount := "10000000", network := .regtest }
  let p2 ← a.previewSend inputs2
  let txid2 := (← a.sendPayment inputs2 p2).txid
  discard <| waitUntil 20_000 (do return (← n.mempool).contains txid2)
  let (s4, _) ← a.snapshot
  check "the unconfirmed send is fee-bumpable" (s4.feeBumpable.contains txid2)
  let (current, _) ← a.pendingFeeRate txid2
  check "pendingFeeRate of the send" (current ≥ 4900 && current ≤ 5100) s!"{current}"
  let bp ← a.previewFeeBump txid2 (current + 5000)
  check "previewFeeBump: a higher rate and fee" (bp.fee > p2.fee && bp.feeRateMilli > current) s!"fee {bp.fee}, rate {bp.feeRateMilli}"
  let replacement ← match ← attempt (a.bumpFee txid2 bp) with
    | .ok r => pure r
    | .error e => check "bumpFee" false e; pure ""
  let replaced ← waitUntil 20_000 (do
    let mp ← n.mempool
    return mp.contains replacement && !mp.contains txid2)
  check "bumpFee: the node accepted the replacement and dropped the original" (replacement != "" && replaced) replacement
  let relayed ← IO.mkRef (#[] : Array String)
  a.watchRelay replacement fun e => relayed.modify (·.push (match e with
    | .announced k => s!"announced {k}" | .requested p => s!"requested {p}" | .echoed p => s!"echoed {p}"
    | .feeFloorExceeded => "feeFloorExceeded" | .confirmed => "confirmed"))
  let (s5, _) ← a.snapshot
  check "history marks the original replaced" ((history? s5 txid2).any (·.replacedBy == some replacement))
  n.mine 1 mineAddr
  n.waitFilterIndex
  let expected2 : Int := expected - 10_000_000 - bp.fee
  let (s6, _) ← syncUntil a 60_000 fun s _ => (history? s replacement).any (·.height > 0)
  check "replacement confirmed; balance = previous − amount − replacement fee" (s6.balance == expected2 &&
    (history? s6 replacement).any (·.height > 0)) s!"{s6.balance} vs {expected2}"
  let confirmedEvent ← waitUntil 10_000 (do return (← relayed.get).contains "confirmed")
  check "watchRelay reports the confirmation" confirmedEvent s!"{← relayed.get}"
  -- 6b. A silent payment (BIP352) to a receiver this test holds the keys of.
  let code ← testReceiverCode
  let spInputs : SendInputs := { destination := code, amount := "150000", network := .regtest }
  let sp ← a.previewSend spInputs
  check "silent payment: the review knows it is one" (sp.silent && sp.destination == code && sp.amount == 150_000)
  let sent ← a.sendPayment spInputs sp
  discard <| waitUntil 20_000 (do return (← n.mempool).contains sent.txid)
  let spTx ← n.json #["getrawtransaction", sent.txid, "true"]
  let expectedScript ← testReceiverScript n spTx
  let paid := ((spTx.getObjValAs? (Array Json) "vout").toOption.getD #[]).any fun o =>
    ((o.getObjValD "scriptPubKey").getObjValAs? String "hex").toOption == some (hex expectedScript) &&
    (o.getObjValAs? Float "value").toOption == some 0.0015
  check "silent payment: the node's transaction pays the output the receiver finds" paid (hex expectedScript)
  check "silent payment: the receipt's address is that output's"
    (sent.derivedAddresses == [(AddressDecoder.address expectedScript .regtest).getD ""]) s!"{sent.derivedAddresses}"
  -- Core, told only the derived key, sees the coin once it is mined
  discard <| n.cli #["-named", "createwallet", "wallet_name=sp-watch", "disable_private_keys=true"]
  let desc ← n.json #["getdescriptorinfo", s!"rawtr({hex (expectedScript.extract 2 34)})"]
  let request := s!"[\{\"desc\":\"{(desc.getObjValAs? String "descriptor").toOption.getD ""}\",\"timestamp\":\"now\"}]"
  discard <| n.cli #["-rpcwallet=sp-watch", "importdescriptors", request]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let watched ← n.json #["-rpcwallet=sp-watch", "listunspent", "1"]
  check "silent payment: Core's watch-only wallet finds the coin"
    (((watched.getArr?).toOption.getD #[]).any fun u => (u.getObjValAs? String "txid").toOption == some sent.txid)
  let (s6b, _) ← syncUntil a 60_000 fun s _ => (history? s sent.txid).any (·.height > 0)
  check "silent payment: confirmed in the app's history" ((history? s6b sent.txid).any (·.height > 0))
  -- 7. The receive window sees a relayed payment.
  let watched ← a.receiveAddress false
  let seen ← IO.mkRef (#[] : Array (String × Int))
  -- a window on an earlier address first: the second call replaces it
  a.watchAddress addr fun t amt => seen.modify (·.push (t, amt))
  a.watchAddress watched fun t amt => seen.modify (·.push (t, amt))
  let incoming ← n.wallet #["sendtoaddress", watched, "0.001"]
  let sawIt ← waitUntil 45_000 (do return (← seen.get).any (·.1 == incoming))
  check "watchAddress: the mempool window reports the payment" sawIt
  a.stopWatchingAddress
  n.mine 1 mineAddr
  n.waitFilterIndex
  -- less the silent payment (6b) and its fee
  let expected3 := expected2 - 150_000 - sp.fee + 100_000
  let (s7, _) ← syncUntil a 60_000 fun s _ => s.balance == expected3
  check "the watched payment confirms" (s7.balance == expected3) s!"{s7.balance}"
  -- 7b. A person from a second phone's card (pay-to only: signer keys went with vaults).
  let keysBob ← IO.mkRef ({} : Keys.InMemorySecrets)
  let bob ← match ← (Wallet.create .regtest (inMemoryKeyStore keysBob)).run with
    | .ok w => pure w
    | .error e => throw (IO.userError s!"Wallet.create: {e.name}")
  let cardBob ← RecordsReal.RM.toIO (do return (← RecordsReal.ownPersonCard bob "Bob").serialized)
  let r0 ← a.records
  check "records: no people yet" r0.people.isEmpty
  let r1 ← a.addPerson "Bob" (some cardBob) (some .supplied) none none
  check "addPerson Bob from his card: paid at fresh addresses"
    ((r1.people.find? (·.name == "Bob")).any (·.payTo == some true))
  -- 7c. A 2-of-2 multisig account with another signer's key, funded, spent and confirmed.
  let ms ← multisigFlow n a msA mineAddr
  -- 7d. A Ledger: paired 2-of-2 and a 2-of-3 with recovery, registered, addresses verified, both funded,
  -- each spend signed by the phone and the Ledger, broadcast and confirmed.
  let ledgerIDs ← ledgerFlow n a msA device mineAddr
  -- 7e. A reorg under a send and the account's coin.
  let ms : MultisigResult := { ms with balance := ← reorgFlow n a dirA ms.id ms.firstAddress mineAddr }
  -- 8. Export, and import into a fresh directory (the wallet as exported: it paid the account in 7c, and a
  -- payment it just sent is still unconfirmed).
  let pendingInputs : SendInputs := { destination := ← n.wallet #["getnewaddress"], amount := "1000000", network := .regtest }
  let pendingTxid := (← a.sendPayment pendingInputs (← a.previewSend pendingInputs)).txid
  check "a payment pending at export" (← waitUntil 20_000 (do return (← n.mempool).contains pendingTxid))
  let (sExported, _) ← a.snapshot
  let bundle ← a.exportBundle false
  check "exportBundle carries the pending payment with the coins it spends" (match ImportBundle.decode bundle with
    | .ok b => b.pendingSends.size == 1 && b.pendingSends.all (fun p =>
        (Winnow.Transaction.decode p.rawTransaction).toOption.any (fun t => Winnow.displayHex t.txid == pendingTxid) && !p.selected.isEmpty)
    | .error _ => false)
  check "exportBundle (watch-only)" ((bundle.splitOn "\"regtest\"").length > 1 && (bundle.splitOn "mnemonic").length == 1)
  check "exportBundle carries the multisig accounts, the Ledger's registrations with them" (match ImportBundle.decode bundle with
    | .ok b => match b.vaults with
      | some vs => vs.map (·.id) == #[ms.id] ++ ledgerIDs && (vs.filter (·.ledger.isSome)).size == 2
      | none => false
    | .error _ => false)
  -- A bundle from the shared-account Winnow (accounts under "vaults") is refused, not restored without them.
  -- a well-formed account record as the shared-account Winnow wrote it (a MuSig2 account: upstream refuses
  -- it with unsupportedWalletData; a malformed record would be a decoding error there)
  let account := "{\"id\":\"q9x7v2kd\",\"name\":\"Joint\",\"descriptor\":\"tr(musig([a1b2c3d4/86'/1'/0']tpubA,[0badcafe/86'/1'/0']tpubB)/<0;1>/*)#q9x7v2kd\"," ++
    "\"createdAtHeight\":100,\"nextReceiveIndex\":0,\"nextChangeIndex\":0,\"utxos\":[]}"
  let withAccounts := "{\"vaults\":[" ++ account ++ "]," ++ (bundle.drop 1).toString
  let emptyAccounts := "{\"vaults\":[]," ++ (bundle.drop 1).toString
  check "ImportBundle: an empty accounts list decodes" ((ImportBundle.decode emptyAccounts) matches .ok _)
  check "ImportBundle: accounts are refused (unsupportedWalletData)"
    (match ImportBundle.decode withAccounts with | .error (.wallet .unsupportedWalletData) => true | _ => false)
  let keysB ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (bImp, envB) ← Backend.realWithEnv (deps keysB "B")
  let dirB := s!"{dir}/B/BTCSwift/regtest"
  IO.FS.createDirAll dirB
  discard <| bImp.openWallet .regtest dirB
  bImp.startNetworking settings
  let refused ← attempt (bImp.importBundle .regtest dirB withAccounts)
  check "importBundle refuses a bundle with accounts, with unsupportedWalletData's text"
    (match refused with | .error e => toString e == WalletError.unsupportedWalletData.description | _ => false)
    (match refused with | .error e => toString e | .ok _ => "imported")
  let (_, report) ← bImp.importBundle .regtest dirB bundle
  say s!"  import report: {report.replace "\n" " | "}"
  let (sb, _) ← bImp.snapshot
  check "importBundle reproduces the balance" (sb.balance == sExported.balance && sb.utxoCount == sExported.utxoCount)
    s!"{sb.balance} vs {sExported.balance}"
  check "import report: scanned and confirmed every claim" (report.startsWith "Scanned from block" &&
    (report.splitOn "Claimed but spent since: 0").length > 1)
  check "importBundle: the pending payment is in history, unconfirmed" ((history? sb pendingTxid).any (·.height == 0))
  check "importBundle: the pending payment is handed to the relay" ((← bImp.rawTransactionHex pendingTxid).isSome)
  -- a pending payment whose coins are not its inputs is refused
  let forgedPending := match ImportBundle.decode bundle with
    | .ok b =>
      let forged : ImportBundle := { b with pendingSends := b.pendingSends.map fun (p : Winnow.PendingSend) => { p with selected := p.selected.extract 1 p.selected.size } }
      some forged.serialized
    | .error _ => none
  let keysF ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (fImp, _) ← Backend.realWithEnv (deps keysF "F")
  let dirF := s!"{dir}/F/BTCSwift/regtest"
  IO.FS.createDirAll dirF
  discard <| fImp.openWallet .regtest dirF
  let forgedResult ← attempt (fImp.importBundle .regtest dirF (forgedPending.getD ""))
  check "importBundle refuses a pending payment whose coins are not its inputs"
    (match forgedResult with | .error e => toString e == (WalletError.invalidBundle "pending payment: its coins are not its inputs").description | _ => false)
    (match forgedResult with | .error e => toString e | .ok _ => "imported")
  let restored := (← bImp.multisigOverview).accounts.find? (·.id == ms.id)
  check "importBundle restores the multisig account with its balance" ((restored.map (·.balance)) == some ms.balance)
    s!"{restored.map (·.balance)} vs {ms.balance}"
  bImp.stopNetworking
  -- 9. Stop networking: nothing keeps running.
  a.stopNetworking
  -- Direct routing, networking stopped
  let quiet ← waitUntil 5_000 (do
    return (← envA.diagnostics).liveLoops == 0 && (← envB.diagnostics).liveLoops == 0)
  check "stopNetworking: no loop thread left" quiet s!"{repr (← envA.diagnostics)}"
  let (sStop, pStop) ← a.snapshot
  check "after stop: no stack, idle, no peers" (pStop == .idle && sStop.peerCount == 0 && !(← envA.diagnostics).hasStack)
  let gone ← waitUntil 5_000 (do return (← n.winnowPeers) == 0)
  check "after stop: the node has no Winnow peer" gone
  let headersBefore ← IO.FS.readBinFile (System.FilePath.mk dirA / "headers.bin")
  let filtersBefore ← IO.FS.readBinFile (System.FilePath.mk dirA / "filters.json")
  let walletBefore ← IO.FS.readBinFile (System.FilePath.mk dirA / "wallet.json")
  let d0 ← envA.diagnostics
  n.mine 2 mineAddr
  -- long enough for two phase ticks (1 s each) and a sync pass, had the loop kept running
  IO.sleep 2_500
  let d1 ← envA.diagnostics
  check "after stop: no sync pass and no phase tick while blocks arrive"
    (d1.syncPasses == d0.syncPasses && d1.phaseTicks == d0.phaseTicks && !d1.syncing) s!"{repr d0} → {repr d1}"
  check "after stop: still no Winnow peer (no reconnect)" ((← n.winnowPeers) == 0)
  check "after stop: headers.bin, filters.json, wallet.json unchanged"
    (headersBefore == (← IO.FS.readBinFile (System.FilePath.mk dirA / "headers.bin")) &&
     filtersBefore == (← IO.FS.readBinFile (System.FilePath.mk dirA / "filters.json")) &&
     walletBefore == (← IO.FS.readBinFile (System.FilePath.mk dirA / "wallet.json")))
  let late ← attempt a.syncNow
  let d2 ← envA.diagnostics
  check "after stop: syncNow without a stack does nothing" (late matches .ok _ && d2.syncPasses == d1.syncPasses)
  -- 9b. A rollback a crash interrupted (`resumeInterruptedRollback`, #38): with the node's networking off, so
  -- no scan can redo it, a marker below a confirmed send's block is replayed when networking starts, before
  -- anything scans; then the node comes back and the send confirms again in its block.
  let relayFile := System.FilePath.mk dirA / "broadcast.json"
  let marker := System.FilePath.mk dirA / Real.rollbackMarkerName
  let tombstones : IO (Array (ByteArray × Option UInt32)) := do
    match TxBroadcaster.decodeStore (← IO.FS.readBinFile relayFile) (← wallTime) with
    | .ok p => return p.toArray.map fun (t, e) => (t, e.confirmedAtHeight)
    | .error _ => return #[]
  let held := (← tombstones).filterMap (fun (t, h) => h.map (t, ·)) |>.qsort (·.2 > ·.2)
  let some (heldTxid, heldAt) := held[0]? | throw (IO.userError "no confirmed send held in broadcast.json")
  discard <| n.cli #["setnetworkactive", "false"]
  IO.FS.writeFile marker (toString (heldAt - 1))
  a.startNetworking settings
  let replayed ← waitUntil 10_000 (do return !(← marker.pathExists))
  let afterReplay ← tombstones
  a.stopNetworking
  discard <| n.cli #["setnetworkactive", "true"]
  check "an interrupted rollback is replayed on start: the marker cleared, the send in the fallen block pending again"
    (replayed && afterReplay.contains (heldTxid, none)) s!"{Winnow.displayHex heldTxid} at {heldAt}: {afterReplay.map (·.2)}"
  discard <| waitUntil 5_000 (do return (← envA.diagnostics).liveLoops == 0)
  a.startNetworking settings
  let tipBack ← n.height
  let reconfirmed ← waitUntil 60_000 (do a.syncNow; return (← tombstones).contains (heldTxid, some heldAt))
  let (sBack, _) ← syncUntil a 30_000 fun s _ => s.nextScanHeight == tipBack + 1
  check "after the replay: the send confirms again in its block, the scan back at the tip"
    (reconfirmed && sBack.nextScanHeight == tipBack + 1) s!"relay {(← tombstones).map (·.2)}, next scan {sBack.nextScanHeight}, tip {tipBack}"
  a.stopNetworking
  discard <| waitUntil 5_000 (do return (← envA.diagnostics).liveLoops == 0)
  -- 10. Open the wallet again from disk (a new backend, the same key store).
  let (c, envC) ← Backend.realWithEnv (deps keysA "C")
  let reopened ← c.openWallet .regtest dirA
  let (sc, _) ← c.snapshot
  check "openWallet from disk: same wallet, same balance and history" (match reopened with
    | .opened _ => sc.balance == sExported.balance && sc.history.length == sExported.history.length | _ => false) s!"{sc.balance}"
  let words2 ← c.revealMnemonic
  check "revealMnemonic reads the same words back" (words2 == words)
  c.deleteWallet
  -- AppModel deletes the wallet's key only; the records' store keys stay (as in the Keychain)
  check "deleteWallet removes the wallet key and wallet.json" ((← keysA.get).keys.all (·.startsWith "store-key.") &&
    !(← (System.FilePath.mk dirA / "wallet.json").pathExists))
  let afterDelete ← c.openWallet .regtest dirA
  check "after deleteWallet the directory opens as missing" (afterDelete matches .missing)
  check "no loop thread in the reopened backend" ((← envC.diagnostics).liveLoops == 0)
  -- 11. The journal: the events AppModel writes, with its field names and value formats.
  checkJournal "wallet.created" ["walletID", "height", "headersContinueInBackground"]
    (fun f => field f "walletID" == walletID && (field f "height").toNat?.isSome && field f "headersContinueInBackground" == "true")
  checkJournal "import.onboardingCompleted" ["walletID"] (field · "walletID" == walletID) "creation finishes onboarding by itself"
  checkJournal "background.completed" ["complete"] (field · "complete" == "true")
  checkJournal "wallet.ready" ["walletID", "balance", "utxoCount", "historyCount", "nextScanHeight"]
    (fun f => field f "walletID" == walletID && field f "balance" == "0")
  let receives ← journaled "address.receive"
  checkJournal "address.receive" ["address"] (field · "address" == addr)
  check "journal: address.receive once per current-address peek, never for New address" (receives.size == 3) s!"{receives.size}"
  checkJournal "transaction.broadcast" ["txid", "raw"] (fun f => field f "txid" == txid && rawIsTxid (field f "raw") txid)
  check "journal: every transaction.broadcast raw decodes to its txid"
    ((← journaled "transaction.broadcast").all fun (_, f) => rawIsTxid (field f "raw") (field f "txid"))
  checkJournal "transaction.sent" ["txid", "raw", "silent", "silentOutputs"]
    (fun f => field f "txid" == txid && rawIsTxid (field f "raw") txid && field f "silent" == "false" && field f "silentOutputs" == "")
    "its raw decodes to the sent txid; not a silent payment"
  check "journal: the silent payment's transaction.sent names its derived output"
    ((← journaled "transaction.sent").any fun (_, f) => field f "silent" == "true" && (field f "silentOutputs").startsWith "5120")
  checkJournal "transaction.replaced" ["original", "replacement", "raw"]
    (fun f => field f "original" == txid2 && field f "replacement" == replacement && rawIsTxid (field f "raw") replacement)
  checkJournal "person.added" ["name", "payToKind"]
    (fun f => field f "name" == "Bob" && field f "payToKind" == "descriptor")
  checkJournal "wallet.exported" ["bundleVersion", "seedBearing", "lastKnownHeight", "utxoCount", "historyCount"]
    (fun f => field f "seedBearing" == "false" && field f "bundleVersion" == "2")
  checkJournal "import.started" ["bundleVersion", "seedBearing", "lastKnownHeight", "utxoCount", "historyCount"]
    (fun f => field f "seedBearing" == "false")
  checkJournal "import.verified" ["scannedFromHeight", "scannedToHeight", "matchesBundle", "confirmedUTXOCount",
      "spentSinceBundleCount", "discoveredUTXOCount", "balance", "utxoCount", "historyCount", "nextScanHeight"]
    (fun f => field f "matchesBundle" == "true" && field f "balance" == toString sExported.balance && field f "spentSinceBundleCount" == "0")
  -- B imports; F starts an import of a forged pending payment, which is refused before anything verifies
  check "journal: import events come from the importing backends"
    ((← journaled "import.started").all (fun e => e.1 == "B" || e.1 == "F") && (← journaled "import.verified").all (·.1 == "B"))
  check "journal: no import.verificationWaiting (the import verified)" (← journaled "import.verificationWaiting").isEmpty
  checkJournal "wallet.destroyed" ["walletID"] (field · "walletID" == walletID)
  checkJournal "multisig.accountAdded" ["id", "descriptor", "height", "firstAddress"]
    (fun f => field f "id" == ms.id && field f "firstAddress" == ms.firstAddress && (field f "height").toNat?.isSome)
  for stage in ["multisig-created", "multisig-signed", "multisig-combined"] do
    checkJournal "psbt.generated" ["stage", "base64", "inputCount", "outputCount"]
      (fun f => field f "stage" == stage && field f "inputCount" == "1" && field f "outputCount" == "2") stage
  checkJournal "multisig.spendBroadcast" ["id", "txid"] (fun f => field f "id" == ms.id && field f "txid" == ms.txid)
  checkJournal "signer.ledgerPaired" ["id", "fingerprint"] (fun f => (field f "fingerprint").length == 8)
  checkJournal "multisig.ledgerRegistered" ["id"] (fun f => ledgerIDs.contains (field f "id"))
  let registered ← journaled "multisig.ledgerRegistered"
  check "journal: multisig.ledgerRegistered for both Ledger accounts" (ledgerIDs.all fun id => registered.any (field ·.2 "id" == id))
  checkJournal "psbt.generated" ["stage", "base64", "inputCount", "outputCount"]
    (fun f => field f "stage" == "multisig-ledger-signed") "multisig-ledger-signed"
  check "journal: the multisig spend's transaction.broadcast raw decodes to its txid"
    ((← journaled "transaction.broadcast").any fun (_, f) => field f "txid" == ms.txid && rawIsTxid (field f "raw") ms.txid)
  checkJournal "peers.status" ["connected", "target", "dialing", "exhausted", "peers", "rejected"]
    (fun f => field f "connected" == "1" && field f "dialing" ∈ ["true", "false"] && (field f "peers").startsWith "127.0.0.1:")
  checkJournal "wallet.snapshot" ["walletID", "balance", "utxoCount", "historyCount", "nextScanHeight", "tipHeight",
      "peerCount", "confirmedTransactions", "pendingTransactions", "replacements"]
    (fun f => field f "walletID" == walletID && ((field f "confirmedTransactions").splitOn s!"{txid}@{sendHeight}").length > 1 &&
       ((field f "replacements").splitOn s!"{txid2}>{replacement}").length > 1)
  let deduped (name : String) : IO Bool := do
    let es ← journaled name
    return ["A", "B", "C"].all fun tag =>
      let fs := (es.filter (·.1 == tag)).map (·.2)
      (List.range (fs.size - 1)).all fun i => fs[i]! != fs[i + 1]!
  check "journal: peers.status and wallet.snapshot are journaled only when they change"
    ((← deduped "peers.status") && (← deduped "wallet.snapshot"))
  let phrase := " ".intercalate words
  check "journal: no field carries the recovery phrase"
    ((← journalEvents.get).all fun (_, _, f) => f.all fun (_, v) => (v.splitOn phrase).length == 1)

/-- `backend-test --fixture <dir>`: a regtest node left running (for driving the iOS app against it) and a
funded wallet's watch-only backup at `<dir>/bundle.json`; prints the node's pid and ports. -/
def fixture (dir : String) : IO UInt32 := do
  IO.FS.createDirAll dir
  let n ← startNode dir
  discard <| n.cli #["createwallet", "w"]
  let mineAddr ← n.wallet #["getnewaddress"]
  n.mine 101 mineAddr
  n.waitFilterIndex
  let keys ← IO.mkRef ({} : Keys.InMemorySecrets)
  let (a, _) ← Backend.realWithEnv (deps keys)
  let wdir := s!"{dir}/wallet/regtest"
  IO.FS.createDirAll wdir
  discard <| a.openWallet .regtest wdir
  a.startNetworking (regtestSettings n)
  discard <| a.createWallet .regtest wdir
  a.finishOnboarding
  let addr ← a.receiveAddress false
  discard <| n.wallet #["sendtoaddress", addr, "0.5"]
  n.mine 1 mineAddr
  n.waitFilterIndex
  let tip ← n.height
  let (s, _) ← syncUntil a 90_000 fun s _ => s.tipHeight == tip && s.balance > 0
  IO.FS.writeFile s!"{dir}/bundle.json" (← a.exportBundle false)
  -- with the recovery phrase: imported, it can spend (the UI test's normal-mode send)
  IO.FS.writeFile s!"{dir}/bundle-seed.json" (← a.exportBundle true)
  IO.FS.writeFile s!"{dir}/fixture.json"
    s!"\{\"p2p\": {n.p2p}, \"rpc\": {n.rpc}, \"pid\": {n.pid}, \"datadir\": \"{n.datadir}\"}"
  a.stopNetworking
  say s!"fixture: node pid {n.pid} p2p {n.p2p} rpc {n.rpc} datadir {n.datadir}; wallet balance {s.balance} at {tip}"
  return 0

def main (args : List String) : IO UInt32 := do
  -- Exit at once: the app's peer pools leave monitor tasks that sleep 30 s between checks, and the runtime
  -- waits for every task before the process ends (the UI journeys wait for the fixture).
  if let ["--fixture", dir] := args then IO.Process.exit (← fixture dir).toUInt8
  -- for the UI journey: the test receiver's code, and the output it finds in a transaction on a fixture
  if let ["--sp-code"] := args then IO.println (← testReceiverCode); return 0
  -- the address a person card's code derives for payment `index` (the journeys' payer, who holds only the card)
  if let ["--card-address", card, index] := args then
    let address := do
      let payTo ← (← (PersonPaste.parse card .regtest).toOption).payTo
      unless payTo.isCard do none
      (payTo.addressAt index.toNat!.toUInt32 .regtest).toOption
    match address with
    | some a => IO.println a; return 0
    | none => IO.eprintln "not a person card with a test-network code"; return 1
  if let ["--sp-expected", datadir, rpc, txid] := args then
    let n ← Node.attach datadir rpc.toNat!.toUInt16
    IO.println (hex (← testReceiverScript n (← n.json #["getrawtransaction", txid, "true"])))
    return 0
  -- the locks' flow alone, which needs none of the others
  if let ["--locks"] := args then
    return ← runMain "backend-test" (progress := true) do
      let tmp ← IO.FS.createTempDir
      try withNode tmp.toString fun n => do
        discard <| n.cli #["createwallet", "w"]
        n.mine 101 (← n.wallet #["getnewaddress"])
        n.waitFilterIndex
        pqsbFlow tmp.toString n
      finally try IO.FS.removeDirAll tmp catch _ => pure ()
  -- and on a chain past block 1,000, where a range scan needs a filter checkpoint
  if let ["--locks-tall"] := args then
    return ← runMain "backend-test" (progress := true) do
      let tmp ← IO.FS.createTempDir
      try withNode tmp.toString fun n => do
        discard <| n.cli #["createwallet", "w"]
        n.mine 101 (← n.wallet #["getnewaddress"])
        n.waitFilterIndex
        tallLocksFlow tmp.toString n
      finally try IO.FS.removeDirAll tmp catch _ => pure ()
  runMain "backend-test" (progress := true) do
    let tmp ← IO.FS.createTempDir
    let dir := tmp.toString
    say s!"backend-test: work dir {dir}"
    try withNode dir fun n => do flow dir n; pqsbFlow dir n; segwitFlow dir n; devicesFlow dir n; walletsFlow dir n; anchorFlow dir n; headStartFlow dir n; heldKeysFlow dir n; accountDuringPassFlow dir n; peopleFlow dir n; cardFlow dir n; cardRestoreFlow dir n; oldPaymentFlow dir n; paymentRaceFlow dir n; oldWalletWritesFlow dir n; resetPeersFlow dir n; resetPeersFailureFlow dir n; retryPeersFlow dir n; refusalsFlow dir n; tallLocksFlow dir n
    finally try IO.FS.removeDirAll tmp catch _ => pure ()
