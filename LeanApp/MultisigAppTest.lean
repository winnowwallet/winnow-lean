import WinnowApp.Real
import WinnowApp.Signers
import WinnowApp.Payments
import WinnowApp.View
import WinnowApp.Main
import TestKit.Regtest
import LeanNative.Erase
import LeanNative.Json
import TestKit.Check
import TestKit.Fixtures
import AppTestNames

/-! `multisig-app-test`: upstream 1cf93fb's app-side multisig tests, ported.

* `AppTests/MultisigStoreTests.swift` (all 10 tests): sealed persistence, backups, and the coin bookkeeping
  the combined filter scan drives (payments, spends, conflicts, reorgs), against `MultisigStore`;
* `AppTests/MultisigAccountFlowTests.swift` without the Ledger: the builder (with another Winnow's key and a
  recovery path), a co-signer's spend signed on two phones with BIP326 sequences, the recovery path's age
  check, through `Backend.realWithMultisig` (`Real/Multisig.lean`) on wallets opened from
  disk with no network;
* Settings → Security → Hardware wallets and keys as a person uses it: a signer saved from pasted keys, opened, renamed and removed (one an
  account still uses among them), through the app's own `perform` on that backend;
* an account's own screens the same way: removal refused until every spend is in a block, joining from a pasted
  descriptor, a new address, the collection page and Discard, and removing members and keys in the builder.

Fixtures as `Tests/Support/TestKeys.swift` (masters from BIP39 over 16 repeated bytes: 0xA1, 0xB2, 0xC3;
0xD4 a recovery key; keys at m/86'/1'/0'). Exits 1 on any failure. -/

open Winnow WinnowApp WinnowApp.RecordsReal TestKit
open Tx (BitcoinNetwork)

instance : Describe RecordsError := ⟨(·.name), fun e => s!"{e.name}: {e.description}"⟩

/-! ## Fixtures -/

def signet : BitcoinNetwork := .signet

def twoOfTwo : IO MultisigAccount := do
  let keys ← ((← masters).extract 0 2).mapM keyExpression
  let d ← need "descriptor" (MultisigAccount.makeDescriptor 2 keys none signet)
  need "account" (MultisigAccount.make d signet)

def spk (a : MultisigAccount) (index : UInt32) (choice : Nat := 0) : IO ByteArray :=
  need "scriptPubKey" (a.scriptPubKey index choice)

def zeros (n : Nat) (b : UInt8 := 0) : ByteArray := ByteArray.mk (Array.replicate n b)

def coinbaseInput : Transaction.Input :=
  { previousOutput := ⟨zeros 32, 0xFFFF_FFFF⟩, scriptSig := ByteArray.mk #[0x01], sequence := 0xFFFF_FFFF }

def fakeMatch (height : UInt32) (txs : Array Transaction) : Net.BlockMatch :=
  let header : Net.BlockHeader := {
    version := 2, previousHash := zeros 32, merkleRoot := zeros 32 0xAA, time := 1_700_000_000 + height,
    bits := 0x207F_FFFF, nonce := 0, hash := .empty }
  -- a 32-byte hash, as a real block has (an entry's `blockHash` is coded as 32 bytes)
  { height, blockHash := zeros 32 (height % 251).toUInt8, block := { header := header, transactions := txs } }

/-- A block whose first transaction is a coinbase paying no one we watch. -/
def block (height : UInt32) (txs : Array Transaction) : Net.BlockMatch :=
  let coinbase : Transaction := {
    version := 1, inputs := #[coinbaseInput],
    outputs := #[{ value := 50, scriptPubKey := ByteArray.mk #[0x51] }], locktime := height }
  fakeMatch height (#[coinbase] ++ txs)

def spend (outpoints : Array Transaction.Outpoint) (outputs : Array Transaction.Output) : Transaction :=
  { version := 2, inputs := outpoints.map fun o => { previousOutput := o, scriptSig := .empty, sequence := 0xFFFF_FFFD },
    outputs, locktime := 0 }

def payment (script : ByteArray) (amount : Int64) (from_ : Transaction.Outpoint) (change : Option Transaction.Output := none) :
    Transaction :=
  spend #[from_] (#[{ value := amount, scriptPubKey := script }] ++ change.toArray)

/-- An outpoint of a transaction this store never saw. -/
def foreign (b : UInt8) : Transaction.Outpoint := ⟨zeros 32 b, 0⟩

def elsewhere : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0x77)

def coin (a : MultisigAccount) (amount : Int64) (height : UInt32 := 100) : IO WalletUTXO := do
  return { txid := zeros 32 0x5A, vout := 0, amount, scriptPubKey := ← spk a 0, chain := .receive, index := 0, height }

def recordOf (a : MultisigAccount) (coins : Array WalletUTXO) : MultisigAccountRecord :=
  { id := a.id, name := "Phone and desktop", descriptor := a.descriptor.serialized, createdAtHeight := 0,
    nextReceiveIndex := 1, allUtxos := coins }

def memoryKeys : IO StoreKeyVault := do return StoreKeyVault.inMemory (← IO.mkRef {})

initialize tempRoot : IO.Ref System.FilePath ← IO.mkRef (System.FilePath.mk ".")
initialize tempCount : IO.Ref Nat ← IO.mkRef 0

def tempFile (name : String) : IO System.FilePath := do
  let k ← tempCount.modifyGet fun n => (n, n + 1)
  let dir := (← tempRoot.get) / s!"t{k}"
  IO.FS.createDirAll dir
  return dir / name

/-- A store under test: the value, its keys, and the actor-like calls. -/
structure S where
  keys : StoreKeyVault
  ref : IO.Ref MultisigStore

def S.open (keys : StoreKeyVault) (path : Option System.FilePath) (network : BitcoinNetwork := signet) : IO (S × OpenResult) := do
  let (store, r) ← MultisigStore.configure keys path network
  return ({ keys, ref := ← IO.mkRef store }, r)

def S.step {α} (s : S) (f : MultisigStore → RM (MultisigStore × α)) : RM α := do
  let (next, a) ← f (← RM.io s.ref.get)
  RM.io (s.ref.set next)
  return a

def S.stepU (s : S) (f : MultisigStore → RM MultisigStore) : RM Unit := s.step fun st => do return (← f st, ())

def S.all (s : S) : IO (Array MultisigAccountRecord) := return (← s.ref.get).records
def S.fetch (s : S) (id : String) : IO MultisigAccountRecord := do
  let some r := (← s.ref.get).record? id | throw (IO.userError s!"no record {id}")
  return r
def S.add (s : S) (name : String) (a : MultisigAccount) (h : UInt32) : RM MultisigAccountRecord :=
  s.step fun st => st.add s.keys writeAtomically name a h
def S.restore (s : S) (rs : Array MultisigAccountRecord) : RM Unit := s.stepU fun st => st.restore s.keys writeAtomically rs
def S.apply (s : S) (m : Net.BlockMatch) (network : BitcoinNetwork := signet) : RM (Array ByteArray) :=
  s.step fun st => st.apply s.keys writeAtomically m network
def S.recordSpend (s : S) (id : String) (tx : Transaction) (ci : Option UInt32) (broadcastHeight : UInt32 := 0) : RM Bool :=
  s.step fun st => st.recordSpend s.keys writeAtomically id tx ci broadcastHeight
def S.applyPaying (s : S) (m : Net.BlockMatch) : RM (Array (String × UInt32)) :=
  s.step fun st => do
    let (next, _, paid) ← st.applyPaying s.keys writeAtomically m signet
    return (next, paid)
def S.setDraft (s : S) (id : String) (d : Option MultisigSpendDraft) : RM Unit :=
  s.stepU fun st => st.setDraft s.keys writeAtomically id d
def S.abandon (s : S) (id : String) (txid : ByteArray) : RM Unit :=
  s.stepU fun st => st.abandonSpend s.keys writeAtomically id txid
def S.rollBack (s : S) (fork : UInt32) : RM Unit := s.stepU fun st => st.rollBack s.keys writeAtomically fork
def S.backup (s : S) : RM (Array MultisigAccountRecord) := do (← RM.io s.ref.get).backupRecords
def S.watch (s : S) (network : BitcoinNetwork := signet) : RM (Array ByteArray) := s.step fun st => do
  let (scripts, next) ← st.watchScripts network
  return (next, scripts)

def unsealedPayloadOf (data : ByteArray) : ByteArray :=
  if !SealedStoreFile.isSealed data then data else
  match SealedStoreFile.firstNewline data with
  | some nl => data.extract (nl + 1) data.size
  | none => data

def unsealedPayload (path : System.FilePath) : IO ByteArray := do
  return unsealedPayloadOf (← IO.FS.readBinFile path)

def spentOf (r : MultisigAccountRecord) (o : Transaction.Outpoint) : Option SpentMarker :=
  (r.allUtxos.find? (·.outpoint == o)).bind (·.spent)

def marker (by_ : ByteArray) (h : Option UInt32) : Option SpentMarker := some { spentBy := by_, height := h }

/-! ## MultisigStoreTests -/

def testBackupPreservesAccountsAndRejectsChangedOwnership : IO Unit := do
  let keys ← memoryKeys
  let url ← tempFile "multisig.json"
  let a ← twoOfTwo
  let record := recordOf a #[← coin a 80_000]
  let (store, _) ← S.open keys (some url)
  need "restore" (store.restore #[record])
  let backup : ImportBundle := { network := "signet", lastKnownHeight := 100, vaults := some (← need "backup" store.backup) }
  let decoded ← needE "decode" unnamed (ImportBundle.decode backup.serialized)
  check "backup: the bundle carries the record" (decoded.vaults == some #[record])
  let (restarted, opened) ← S.open keys (some url)
  check "backup: the store reopens loaded" (opened == .loaded)
  check "backup: the same records" ((← restarted.all) == #[record])
  let changed := { record with allUtxos := record.allUtxos.modify 0 fun u => { u with scriptPubKey := ByteArray.mk #[0x51] } }
  refused "backup: a foreign coin is refused" (restarted.restore #[changed])
  check "backup: the refused restore changed nothing" ((← restarted.all) == #[record])
  let payload ← unsealedPayload url
  let onDisk := (String.fromUTF8? payload).bind fun t =>
    (SwiftJSON.decodeText t (SwiftJSON.asArray MultisigAccountRecord.ofJV)).toOption
  check "backup: the file holds exactly the record" (onDisk == some #[record])

/-- A backup carries what no block has taken yet, so a restored phone keeps waiting for it instead of
forgetting it (upstream inverted this test in #259). -/
def testBackupCarriesPendingAccountPayments : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) none
  let pending := recordOf a #[← coin a 80_000 0]
  need "restore" (store.restore #[pending])
  let backup ← need "backup" store.backup
  let bundle : ImportBundle := { network := "signet", lastKnownHeight := 100, vaults := some backup }
  let decoded ← needE "decode" unnamed (ImportBundle.decode bundle.serialized)
  check "the pending account snapshot round-trips through a bundle" (decoded.vaults == some #[pending])

def testPaymentsSpendsAndRollbacks : IO Unit := do
  let keys ← memoryKeys
  let url ← tempFile "multisig.json"
  let a ← twoOfTwo
  let (store, _) ← S.open keys (some url)
  let added ← need "add" (store.add "Shared" a 100)
  let initial ← need "watch" store.watch
  check "receive and change up to the gap limit" (initial.size == 2 * Wallet.gapLimit.toNat)
  let funding := payment (← spk a 0) 60_000 ⟨zeros 32 0x11, 0⟩
  discard <| need "apply 101" (store.apply (block 101 #[funding]))
  let later := payment (← spk a 2) 7_000 ⟨zeros 32 0x12, 0⟩
  discard <| need "apply 102" (store.apply (block 102 #[later]))
  let mut current ← store.fetch added.id
  check "payments: balance" (current.balance == 67_000) s!"{current.balance}"
  check "a payment at index 2 moves the frontier past it" (current.nextReceiveIndex == 3)
  check "no coinbase coin" (!current.utxos.any (·.isCoinbase))
  -- Our own spend, recorded at broadcast: the input is reserved and the change waits at height 0.
  let changeScript ← spk a 0 1
  let sp := payment elsewhere 40_000 ⟨funding.txid, 0⟩ (some { value := 19_000, scriptPubKey := changeScript })
  check "recordSpend touches the coin" (← need "recordSpend" (store.recordSpend added.id sp (some 0)))
  check "a repeated relay changes nothing" (!(← need "recordSpend again" (store.recordSpend added.id sp (some 0))))
  current ← store.fetch added.id
  check "spend recorded: balance" (current.balance == 26_000) s!"{current.balance}"
  check "spend recorded: change frontier" (current.nextChangeIndex == 1)
  -- The spend is in the history as pending, with its exact fee and breakdown, and its bytes are kept.
  match current.history.find? (·.txid == sp.txid) with
  | some e =>
    check "pending entry: height 0, spent, change received, exact fee"
      (e.height == 0 && e.spent == 60_000 && e.received == 19_000 && e.fee == some 1_000)
    check "pending entry: the breakdown" ((e.outputs.map (·.change)) == some #[1] &&
      (e.outputs.map (·.external.map (·.amount))) == some #[40_000])
  | none => check "the spend is in the history" false
  check "its bytes are kept" (current.inFlight.map (·.txid) == #[sp.txid] && current.inFlight[0]!.transaction.toOption == some sp)
  check "history order" (current.history.map (·.txid) == #[funding.txid, later.txid, sp.txid])
  check "a payment from elsewhere: received, no exact fee"
    (current.history[0]!.received == 60_000 && current.history[0]!.height == 101 && current.history[0]!.fee.isNone)
  check "a backup carries the pending spend" ((← need "backup" store.backup) == #[current])
  -- A reorg below the later payment drops it, with its entry, and keeps the in-flight spend's input reserved.
  need "rollBack 101" (store.rollBack 101)
  current ← store.fetch added.id
  check "rollback: balance" (current.balance == 19_000) s!"{current.balance}"
  check "a reorg never costs an address gap" (current.nextReceiveIndex == 3)
  check "rollback: the later payment's entry left" (current.history.map (·.txid) == #[funding.txid, sp.txid])
  -- The spend confirms in place; a reorg below it puts it back in flight and its entry re-pends.
  discard <| need "apply 103" (store.apply (block 103 #[sp]))
  current ← store.fetch added.id
  check "the spend's tombstone is heighted" ((spentOf current ⟨funding.txid, 0⟩).bind (·.height) == some 103)
  check "the change is confirmed" ((current.utxos.find? (·.txid == sp.txid)).map (·.height) == some 103)
  match current.history.find? (·.txid == sp.txid) with
  | some e =>
    check "confirmed in place: height, fee, the breakdown survives"
      (e.height == 103 && e.fee == some 1_000 && (e.outputs.map (·.change)) == some #[1])
  | none => check "confirmed in place" false
  check "confirmed in place, not appended again" (current.history.size == 2)
  check "bytes kept until the block is buried" (current.inFlight.map (·.txid) == #[sp.txid])
  need "rollBack 102" (store.rollBack 102)
  current ← store.fetch added.id
  check "the fallen spend is in flight again" (spentOf current ⟨funding.txid, 0⟩ == marker sp.txid none)
  check "and its change left" (current.balance == 0) s!"{current.balance}"
  check "its entry re-pended" (((current.history.find? (·.txid == sp.txid)).map (·.height)) == some 0)
  check "its bytes still kept" (current.inFlight.map (·.txid) == #[sp.txid])
  -- Buried deep enough, the bytes are no longer kept.
  discard <| need "apply 103 again" (store.apply (block 103 #[sp]))
  for h in [104:104 + MultisigStore.inFlightDepth.toNat] do
    discard <| need s!"apply {h}" (store.apply (block h.toUInt32 #[payment (ByteArray.mk #[0x51]) 1 (foreign h.toUInt8)]))
  current ← store.fetch added.id
  check "buried: no bytes kept" current.inFlight.isEmpty
  check "buried: the entry stays confirmed" (((current.history.find? (·.txid == sp.txid)).map (·.height)) == some 103)
  let (restarted, _) ← S.open keys (some url)
  check "reopened from disk: the same records" ((← restarted.all) == #[current])

def testARollbackKeepsTheInputsOfAFallenSpendReserved : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) (some (← tempFile "multisig.json"))
  let added ← need "add" (store.add "Shared" a 100)
  let funding := payment (← spk a 0) 60_000 (foreign 0x51)
  let other := payment (← spk a 1) 5_000 (foreign 0x52)
  discard <| need "apply 101" (store.apply (block 101 #[funding, other]))
  let fundingCoin : Transaction.Outpoint := ⟨funding.txid, 0⟩
  let sp := payment elsewhere 40_000 fundingCoin (some { value := 19_000, scriptPubKey := ← spk a 0 1 })
  discard <| need "recordSpend" (store.recordSpend added.id sp (some 0))
  discard <| need "apply 103" (store.apply (block 103 #[sp]))
  let mut current ← store.fetch added.id
  check "fallen spend: balance before" (current.balance == 24_000)
  need "rollBack" (store.rollBack 102)
  current ← store.fetch added.id
  check "fallen spend: in flight again" (spentOf current fundingCoin == marker sp.txid none)
  check "only the coin no spend holds can go into a new one" (current.utxos.map (·.outpoint) == #[⟨other.txid, 0⟩])
  check "the change left with its block" (current.balance == 5_000)
  let backup ← need "backup" store.backup
  check "a backup carries the reservation, so a restore cannot double-spend it"
    (((backup[0]?.bind fun r => r.allUtxos.find? (·.outpoint == fundingCoin)).bind (·.spent)) == marker sp.txid none)
  need "rollBack again" (store.rollBack 102)
  check "a rollback redone after a crash changes nothing" ((← store.fetch added.id) == current)
  let discarded ← need "apply 104" (store.apply (block 104 #[sp]))
  check "nothing discarded" discarded.isEmpty
  current ← store.fetch added.id
  check "the reservation takes its height" (spentOf current fundingCoin == marker sp.txid (some 104))
  check "and the change is back" (current.balance == 24_000)

def testARollbackKeepsAReservedCoinFromAFallenBlock : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) (some (← tempFile "multisig.json"))
  let added ← need "add" (store.add "Shared" a 100)
  let funding := payment (← spk a 0) 60_000 (foreign 0x61)
  discard <| need "apply 101" (store.apply (block 101 #[funding]))
  let first := payment elsewhere 40_000 ⟨funding.txid, 0⟩ (some { value := 19_000, scriptPubKey := ← spk a 0 1 })
  let changeCoin : Transaction.Outpoint := ⟨first.txid, 1⟩
  let second := payment elsewhere 18_000 changeCoin
  discard <| need "apply 103" (store.apply (block 103 #[first]))
  discard <| need "apply 104" (store.apply (block 104 #[second]))
  need "rollBack" (store.rollBack 102)
  let mut current ← store.fetch added.id
  match current.allUtxos.find? (·.outpoint == changeCoin) with
  | some kept =>
    check "the reserved row stays, not in a block yet" (kept.height == 0)
    check "reserved for the second spend" (kept.spent == marker second.txid none)
  | none => check "the reserved row stays" false
  check "reserved coin: balance 0" (current.balance == 0)
  discard <| need "apply 103 again" (store.apply (block 103 #[first]))
  current ← store.fetch added.id
  check "the change is re-heighted, not admitted twice"
    ((current.allUtxos.filter (·.outpoint == changeCoin)).map (·.height) == #[103])
  check "the change is still the second spend's" (current.balance == 0)
  discard <| need "apply 104 again" (store.apply (block 104 #[second]))
  current ← store.fetch added.id
  check "the second spend confirms" (spentOf current changeCoin == marker second.txid (some 104))
  check "nothing pending" (!current.allUtxos.any fun u => u.height == 0 || MultisigStore.isPending u)

def testZeroValueOutputIsIgnoredAndTheScanMovesOn : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) (some (← tempFile "multisig.json"))
  let added ← need "add" (store.add "Shared" a 100)
  let dust := spend #[foreign 0x21] #[{ value := 0, scriptPubKey := ← spk a 1 }, { value := 5_000, scriptPubKey := ← spk a 0 }]
  discard <| need "apply 101" (store.apply (block 101 #[dust]))
  let mut current ← store.fetch added.id
  check "the zero-value output is not a coin" (current.allUtxos.map (·.amount) == #[5_000])
  check "and does not use up its address" (current.nextReceiveIndex == 1)
  let later := payment (← spk a 1) 7_000 (foreign 0x22)
  discard <| need "apply 102" (store.apply (block 102 #[later]))
  current ← store.fetch added.id
  check "the scan moves on" (current.balance == 12_000 && current.nextReceiveIndex == 2)

def testALosingInFlightSpendReleasesItsCoinsAndDropsItsChange : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) (some (← tempFile "multisig.json"))
  let added ← need "add" (store.add "Shared" a 100)
  let first := payment (← spk a 0) 60_000 (foreign 0x31)
  let second := payment (← spk a 1) 30_000 (foreign 0x32)
  discard <| need "apply 101" (store.apply (block 101 #[first, second]))
  let firstCoin : Transaction.Outpoint := ⟨first.txid, 0⟩
  let secondCoin : Transaction.Outpoint := ⟨second.txid, 0⟩
  let ours := spend #[firstCoin, secondCoin] #[{ value := 70_000, scriptPubKey := elsewhere }, { value := 19_000, scriptPubKey := ← spk a 0 1 }]
  discard <| need "recordSpend ours" (store.recordSpend added.id ours (some 0))
  let chained := payment elsewhere 10_000 ⟨ours.txid, 1⟩ (some { value := 8_000, scriptPubKey := ← spk a 1 1 })
  discard <| need "recordSpend chained" (store.recordSpend added.id chained (some 1))
  let mut current ← store.fetch added.id
  check "losing spend: balance before" (current.balance == 8_000) s!"{current.balance}"
  let theirs := payment elsewhere 45_000 firstCoin (some { value := 14_000, scriptPubKey := ← spk a 0 1 })
  let discarded ← need "apply theirs" (store.apply (block 102 #[theirs]))
  check "the broadcaster stops relaying both" (discarded == #[ours.txid, chained.txid])
  current ← store.fetch added.id
  check "the winner holds the coin" (spentOf current firstCoin == marker theirs.txid (some 102))
  let live := current.utxos.map (·.outpoint)
  check "the coins left" (live.size == 2 && live.contains secondCoin && live.contains ⟨theirs.txid, 1⟩)
  check "losing spend: balance after" (current.balance == 44_000) s!"{current.balance}"
  check "the losing spends' outputs never existed" (!current.allUtxos.any fun u => u.txid == ours.txid || u.txid == chained.txid)
  check "nothing stays reserved" (!current.allUtxos.any MultisigStore.isPending)
  let entry (t : ByteArray) := current.history.find? (·.txid == t)
  check "the losing spend stays listed beside the one that took its coin" (((entry ours.txid).bind (·.replacedBy)) == some theirs.txid)
  check "the chained one too" (((entry chained.txid).bind (·.replacedBy)) == some theirs.txid)
  check "nothing is left to announce" current.inFlight.isEmpty
  check "the winner: spent and an exact fee" (((entry theirs.txid).map (·.spent)) == some 60_000 &&
    ((entry theirs.txid).bind (·.fee)) == some 1_000)
  need "rollBack 101" (store.rollBack 101)
  current ← store.fetch added.id
  check "the winner is back in flight" (spentOf current firstCoin == marker theirs.txid none)
  check "its change left with the block" (current.balance == 30_000) s!"{current.balance}"
  let beaten ← need "apply ours" (store.apply (block 102 #[ours]))
  check "ours beats it on the new branch" (beaten == #[theirs.txid])
  current ← store.fetch added.id
  check "ours confirmed: the change" (current.utxos.map (·.outpoint) == #[⟨ours.txid, 1⟩] && current.balance == 19_000)
  let entry (t : ByteArray) := current.history.find? (·.txid == t)
  check "ours won after all" (((entry ours.txid).bind (·.replacedBy)).isNone)
  check "theirs is now the replaced one" (((entry theirs.txid).bind (·.replacedBy)) == some ours.txid)

/-- A creator's PSBT for `sp`, as the draft a phone files. -/
def psbtFor (sp : Transaction) (coins : Array WalletUTXO) : IO PSBT :=
  needE "psbt" unnamed (PSBT.create sp
    (sp.inputs.map fun i =>
      let c := coins.find? (·.outpoint == i.previousOutput)
      ({ spentOutput := { amount := (c.map (·.amount)).getD 1, scriptPubKey := (c.map (·.scriptPubKey)).getD (ByteArray.mk #[0x51]) } } : PSBT.InputInfo))
    (sp.outputs.map fun _ => {}))

def draftFor (sp : Transaction) (coins : Array WalletUTXO) (height : UInt32) (person : Option String := none)
    (index : Option UInt32 := none) : IO MultisigSpendDraft := do
  needE "draft" unnamed (MultisigSpendDraft.ofPSBT (← psbtFor sp coins) height person index)

/-- A draft lives on the record until its coins are gone: this phone broadcasting it, a co-signer's
conflicting spend confirming, or a reorg taking a coin all drop it. A spend given up on frees its coins. -/
def testDraftsFollowTheirCoinsAndAnAbandonedSpendFreesThem : IO Unit := do
  let keys ← memoryKeys
  let url ← tempFile "multisig.json"
  let a ← twoOfTwo
  let (store, _) ← S.open keys (some url)
  let added ← need "add" (store.add "Shared" a 100)
  let funding := payment (← spk a 0) 60_000 (foreign 0x71)
  discard <| need "apply 101" (store.apply (block 101 #[funding]))
  let fundingCoin : Transaction.Outpoint := ⟨funding.txid, 0⟩
  let sp := payment elsewhere 40_000 fundingCoin (some { value := 19_000, scriptPubKey := ← spk a 0 1 })
  let coins := (← store.fetch added.id).allUtxos
  let draft ← draftFor sp coins 101 (some "bob") (some 3)
  check "a draft's text is BIP174 v0" (draft.psbtBase64.startsWith "cHNidP8BA") draft.psbtBase64
  -- Filed, read back from disk, and carried by a backup.
  need "setDraft" (store.setDraft added.id (some draft))
  check "filed" ((← store.fetch added.id).draft == some draft)
  let (restarted, _) ← S.open keys (some url)
  check "read back from disk" ((← restarted.fetch added.id).draft == some draft)
  check "carried by a backup" (((← need "backup" store.backup)[0]?.bind (·.draft)) == some draft)
  -- A draft of a coin the account does not hold is refused.
  let stranger ← draftFor (payment elsewhere 1 (foreign 0x72)) #[] 101
  refused "a draft of a foreign coin" (store.setDraft added.id (some stranger)) "invalidState"
  -- Broadcast: the draft is retired with the coin it spent...
  discard <| need "recordSpend" (store.recordSpend added.id sp (some 0) 102)
  let mut current ← store.fetch added.id
  check "broadcast: the draft retired" current.draft.isNone
  check "broadcast: the height kept" (current.inFlight.map (·.broadcastHeight) == #[102])
  -- ...and given up on, everything it took is back.
  need "abandon" (store.abandon added.id sp.txid)
  current ← store.fetch added.id
  check "given up: the coin is live" (current.utxos.map (·.outpoint) == #[fundingCoin] && current.balance == 60_000)
  check "given up: its entry and bytes gone" (current.history.map (·.txid) == #[funding.txid] && current.inFlight.isEmpty)
  refused "a confirmed transaction cannot be given up" (store.abandon added.id funding.txid) "invalidState"
  -- Filed again, then a co-signer's spend of the same coin confirms: the draft goes.
  need "setDraft again" (store.setDraft added.id (some draft))
  let theirs := payment elsewhere 50_000 fundingCoin
  let paid ← need "apply theirs" (store.applyPaying (block 103 #[theirs]))
  current ← store.fetch added.id
  check "a co-signer's other spend: the draft goes" current.draft.isNone
  check "a co-signer's other spend paid nobody of the draft" paid.isEmpty
  check "and is in the history" (current.history.map (·.txid) == #[funding.txid, theirs.txid])
  -- And one whose coin a reorg takes away goes with it.
  need "rollBack 102" (store.rollBack 102)
  let late := payment (← spk a 1) 9_000 (foreign 0x73)
  discard <| need "apply late" (store.apply (block 103 #[late]))
  let lateDraft ← draftFor (payment elsewhere 8_000 ⟨late.txid, 0⟩) (← store.fetch added.id).allUtxos 103
  need "setDraft late" (store.setDraft added.id (some lateDraft))
  need "rollBack 102 again" (store.rollBack 102)
  check "a reorg took its coin: the draft goes" (← store.fetch added.id).draft.isNone

/-- Fixed upstream bug 3: the person a draft pays has their address index advanced when the draft's own
transaction confirms, whoever broadcast it; a different spend of the coin pays nobody. -/
def testADraftConfirmedByACoSignerPaysItsPerson : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) none
  let added ← need "add" (store.add "Shared" a 100)
  let funding := payment (← spk a 0) 60_000 (foreign 0x81)
  discard <| need "apply 101" (store.apply (block 101 #[funding]))
  let fundingCoin : Transaction.Outpoint := ⟨funding.txid, 0⟩
  let sp := payment elsewhere 40_000 fundingCoin (some { value := 19_000, scriptPubKey := ← spk a 0 1 })
  need "setDraft" (store.setDraft added.id (some (← draftFor sp (← store.fetch added.id).allUtxos 101 (some "bob") (some 3))))
  -- the co-signer broadcast it (this phone never did): its block reaches this phone
  let paid ← need "apply" (store.applyPaying (block 102 #[sp]))
  check "the draft's own transaction confirming pays Bob at index 3" (paid == #[("bob", 3)])
  check "the draft is gone" (← store.fetch added.id).draft.isNone

def testLookaheadFindsPaymentsUpToTheGapLimitAhead : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) none
  let added ← need "add" (store.add "Shared" a 100)
  let last := Wallet.gapLimit - 1
  let watched ← need "watch" store.watch
  check "watches the last receive index" (watched.contains (← spk a last))
  check "watches the last change index" (watched.contains (← spk a last 1))
  check "not past the gap limit" (!watched.contains (← spk a Wallet.gapLimit))
  discard <| need "apply 101" (store.apply (block 101 #[payment (← spk a last) 9_000 (foreign 0x41)]))
  let mut current ← store.fetch added.id
  check "lookahead: the far payment" (current.balance == 9_000 && current.nextReceiveIndex == Wallet.gapLimit)
  let furthest := 2 * Wallet.gapLimit - 1
  let receive := payment (← spk a furthest) 3_000 (foreign 0x42)
  let toChange := payment (← spk a furthest 1) 2_000 (foreign 0x43)
  discard <| need "apply 102" (store.apply (block 102 #[receive, toChange]))
  current ← store.fetch added.id
  check "the window moved with the frontier" (current.balance == 14_000 &&
    current.nextReceiveIndex == 2 * Wallet.gapLimit && current.nextChangeIndex == 2 * Wallet.gapLimit)

def testTamperedUnsealedAndOversizedFilesAreRefusedAndKept : IO Unit := do
  let keys ← memoryKeys
  let url ← tempFile "multisig.json"
  let a ← twoOfTwo
  let (store, _) ← S.open keys (some url)
  discard <| need "add" (store.add "Shared" a 100)
  check "the file is sealed" (SealedStoreFile.isSealed (← IO.FS.readBinFile url))
  check "the key is established" (((← (keys.key "multisig.signet").run).toOption.join).isSome)
  -- One payload byte changed: the seal refuses it, and nothing is written.
  let bytes ← IO.FS.readBinFile url
  let some i := (List.range bytes.size).reverse.find? (bytes[·]! == 'S'.toNat.toUInt8) | throw (IO.userError "no S")
  let tamperedBytes := bytes.set! i 'T'.toNat.toUInt8
  IO.FS.writeBinFile url tamperedBytes
  let (tampered, r) ← S.open keys (some url)
  check "a tampered account file is not read" (r == .damaged MultisigStore.unverifiedStorageMessage)
  refused "a damaged store accepts no change" (tampered.add "Other" a 1) "damaged"
  check "the damaged file is left as it was" ((← IO.FS.readBinFile url) == tamperedBytes)
  -- A well-formed but unsealed file, on a phone that never sealed one.
  let planted ← tempFile "multisig.json"
  IO.FS.writeBinFile planted (MultisigStore.encode #[recordOf a #[]])
  let (_, r2) ← S.open (← memoryKeys) (some planted)
  check "an unsealed account file is not adopted" (r2 == .damaged MultisigStore.unverifiedStorageMessage)
  let oversized ← tempFile "multisig.json"
  let h ← IO.FS.Handle.mk oversized .write
  h.truncate
  h.write (zeros (MultisigStore.maximumFileBytes + 1))
  h.flush
  let (_, r3) ← S.open keys (some oversized)
  check "an oversized account file is not read" (r3 == .damaged MultisigStore.damagedStorageMessage)

/-- A vault over `inner` whose Keychain refuses every read while `locked` holds, as one does for an item kept
while the phone is unlocked, during a background launch with the phone locked. -/
def lockableKeys (inner : StoreKeyVault) (locked : IO.Ref Bool) : StoreKeyVault :=
  { inner with key := fun a => do
      if ← RM.io locked.get then throw (.keyVault (.keychain Keys.errSecInteractionNotAllowed))
      inner.key a }

/-- #92's second finding: an account file whose key cannot be read now is not an empty store, a scan never runs
without the accounts' scripts, and the file is read again once the key can be. -/
def testAnAccountFileWhoseKeyIsLockedIsReadAgainAndNeverScannedWithout : IO Unit := do
  let inner ← memoryKeys
  let locked ← IO.mkRef false
  let keys := lockableKeys inner locked
  let url ← tempFile "multisig.json"
  let a ← twoOfTwo
  let (store, _) ← S.open keys (some url)
  discard <| need "add" (store.add "Shared" a 100)
  let (open_, _) ← S.open keys (some url)
  let (wanted, _) ← need "watch scripts" ((← open_.ref.get).watchScripts signet)
  check "the account has scripts to watch" (!wanted.isEmpty)
  locked.set true
  let (opened, r) ← S.open keys (some url)
  check "a locked key opens as unavailable, not damaged" (r == .unavailable && !(← opened.ref.get).isDamaged)
  refused "a scan's scripts are refused while the file cannot be read" ((← opened.ref.get).watchScripts signet |>.map (·.1))
    "unavailable"
  refused "and so is a change" (opened.add "Other" a 1) "unavailable"
  -- the host reads it again on its next use, once the phone is unlocked
  let host ← MultisigHost.new keys
  host.configure signet (some url.parent.get!)
  check "the host's store is unavailable while locked, with no damage notice"
    ((← host.read).unavailable && (← host.notice.get).isNone)
  let appLocked ← Real.MultisigApp.new keys
  appLocked.host.configure signet (some url.parent.get!)
  check "MultisigApp.watchScripts reports locked (not failed) while the key is locked"
    ((← appLocked.watchScripts signet) matches .error (.locked _))
  host.readAgainIfUnavailable
  check "read again while still locked: still unavailable" (← host.read).unavailable
  locked.set false
  host.readAgainIfUnavailable
  let again ← host.read
  check "read again once unlocked: the account is back" (!again.unavailable && again.records.size == 1)
  let (scripts, _) ← need "watch scripts after unlock" (again.watchScripts signet)
  check "and its scripts are the ones it had" (scripts == wanted)
  -- real damage is still damage
  let bytes ← IO.FS.readBinFile url
  IO.FS.writeBinFile url (bytes.set! (bytes.size - 1) (bytes[bytes.size - 1]! ^^^ 1))
  let (_, damaged) ← S.open keys (some url)
  check "a tampered file still reads as damage" (match damaged with | .damaged _ => true | _ => false)

/-- A damaged account file stops the scan, and is set aside by the person: renamed and kept, the accounts begun
again from none, so the wallet syncs and an account can be joined again. -/
def testADamagedAccountFileStopsTheScanUntilItIsSetAside : IO Unit := do
  let keys ← memoryKeys
  let url ← tempFile "multisig.json"
  let dir := url.parent.get!
  let a ← twoOfTwo
  let (store, _) ← S.open keys (some url)
  discard <| need "add" (store.add "Shared" a 100)
  let bytes ← IO.FS.readBinFile url
  let damagedBytes := bytes.set! (bytes.size - 1) (bytes[bytes.size - 1]! ^^^ 1)
  IO.FS.writeBinFile url damagedBytes
  let host ← MultisigHost.new keys
  host.configure signet (some dir)
  check "damaged: the host says so" ((← host.read).isDamaged && (← host.notice.get).isSome)
  refused "damaged: no scripts for a scan while the file is in place" ((← host.read).watchScripts signet |>.map (·.1)) "damaged"
  let appDamaged ← Real.MultisigApp.new keys
  appDamaged.host.configure signet (some dir)
  check "MultisigApp.watchScripts reports failed (not locked) when the file is damaged"
    ((← appDamaged.watchScripts signet) matches .error (.failed _))
  -- the model: the notice has the button, the button asks, and only the confirmation sets aside
  let noticed : Model := { stage := .ready, active := true, walletID := some "w",
                           multisig := { notice := ← host.notice.get } }
  let section_ := (LeanNative.Html.toWire (multisigSection noticed)).toJson.compress
  check "damaged: the notice offers to set the file aside" ((section_.splitOn "Set the damaged file aside").length > 1)
  let (asked, cs) := stepMultisig .askSetAside noticed
  check "damaged: the button asks first" (asked.confirm == some .setAsideMultisig && cs.isEmpty)
  let (stray, cs) := stepMultisig .setAside noticed
  check "damaged: nothing is set aside without the question" (stray.confirm.isNone && cs.isEmpty)
  let (confirmed, cs) := stepMultisig .setAside asked
  check "damaged: confirmed, the file is set aside" (confirmed.confirm.isNone && cs.any (· matches .setAsideMultisig _))
  let (quiet, cs) := stepMultisig .askSetAside { noticed with multisig := {} }
  check "damaged: with no notice there is nothing to ask" (quiet.confirm.isNone && cs.isEmpty)
  -- the host
  host.setAsideDamaged 42
  let after ← host.read
  check "set aside: the accounts begin again from none, readable" (!after.isDamaged && after.records.isEmpty && (← host.notice.get).isNone)
  check "set aside: the damaged file is kept under another name, byte for byte"
    (!(← url.pathExists) && (← IO.FS.readBinFile (dir / MultisigHost.setAsideName 42)) == damagedBytes)
  let (scripts, _) ← need "watch scripts after" (after.watchScripts signet)
  check "set aside: a scan has no account scripts, and is not refused" scripts.isEmpty
  let added ← (host.modify fun s => do
    let (s', r) ← s.add keys writeAtomically "Shared again" a 200
    return (s', r)).run
  check "set aside: the account can be joined again" (added.toOption.isSome && (← host.read).records.size == 1)
  host.setAsideDamaged 43
  check "set aside: a store that is not damaged is left alone"
    ((← host.read).records.size == 1 && !(← (dir / MultisigHost.setAsideName 43).pathExists))

def testDuplicateWrongNetworkAndBadNamesAreRefused : IO Unit := do
  let a ← twoOfTwo
  let (store, _) ← S.open (← memoryKeys) (some (← tempFile "multisig.json"))
  discard <| need "add" (store.add "Shared" a 1)
  refused "the same account twice" (store.add "Again" a 1) "duplicate"
  let regtest ← need "regtest account" (MultisigAccount.make a.descriptor .regtest)
  refused "another network's account" (store.add "Regtest" regtest 1) "invalidState"
  for name in ["", "two\nlines", String.ofList (List.replicate (DisplayName.maximumLength + 1) 'x')] do
    let (fresh, _) ← S.open (← memoryKeys) none
    refused s!"an unusable name ({name.length} characters)" (fresh.add name a 1) "invalidState"
  check "one account" ((← store.all).size == 1)


/-! ## MultisigAccountFlowTests (no Ledger) -/

/-- A ready phone (`readyMultisigModel`): a signet wallet created from one repeated entropy byte in its own
directory, opened by `Backend.realWithMultisig` with no network. -/
structure Phone where
  backend : Backend
  env : Real.Env
  multisig : Real.MultisigApp

def phoneWith (entropyByte : UInt8) : IO Phone := do
  let dir := (← tempFile "wallet.json").parent.get!
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let ks := Winnow.inMemoryKeyStore secrets
  match ← (Wallet.create .signet ks (some (dir / "wallet.json")) (entropy := some (zeros 16 entropyByte))).run with
  | .ok _ => pure ()
  | .error e => throw (IO.userError s!"Wallet.create: {e.name}")
  let (backend, env, multisig) ← Backend.realWithMultisig { keyStore := ks, fetch := fun _ => throw (.other "offline") }
  let r ← backend.openWallet .signet dir.toString
  check "the phone boots ready" (r matches .opened _)
  return { backend, env, multisig }

def failsWith {α} (name : String) (x : IO α) (text : String) : IO Unit := do
  match ← (x.toBaseIO) with
  | .ok _ => check name false "accepted"
  | .error e => check name (toString e == text) s!"got {e}"

def Phone.keyExpression (p : Phone) : IO String := Real.multisigKeyExpression p.env
def Phone.record (p : Phone) (id : String) : IO MultisigAccountRecord := Real.record p.multisig id
def Phone.accounts (p : Phone) : IO (List MultisigInfo) := do return (← p.backend.multisigOverview).accounts

/-- `createMultisigAccount(name:threshold:members:recovery:)`: id and descriptor. -/
def Phone.build (p : Phone) (name : String) (threshold : Nat) (members : List (List String))
    (recovery : Option MultisigRecovery := none) : IO (String × String) := do
  let (id, d, _) ← p.backend.createMultisigAccount name threshold (members.map (·, none)) recovery
  return (id, d)

/-- This phone and the other keys, each a member of its own. -/
def Phone.buildWith (p : Phone) (name : String) (threshold : Nat) (others : List String)
    (recovery : Option MultisigRecovery := none) : IO (String × String) := do
  p.build name threshold ([← p.keyExpression] :: others.map ([·])) recovery

def Phone.join (p : Phone) (name descriptor : String) : IO String := do
  return (← p.backend.addMultisigAccount name descriptor).1

def testBuilderMakesAccountWithAnotherWinnowAndRecovery : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  let otherWinnow ← keyExpression ms[2]!
  let (id, descriptor) ← phone.buildWith "Family 2-of-2" 2 [s!" {otherWinnow} "] (some (.fewerSigners 1 4320))
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  check "builder: 2 of 2 with a recovery path of 1 after 4320 blocks" (account.threshold == 2 && account.signers.size == 2 &&
    (account.recovery.map (·.blocks)) == some 4320 && (account.recovery.map (·.threshold)) == some 1)
  check "builder: the record is the account" (id == account.id)
  let otherKey ← needE "other account key" unnamed (ms[2]!.derived "m/86'/1'/0'")
  check "the other Winnow's key is a signer" (account.includes otherKey.neutered)
  -- The same account with this phone's recovery copy under another fingerprint (SEC-037).
  let phoneKey ← phone.keyExpression
  let bare := (phoneKey.dropEnd "/<0;1>/*".length).copy
  let body := (descriptor.splitOn "#")[0]!
  let relabelled := body.replace (bare ++ "/<2;3>/*") ("[deadbeef" ++ (bare.drop 9).copy ++ "/<2;3>/*")
  check "the relabelled descriptor differs" (relabelled != body)
  failsWith "joining refuses a recovery leaf that relabels a signer" (phone.join "Relabelled" relabelled)
    (MultisigAccountError.invalidDescriptor "a signer reused for recovery must keep its own fingerprint and path there").description
  check "one account" ((← phone.accounts).length == 1)
  -- Phone and another Winnow with a separate recovery key.
  let recoveryKey ← keyExpression (← master 0xD4)
  let (_, pair) ← phone.buildWith "Two phones" 2 [otherWinnow] (some (.separateKey recoveryKey 144))
  let pairAccount ← need "pair" (MultisigAccount.parse pair signet)
  check "a separate recovery key" ((pairAccount.recovery.map (·.keys.size)) == some 1)
  check "two accounts" ((← phone.accounts).length == 2)
  let info := (← phone.accounts).find? (·.id == id)
  check "the overview: policy and recovery text" ((info.bind (·.policy)) == some "2 of 2" &&
    (info.bind (·.recovery)) == some "after 4320 blocks: any 1 of the signers")
  let pairInfo := (← phone.accounts).find? (·.name == "Two phones")
  check "the overview: a separate recovery key" ((pairInfo.bind (·.recovery)) == some "after 144 blocks: the recovery key")

def fundingTx (seed : UInt8) (script : ByteArray) : Transaction :=
  spend #[⟨zeros 32 seed, 0⟩] #[{ value := 60_000, scriptPubKey := script }]

def coinbaseAt (height : UInt32) : Transaction := {
  version := 1, inputs := #[coinbaseInput],
  outputs := #[{ value := 50, scriptPubKey := ByteArray.mk #[0x51] }], locktime := height }

def testTwoPhonesSignACoSignersSpendWithBIP326Sequences : IO Unit := do
  let phone ← phoneWith 0xA1
  let otherPhone ← phoneWith 0xC3
  let recoveryKey ← keyExpression (← master 0xD4)
  let (id, descriptor) ← phone.buildWith "Two phones" 2 [← otherPhone.keyExpression]
    (some (.separateKey recoveryKey 144))
  let otherID ← otherPhone.join "Two phones" descriptor
  check "the other phone joins the same account" (otherID == id)
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  let created ← phone.record id
  -- Two coins 300 blocks apart reach both phones.
  let height := created.createdAtHeight + 1
  let mut coins : Array Transaction := #[]
  for (offset, index) in [((0 : UInt32), (0 : UInt32)), (300, 1)] do
    let funding := fundingTx (0x35 + index.toUInt8) (← spk account index)
    coins := coins.push funding
    for p in [phone, otherPhone] do
      discard <| p.multisig.applyMatch (fakeMatch (height + offset) #[coinbaseAt (height + offset), funding]) signet
  let record ← phone.record id
  check "both coins credited" (record.balance == 120_000) s!"{record.balance}"
  check "the overview shows the balance" (((← phone.accounts).find? (·.id == id)).map (·.balance) == some 120_000)
  -- A co-signer's wallet sets each input's sequence to its coin's confirmations (BIP326): one meets the
  -- 144-block recovery lock, one does not. Both phones take it as the signers' path.
  let destination ← do
    let d ← needE "destination descriptor" unnamed (Descriptor.parse s!"tr({← keyExpression (← masters)[1]!})")
    pure ((← needE "derived" unnamed (d.derived 0 signet))[0]!.address)
  let created ← Real.createMultisigSpend phone.env phone.multisig id destination 100_000 2.0 false
  let proposal ← needE "proposal" unnamed (PSBT.ofBase64 created.psbt)
  let tx ← needE "unsigned" unnamed proposal.unsignedTransaction
  let mut edited := proposal
  for h : k in [0:tx.inputs.size] do
    let seq : UInt32 := if tx.inputs[k].previousOutput.txid == coins[0]!.txid then 305 else 5
    edited := { edited with inputs := edited.inputs.modify k (·.setSequence (some seq)) }
  let proposalText := edited.base64
  for p in [phone, otherPhone] do
    let shown ← Real.reviewMultisigPSBT p.env p.multisig id proposalText
    check "the signers' path only" ((shown.screen.map (·.signatures.map (·.1))) == some [false]) s!"{shown.reviewError}"
    check "this phone has not signed" ((shown.screen.map (·.progress.phoneUnsigned)) == some true)
  let mine ← Real.signMultisigSpend phone.env phone.multisig id proposalText
  let theirs ← Real.signMultisigSpend otherPhone.env otherPhone.multisig id proposalText
  check "one signature after signing here" ((mine.screen.map (·.signatures)) == some [(false, 1, 2)])
  check "signed here: share it" ((mine.screen.map (·.progress.nextStep)) ==
    some "Share the PSBT below with the other signers, then combine their signed copies here.")
  let combined ← Real.addPastedPSBT phone.env phone.multisig id (some mine.psbt) theirs.output.get!
  check "combined: complete" ((combined.screen.map (·.progress.complete)) == some true)
  check "combined: next step" ((combined.screen.map (·.progress.nextStep)) == some "Enough signatures verify. Finalize and broadcast.")
  let full ← needE "combined psbt" unnamed (PSBT.ofBase64 combined.psbt)
  let (_, final) ← need "finalize" (account.finalizeSpend full record.utxos (Real.ownedCoordinates record) (height + 304))
  check "the BIP326 sequences survive" ((final.inputs.map (·.sequence)).qsort (· < ·) == #[5, 305])

def testRecoveryPathRefusesCoinsThatAreTooYoung : IO Unit := do
  let phone ← phoneWith 0xA1
  let (id, descriptor) ← phone.buildWith "Two phones" 2 [← keyExpression (← masters)[2]!]
    (some (.fewerSigners 1 1000))
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  let height := (← phone.record id).createdAtHeight + 1
  discard <| phone.multisig.applyMatch (fakeMatch height #[coinbaseAt height, fundingTx 0x34 (← spk account 0)]) signet
  let destination ← do
    let d ← needE "destination descriptor" unnamed (Descriptor.parse s!"tr({← keyExpression (← masters)[0]!})")
    pure ((← needE "derived" unnamed (d.derived 5 signet))[0]!.address)
  match ← (Real.createMultisigSpend phone.env phone.multisig id destination 20_000 2.0 true).toBaseIO with
  | .ok _ => check "a coin younger than the recovery delay is not offered to the recovery path" false
  | .error e =>
    check "a coin younger than the recovery delay is not offered to the recovery path"
      ((toString e).startsWith "This multisig spend is unsafe:") (toString e)
  match ← (Real.createMultisigSpend phone.env phone.multisig id destination 20_000 2.0 false).toBaseIO with
  | .ok p => check "the signers' path spends it at once" p.screen.isSome
  | .error e => check "the signers' path spends it at once" false (toString e)

/-- The Keychain names a wallet's secret by the master key's fingerprint, which says nothing of the network:
one phrase used on two networks is one item. Deleting one of the two wallets must leave the other its key. -/
def testOnePhraseOnTwoNetworksKeepsItsKeyUntilTheLastWalletGoes : IO Unit := do
  let root := (← tempFile "x").parent.get!
  let signet := root / "signet"
  let regtest := root / "regtest"
  IO.FS.createDirAll signet
  IO.FS.createDirAll regtest
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let ks := Winnow.inMemoryKeyStore secrets
  let entropy := some (zeros 16 0xD4)
  let first ← match ← (Wallet.create .signet ks (some (signet / "wallet.json")) (entropy := entropy)).run with
    | .ok w => pure w
    | .error e => throw (IO.userError s!"Wallet.create: {e.name}")
  -- the same phrase restored on regtest: a bundle of it, made by a wallet that keeps its key elsewhere
  let elsewhere := Winnow.inMemoryKeyStore (← IO.mkRef ({} : Keys.InMemorySecrets))
  let bundle ← match ← (do
      let w ← Wallet.create .regtest elsewhere none (entropy := entropy)
      w.exportBundle true).run with
    | .ok b => pure b
    | .error e => throw (IO.userError s!"the regtest bundle: {e.name}")
  match ← (Wallet.importing bundle ks (some (regtest / "wallet.json"))).run with
  | .ok w => check "one phrase on two networks is one wallet id" (w.id == first.id)
  | .error e => throw (IO.userError s!"Wallet.importing: {e.name}")
  check "…and one Keychain item" ((← secrets.get).size == 1)
  let (backend, env, _) ← Backend.realWithMultisig { keyStore := ks, fetch := fun _ => throw (.other "offline") }
  check "the regtest wallet opens" ((← backend.openWallet .regtest regtest.toString) matches .opened _)
  failsWith "a wallet is never created over one" (backend.createWallet .regtest regtest.toString)
    Real.AppError.walletAlreadyHere.text
  check "…and the one there is as it was" ((← backend.openWallet .regtest regtest.toString) matches .opened _)
  Real.deleteWallet env
  check "deleting one of the two leaves the key the other needs" ((← secrets.get).size == 1)
  check "the signet wallet opens" ((← backend.openWallet .signet signet.toString) matches .opened _)
  check "…and still reads its phrase" ((← backend.revealMnemonic).length == 12)
  failsWith "a delete names the wallet it means" (Real.deleteWallet env (expected := some "00000000"))
    Real.AppError.walletReplaced.text
  Real.deleteWallet env (expected := some first.id)
  check "deleting the last one deletes the key" ((← secrets.get).isEmpty)

/-- Two wallets kept for one network. The first stays in the network's own directory and is not touched by
the second, which has a directory, accounts and files of its own; each opens with its own key; a wallet
already kept is not kept twice; and deleting the added one takes its directory and nothing of the first. -/
def testTwoWalletsAreKeptSideBySideOnOneNetwork : IO Unit := do
  let net := (← tempFile "x").parent.get! / "signet"
  IO.FS.createDirAll net
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let ks := Winnow.inMemoryKeyStore secrets
  let make (dir : System.FilePath) (byte : UInt8) : IO Wallet := do
    IO.FS.createDirAll dir
    match ← (Wallet.create .signet ks (some (dir / "wallet.json")) (entropy := some (zeros 16 byte))).run with
    | .ok w => pure w
    | .error e => throw (IO.userError s!"Wallet.create: {e.name}")
  let a ← make net 0xA1
  let (backend, env, _) ← Backend.realWithMultisig { keyStore := ks, fetch := fun _ => throw (.other "offline") }
  check "the first wallet opens where it always was" ((← backend.openWallet .signet net.toString) matches .opened _)
  check "one wallet, open, and no pointer written for it"
    ((← backend.wallets net.toString) == [{ id := a.id, slot := "", active := true }] && !(← (Real.activeSlotPath net.toString).pathExists))
  let before ← IO.FS.readBinFile (net / "wallet.json")
  -- a second wallet, in the slot the backend names
  let slot ← Real.freeSlot net.toString
  let second := System.FilePath.mk (Real.slotDir net.toString slot)
  let b ← make second 0xB2
  check "the second wallet has a slot of its own" (slot == "1" && b.id != a.id)
  check "…and opens there" ((← backend.openWallet .signet second.toString) matches .opened _)
  check "both are listed, the second open"
    ((← backend.wallets net.toString) == [{ id := a.id, slot := "", active := false }, { id := b.id, slot := "1", active := true }])
    s!"{repr (← backend.wallets net.toString)}"
  check "the one open last is the one a launch opens" ((← Real.resolveSlot net.toString) == "1")
  check "its phrase is its own" ((← backend.revealMnemonic) != [] && (← secrets.get).size == 2)
  -- what the second wallet does is in its own directory
  let ms ← masters
  let other ← keyExpression ms[2]!
  let own ← Real.multisigKeyExpression env
  let (account, _, _) ← backend.createMultisigAccount "Second's" 2 [([own], none), ([other], none)] none
  check "an account built in the second wallet is the second's" ((← backend.multisigOverview).accounts.map (·.id) == [account])
  check "the first wallet's file is as it was" ((← IO.FS.readBinFile (net / "wallet.json")) == before)
  check "back in the first" ((← backend.openWallet .signet net.toString) matches .opened _)
  check "the first has none of the second's accounts" ((← backend.multisigOverview).accounts.isEmpty)
  check "…and is the one a launch opens now" ((← Real.resolveSlot net.toString) == "")
  -- the first wallet's own backup, taken as a wallet to add
  let bundle ← match ← (do let w ← Wallet.open (net / "wallet.json") ks; w.exportBundle true).run with
    | .ok bundle => pure bundle
    | .error e => throw (IO.userError s!"exportBundle: {e.name}")
  let third := Real.slotDir net.toString (← Real.freeSlot net.toString)
  failsWith "a wallet already kept is not kept twice" (Real.importDecoded env .signet third bundle)
    Real.AppError.walletAlreadyHeld.text
  check "…and nothing was written for it" (!(← Real.holdsWallet third) && (← backend.wallets net.toString).length == 2)
  -- the second wallet is deleted
  check "the second again" ((← backend.openWallet .signet second.toString) matches .opened _)
  check "its account is still there" ((← backend.multisigOverview).accounts.map (·.id) == [account])
  Real.deleteWallet env (expected := some b.id)
  check "deleted: its directory is gone" (!(← second.pathExists))
    s!"{(← (try second.readDir catch _ => pure #[])).map (·.fileName)}"
  check "…and its key, and not the first's" (!(← secrets.get).contains b.id && (← secrets.get).contains a.id)
  check "one wallet is kept, and it is the one a launch opens"
    ((← backend.wallets net.toString) == [{ id := a.id, slot := "", active := false }] && (← Real.resolveSlot net.toString) == "")
  check "the first opens, with its file as it was"
    (((← backend.openWallet .signet net.toString) matches .opened _) && (← IO.FS.readBinFile (net / "wallet.json")) == before)
  check "…and reads its phrase" ((← backend.revealMnemonic).length == 12)

def flowTests : List (String × IO Unit) :=
  [ ("testBuilderMakesAccountWithAnotherWinnowAndRecovery", testBuilderMakesAccountWithAnotherWinnowAndRecovery)
  , ("testTwoPhonesSignACoSignersSpendWithBIP326Sequences", testTwoPhonesSignACoSignersSpendWithBIP326Sequences)
  , ("testRecoveryPathRefusesCoinsThatAreTooYoung", testRecoveryPathRefusesCoinsThatAreTooYoung) ]


/-! ## LedgerPairingTests and LedgerBluetoothTests -/

/-- `SimulatorConnector`: the phone's Ledger is the simulator; `relabelsLeaves` rewrites the leaf hash in
every signature the device yields, as a faulty or tampered device or link would. -/
def Phone.useLedger (p : Phone) (device : IO.Ref Ledger.Simulator) (relabelsLeaves : Bool := false) : IO Unit :=
  p.multisig.ledger.set do
    let base ← Real.simulatedLedger device
    if !relabelsLeaves then return base
    return { base with exchange := fun apdu => do
      let reply ← base.exchange apdu
      -- a yielded script-path signature: tag, input, key length 64, x-only key, leaf hash, signature
      if reply.size > 70 && reply[0]! == 0x10 && reply[2]! == 64 && reply[reply.size - 2]! == 0xE0 && reply[reply.size - 1]! == 0x00 then
        return reply.extract 0 35 ++ zeros 32 0xEE ++ reply.extract 67 reply.size
      return reply }

def simulator (entropyByte : UInt8) : IO (IO.Ref Ledger.Simulator) := do
  IO.mkRef (Ledger.Simulator.new (← master entropyByte)).atHome

/-- `buildWithLedger`: pairs the simulator as "Nano X" and builds `threshold` of this phone, `otherKeys` and
the Ledger, which then registers the account (the builder's registration step). -/
def Phone.buildWithLedger (p : Phone) (name : String) (otherKeys : List String := []) (threshold := 2)
    (recovery : Option MultisigRecovery := none) : IO (String × String × Option (Except String String)) := do
  let ledgerID ← p.backend.pairLedger "Nano X"
  let some ledger := (← p.backend.multisigOverview).signers.find? (·.id == ledgerID) | throw (IO.userError "no Ledger")
  p.backend.createMultisigAccount name threshold
    (([← p.keyExpression] :: otherKeys.map ([·]) ++ [ledger.keys]).map (·, none)) recovery

def screenOf (p : MultisigPSBT) : IO MultisigScreen := do
  let some s := p.screen | throw (IO.userError s!"no review: {p.reviewError}")
  return s

def testPairVerifyAndSpendWithBothSigners : IO Unit := do
  let phone ← phoneWith 0xA1
  let device ← simulator 0xB2
  phone.useLedger device
  -- Pairing files the Ledger among the signers; nothing is registered yet.
  let ledgerID ← phone.backend.pairLedger "Nano X"
  let some ledger := (← phone.backend.multisigOverview).signers.find? (·.id == ledgerID) | throw (IO.userError "no Ledger")
  check "paired: a Ledger signer" (ledger.isLedger && ledger.keysText == Descriptor.hex8 (← master 0xB2).fingerprint)
  check "nothing registered by pairing" (← device.get).registeredNames.isEmpty
  let againID ← phone.backend.pairLedger "Nano X, renamed"
  check "pairing again renames it" (againID == ledgerID &&
    (← phone.backend.multisigOverview).signers.map (·.name) == ["Nano X, renamed"])
  -- The 2-of-2 of this phone and the Ledger, which the Ledger then approves.
  let members := [[← phone.keyExpression], ledger.keys]
  let (id, _, registration) ← phone.backend.createMultisigAccount "Phone and Ledger" 2 (members.map (·, none)) none
  check "the paired Ledger approved it" (registration matches some (.ok "Nano X, renamed"))
  let record ← phone.record id
  let account ← need "account" (MultisigAccount.parse record.descriptor signet)
  check "paired: 2 of 2" (account.threshold == 2 && account.signers.size == 2 && !account.isNested)
  let ledgerFingerprint := (← master 0xB2).fingerprint
  check "the registration names the Ledger's master and BIP87 path" (match record.ledger with
    | some r => r.masterFingerprint == ledgerFingerprint && r.keyPath == Ledger.Multisig.keyPath .signet
    | none => false)
  check "the Ledger approved the account by name" ((← device.get).registeredNames == #["Phone and Ledger"])
  check "the account names the Ledger" ((((← phone.accounts).find? (·.id == id)).bind (·.ledgerName)) ==
    some s!"Nano X, renamed · {Descriptor.hex8 (← master 0xB2).fingerprint}")
  -- Building the same account again yields it rather than a copy, and registers no further.
  let (same, _, again) ← phone.backend.createMultisigAccount "Phone and Ledger" 2 (members.map (·, none)) none
  check "building again yields the same account" (same == id && (← phone.accounts).length == 1)
  check "a registered account registers no further" (again.isNone && (← device.get).registeredNames.size == 1)
  let shown ← phone.backend.verifyLedgerAddress id 0
  check "the Ledger shows the phone's first address" ((account.address 0).toOption == some shown)
  check "on its screen" ((← device.get).displayedAddresses == #[shown])
  check "the account screen shows the Ledger" (((← phone.accounts).find? (·.id == id)).bind (·.ledgerFingerprint) ==
    some (Descriptor.hex8 (← master 0xB2).fingerprint))
  -- Fund the account, then spend: the phone and the Ledger each sign.
  let height := record.createdAtHeight + 1
  discard <| phone.multisig.applyMatch (fakeMatch height #[coinbaseAt height, fundingTx 0x33 (← spk account 0)]) signet
  let record ← phone.record id
  check "funded" (record.balance == 60_000)
  let destination ← do
    let d ← needE "destination descriptor" unnamed (Descriptor.parse s!"tr({← keyExpression (← masters)[2]!})")
    pure ((← needE "derived" unnamed (d.derived 0 signet))[0]!.address)
  let created ← Real.createMultisigSpend phone.env phone.multisig id destination 40_000 2.0 false
  let screen ← screenOf created
  check "before signing: the signers' path, nothing signed" (screen.signatures == [(false, 0, 2)])
  check "both still to sign" (screen.progress == { phoneHolds := true, phoneUnsigned := true, ledgerHolds := true, ledgerUnsigned := true })
  check "the footer asks for both" (screen.progress.nextStep.startsWith "Add this phone's signature and the Ledger's")
  let byLedger ← Real.signMultisigSpendWithLedger phone.env phone.multisig id created.psbt
  let screen ← screenOf byLedger
  check "the Ledger's signature verifies" (screen.signatures == [(false, 1, 2)] && !screen.progress.ledgerUnsigned && !screen.progress.complete)
  check "then the footer asks for the phone" (screen.progress.nextStep ==
    "Check the payment, then add this phone's signature. Signers can sign in any order.")
  let both ← Real.signMultisigSpend phone.env phone.multisig id byLedger.psbt
  let screen ← screenOf both
  check "both signed: complete" (screen.signatures == [(false, 2, 2)] && screen.progress.complete &&
    screen.progress.nextStep == "Enough signatures verify. Finalize and broadcast.")
  let full ← needE "psbt" unnamed (PSBT.ofBase64 both.psbt)
  let (_, tx) ← need "finalize" (account.finalizeSpend full record.utxos (Real.ownedCoordinates record) height)
  check "finalized with one input" (tx.inputs.size == 1)
  -- A refusal on the Ledger reaches the user as that, and signs nothing (not a tamper fault).
  device.modify (·.setDecision .reject)
  let unsigned ← Real.createMultisigSpend phone.env phone.multisig id destination 40_000 2.0 false
  failsWith "a refusal on the Ledger" (Real.signMultisigSpendWithLedger phone.env phone.multisig id unsigned.psbt)
    LedgerError.rejectedOnDevice.description
  device.modify (·.setDecision .approve)
  -- A device whose signatures name a leaf they were not made for is refused (SEC-036), quarantined, and nothing added.
  phone.useLedger device (relabelsLeaves := true)
  failsWith "a relabelled Ledger signature is refused and stops immediately"
    (Real.signMultisigSpendWithLedger phone.env phone.multisig id byLedger.psbt)
    (Real.ledgerIntegrityStopText "a Ledger signature does not verify" true)
  phone.useLedger device
  failsWith "a quarantined Ledger is blocked on subsequent signing"
    (Real.signMultisigSpendWithLedger phone.env phone.multisig id unsigned.psbt)
    (Real.ledgerQuarantinedText "Nano X, renamed" "a Ledger signature does not verify")

def testBuilderMakesTwoOfThreeWithAnotherWinnowALedgerAndRecovery : IO Unit := do
  let phone ← phoneWith 0xA1
  let device ← simulator 0xB2
  phone.useLedger device
  let ms ← masters
  let otherWinnow ← keyExpression ms[2]!
  let (id, descriptor, _) ← phone.buildWithLedger "Family 2-of-3" [s!" {otherWinnow} "] (recovery := some (.fewerSigners 1 4320))
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  check "2 of 3 with recovery" (account.threshold == 2 && account.signers.size == 3 &&
    (account.recovery.map (·.blocks)) == some 4320 && (account.recovery.map (·.threshold)) == some 1)
  check "registered" ((← phone.record id).ledger.isSome && (← device.get).registeredNames == #["Family 2-of-3"])
  let otherKey ← needE "other account key" unnamed (ms[2]!.derived "m/86'/1'/0'")
  check "the other Winnow's key is a signer" (account.includes otherKey.neutered)
  check "one account" ((← phone.accounts).length == 1)
  let some ledger := (← phone.backend.multisigOverview).ledgers.head? | throw (IO.userError "no Ledger")
  failsWith "a name the Ledger cannot show"
    (phone.build "Family é" 2 [[← phone.keyExpression], [otherWinnow], ledger.keys]) Real.invalidNameText

def testStoreRefusesARegistrationForAnotherAccount : IO Unit := do
  let phone ← phoneWith 0xA1
  phone.useLedger (← simulator 0xB2)
  let (id, _, _) ← phone.buildWithLedger "Phone and Ledger"
  let record ← phone.record id
  let some registration := record.ledger | throw (IO.userError "no registration")
  let forged := { registration with policyID := zeros 32 0x11 }
  match ← (Real.setLedger phone.multisig id forged).toBaseIO with
  | .ok _ => check "a registration for another policy is not filed" false
  | .error _ => check "a registration for another policy is not filed" true
  check "the store keeps the real one" ((← phone.record id).ledger == some registration)
  check "validate refuses a tampered record"
    ((← (MultisigStore.validate #[{ record with ledger := some forged }] signet).run) matches .error _)
  check "validate accepts the record" ((← (MultisigStore.validate #[record] signet).run) matches .ok _)

def testBluetoothStatesStartFailOrWait : IO Unit := do
  check "poweredOn starts" (match Ledger.Bluetooth.readiness "poweredOn" with | some (.ok ()) => true | _ => false)
  for state in ["poweredOff", "unauthorized", "unsupported"] do
    check s!"{state} fails with a step the user can take" (match Ledger.Bluetooth.readiness state with
      | some (.error (.transport _)) => true | _ => false)
  check "resetting and unknown wait" ((Ledger.Bluetooth.readiness "resetting").isNone && (Ledger.Bluetooth.readiness "unknown").isNone)
  -- the app's transport over a shell answering `unsupported` (the simulator has no Bluetooth)
  let ask : Real.Ask := fun name _ => pure (Task.pure (if name == "ble.state" then
    Lean.Json.mkObj [("state", .str "unsupported")] else Lean.Json.mkObj [("ok", .bool false)]))
  match ← (Real.openLedger ask).toBaseIO with
  | .ok _ => check "no Bluetooth: opening fails" false
  | .error e => check "no Bluetooth: Swift's text" (toString e ==
      (LedgerError.transport "this device has no Bluetooth Low Energy").description) (toString e)

def testNotificationsReachOnlyTheStepInFlight : IO Unit := do
  let router : Ledger.Bluetooth.NotificationRouter := {}
  let mtu := ByteArray.mk #[0x08, 0, 0, 0, 1, 153]
  check "the frame-size reply while asking for it" (((router.receive mtu (some .frameSize)).2.map (·.toOption)) == some (some mtu))
  check "a reply frame is not a frame size" (router.receive (ByteArray.mk #[0x05, 0, 0, 0, 2, 0x90, 0x00]) (some .frameSize)).2.isNone
  check "nothing reaches a written step" (router.receive mtu (some .written)).2.isNone
  check "nothing reaches no step" (router.receive mtu none).2.isNone
  let reply := zeros 30 0x42
  let frames ← needE "frames" unnamed (Ledger.BluetoothFraming.frames reply 20)
  check "two frames" (frames.size == 2)
  let (r1, first) := router.receive frames[0]! (some .reply)
  check "the first frame completes nothing" first.isNone
  check "the second completes the reply" (((r1.receive frames[1]! (some .reply)).2.map (·.toOption)) == some (some reply))
  check "a frame without the APDU tag fails the reply" (match ((({} : Ledger.Bluetooth.NotificationRouter).receive
    (ByteArray.mk #[0x07, 0, 0]) (some .reply)).2) with | some (.error _) => true | _ => false)

def ledgerTests : List (String × IO Unit) :=
  [ ("testPairVerifyAndSpendWithBothSigners", testPairVerifyAndSpendWithBothSigners)
  , ("testBuilderMakesTwoOfThreeWithAnotherWinnowALedgerAndRecovery", testBuilderMakesTwoOfThreeWithAnotherWinnowALedgerAndRecovery)
  , ("testStoreRefusesARegistrationForAnotherAccount", testStoreRefusesARegistrationForAnotherAccount)
  , ("testBluetoothStatesStartFailOrWait", testBluetoothStatesStartFailOrWait)
  , ("testNotificationsReachOnlyTheStepInFlight", testNotificationsReachOnlyTheStepInFlight) ]

/-! ## SignerRosterTests (upstream d2ca878) -/

def failsStarting {α} (name : String) (x : IO α) (prefix_ : String) : IO Unit := do
  match ← (x.toBaseIO) with
  | .ok _ => check name false "accepted"
  | .error e => check name ((toString e).startsWith prefix_) s!"got {e}"

def Phone.signers (p : Phone) : IO (List SignerInfo) := do return (← p.backend.multisigOverview).signers
def Phone.dir (p : Phone) : IO System.FilePath := do
  let some d := (← p.env.get).dir | throw (IO.userError "no directory")
  return System.FilePath.mk d
/-- `importWallet(bundleJSON:)` with the scene going to the background as soon as the import builds its
stack: the catch-up scan, which has no peer in this fixture, is not what these tests are about. -/
def Phone.importOffline (p : Phone) (json : String) : IO String := do
  let dir ← p.dir
  let _stopper ← IO.asTask do
    for _ in [0:600] do
      IO.sleep 50
      if (← p.env.get).stack.isSome then
        p.backend.stopNetworking
        return
  return (← p.backend.importBundle .signet dir.toString json).2

/-- `configureSigners()`: the file read again. -/
def Phone.reloadSigners (p : Phone) : IO Unit := do p.multisig.signers.configure signet (some (← p.dir))

def testPairedLedgerAndSavedKeysPersistAndRefuseDuplicates : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  phone.useLedger (← simulator 0xB2)
  let ledgerID ← phone.backend.pairLedger "Nano X"
  let some ledger := (← phone.signers).find? (·.id == ledgerID) | throw (IO.userError "no Ledger signer")
  check "paired: a Ledger with one key" (ledger.isLedger && ledger.keys.length == 1)
  check "its keys text is its fingerprint" (ledger.keysText == Descriptor.hex8 ms[1]!.fingerprint) ledger.keysText
  -- Bob's phone and Ledger, sent together, are one signer.
  let bobPhone ← keyExpression ms[2]!
  let bobLedger ← keyExpression (← master 0xD4)
  let bobID ← phone.backend.addSignerKeys "Bob" s!" {bobPhone}\n{bobLedger} "
  let some bob := (← phone.signers).find? (·.id == bobID) | throw (IO.userError "no Bob")
  check "Bob's two keys" (bob.keys == [bobPhone, bobLedger] && !bob.isLedger)
  check "the list" ((← phone.signers).map (·.name) == ["Nano X", "Bob"])
  -- A key already held is refused, the Ledger's too; so are text that is no key and a mainnet key.
  failsWith "a key saved twice" (phone.backend.addSignerKeys "Bob again" bobLedger) "That key is already saved as Bob."
  failsWith "the Ledger's key again" (phone.backend.addSignerKeys "Me" ledger.keys[0]!) "That key is already saved as Nano X."
  for text in ["tpubnonsense", bobPhone.replace "tpub" "xpub", s!"sortedmulti_a(2,{bobPhone})"] do
    failsStarting s!"not a signer: {(text.take 20).toString}" (phone.backend.addSignerKeys "Nobody" text)
      "The multisig descriptor is invalid:"
  check "still two" ((← phone.signers).length == 2)
  -- Renamed, written sealed, and read back from disk.
  phone.backend.renameSigner bobID "Bob and his Ledger"
  phone.reloadSigners
  let o ← phone.backend.multisigOverview
  check "read back: no notice" o.signerNotice.isNone
  check "read back: renamed" (o.signers.map (·.name) == ["Nano X", "Bob and his Ledger"])
  check "read back: Bob's keys" ((o.signers.getLast?.map (·.keys)) == some [bobPhone, bobLedger])
  let sealed ← IO.FS.readBinFile ((← phone.dir) / "signers.json")
  check "the file is sealed" (SealedStoreFile.isSealed sealed)
  -- An unsealed file put there by something else is refused, and the list stays empty.
  IO.FS.writeBinFile ((← phone.dir) / "signers.json") (unsealedPayloadOf sealed)
  phone.reloadSigners
  let o ← phone.backend.multisigOverview
  check "planted: a notice" o.signerNotice.isSome
  check "planted: nothing trusted" o.signers.isEmpty
  failsWith "a damaged list is not changed" (phone.backend.addSignerKeys "Carol" bobPhone)
    "Winnow could not safely read its signers, so they cannot be changed until the file is readable again."

def testEveryBackupCarriesTheListAndAnImportMergesIt : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  phone.useLedger (← simulator 0xB2)
  let ledgerID ← phone.backend.pairLedger "Nano X"
  let bobID ← phone.backend.addSignerKeys "Bob" (← keyExpression ms[2]!)
  let json ← phone.backend.exportBundle true
  let bundle ← needE "bundle" unnamed (ImportBundle.decode json)
  check "the export carries both" ((bundle.signers.map (·.toList.map (·.name))) == some ["Nano X", "Bob"])
  check "with the Ledger's fingerprint" ((bundle.signers.bind (·[0]?)).bind (·.masterFingerprint) == some ms[1]!.fingerprint)
  -- Restored on a phone that lost Bob and saved Carol since: Bob is back, Carol and the Ledger stay.
  phone.backend.removeSigner bobID
  let carolID ← phone.backend.addSignerKeys "Carol" (← keyExpression (← master 0xE5))
  discard <| phone.importOffline json
  let signers ← phone.signers
  check "merged: the phone's own first, the bundle's added" (signers.map (·.id) == [ledgerID, carolID, bobID])
    s!"{signers.map (·.name)}"
  check "merged names" (signers.map (·.name) == ["Nano X", "Carol", "Bob"])
  -- An invalid record in a backup (e.g. a Ledger without its own key, or a repeated-key record from an
  -- earlier build) is skipped on import while valid signers and the wallet itself still restore.
  let fake : SignerRecord := { id := "fake", kind := .ledger, name := "Not a Ledger", keys := #[← keyExpression ms[2]!],
                               masterFingerprint := some ms[1]!.fingerprint, addedAt := 0 }
  discard <| phone.importOffline ({ bundle with signers := some #[fake] }).serialized
  check "invalid signer record skipped and existing list unchanged" ((← phone.signers).length == 3)

def testARestoredListJoinsThePhonesOwn : IO Unit := do
  let ms ← masters
  let keys ← memoryKeys
  let (store, _) ← SignerStore.configure keys none signet
  let bob ← keyExpression ms[2]!
  let (store, local_) ← need "add" (store.addKeys keys writeAtomically "Bob" #[bob] "local-bob" 0)
  let incoming : Array SignerRecord :=
    #[{ id := "other-bob", kind := .keys, name := "Bob elsewhere", keys := #[bob], addedAt := 0 },
      { id := "carol", kind := .keys, name := "Carol", keys := #[← keyExpression (← master 0xE5)], addedAt := 0 }]
  let merged ← need "plan" (store.planRestore incoming)
  check "the record here stays; the same key under another id is dropped; a new one joins"
    (merged.toList.map (·.name) == ["Bob", "Carol"])
  let store ← need "restore" (store.restore keys writeAtomically merged)
  check "restored ids" (store.records.toList.map (·.id) == [local_.id, "carol"])
  let fake : SignerRecord := { id := "fake", kind := .ledger, name := "Not a Ledger", keys := #[← keyExpression ms[1]!],
                               masterFingerprint := some ms[1]!.fingerprint, addedAt := 0 }
  refused "a Ledger record must carry its own key at the Ledger's path" (SignerStore.validateBackup #[fake] signet)
    "invalidState"

/-- `SignerStore.validate` refuses each kind of bad list, for its own reason, and takes a list at both limits. -/
def testABadSignerListIsRefused : IO Unit := do
  let distinct ← (Array.range (SignerRecord.maximumSigners + 1)).mapM fun i => do keyExpression (← master i.toUInt8)
  let signer (i : Nat) : SignerRecord :=
    { id := s!"id-{i}", kind := .keys, name := s!"Signer {i}", keys := #[distinct[i]!], addedAt := 0 }
  let accepts (name : String) (records : Array SignerRecord) : IO Unit := do
    need name (SignerStore.validate records signet)
  let refuses (name : String) (records : Array SignerRecord) (reason : String) : IO Unit :=
    refused name (SignerStore.validate records signet) "invalidState"
      fun e => e.description == s!"Invalid signer storage: {reason}"
  let full := (Array.range SignerRecord.maximumSigners).map signer
  accepts "as many signers as fit" full
  refuses "one signer too many" (full.push (signer SignerRecord.maximumSigners)) "too many signers"
  refuses "two signers with one id" #[signer 0, { signer 1 with id := "id-0" }] "duplicate signer identifier"
  refuses "a signer with no id" #[{ signer 0 with id := "" }] "duplicate signer identifier"
  for (what, name) in [("empty", ""), ("blank", "  "), ("untrimmed", " Bob"), ("two-line", "Bob\nCarol"),
      ("overlong", "".pushn 'a' (DisplayName.maximumLength + 1))] do
    refuses s!"a signer name that is {what}" #[{ signer 0 with name }] "a signer has no usable name"
  accepts "as many keys as a signer may have"
    #[{ signer 0 with keys := distinct.extract 0 SignerRecord.maximumKeysPerSigner }]
  refuses "a signer with no keys" #[{ signer 0 with keys := #[] }] "a signer has no keys, or too many"
  refuses "a signer with one key too many"
    #[{ signer 0 with keys := distinct.extract 0 (SignerRecord.maximumKeysPerSigner + 1) }]
    "a signer has no keys, or too many"
  refuses "a key two signers hold" #[signer 0, { signer 1 with keys := #[distinct[1]!, distinct[0]!] }]
    "a key is held by two signers"

def testBuilderTakesMembersFromTheListAndAWholeAccountAsOne : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  let nanoX ← simulator 0xB2
  phone.useLedger nanoX
  let ledgerID ← phone.backend.pairLedger "Nano X"
  let o ← phone.backend.multisigOverview
  let some ledger := o.signers.find? (·.id == ledgerID) | throw (IO.userError "no Ledger")
  let phoneKey ← phone.keyExpression
  let bobID ← phone.backend.addSignerKeys "Bob" s!"{← keyExpression ms[2]!} {← keyExpression (← master 0xD4)}"
  let carolMaster ← master 0xE5
  let carolID ← phone.backend.addSignerKeys "Carol" (← keyExpression carolMaster)
  let signers ← phone.signers
  let some bob := signers.find? (·.id == bobID) | throw (IO.userError "no Bob")
  let some carol := signers.find? (·.id == carolID) | throw (IO.userError "no Carol")
  -- The household: this phone and its Ledger, 2-of-2, which the Ledger approves.
  let (householdID, householdD, reg) ← phone.backend.createMultisigAccount "Household" 2
    [([phoneKey], none), (ledger.keys, none)] none
  check "the household is approved on the Ledger" (reg matches some (.ok "Nano X"))
  let household ← need "household" (MultisigAccount.parse householdD signet)
  check "the household's preview" (previewText household == "2 of 2: any 2 of the 2 keys sign a spend.") (previewText household)
  check "the household's keys" (household.signerExpressions.toList.mergeSort (· ≤ ·) == ([phoneKey] ++ ledger.keys).mergeSort (· ≤ ·))
  -- The household's keys as one member of a 2-of-3 with Bob and Carol.
  let (nestedID, nestedD, reg) ← phone.backend.createMultisigAccount "Three households" 2
    [(household.signerExpressions.toList, none), (bob.keys, none), (carol.keys, none)] none
  let account ← need "nested" (MultisigAccount.parse nestedD signet)
  check "2 of 3 members" (account.policySummary == "2 of 3 members") account.policySummary
  check "member sizes" ((account.members.map (·.groups.toList.map (·.size) |>.mergeSort (· ≤ ·))) == some [1, 2, 2])
  check "the nested preview" (previewText account ==
    "2 of 3 members: 3 ways to spend, each needing every key it lists, up to 4 keys. A member short of the keys it needs cannot help.")
    (previewText account)
  check "registered on the Ledger" (reg matches some (.ok "Nano X"))
  check "the Ledger saw both names" ((← nanoX.get).registeredNames == #["Household", "Three households"])
  let registered ← phone.record nestedID
  check "the registration is the Ledger's" ((registered.ledger.map (·.masterFingerprint)) == some ms[1]!.fingerprint)
  let names := Real.signerNames (← phone.multisig.signers.all) registered signet
  check "names: the Ledger" (names.lookup ms[1]!.fingerprint == some "Nano X")
  check "names: Bob" (names.lookup ms[2]!.fingerprint == some "Bob")
  check "names: Carol" (names.lookup carolMaster.fingerprint == some "Carol")
  -- A second Ledger of this phone in the same account is refused.
  phone.useLedger (← simulator 0xE6)
  let nanoSID ← phone.backend.pairLedger "Nano S"
  let some nanoS := (← phone.signers).find? (·.id == nanoSID) | throw (IO.userError "no Nano S")
  check "two Ledgers listed" ((← phone.backend.multisigOverview).ledgers.map (·.name) == ["Nano X", "Nano S"])
  failsWith "two of this phone's Ledgers" (phone.build "Two Ledgers" 2 [[phoneKey], ledger.keys, nanoS.keys])
    Real.oneLedgerPerAccountText
  failsWith "a Ledger account wants a name it can show" (phone.build "Ménage à trois" 2 [[phoneKey], ledger.keys, carol.keys])
    Real.invalidNameText
  check "two accounts" ((← phone.accounts).length == 2)
  check "the household" (householdID != nestedID)

/-! ## NestedMultisigFlowTests (upstream d2ca878) -/

def destinationOf (m : Keys.HDKey) (index : UInt32) : IO String := do
  let d ← needE "destination descriptor" unnamed (Descriptor.parse s!"tr({← keyExpression m})")
  return (← needE "derived" unnamed (d.derived index signet))[0]!.address

def completePaths (s : MultisigScreen) : List (Bool × Nat × Nat) := s.signatures.filter fun (_, a, t) => a ≥ t

def testTwoPhonesWithLedgersAndAThirdMember : IO Unit := do
  let phoneA ← phoneWith 0xA1
  let phoneB ← phoneWith 0xC3
  let ledgerA ← simulator 0xB2
  let ledgerB ← simulator 0xD5
  phoneA.useLedger ledgerA
  phoneB.useLedger ledgerB
  let third ← master 0xD4
  let pairedA ← phoneA.backend.pairLedger "Ledger A"
  let pairedB ← phoneB.backend.pairLedger "Ledger B"
  let some ledgerAInfo := (← phoneA.signers).find? (·.id == pairedA) | throw (IO.userError "no Ledger A")
  let some ledgerBInfo := (← phoneB.signers).find? (·.id == pairedB) | throw (IO.userError "no Ledger B")
  let shareB := (← phoneB.keyExpression) ++ "\n" ++ ledgerBInfo.keys.headD ""
  let savedB ← phoneA.backend.addSignerKeys "Household B" shareB
  let some savedBInfo := (← phoneA.signers).find? (·.id == savedB) | throw (IO.userError "no B")
  check "B's share is two keys" (savedBInfo.keys.length == 2)
  let savedThird ← phoneA.backend.addSignerKeys "Carol" (← keyExpression third)
  let some thirdInfo := (← phoneA.signers).find? (·.id == savedThird) | throw (IO.userError "no Carol")
  let (id, descriptor, reg) ← phoneA.backend.createMultisigAccount "Three households" 2
    [((← phoneA.keyExpression) :: ledgerAInfo.keys, none), (savedBInfo.keys, none), (thirdInfo.keys, none)] none
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  check "nested" account.isNested
  check "2 of 3 members" (account.policySummary == "2 of 3 members")
  check "Ledger A registered it" (reg matches some (.ok "Ledger A"))
  check "Ledger A saw the name" ((← ledgerA.get).registeredNames == #["Three households"])
  check "phone A's record has the registration" (← phoneA.record id).ledger.isSome
  let some infoA := (← phoneA.accounts).find? (·.id == id) | throw (IO.userError "no info")
  let lines := infoA.memberLines
  let has (needle : String) (line : String) := (line.splitOn needle).length > 1
  check "names: this phone with Ledger A" (lines.any fun l => has "(this phone)" l && has "(Ledger A)" l) s!"{lines}"
  check "names: Household B" (lines.any (has "(Household B)")) s!"{lines}"
  check "names: Carol" (lines.any (has "(Carol)")) s!"{lines}"
  check "the members header" (infoA.membersHeader == some "Members · any 2 of 3")
  -- Phone B joins with the descriptor; its own paired Ledger registers it.
  let (joined, regB) ← phoneB.backend.addMultisigAccount "Three households" descriptor
  check "B joined the same account" (joined == id)
  check "Ledger B registered it" (regB matches some (.ok "Ledger B"))
  check "Ledger B saw the name" ((← ledgerB.get).registeredNames == #["Three households"])
  check "B's registration is Ledger B's" (((← phoneB.record id).ledger.map (·.masterFingerprint)) == some (← master 0xD5).fingerprint)
  -- The same coin reaches both phones.
  let height := (← phoneA.record id).createdAtHeight + 1
  let funding := spend #[⟨zeros 32 0x36, 0⟩] #[{ value := 80_000, scriptPubKey := ← spk account 0 }]
  for p in [phoneA, phoneB] do
    discard <| p.multisig.applyMatch (fakeMatch height #[coinbaseAt height, funding]) signet
  check "funded" ((← phoneA.record id).balance == 80_000)
  -- Phone A creates the spend: three groups could finish it, none has.
  let destination ← destinationOf third 1
  let created ← Real.createMultisigSpend phoneA.env phoneA.multisig id destination 50_000 2.0 false
  let screen ← screenOf created
  check "three paths" (screen.signatures.length == 3)
  check "the group titles" (screen.signatureTitles.map (·.1) == ["Group 1 signatures", "Group 2 signatures", "Group 3 signatures"])
  check "both devices wanted" (screen.progress == { phoneHolds := true, phoneUnsigned := true, ledgerHolds := true, ledgerUnsigned := true })
  -- Household A signs with both devices: one member, nothing finishes.
  let signed ← Real.signMultisigSpend phoneA.env phoneA.multisig id created.psbt
  let signed ← Real.signMultisigSpendWithLedger phoneA.env phoneA.multisig id signed.psbt
  let screen ← screenOf signed
  check "one member is not enough" (!(screen.progress.complete || screen.progress.phoneUnsigned || screen.progress.ledgerUnsigned))
  check "share it" (screen.progress.nextStep.startsWith "Share the PSBT")
  -- Household B signs its copy with both devices; A combines it.
  let copy ← Real.signMultisigSpend phoneB.env phoneB.multisig id signed.psbt
  let copy ← Real.signMultisigSpendWithLedger phoneB.env phoneB.multisig id copy.psbt
  let combined ← Real.addPastedPSBT phoneA.env phoneA.multisig id (some signed.psbt) copy.psbt
  let screen ← screenOf combined
  check "two whole members: complete" screen.progress.complete
  check "exactly one leaf finishes, of four keys" (completePaths screen == [(false, 4, 4)]) s!"{screen.signatures}"
  let record ← phoneA.record id
  let full ← needE "psbt" unnamed (PSBT.ofBase64 combined.psbt)
  let (_, tx) ← need "finalize" (account.finalizeSpend full record.utxos (Real.ownedCoordinates record) height)
  check "four signatures, the leaf and its control block" (tx.inputs[0]!.witness.size == 6)

def testAThresholdAccountAsOneMember : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  let ledger ← simulator 0xD5
  phone.useLedger ledger
  let nanoXID ← phone.backend.pairLedger "Nano X"
  let bobID ← phone.backend.addSignerKeys "Bob" (← keyExpression ms[1]!)
  let carolID ← phone.backend.addSignerKeys "Carol" (← keyExpression ms[2]!)
  let daveMaster ← master 0xE5
  let daveID ← phone.backend.addSignerKeys "Dave" (← keyExpression daveMaster)
  let signers ← phone.signers
  let keysOf (id : String) : List String := ((signers.find? (·.id == id)).map (·.keys)).getD []
  let phoneKey ← phone.keyExpression
  -- The family: this phone, Bob and Carol, any two.
  let (familyID, _) ← phone.build "Family" 2 [[phoneKey], keysOf bobID, keysOf carolID]
  let some family := (← phone.accounts).find? (·.id == familyID) | throw (IO.userError "no family")
  check "picker: eligible" (pickerAccountText family true == "2 of 3: any 2 of its 3 keys") (pickerAccountText family true)
  check "picker: not into a member" (pickerAccountText family false == "2 of 3: a member of its own only")
  check "picker: into a member it is not eligible" (!pickerAccountEligible family false && pickerAccountEligible family true)
  let member : BuildMember :=
    { keys := family.signerExpressions.map fun k => { key := k, label := if k == phoneKey then phoneLabel else "Family" },
      name := some "Family", threshold := some 2 }
  check "member title" (member.title == "Family 2-of-3") member.title
  check "member caption" (member.caption == some "any 2 of its 3 keys")
  check "a threshold member" member.isThreshold
  -- The estate: the family, the Ledger and Dave, any two members.
  let (estateID, estateD, reg) ← phone.backend.createMultisigAccount "Estate" 2
    [member.plan, (keysOf nanoXID, none), (keysOf daveID, none)] none
  let account ← need "estate" (MultisigAccount.parse estateD signet)
  check "nested, seven leaves" (account.isNested && account.signersLeaves.size == 7)
  check "the summary" (account.policySummary == "2 of 3 members, one of them 2 of 3") account.policySummary
  check "the preview" (previewText account ==
    "2 of 3 members, one of them 2 of 3: 7 ways to spend, each needing every key it lists, up to 3 keys. A member short of the keys it needs cannot help.")
  let some estate := (← phone.accounts).find? (·.id == estateID) | throw (IO.userError "no estate")
  check "a nested account cannot be one member yet"
    (pickerAccountText estate false == "2 of 3 members, one of them 2 of 3: cannot be one member yet")
  check "member thresholds" ((account.members.map (·.thresholds.toList.mergeSort (· ≤ ·))) == some [1, 1, 2])
  let has (needle : String) (line : String) := (line.splitOn needle).length > 1
  let lines := estate.memberLines
  check "the family line" (lines.any fun l => l.startsWith "any 2 of: " && has "(this phone)" l && has "(Bob)" l && has "(Carol)" l)
    s!"{lines}"
  check "the Ledger line" (lines.any fun l => has "(Nano X)" l && !l.startsWith "any") s!"{lines}"
  check "the Dave line" (lines.any (has "(Dave)")) s!"{lines}"
  check "registered" (reg matches some (.ok "Nano X"))
  check "the Ledger saw the estate" ((← ledger.get).registeredNames == #["Estate"])
  -- A coin, and a spend: the phone's family key and the Ledger are one whole member; Bob completes the family.
  let height := (← phone.record estateID).createdAtHeight + 1
  let funding := spend #[⟨zeros 32 0x37, 0⟩] #[{ value := 80_000, scriptPubKey := ← spk account 0 }]
  discard <| phone.multisig.applyMatch (fakeMatch height #[coinbaseAt height, funding]) signet
  let record ← phone.record estateID
  check "funded" (record.balance == 80_000)
  let owned := Real.ownedCoordinates record
  let tip ← Real.chainTip phone.env
  let destination ← destinationOf daveMaster 1
  let created ← Real.createMultisigSpend phone.env phone.multisig estateID destination 50_000 2.0 false
  check "seven paths" ((← screenOf created).signatures.length == 7)
  let signed ← Real.signMultisigSpend phone.env phone.multisig estateID created.psbt
  let signed ← Real.signMultisigSpendWithLedger phone.env phone.multisig estateID signed.psbt
  let screen ← screenOf signed
  check "not yet" (!(screen.progress.complete || screen.progress.phoneUnsigned || screen.progress.ledgerUnsigned))
  let psbt ← needE "psbt" unnamed (PSBT.ofBase64 signed.psbt)
  let psbt ← need "Bob signs" (account.sign psbt ms[1]! record.utxos owned tip (zeros 32))
  let shown ← Real.reviewMultisigPSBT phone.env phone.multisig estateID psbt.base64
  let screen ← screenOf shown
  check "Bob completes the family: one leaf of three keys" (screen.progress.complete && completePaths screen == [(false, 3, 3)])
    s!"{screen.signatures}"
  let (_, tx) ← need "finalize" (account.finalizeSpend psbt record.utxos owned tip)
  check "three signatures, the leaf and its control block" (tx.inputs[0]!.witness.size == 5)
  -- This phone and Dave: one family key and one whole member, nothing; Carol completes the family.
  let other ← Real.createMultisigSpend phone.env phone.multisig estateID destination 50_000 2.0 false
  let other ← Real.signMultisigSpend phone.env phone.multisig estateID other.psbt
  let o ← needE "psbt" unnamed (PSBT.ofBase64 other.psbt)
  let o ← need "Dave signs" (account.sign o daveMaster record.utxos owned tip (zeros 32))
  check "the phone and Dave are not enough"
    (!((← screenOf (← Real.reviewMultisigPSBT phone.env phone.multisig estateID o.base64)).progress.complete))
  let o ← need "Carol signs" (account.sign o ms[2]! record.utxos owned tip (zeros 32))
  let screen ← screenOf (← Real.reviewMultisigPSBT phone.env phone.multisig estateID o.base64)
  check "Carol completes the family" (screen.progress.complete && (completePaths screen).length == 1)

/-- #92's finding 4: what Join an account says of a pasted descriptor before Save. The policy line is the
signers' alone, so the recovery path is said beside it, and a phone that is on that path only is told so. -/
def testTheJoinCheckSaysTheRecoveryPathAndThisPhonesPart : IO Unit := do
  let phone ← phoneWith 0xA4
  let ms ← masters
  let phoneKey ← phone.keyExpression
  let bob ← keyExpression ms[1]!
  let carol ← keyExpression ms[2]!
  let stranger ← keyExpression (← master 0xD9)
  let text (plan : Option MultisigAccount.RecoveryPlan) (signers : Array String) : IO String := do
    return (← need "descriptor" (MultisigAccount.makeDescriptor 2 signers plan signet)).serialized
  -- no recovery path: the policy, and nothing else to say
  let plain ← phone.backend.checkMultisigDescriptor (← text none #[phoneKey, bob, carol])
  check "join check: no recovery path, no recovery line and no warning"
    (plain.policy == "2 of 3" && plain.recovery.isNone && plain.warning.isNone) s!"{repr plain}"
  -- someone else's key alone after one block: "2 of 3" is not the whole of it
  let swept ← phone.backend.checkMultisigDescriptor (← text (some (.separateKeys 1 #[stranger] 1)) #[phoneKey, bob, carol])
  check "join check: a recovery key after one block is said beside the policy"
    (swept.policy == "2 of 3" && swept.recovery == some "after 1 blocks: the recovery key" && swept.warning.isNone)
    s!"{repr swept}"
  -- this phone on the recovery path only
  let aside ← phone.backend.checkMultisigDescriptor (← text (some (.separateKeys 1 #[phoneKey] 144)) #[bob, carol])
  check "join check: a phone that is only the recovery key is told it does not sign"
    (aside.policy == "2 of 2" && aside.recovery == some "after 144 blocks: the recovery key" &&
     aside.warning == some Real.recoveryOnlyText) s!"{repr aside}"
  -- and the screen shows both
  let form : MultisigAddForm := { descriptor := "d", check := some ("d", .ok aside) }
  let screen := (LeanNative.Html.toWire (LeanNative.Html.list (multisigAddSections { ({} : Model) with multisigAdd := form }))).toJson.compress
  let shows (text : String) : Bool := (screen.splitOn text).length > 1
  check "join check: the screen shows the recovery path and the warning"
    (shows "after 144 blocks: the recovery key" && shows "not one of the signers") screen

/-- What an account's page says of a recovery path of fewer members. The recovery leaves alone can read as
more members than the account has, and it is the members of the policy line above that the page counts. -/
def testRecoveryTextCountsTheAccountsMembers : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  let phoneKey ← phone.keyExpression
  let bob ← keyExpression ms[1]!
  let carol ← keyExpression ms[2]!
  let dave ← keyExpression (← master 0xE5)
  let erin ← keyExpression (← master 0xE6)
  let frank ← keyExpression (← master 0xE7)
  let textOf (id : String) : IO (Option String × Option String) := do
    let info := (← phone.accounts).find? (·.id == id)
    return (info.bind (·.policy), info.bind (·.recovery))
  -- Recovery by all three members: every leaf holds Carol, Dave, Erin and Frank, so they read as one key each.
  let (everyID, everyD, _) ← phone.backend.createMultisigAccount "Everyone" 2
    [([phoneKey, bob], some 1), ([carol, dave, erin], none), ([frank], none)] (some (.fewerSigners 3 144))
  let every ← need "everyone" (MultisigAccount.parse everyD signet)
  check "every member: two recovery leaves" (every.recoveryLeaves.size == 2)
  check "every member: the leaves alone read five members"
    ((every.recoveryMembers.map fun m => (m.threshold, m.groups.size)) == some (5, 5))
  let (policy, recovery) ← textOf everyID
  check "every member: the policy" (policy == some "2 of 3 members, one of them 1 of 2") s!"{policy}"
  check "every member: the recovery text" (recovery == some "after 144 blocks: any 3 of the members") s!"{recovery}"
  -- Recovery by any one member: the 1-of-2 member's keys read as two members.
  let (anyID, anyD, _) ← phone.backend.createMultisigAccount "Anyone" 2
    [([phoneKey, bob], some 1), ([carol], none), ([dave], none)] (some (.fewerSigners 1 144))
  let any ← need "anyone" (MultisigAccount.parse anyD signet)
  check "any member: four recovery leaves" (any.recoveryLeaves.size == 4)
  check "any member: the leaves alone read four members"
    ((any.recoveryMembers.map fun m => (m.threshold, m.groups.size)) == some (1, 4))
  let (policy, recovery) ← textOf anyID
  check "any member: the policy" (policy == some "2 of 3 members, one of them 1 of 2") s!"{policy}"
  check "any member: the recovery text" (recovery == some "after 144 blocks: any 1 of the members") s!"{recovery}"
  -- Every member signs, so the policy reads Erin and Frank as two members, where recovery can tell them one.
  let (allID, allD, _) ← phone.backend.createMultisigAccount "All of us" 3
    [([phoneKey, bob, carol], some 2), ([dave, erin], none), ([frank], none)] (some (.fewerSigners 2 144))
  check "all members: seven recovery leaves" ((← need "all of us" (MultisigAccount.parse allD signet)).recoveryLeaves.size == 7)
  let (policy, recovery) ← textOf allID
  check "all members: the policy" (policy == some "4 of 4 members, one of them 2 of 3") s!"{policy}"
  check "all members: the recovery text" (recovery == some "after 144 blocks: any 2 of the members") s!"{recovery}"
  -- Two members whose every leaf would hold both are an ordinary account, with members only in recovery.
  let (flatID, flatD, _) ← phone.backend.createMultisigAccount "Ordinary" 2
    [([phoneKey, bob], none), ([carol], none)] (some (.fewerSigners 1 144))
  check "ordinary: not nested, two recovery leaves" ((← need "ordinary" (MultisigAccount.parse flatD signet)).recoveryLeaves.size == 2)
  let (policy, recovery) ← textOf flatID
  check "ordinary: the policy" (policy == some "3 of 3") s!"{policy}"
  check "ordinary: the recovery text" (recovery == some "after 144 blocks: any 1 of the members") s!"{recovery}"
  -- Keys of no member, from someone else's descriptor: leaves that read as members of their own, but are not.
  let bare (key : String) := (key.dropEnd "/<0;1>/*".length).copy
  let nums := Winnow.hex Keys.Taproot.unspendableInternalKey
  let (firstKey, secondKey) := (← keyExpression (← master 0xE8), ← keyExpression (← master 0xE9))
  let separate := s!"tr({nums},\{\{sortedmulti_a(2,{phoneKey},{bob}),sortedmulti_a(2,{bare phoneKey}/<2;3>/*,{carol})},\{and_v(v:pk({firstKey}),older(144)),and_v(v:pk({secondKey}),older(144))}})"
  let (policy, recovery) ← textOf (← phone.join "Two heirs" separate)
  check "separate keys: the policy" (policy == some "2 of 2 members, one of them 1 of 2") s!"{policy}"
  check "separate keys: the recovery text" (recovery == some "after 144 blocks: any of 2 recovery groups") s!"{recovery}"
  -- Signers' keys, in leaves that read as more members than the account's two.
  let cross := s!"tr({nums},\{\{sortedmulti_a(2,{phoneKey},{bob}),sortedmulti_a(2,{carol},{dave})},\{and_v(v:multi_a(3,{bare phoneKey}/<2;3>/*,{bare bob}/<2;3>/*,{bare carol}/<2;3>/*),older(144)),and_v(v:multi_a(3,{bare phoneKey}/<4;5>/*,{bare bob}/<4;5>/*,{bare dave}/<2;3>/*),older(144))}})"
  let (policy, recovery) ← textOf (← phone.join "Crossed" cross)
  check "crossed leaves: the policy" (policy == some "1 of 2 members") s!"{policy}"
  check "crossed leaves: the recovery text" (recovery == some "after 144 blocks: any of 2 recovery groups") s!"{recovery}"

def nestedTests : List (String × IO Unit) :=
  [ ("testTwoPhonesWithLedgersAndAThirdMember", testTwoPhonesWithLedgersAndAThirdMember)
  , ("testAThresholdAccountAsOneMember", testAThresholdAccountAsOneMember)
  , ("testRecoveryTextCountsTheAccountsMembers", testRecoveryTextCountsTheAccountsMembers)
  , ("testTheJoinCheckSaysTheRecoveryPathAndThisPhonesPart", testTheJoinCheckSaysTheRecoveryPathAndThisPhonesPart) ]

/-- The signer list is not a wallet's: deleting the wallet keeps `signers.json`, and the list reads back. -/
def testTheSignerListSurvivesDeletingTheWallet : IO Unit := do
  let phone ← phoneWith 0xA1
  let dir ← phone.dir
  discard <| phone.backend.addSignerKeys "Bob" (← keyExpression (← masters)[2]!)
  phone.backend.deleteWallet
  check "signers.json stays" (← (dir / "signers.json").pathExists)
  let o ← phone.backend.multisigOverview
  check "the list reads back after the deletion" (o.signers.map (·.name) == ["Bob"] && o.signerNotice.isNone)

/-- Repeating the same key in one "Save keys someone sent" paste must be refused before writing so
`signers.json` and subsequent backups remain readable. -/
def testASignersOwnKeysMayNotRepeat : IO Unit := do
  let phone ← phoneWith 0xA1
  let twice ← keyExpression (← master 0xE6)
  failsStarting "one signer's keys may not repeat" (phone.backend.addSignerKeys "Twice" s!"{twice} {twice}")
    "Invalid signer storage:"
  check "…and nothing is filed" (← phone.signers).isEmpty
  check "…and the UI validator rejects the repeated paste"
    ((signerKeysError s!"{twice} {twice}" .signet).isSome)
  let reloaded ← RecordsReal.SignerHost.new phone.multisig.signers.keys
  reloaded.configure signet ((← phone.multisig.signers.read).path.bind (·.parent))
  check "…and the list still reads" ((← reloaded.notice.get).isNone)

def signerTests : List (String × IO Unit) :=
  [ ("testPairedLedgerAndSavedKeysPersistAndRefuseDuplicates", testPairedLedgerAndSavedKeysPersistAndRefuseDuplicates)
  , ("testASignersOwnKeysMayNotRepeat", testASignersOwnKeysMayNotRepeat)
  , ("testEveryBackupCarriesTheListAndAnImportMergesIt", testEveryBackupCarriesTheListAndAnImportMergesIt)
  , ("testARestoredListJoinsThePhonesOwn", testARestoredListJoinsThePhonesOwn)
  , ("testABadSignerListIsRefused", testABadSignerListIsRefused)
  , ("testBuilderTakesMembersFromTheListAndAWholeAccountAsOne", testBuilderTakesMembersFromTheListAndAWholeAccountAsOne)
  , ("testTheSignerListSurvivesDeletingTheWallet", testTheSignerListSurvivesDeletingTheWallet) ]

/-! ## MultisigAccountFlowTests: one wallet (upstream #259) -/

/-- Two phones sharing a 2-of-2, the account funded by one block on both; this phone has a stack, so a
broadcast queues with its broadcaster (no peer answers in this fixture). -/
structure TwoPhones where
  phone : Phone
  other : Phone
  id : String
  account : MultisigAccount
  funding : Transaction
  height : UInt32

initialize stackedPhones : IO.Ref (Array Phone) ← IO.mkRef #[]

def twoPhones : IO TwoPhones := do
  let phone ← phoneWith 0xA1
  let other ← phoneWith 0xC3
  Real.buildStackIfNeeded phone.env
  stackedPhones.modify (·.push phone)
  check "this phone has a stack" (← phone.env.get).stack.isSome
  let (id, d) ← phone.build "Two phones" 2 [[← phone.keyExpression], [← other.keyExpression]]
  discard <| other.join "Two phones" d
  let account ← need "account" (MultisigAccount.parse d signet)
  let height := (← phone.record id).createdAtHeight + 1
  let funding := spend #[⟨zeros 32 0x45, 0⟩] #[{ value := 60_000, scriptPubKey := ← spk account 0 }]
  for p in [phone, other] do
    discard <| p.multisig.applyMatch (block height #[funding]) signet
  return { phone, other, id, account, funding, height }

def Phone.status (p : Phone) : IO Status := do return (← p.backend.snapshot).1
def Phone.info (p : Phone) (id : String) : IO MultisigInfo := do
  let some i := (← p.accounts).find? (·.id == id) | throw (IO.userError s!"no account {id}")
  return i

def accountDestination (index : UInt32 := 0) : IO String := do destinationOf (← masters)[1]! index

def accountInputs (id destination : String) (amount : Nat) : SendInputs :=
  { destination, amount := toString amount, network := .signet, accountID := some id }

/-- The other phone signs this phone's draft and this phone takes the signatures back, the way the PSBT
text travels between signers. -/
def collectOtherSignature (t : TwoPhones) : IO Unit := do
  let some d := (← t.phone.record t.id).draft | throw (IO.userError "no draft")
  t.other.backend.adoptDraft t.id d.psbtBase64
  t.other.backend.signDraft t.id
  let some theirs := (← t.other.record t.id).draft | throw (IO.userError "no draft on the other phone")
  t.phone.backend.adoptDraft t.id theirs.psbtBase64

def isV0 (text : String) : Bool :=
  match PSBT.ofBase64 text with
  | .ok p => p.base64V0.toOption == some text
  | .error _ => false

/-- Send, From: the account. The review is the PSBT this phone built; "Sign and continue" files it as the
draft (BIP174 v0), which survives a reload and shows in Transactions; the other phone signs; the broadcast
lands in both phones' lists named with the account, confirms in place, and a reorg re-pends it. -/
def testSendTabSpendsFromAnAccountAcrossTwoPhones : IO Unit := do
  let t ← twoPhones
  let phone := t.phone
  let s ← phone.status
  check "one balance: the account's" (s.accountsBalance == 60_000 && s.balance == 0)
  check "one row: the funding" (s.payments.map (·.item.txid) == [Winnow.displayHex t.funding.txid])
  check "named with the account" ((s.payments.head?.map (·.source)) == some (.account "Two phones"))
  check "received at its height" ((s.payments.head?.map fun r => (r.item.received, r.item.height)) == some (60_000, t.height.toNat))
  let destination ← accountDestination
  let inputs := accountInputs t.id destination 25_000
  let preview ← phone.backend.previewSend inputs
  check "the review names the account" ((preview.account.map fun a => (a.name, a.threshold, a.signerCount)) == some ("Two phones", 2, 2))
  check "the review's amounts" (preview.amount == 25_000 && preview.inputCount == 1 && preview.change == some (60_000 - 25_000 - preview.fee))
  failsWith "no silent payment code from an account" (phone.backend.previewSend (accountInputs t.id "tsp1qqnonsense" 1_000))
    Real.silentPaymentUnsupportedText
  failsWith "a review for other inputs does not sign" (phone.backend.signAndDraft { inputs with amount := "25001" } preview)
    (Real.AppError.sendReviewChanged).text
  discard <| phone.backend.signAndDraft inputs preview
  let record ← phone.record t.id
  let some d := record.draft | throw (IO.userError "no draft")
  check "the draft is BIP174 v0 (fixed upstream bug 1)" (isV0 d.psbtBase64)
  let info ← phone.info t.id
  check "one signature: this phone's" ((info.draft.bind (·.screen)).map (·.signatures) == some [(false, 1, 2)])
  check "signed here" ((info.draft.bind (·.screen)).any (·.progress.signedHere))
  check "the share text is the draft's v0" ((info.draft.map (·.psbt)) == some d.psbtBase64)
  let s ← phone.status
  let some row := s.payments.head? | throw (IO.userError "no rows")
  check "the draft row on top" (row.isDraft && row.source == .draft "Two phones" "1 of 2") s!"{repr row.source}"
  check "the draft row's txid" (some row.item.txid == ((d.txid.toOption).map Winnow.displayHex))
  check "the draft row's amounts" (row.item.spent == 60_000 && row.item.received == (60_000 - 25_000 - preview.fee : Nat) &&
    row.item.fee == some (preview.fee : Int))
  check "the draft row's recipient" ((paymentRecipients {} row.item).map (·.amount) == [25_000])
  phone.multisig.host.configure signet (some (← phone.dir))
  check "the draft survives a reload" ((← phone.record t.id).draft == some d)
  failsWith "one draft per account" (phone.backend.previewSend (accountInputs t.id destination 1_000)) Real.draftInProgressText
  -- Another payment's PSBT cannot be combined into the draft.
  let different ← Real.createMultisigSpend t.other.env t.other.multisig t.id (← accountDestination 1) 1_000 1.0 false
  failsWith "a different payment is not combined" (phone.backend.adoptDraft t.id different.psbt) Real.draftMismatchText
  collectOtherSignature t
  check "complete" ((((← phone.info t.id).draft.bind (·.screen)).map (·.progress.complete)) == some true)
  let txid ← phone.backend.broadcastDraft t.id
  check "the draft's txid went out" (some txid == ((d.txid.toOption).map Winnow.displayHex))
  let record ← phone.record t.id
  check "the draft retired, the bytes kept" (record.draft.isNone && record.inFlight.map (Winnow.displayHex ·.txid) == #[txid])
  let s ← phone.status
  let some pending := s.payments.head? | throw (IO.userError "no rows")
  check "pending, named with the account, its exact fee" (pending.source == .account "Two phones" && pending.item.height == 0 &&
    pending.item.fee == some (preview.fee : Int))
  check "the balance follows" (s.accountsBalance == (60_000 - 25_000 - preview.fee : Nat))
  -- It confirms on both phones: in place here, as the account's spend there.
  let some spendTx := record.inFlight[0]?.bind (·.transaction.toOption) | throw (IO.userError "no bytes")
  for p in [phone, t.other] do
    discard <| p.multisig.applyMatch (block (t.height + 1) #[spendTx]) signet
  let s ← phone.status
  check "two rows, newest first" (s.payments.map (·.item.txid) == [txid, Winnow.displayHex t.funding.txid])
  check "confirmed in place" ((s.payments.head?.map (·.item.height)) == some (t.height + 1).toNat)
  let so ← t.other.status
  check "on the other phone: the account's spend" ((so.payments.head?.map fun r => (r.source, r.item.spent)) ==
    some (.account "Two phones", 60_000))
  check "its draft went with the coin" (← t.other.record t.id).draft.isNone
  -- A reorg below the spend puts it back in flight, bytes still kept.
  phone.multisig.rollBack t.height
  let s ← phone.status
  check "re-pended" ((s.payments.head?.map (·.item.height)) == some 0)
  check "bytes still kept" ((← phone.record t.id).inFlight.map (Winnow.displayHex ·.txid) == #[txid])

/-- A payment between the wallet and one of its accounts is one row. -/
def testATransferBetweenTheWalletAndAnAccountIsOneRow : IO Unit := do
  let t ← twoPhones
  let phone := t.phone
  let some w := (← phone.env.get).wallet | throw (IO.userError "no wallet")
  let walletScript ← match ← (w.scriptPubKey .receive 0).run with
    | .ok sc => pure sc | .error _ => throw (IO.userError "script")
  let walletFunding := spend #[⟨zeros 32 0x46, 0⟩] #[{ value := 30_000, scriptPubKey := walletScript }]
  discard <| phone.env.walletWrite (← phone.env.get).walletSerial "test.apply" (w.apply (block (t.height + 1) #[walletFunding]))
  let change ← match ← (w.scriptPubKey .change 0).run with
    | .ok sc => pure sc | .error _ => throw (IO.userError "script")
  let transfer := spend #[⟨walletFunding.txid, 0⟩]
    #[{ value := 20_000, scriptPubKey := ← spk t.account 1 }, { value := 9_500, scriptPubKey := change }]
  let m := block (t.height + 2) #[transfer]
  discard <| phone.env.walletWrite (← phone.env.get).walletSerial "test.apply" (w.apply m)
  discard <| phone.multisig.applyMatch m signet
  let s ← phone.status
  check "balances" (s.balance == 9_500 && s.accountsBalance == 80_000) s!"{s.balance} {s.accountsBalance}"
  check "three rows" (s.payments.map (·.item.txid) ==
    [Winnow.displayHex transfer.txid, Winnow.displayHex walletFunding.txid, Winnow.displayHex t.funding.txid])
  let some moved := s.payments.head? | throw (IO.userError "no rows")
  check "one transfer row" (moved.source == .transfer "Wallet" "Two phones" 20_000) s!"{repr moved.source}"
  check "carrying the wallet's entry" (moved.accountID.isNone && moved.item.spent == 30_000 && moved.item.fee == some 500)
  check "the payment screen's row" ((s.displayedPayment? (Winnow.displayHex transfer.txid)).map (·.source) == some moved.source)

/-- A backup carries a spend no block has taken, with its bytes, so a restored phone can announce it again;
given up on, its coins are the account's again. -/
def testAnInFlightAccountSpendSurvivesABackupAndCanBeRebroadcastOrGivenUp : IO Unit := do
  let t ← twoPhones
  let phone := t.phone
  let inputs := accountInputs t.id (← accountDestination) 25_000
  let preview ← phone.backend.previewSend inputs
  discard <| phone.backend.signAndDraft inputs preview
  collectOtherSignature t
  let txid ← phone.backend.broadcastDraft t.id
  let json ← phone.backend.exportBundle false
  let bundle ← needE "bundle" unnamed (ImportBundle.decode json)
  let some carried := bundle.vaults.bind (·[0]?) | throw (IO.userError "no account in the backup")
  check "the backup carries the spend in flight" (carried.inFlight.map (Winnow.displayHex ·.txid) == #[txid])
  check "as pending in its history" (((carried.history.find? (Winnow.displayHex ·.txid == txid)).map (·.height)) == some 0)
  check "with bytes that are the spend" ((carried.inFlight[0]?.bind (·.transaction.toOption)).map (Winnow.displayHex ·.txid) == some txid)
  phone.backend.rebroadcastSpend t.id txid
  phone.backend.abandonSpend t.id txid
  let record ← phone.record t.id
  check "given up: nothing in flight, the coin back" (record.inFlight.isEmpty && record.balance == 60_000)
  let s ← phone.status
  check "given up: the balance and the list" (s.accountsBalance == 60_000 && s.payments.map (·.item.txid) == [Winnow.displayHex t.funding.txid])
  failsWith "a spend given up on is not announced" (phone.backend.rebroadcastSpend t.id txid) Real.notInFlightText

/-- Fixed upstream bug 3 through the app's hook: a block confirming the draft's own transaction, broadcast by
the co-signer, advances the paid person's address index here. -/
def testACoSignersBroadcastAdvancesThePaidPersonsIndex : IO Unit := do
  let t ← twoPhones
  let phone := t.phone
  let inputs := accountInputs t.id (← accountDestination) 25_000
  let preview ← phone.backend.previewSend inputs
  discard <| phone.backend.signAndDraft inputs preview
  -- the draft pays a person at index 4 (as a Send to a saved person files it)
  let some d := (← phone.record t.id).draft | throw (IO.userError "no draft")
  Real.fileDraft phone.multisig t.id (some { d with personID := some "bob", paymentIndex := some 4 })
  collectOtherSignature t
  -- the other phone finalizes and broadcasts; its block reaches this phone
  let some theirs := (← t.phone.record t.id).draft | throw (IO.userError "no draft")
  let full ← needE "psbt" unnamed (PSBT.ofBase64 theirs.psbtBase64)
  let record ← phone.record t.id
  let (_, tx) ← need "finalize" (t.account.finalizeSpend full record.utxos (Real.ownedCoordinates record) t.height)
  let advanced ← IO.mkRef (#[] : Array (String × UInt32))
  discard <| phone.multisig.applyMatchPaying (fun p i => advanced.modify (·.push (p, i))) (block (t.height + 1) #[tx]) signet
  check "Bob's index moves past 4 although this phone never broadcast" ((← advanced.get) == #[("bob", 4)])
  check "the draft went with its coin" (← phone.record t.id).draft.isNone

/-- The phones a test built a stack for are stopped when it ends (their tasks would keep the process up). -/
def withStacksStopped (t : IO Unit) : IO Unit := do
  try t finally
    for p in ← stackedPhones.get do p.backend.stopNetworking
    stackedPhones.set #[]

def oneWalletTests : List (String × IO Unit) :=
  [ ("testSendTabSpendsFromAnAccountAcrossTwoPhones", withStacksStopped testSendTabSpendsFromAnAccountAcrossTwoPhones)
  , ("testATransferBetweenTheWalletAndAnAccountIsOneRow", withStacksStopped testATransferBetweenTheWalletAndAnAccountIsOneRow)
  , ("testAnInFlightAccountSpendSurvivesABackupAndCanBeRebroadcastOrGivenUp",
      withStacksStopped testAnInFlightAccountSpendSurvivesABackupAndCanBeRebroadcastOrGivenUp)
  , ("testACoSignersBroadcastAdvancesThePaidPersonsIndex", withStacksStopped testACoSignersBroadcastAdvancesThePaidPersonsIndex) ]

/-! ## HistoryDisplayTests, SendReviewBindingTests, the draft row's leaf (pure) -/

def row (id : UInt8) (height : Nat) (received spent : Int) : HistoryItem :=
  { txid := Winnow.displayHex (zeros 32 id), height, received, spent, fee := none }

/-- The one list: wallet rows, account rows named, a transaction in both histories folded into one transfer
row, drafts on top, newest first. -/
def testPaymentsMergeWalletAndAccountRowsAndFoldTransfers : IO Unit := do
  let walletReceive := row 1 100 10_000 0
  let toAccount := row 2 105 4_000 10_000
  let accountSide := row 2 105 5_000 0
  let fromAccount := row 3 110 0 5_000
  let walletSide := row 3 110 4_500 0
  let bothSpent := row 4 111 0 1_000
  let bothSpentAccount := row 4 111 0 2_000
  let accountPending := row 5 0 0 3_000
  let draft : DisplayedPayment := { item := row 9 0 0 500, source := .draft "Household" "1 of 2", accountID := some "acct" }
  let rows := payments [walletReceive, toAccount, walletSide, bothSpent]
    [("acct", "Household", [accountSide, fromAccount, bothSpentAccount, accountPending])] [draft]
  check "order" (rows.map (·.item.txid) == [draft.item.txid, accountPending.txid, bothSpent.txid, bothSpentAccount.txid,
    fromAccount.txid, toAccount.txid, walletReceive.txid]) s!"{rows.map (·.item.txid.take 2)}"
  check "sources" (rows.map (·.source) == [.draft "Household" "1 of 2", .account "Household", .wallet, .account "Household",
    .transfer "Household" "Wallet" 4_500, .transfer "Wallet" "Household" 5_000, .wallet]) s!"{repr (rows.map (·.source))}"
  check "the transfer row carries the spender's entry" ((rows[4]?.bind (·.accountID)) == some "acct" &&
    (rows[5]?.bind (·.accountID)).isNone && (rows[5]?.map (·.item.spent)) == some 10_000)
  check "account names" (rows.map (·.accountName) ==
    [some "Household", some "Household", none, some "Household", some "Household", some "Household", none])

def testAReviewForTheWalletNeverSignsForAnAccount : IO Unit := do
  let baseline : SendInputs := { destination := "tb1p-destination", amount := "1000", network := .signet, walletID := some "w" }
  check "a review made for the wallet never signs for an account" (baseline != { baseline with accountID := some "household" })
  check "the same inputs are the same review" (baseline == { baseline with accountID := none })

/-- Fixed upstream bug 2: the leaf a draft row shows is chosen by signature counts as numbers. -/
def testTheDraftRowShowsTheLeafClosestToFinishing : IO Unit := do
  check "2 of 3 over an untouched 0 of 12 (upstream picked the longer text)" (bestLeafSignatures [(0, 12), (2, 3)] == some (2, 3))
  check "fewest further signatures" (bestLeafSignatures [(1, 3), (1, 2)] == some (1, 2))
  check "a tie: the most approvals" (bestLeafSignatures [(0, 1), (2, 3)] == some (2, 3))
  check "a full tie: the first path" (bestLeafSignatures [(1, 2), (1, 2)] == some (1, 2))
  check "complete beats incomplete" (bestLeafSignatures [(3, 4), (2, 2)] == some (2, 2))
  check "no path" (bestLeafSignatures [] == none)


/-! ## One mode: the accounts on the home, the rest in Settings -/

def contains (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-- The rendered tree as the shell receives it. -/
def rendered (m : Model) : String := (LeanNative.Html.toWire (view m)).toJson.compress

/-- A phone with a multisig account holding a draft, its rows in the one list, a paired Ledger and saved keys. -/
def modelWithAccounts : Model :=
  let draftItem : HistoryItem := { txid := "dd", height := 0, received := 30_000, spent := 60_000, fee := some 500 }
  let accountItem : HistoryItem := { txid := "aa", height := 120, received := 60_000, spent := 0, fee := none }
  let walletItem : HistoryItem := { txid := "ww", height := 110, received := 10_000, spent := 0, fee := none }
  let account : MultisigInfo :=
    { id := "acct", name := "Household", descriptor := "tr(…)", balance := 60_000, policy := some "2 of 2",
      threshold := 2, signerCount := 2, needsLedgerRegistration := true,
      draft := some { psbt := "cHNidP8BAA", txid := "dd", signatures := "1 of 2" } }
  { stage := .ready, settings := { network := .signet }, walletID := some "w",
    status := { balance := 10_000, accountsBalance := 60_000, history := [walletItem],
                payments := [{ item := draftItem, source := .draft "Household" "1 of 2", accountID := some "acct" },
                             { item := accountItem, source := .account "Household", accountID := some "acct" },
                             { item := walletItem, source := .wallet }] },
    multisig := { accounts := [account], keyExpression := some "[deadbeef/86'/1'/0']tpubXYZ/<0;1>/*",
                  signers := [{ id := "l", isLedger := true, name := "Nano X", keys := ["k"], keysText := "5992698d" },
                              { id := "b", isLedger := false, name := "Bob", keys := ["k2"], keysText := "1a2b3c4d" }] } }

/-- One home (issue 97): the one balance with its "of which…" line, an Accounts section once an account
exists, and the Activity rows that act: a draft opens its collection step, an account's payment its screen.
Signers, the Ledger and building accounts are in Settings → Security; the Send sheet offers From. -/
def testTheOneHomeShowsAccountsAndActs : IO Unit := do
  let m := modelWithAccounts
  let home := rendered m
  check "home: the one balance" (contains home (satsText 70_000))
  check "home: the of-which line" (contains home "of which" && contains home "accountsBalanceText")
  check "home: the Accounts section" (contains home "homeAccountsSection" && contains home "multisigAccount-acct")
  check "home: the draft's step" (contains home "historyDraft-acct" && contains home "1 of 2 signed · tap to continue")
  check "home: no tabs, no mode switch" (!contains home "\"tabs\"" && !contains home "Advanced" && !contains home "simpleModeButton")
  let draftRow := paymentRow m m.status.payments[0]!
  let accountRow := paymentRow m m.status.payments[1]!
  let walletRow := paymentRow m m.status.payments[2]!
  let actions (h : H) := (LeanNative.Html.toWire h).toJson.compress
  check "the draft row opens its collection step" (contains (actions draftRow) "\"button\"")
  check "the account row opens its payment" (contains (actions accountRow) "\"button\"")
  check "the wallet's row opens its payment" (contains (actions walletRow) "\"button\"")
  -- Settings: Security's rows
  let settings := rendered { m with routes := [.settings] }
  for needle in ["Security", "signersButton", "Hardware wallets and keys", "multisigAccountsButton", "Network", "networkPeersButton",
                 "networkSyncButton", "revealPhraseButton", "cloudBackupRow", "Wallet ID"] do
    check s!"Settings has {needle}" (contains settings needle)
  check "Settings has no Advanced row" (!contains settings "advancedModeButton" && !contains settings "Turn on Advanced mode")
  let accounts := rendered (stepHome .openMultisigAccounts { m with routes := [.settings] }).1
  check "Settings → Security → Multisig accounts" (contains accounts "multisigBuildButton" && contains accounts "multisigAddButton" &&
    contains accounts "multisigAccount-acct")
  -- the Send sheet: From, the account's
  let sendModel := { m with send := { inputs := { network := .signet, accountID := some "acct" } } }.present .send
  let send := (LeanNative.Html.toWire (sendSheet sendModel [])).toJson.compress
  check "Send: From" (contains send "sendFromWallet" && contains send "sendFrom-acct")
  check "a review from the account" (sendModel.sendInputs.accountID == some "acct")
  -- without an account, From is not shown
  let none := { sendModel with multisig := { sendModel.multisig with accounts := [] } }
  check "Send without accounts: no From" (!contains (LeanNative.Html.toWire (sendSheet none [])).toJson.compress "sendFromWallet")

/-- The builder starts with this phone as its first member and any 2 of the members (upstream's builder
falls to any 1 when it seeds this phone). -/
def testTheBuilderStartsAtAnyTwoMembers : IO Unit := do
  let (m, _) := stepMultisig .openBuild (modelWithAccounts)
  check "seeded with this phone" (m.multisigBuild.members.map (·.title) == ["This phone"])
  check "any 2 by default" (m.multisigBuild.threshold == 2 && m.multisigBuild.shownThreshold == 1)
  let f := (m.multisigBuild.addPick [{ key := "k2", label := "Bob" }] none none none).clamp .signet
  check "two members: any 2 of 2" (f.threshold == 2 && f.shownThreshold == 2)
  let f := (f.addPick [{ key := "k3", label := "Carol" }] none none none).clamp .signet
  check "three members: still any 2" (f.threshold == 2 && f.members.length == 3)

/-- One navigation stack over the home: Settings, then Security's screens, each popped in turn. -/
def testSettingsPushesOnTheOneStack : IO Unit := do
  let m := modelWithAccounts
  let (m, _) := stepHome .openSettings m
  let (m, _) := stepSigner .openSigners m
  check "Settings pushed Hardware wallets and keys" (m.routes == [.settings, .signers])
  check "and it renders there" (contains (rendered m) "signersPairLedgerButton")
  let (m, _) := stepSigner .pop m
  let (m, cs) := stepHome .openMultisigAccounts m
  check "Multisig accounts, with a fresh overview" (m.routes == [.settings, .multisigAccounts] &&
    cs.any (· matches .multisigOverview _))
  let (m, _) := stepMultisig (.openAccount "acct") m
  check "an account over it" (m.routes == [.settings, .multisigAccounts, .multisigAccount "acct"])
  let (m, _) := stepMultisig .pop m
  let (m, _) := stepHome .pop m
  let (m, _) := stepHome .pop m
  check "back to the home" m.routes.isEmpty

/-- One Send (PORT.md, deliberate departures, user 2026-10-28): the account page has no payment form; its
"Send from this account" opens the Send sheet with the account under From, where an account with a recovery
path offers "Spend with"; a co-signer's PSBT is pasted from the page, and the descriptor is
shared with one button. -/
def testOneSendForAccounts : IO Unit := do
  let base := modelWithAccounts
  let plain : MultisigInfo := { base.multisig.accounts[0]! with draft := none, recovery := some "after 144 blocks: any 1 of the signers" }
  let other : MultisigInfo := { plain with id := "solo", name := "Solo", recovery := none }
  -- in the foreground: the collection step takes answers only then
  let m := { base with multisig := { base.multisig with accounts := [plain, other] }, active := true }
  let (page, _) := stepMultisig (.openAccount "acct") m
  let shown := rendered page
  for needle in ["multisigSendButton", "Send from this account", "multisigPastePSBTButton", "Paste a PSBT from a co-signer",
                 "multisigShareButton", "Share with co-signers", "Everyone who signs needs this to see the account."] do
    check s!"the account page has {needle}" (contains shown needle)
  for needle in ["multisigAddressField", "multisigAmountField", "multisigFeeRateField", "multisigCreateButton", "Create PSBT",
                 "multisigPathPicker", "psbtPasteField", "\"multisigDescriptor\"", "multisigPSBTButton"] do
    check s!"the account page has no {needle}" (!contains shown needle)
  -- Send from this account: the Send sheet, From the account, over the account page
  let (send, cs) := stepMultisig (.sendFrom "acct") page
  check "Send from this account: the Send sheet" (send.hasSheet .send && send.send.inputs.accountID == some "acct" && cs.length == 1)
  check "the account page stays under it" (send.routes == [.multisigAccount "acct"])
  let tab := rendered send
  check "Send: Spend with, for an account with a recovery path" (contains tab "multisigPathPicker" && contains tab "Recovery path")
  check "Send: no recovery caption on the signers' path" (!contains tab "sendRecoveryNote")
  let (rec, _) := stepSend (.setRecovery true) send
  check "Spend with: the recovery path" rec.sendInputs.recovery
  check "the recovery caption" (contains (rendered rec) "Only coins that have not moved for the recovery delay can be spent this way")
  let (solo, _) := stepSend (.setSource (some "solo")) rec
  check "another account: the signers again, no picker" (!solo.sendInputs.recovery && !contains (rendered solo) "multisigPathPicker")
  let (wallet, _) := stepSend (.setSource none) rec
  check "the wallet: no picker" (!wallet.sendInputs.recovery && !contains (rendered wallet) "multisigPathPicker")
  -- a pasted co-signer's PSBT is filed at once, then the collection step opens
  let (pasting, cs) := onHost (.pasted (.accountPSBT "acct") "cHNidP8BAA") page
  check "the paste files the draft" (pasting.collect.busy && cs.any fun c => c matches .adoptDraft _ _ "acct" "cHNidP8BAA")
  let (opened, _) := onHost (.collected pasting.generation pasting.collect.epoch "acct" true) pasting
  check "then the collection step" (opened.routes == [.multisigAccount "acct", .multisigPSBT "acct"] && !opened.collect.busy)
  let (empty, _) := onHost (.pasted (.accountPSBT "acct") "  ") page
  check "an empty clipboard says so on the page" (contains (rendered empty) "The clipboard holds no PSBT.")
  -- with a draft, the page points at it instead
  let drafted := rendered (stepMultisig (.openAccount "acct") base).1
  check "a draft: Payment awaiting signatures" (contains drafted "multisigDraftButton" && !contains drafted "multisigSendButton")

/-- Plain wording for creating and joining (PORT.md, deliberate departures, user 2026-10-28). -/
def testPlainCreateAndJoinWording : IO Unit := do
  let m := modelWithAccounts
  let wallet := rendered { m with routes := [.settings, .multisigAccounts] }
  for needle in ["Accounts that need more than one signature to spend.", "Create an account", "Join an account",
                 "You choose who signs, then share the account with them.", "Paste the account someone shared with you.",
                 "multisigBuildButton", "multisigAddButton"] do
    check s!"Multisig accounts: {needle}" (contains wallet needle)
  check "Multisig accounts: no jargon" (!contains wallet "k-of-n" && !contains wallet "Join with a descriptor")
  let (join, _) := stepMultisig .openAdd m
  let shown := rendered join
  for needle in ["Join an account", "Send this to whoever is creating the account.", "Paste the account (tr(…) or wsh(…))",
                 "Winnow finds coins sent to it from now on.", "multisigKeyText", "multisigDescriptorField"] do
    check s!"Join: {needle}" (contains shown needle)
  for needle in ["Copy 2-of-2 template", "NUMS", "/<0;1>/* suffix", "Add multisig account"] do
    check s!"Join has no {needle}" (!contains shown needle)
  let (build, _) := stepMultisig .openBuild m
  check "Builder: Create an account" (contains (rendered build) "Create an account")

/-- The phone locks while the person approves on the Ledger, or while a payment broadcasts: the scene goes to
the background, which starts a new generation, and the answer comes back from the old one. It still lands
(0.9.1 left "Creating…" and "Sending…" up for good, with the payment sent); a network switch still drops it. -/
def testAnswersFinishAcrossTheBackground : IO Unit := do
  let m := modelWithAccounts
  let building := { m with multisigBuild := { m.multisigBuild with name := "Pair", creating := true } }
  let g := building.generation
  let (away, _) := onHost (.scene false) building
  let (back, _) := onHost (.scene true) away
  check "the background started a new generation" (back.generation != g)
  let (done, cs) := onHost (.multisigCreated g "id1" "tr(…)" (some (.ok "nnn"))) back
  check "the account built before the background shows" (!done.multisigBuild.creating &&
    done.multisigBuild.created.any (·.1 == "id1") && done.multisigBuild.registration matches some (.ok "nnn"))
  check "the overview is asked for in the new generation" (cs.any fun | .multisigOverview g' => g' == back.generation | _ => false)
  check "and the screen says so" (contains (rendered (stepMultisig .openBuild done).1) "Create an account" &&
    !contains (rendered done) "Creating…")
  let (failed, _) := onHost (.failed g (.multisig .build) false "the Ledger did not answer in time") back
  check "a failure from before the background shows too" (!failed.multisigBuild.creating &&
    failed.multisigBuild.error == some "the Ledger did not answer in time")
  -- pairing: the same
  let (pairing, _) := stepMultisig .openLedgerPair m
  let (pairing, _) := stepMultisig (.setLedgerName "nnn") pairing
  let (pairing, cs) := stepMultisig .pairLedger pairing
  let some pg := cs.findSome? fun | .pairLedger g' _ => some g' | _ => none
    | check "Pair a Ledger asks the backend" false
  let (paired, _) := onHost (.ledgerPaired pg "sig1") (onHost (.scene true) (onHost (.scene false) pairing).1).1
  check "pairing finished across the background" (!paired.ledgerPair.pairing && paired.routes.getLast? != some .ledgerPair)
  -- a payment broadcast while the phone was locked: the receipt shows and Send is free again
  let paying := { m with send := { m.send with sending := true }, spendingInFlight := true }
  let pg := paying.generation
  let (back, _) := onHost (.scene true) (onHost (.scene false) paying).1
  let (paid, cs) := onHost (.sent pg "tx1" []) back
  check "the payment's receipt shows after the background" (!paid.send.sending && paid.send.sentTxid == some "tx1")
  check "its follow-ups run in the new generation" (cs.any fun | .refresh g' => g' == back.generation | _ => false)
  -- another wallet: dropped
  let (other, _) := building.switchNetwork .mainnet
  let (other, _) := onHost (.multisigCreated g "id1" "tr(…)" none) { other with multisigBuild := building.multisigBuild }
  check "another network's wallet drops it" other.multisigBuild.created.isNone

/-- Every stale-generation, wrong-epoch, backgrounded, registration-error, and route edge guard in
`Model.onMultisigHost`, plus the non-multisig wildcard arm. -/
def testOnMultisigHostGuards : IO Unit := do
  let base := { modelWithAccounts with active := true }
  let g := base.generation
  let stale := g + 99
  let (switched, _) := base.switchNetwork .mainnet
  -- .multisig: stale dropped, current updates and clears loadingDraft
  let loading := { base with collect := { base.collect with loadingDraft := true } }
  check "onMultisigHost.multisig: stale dropped" (onHost (.multisig stale {}) loading).1.collect.loadingDraft
  check "onMultisigHost.multisig: current clears loadingDraft" (!(onHost (.multisig g base.multisig) loading).1.collect.loadingDraft)
  -- .multisigChecked: stale or mismatched trimmed text dropped, matching sets check
  let adding := { base with multisigAdd := { descriptor := "  tr(x)  " }, routes := [.multisigAdd] }
  check "onMultisigHost.multisigChecked: stale dropped" (onHost (.multisigChecked stale "tr(x)" (.error "bad")) adding).1.multisigAdd.check.isNone
  check "onMultisigHost.multisigChecked: text mismatch dropped" (onHost (.multisigChecked g "tr(other)" (.error "bad")) adding).1.multisigAdd.check.isNone
  let chk : MultisigCheck := { policy := "2 of 2", firstAddress := some "tb1p..." }
  check "onMultisigHost.multisigChecked: matching sets check"
    (match (onHost (.multisigChecked g "tr(x)" (.ok chk)) adding).1.multisigAdd.check with
     | some ("tr(x)", .ok c) => c == chk | _ => false)
  -- .multisigAdded: other wallet dropped; registration error stays on screen with saved=true; ok pops .multisigAdd and leaves other routes alone
  let savingAdd := { adding with multisigAdd := { adding.multisigAdd with saving := true } }
  check "onMultisigHost.multisigAdded: other wallet dropped" (onHost (.multisigAdded g "id1" none) { switched with multisigAdd := savingAdd.multisigAdd }).1.multisigAdd.saving
  let (regErr, regErrCs) := onHost (.multisigAdded g "id1" (some (.error "denied"))) savingAdd
  check "onMultisigHost.multisigAdded: registration error stays on screen with Done"
    (!regErr.multisigAdd.saving && regErr.multisigAdd.saved && regErr.multisigAdd.error.isSome &&
     regErr.routes == [.multisigAdd] && (regErrCs matches [.multisigOverview _]))
  let (popped, poppedCs) := onHost (.multisigAdded g "id1" (some (.ok "Nano X"))) savingAdd
  check "onMultisigHost.multisigAdded: ok pops .multisigAdd"
    (!popped.multisigAdd.saving && popped.routes.isEmpty && (poppedCs matches [.multisigOverview _]))
  let (keptRoute, _) := onHost (.multisigAdded g "id1" none) { savingAdd with routes := [.settings] }
  check "onMultisigHost.multisigAdded: other route stays" (keptRoute.routes == [.settings])
  -- .ledgerRegistered: other wallet dropped; ok updates matching created build (with and without paired Ledger), leaves unrelated created alone; error records ledgerRegisterError
  let regM := { base with ledgerRegistering := some "a1", multisigBuild := { created := some ("a1", "tr(…)"), members := [] } }
  check "onMultisigHost.ledgerRegistered: other wallet dropped" (onHost (.ledgerRegistered g "a1" (.ok ())) { switched with ledgerRegistering := some "a1" }).1.ledgerRegistering.isSome
  let (regOkDefault, _) := onHost (.ledgerRegistered g "a1" (.ok ())) regM
  check "onMultisigHost.ledgerRegistered: ok without paired Ledger falls back to 'the Ledger'"
    (regOkDefault.ledgerRegistering.isNone && (regOkDefault.multisigBuild.registration matches some (.ok "the Ledger")) && regOkDefault.ledgerRegisterError.isNone)
  let (regOkUnrelated, _) := onHost (.ledgerRegistered g "other" (.ok ())) regM
  check "onMultisigHost.ledgerRegistered: ok for other id leaves build registration alone"
    (regOkUnrelated.ledgerRegistering.isNone && regOkUnrelated.multisigBuild.registration.isNone)
  let (regFail, _) := onHost (.ledgerRegistered g "a1" (.error "rejected")) regM
  check "onMultisigHost.ledgerRegistered: error records ledgerRegisterError"
    (regFail.ledgerRegistering.isNone && regFail.ledgerRegisterError == some ("a1", "rejected"))
  -- .multisigRemoved: other wallet dropped; pops matching account route; leaves other route
  let onAcct := { base with routes := [.multisigAccount "acct"] }
  check "onMultisigHost.multisigRemoved: other wallet dropped" ((onHost (.multisigRemoved g "acct") { switched with routes := [.multisigAccount "acct"] }).1.routes == [.multisigAccount "acct"])
  check "onMultisigHost.multisigRemoved: pops matching account" (onHost (.multisigRemoved g "acct") onAcct).1.routes.isEmpty
  check "onMultisigHost.multisigRemoved: keeps different route" ((onHost (.multisigRemoved g "other") onAcct).1.routes == [.multisigAccount "acct"])
  -- .drafted: other wallet clears spendingInFlight only; same wallet advances collect epoch and sets collecting
  let inFlight := { switched with spendingInFlight := true, send := { sending := true } }
  let (drOther, drOtherCs) := onHost (.drafted g "acct") inFlight
  check "onMultisigHost.drafted: other wallet clears spendingInFlight and drops" (!drOther.spendingInFlight && drOther.send.collecting.isNone && drOtherCs.isEmpty)
  let (drOk, drOkCs) := onHost (.drafted g "acct") { base with spendingInFlight := true, send := { sending := true } }
  check "onMultisigHost.drafted: same wallet opens collection"
    (!drOk.spendingInFlight && !drOk.send.sending && drOk.send.collecting == some "acct" && drOk.collect.loadingDraft && drOkCs.length == 2)
  -- .handedOver: rejected on wrong gen / epoch / account / inactive
  let collecting := { base with routes := [.multisigPSBT "acct"], collect := { epoch := 3, busy := true, pasted := "abc" } }
  check "onMultisigHost.handedOver: wrong epoch dropped" (onHost (.handedOver g 2 "acct" "1") collecting).2.isEmpty
  check "onMultisigHost.handedOver: inactive dropped" (onHost (.handedOver g 3 "acct" "1") { collecting with active := false }).2.isEmpty
  check "onMultisigHost.handedOver: wrong account dropped" (onHost (.handedOver g 3 "other" "1") collecting).2.isEmpty
  -- .collected: rejected still refreshes overview; accepted clears pasted only when fromPaste=true and pushes .multisigPSBT from .multisigAccount
  let (colRej, colRejCs) := onHost (.collected stale 3 "acct" true) collecting
  check "onMultisigHost.collected: stale asks overview and keeps busy" (colRej.collect.busy && (colRejCs matches [.multisigOverview _]))
  let (colKeep, _) := onHost (.collected g 3 "acct" false) collecting
  check "onMultisigHost.collected: non-paste keeps pasted text" (!colKeep.collect.busy && colKeep.collect.pasted == "abc" && colKeep.routes == [.multisigPSBT "acct"])
  let (colClear, _) := onHost (.collected g 3 "acct" true) { collecting with routes := [.multisigAccount "acct"] }
  check "onMultisigHost.collected: paste from account clears pasted and pushes PSBT"
    (!colClear.collect.busy && colClear.collect.pasted == "" && colClear.routes == [.multisigAccount "acct", .multisigPSBT "acct"])
  -- .spendHandled: current refreshes, stale drops
  check "onMultisigHost.spendHandled: current refreshes" ((onHost (.spendHandled g "acct" "tx") base).2 matches [.multisigOverview _, .refresh _])
  check "onMultisigHost.spendHandled: stale drops" ((onHost (.spendHandled stale "acct" "tx") base).2.isEmpty)
  -- .ledgerPaired: other wallet dropped; same wallet pops .ledgerPair and leaves other routes
  let pairing := { base with ledgerPair := { pairing := true }, routes := [.ledgerPair] }
  check "onMultisigHost.ledgerPaired: other wallet dropped" (onHost (.ledgerPaired g "s1") { switched with ledgerPair := { pairing := true } }).1.ledgerPair.pairing
  check "onMultisigHost.ledgerPaired: pops .ledgerPair" (onHost (.ledgerPaired g "s1") pairing).1.routes.isEmpty
  check "onMultisigHost.ledgerPaired: keeps other route" ((onHost (.ledgerPaired g "s1") { pairing with routes := [.settings] }).1.routes == [.settings])
  -- .ledgerAddressShown: dropped on wrong wallet/id/index; ok and error both update result
  let verifying := { base with ledgerVerify := { id := "acct", index := 2, checking := true } }
  check "onMultisigHost.ledgerAddressShown: wrong wallet dropped" (onHost (.ledgerAddressShown g "acct" 2 (.ok "addr")) { switched with ledgerVerify := verifying.ledgerVerify }).1.ledgerVerify.checking
  check "onMultisigHost.ledgerAddressShown: wrong id dropped" (onHost (.ledgerAddressShown g "other" 2 (.ok "addr")) verifying).1.ledgerVerify.checking
  check "onMultisigHost.ledgerAddressShown: wrong index dropped" (onHost (.ledgerAddressShown g "acct" 3 (.ok "addr")) verifying).1.ledgerVerify.checking
  let (vOk, _) := onHost (.ledgerAddressShown g "acct" 2 (.ok "addr")) verifying
  check "onMultisigHost.ledgerAddressShown: ok sets non-error result" (!vOk.ledgerVerify.checking && vOk.ledgerVerify.result.map (·.2) == some false)
  let (vErr, _) := onHost (.ledgerAddressShown g "acct" 2 (.error "denied")) verifying
  check "onMultisigHost.ledgerAddressShown: error sets error result" (!vErr.ledgerVerify.checking && vErr.ledgerVerify.result == some ("denied", true))
  -- .draftBroadcast: rejected clears spendingInFlight and refreshes; accepted updates Send sheet vs account page
  let (bcRej, bcRejCs) := onHost (.draftBroadcast g 99 "acct" "tx1") { collecting with spendingInFlight := true }
  check "onMultisigHost.draftBroadcast: rejected clears spendingInFlight and refreshes"
    (!bcRej.spendingInFlight && (bcRejCs matches [.refresh _, .multisigOverview _]))
  let (bcSend, bcSendCs) := onHost (.draftBroadcast g 3 "acct" "tx1") { collecting with spendingInFlight := true, send := { collecting := some "acct" } }
  check "onMultisigHost.draftBroadcast: from Send sets sentTxid and requests rawTransaction"
    (!bcSend.spendingInFlight && bcSend.send.sentTxid == some "tx1" && bcSend.send.collecting.isNone && bcSendCs.length == 4)
  let (bcAcct, bcAcctCs) := onHost (.draftBroadcast g 3 "acct" "tx2") { collecting with spendingInFlight := true }
  check "onMultisigHost.draftBroadcast: from account sets broadcastTxid"
    (!bcAcct.spendingInFlight && bcAcct.collect.broadcastTxid == some "tx2" && bcAcctCs.length == 3)
  -- wildcard arm on non-multisig Host event
  check "onMultisigHost: non-multisig event is a no-op" ((base.onMultisigHost .sceneInactive).2.isEmpty)

/-- Every branch of `Model.onSyncHost` and `Model.onSendHost` including stale generations, mismatched inputs,
card-payment re-read triggers, receipt confirmations, and fee-bump error/mismatch paths. -/
def testOnSyncAndSendHostGuards : IO Unit := do
  let base := { modelWithAccounts with active := true, walletID := some "w1" }
  let g := base.generation
  let stale := g + 99
  let (switched, _) := base.switchNetwork .mainnet
  -- onSyncHost.snapshot: stale dropped; continuedSyncGen accepted; card payment triggers .records; confirmed receipt & unconfirmed filter; inactive skips loadPayment
  check "onSyncHost.snapshot: stale dropped" ((base.onSyncHost (.snapshot stale { balance := 5 } .idle false)).1.status.balance == base.status.balance)
  let cardPerson : Person := { id := "p1", name := "Ada", hasCard := true }
  let histIn : HistoryItem := { txid := "txIn", height := 10, received := 5000, spent := 0, fee := none }
  let mSnap := { base with
    status := { syncing := true },
    records := { people := [cardPerson] },
    receive := { address := "tb1p1", unconfirmed := [("txIn", 5000), ("txStay", 1000)] },
    send := { sentTxid := some "txIn" } }
  let (afterSnap, snapCs) := mSnap.onSyncHost (.snapshot g { syncing := false, history := [histIn] } .synced true)
  check "onSyncHost.snapshot: confirms sentTxid, drops confirmed unconfirmed, reloads records for card"
    (afterSnap.send.confirmedHeight == some 10 && afterSnap.receive.unconfirmed == [("txStay", 1000)] &&
     snapCs.any (· matches .records _))
  let (_, inactiveCs) := { mSnap with active := false, continuedSync := some (.running "bg" .signet g none) }.onSyncHost
    (.snapshot g { syncing := false, history := [histIn] } .synced true)
  check "onSyncHost.snapshot: inactive skips loadPayment and records" (!inactiveCs.any (· matches .records _))
  -- onSyncHost.records / updated / receiveAddress / unconfirmed / failed / wildcard
  check "onSyncHost.records: stale dropped" ((base.onSyncHost (.records stale { people := [cardPerson] })).1.records.people.isEmpty)
  check "onSyncHost.records: current applied" ((base.onSyncHost (.records g { people := [cardPerson] })).1.records.people.length == 1)
  check "onSyncHost.updated: other wallet dropped" ((switched.onSyncHost (.updated g .none { people := [cardPerson] })).1.records.people.isEmpty)
  check "onSyncHost.updated: none keeps sheets" ((base.onSyncHost (.updated g .none {})).2.isEmpty)
  let withAddPerson := { base with sheets := [.addPerson] }
  check "onSyncHost.updated: senderLabeled closes addPerson" ((withAddPerson.onSyncHost (.updated g .senderLabeled {})).1.sheets.isEmpty)
  let withLabel := { base with receive := { editingLabel := true } }
  check "onSyncHost.updated: labelSaved finishes label" (!(withLabel.onSyncHost (.updated g .labelSaved {})).1.receive.editingLabel)
  check "onSyncHost.receiveAddress: without sheet dropped" ((base.onSyncHost (.receiveAddress g "tb1pNew")).1.receive.address == "")
  check "onSyncHost.receiveAddress: with sheet applied" (({ base with sheets := [.receive] }.onSyncHost (.receiveAddress g "tb1pNew")).1.receive.address == "tb1pNew")
  let recvM := { base with receive := { address := "tb1pA" } }
  let (recv1, _) := recvM.onSyncHost (.unconfirmed g "tb1pA" "txU" 2500)
  check "onSyncHost.unconfirmed: matching address appends once" (recv1.receive.unconfirmed == [("txU", 2500)])
  check "onSyncHost.unconfirmed: duplicate ignored" ((recv1.onSyncHost (.unconfirmed g "tb1pA" "txU" 2500)).1.receive.unconfirmed == [("txU", 2500)])
  check "onSyncHost.unconfirmed: wrong address or stale ignored"
    ((recvM.onSyncHost (.unconfirmed stale "tb1pA" "txU" 2500)).1.receive.unconfirmed.isEmpty &&
     (recvM.onSyncHost (.unconfirmed g "tb1pOther" "txU" 2500)).1.receive.unconfirmed.isEmpty)
  check "onSyncHost.failed: other wallet dropped" ((switched.onSyncHost (.failed g (.payment .send) false "boom")).1.send.error.isNone)
  check "onSyncHost.failed: same wallet records error" ((base.onSyncHost (.failed g (.payment .send) false "boom")).1.send.error == some "boom")
  check "onSyncHost: wildcard no-op" ((base.onSyncHost .sceneInactive).2.isEmpty)
  -- onSendHost: resolvedRate, previewed, sent, rawTransaction, relay, paymentLoaded, pendingRate, bumpPreviewed, bumped, wildcard
  let inputs := base.sendInputs
  check "onSendHost.resolvedRate: stale or mismatched dropped"
    ((base.onSendHost (.resolvedRate stale inputs 2000)).1.send.resolvedRateMilli.isNone &&
     (base.onSendHost (.resolvedRate g { inputs with override := "9" } 2000)).1.send.resolvedRateMilli.isNone)
  check "onSendHost.resolvedRate: matching sets rate" ((base.onSendHost (.resolvedRate g inputs 2000)).1.send.resolvedRateMilli == some 2000)
  let prev : Preview := { destination := "tb1p...", amount := 1000, fee := 200, feeRateMilli := 1000, inputCount := 1, change := none, locktimeLagsTip := false }
  let reviewingM := { base with send := { reviewing := true } }
  let (prevMiss, _) := reviewingM.onSendHost (.previewed g { inputs with amount := "999" } prev)
  check "onSendHost.previewed: mismatched inputs clears reviewing without storing preview" (!prevMiss.send.reviewing && prevMiss.send.preview.isNone)
  let (prevHit, _) := reviewingM.onSendHost (.previewed g inputs prev)
  check "onSendHost.previewed: matching stores preview" (!prevHit.send.reviewing && prevHit.send.preview.isSome)
  check "onSendHost.sent: other wallet dropped" ((switched.onSendHost (.sent g "tx1" [])).1.send.sentTxid.isNone)
  let (sentM, sentCs) := ({ base with send := { sending := true }, spendingInFlight := true }).onSendHost (.sent g "tx1" ["addr1"])
  check "onSendHost.sent: same wallet sets receipt and 3 follow-ups"
    (!sentM.send.sending && !sentM.spendingInFlight && sentM.send.sentTxid == some "tx1" && sentCs.length == 3)
  check "onSendHost.rawTransaction: mismatched txid or stale dropped"
    ((sentM.onSendHost (.rawTransaction stale "tx1" (some "02"))).1.send.rawTransaction.isNone &&
     (sentM.onSendHost (.rawTransaction g "txOther" (some "02"))).1.send.rawTransaction.isNone)
  check "onSendHost.rawTransaction: matching stores hex" ((sentM.onSendHost (.rawTransaction g "tx1" (some "02"))).1.send.rawTransaction == some "02")
  check "onSendHost.relay: stale dropped, current recorded"
    ((sentM.onSendHost (.relay stale "tx1" (.announced 1))).1.send.relayLog.isEmpty &&
     !(sentM.onSendHost (.relay g "tx1" (.announced 1))).1.send.relayLog.isEmpty)
  let payLoadM := { base with payment := { loading := true } }
  check "onSendHost.paymentLoaded: other wallet dropped" ((switched.onSendHost (.paymentLoaded g "tx1")).2.isEmpty)
  let (payDone, payCs) := payLoadM.onSendHost (.paymentLoaded g "tx1")
  check "onSendHost.paymentLoaded: same wallet clears loading and refreshes" (!payDone.payment.loading && (payCs matches [.refresh _]))
  let bumpM := { base with feeBump := { txid := "txB", targetText := "5" }, spendingInFlight := true }
  check "onSendHost.pendingRate: stale or wrong txid dropped"
    ((bumpM.onSendHost (.pendingRate stale "txB" 2000 "4")).2.isEmpty &&
     (bumpM.onSendHost (.pendingRate g "other" 2000 "4")).2.isEmpty)
  let (prOk, prOkCs) := bumpM.onSendHost (.pendingRate g "txB" 2000 "4")
  check "onSendHost.pendingRate: parseable text previews bump" (prOk.feeBump.targetText == "4" && prOkCs.length == 1)
  let (prBad, prBadCs) := bumpM.onSendHost (.pendingRate g "txB" 2000 "not-a-rate")
  check "onSendHost.pendingRate: unparseable text skips preview" (prBad.feeBump.targetText == "not-a-rate" && prBadCs.isEmpty)
  let bp : WinnowApp.FeeBumpPreview := { feeRateMilli := 5000, fee := 700, change := none }
  check "onSendHost.bumpPreviewed: mismatched text dropped" ((bumpM.onSendHost (.bumpPreviewed g "txB" "9" bp)).1.feeBump.reviewed.isNone)
  check "onSendHost.bumpPreviewed: matching stores review" ((bumpM.onSendHost (.bumpPreviewed g "txB" "5" bp)).1.feeBump.reviewed == some ("5", bp))
  let (bOther, bOtherCs) := ({ switched with spendingInFlight := true }).onSendHost (.bumped g "txB" "txB2")
  check "onSendHost.bumped: other wallet clears spendingInFlight only" (!bOther.spendingInFlight && bOtherCs.isEmpty)
  let (bWrong, bWrongCs) := bumpM.onSendHost (.bumped g "other" "txB2")
  check "onSendHost.bumped: wrong txid clears spendingInFlight and refreshes" (!bWrong.spendingInFlight && bWrong.feeBump.replacement.isNone && (bWrongCs matches [.refresh _]))
  let (bOk, bOkCs) := bumpM.onSendHost (.bumped g "txB" "txB2")
  check "onSendHost.bumped: matching records replacement" (!bOk.spendingInFlight && bOk.feeBump.replacement == some "txB2" && (bOkCs matches [.refresh _]))
  check "onSendHost: wildcard no-op" ((base.onSendHost .sceneInactive).2.isEmpty)

/-! ## Settings → Security → Hardware wallets and keys, as a person uses it (#46)

The Model gets what a tap sends (`step`), the commands run through the app's own `perform` against a phone's
real backend, and every answer comes back through `onHost` (the signer answers through `onSignerHost`); the
screens are read as the shell receives them. -/

/-- The shell's side of `perform`: the answers it posts, collected; `clipboard.get` answers `clipboard`, every
other capability says yes. -/
structure Shell where
  posted : IO.Ref (Array Host)
  clipboard : IO.Ref String
  /-- How many answers `perform` posts for each command the flow runs (`answersTo`, or more). -/
  answers : Cmd → Option Nat

/-- How many answers `perform` posts for the commands this flow runs; none for the ones it leaves out. -/
def answersTo : Cmd → Option Nat
  | .multisigOverview .. | .addSignerKeys .. | .renameSigner .. | .removeSigner .. | .paste ..
  | .checkMultisigDescriptor .. | .addMultisigAccount .. | .removeMultisigAccount .. | .newMultisigAddress ..
  | .discardDraft .. => some 1
  | _ => none

def Shell.new (answers : Cmd → Option Nat := answersTo) : IO Shell := do
  return { posted := ← IO.mkRef #[], clipboard := ← IO.mkRef "", answers }

def Shell.fx (s : Shell) : LeanNative.Native.Effects Host where
  post h := s.posted.modify (·.push h)
  cap _ _ _ := pure ()
  ask name _ := do
    if name == "clipboard.get" then return Task.pure (Lean.Json.mkObj [("text", Lean.Json.str (← s.clipboard.get))])
    return Task.pure (Lean.Json.mkObj [("ok", Lean.Json.bool true)])

/-- Runs `cs` through `perform`, each answer back through `onHost` and what that asks for in turn; the model
after, and the commands left out. -/
partial def Shell.run (s : Shell) (m : Model) (cs : List Cmd) : IO (Model × List Cmd) := do
  let mut m := m
  let mut left : List Cmd := []
  for c in cs do
    match s.answers c with
    | none => left := left ++ [c]
    | some n =>
      let before := (← s.posted.get).size
      WinnowApp.perform c s.fx
      unless ← TestKit.Regtest.waitUntil 10_000 (every := 2) (do return (← s.posted.get).size ≥ before + n) do
        throw (IO.userError "a command posted no answer within 10 s")
      for h in (← s.posted.get).extract before (before + n) do
        let (m', cs') := onHost h m
        let (m', rest) ← s.run m' cs'
        m := m'
        left := left ++ rest
  return (m, left)

def Shell.tap (s : Shell) (msg : Msg) (m : Model) : IO (Model × List Cmd) := do
  let (m, cs) := step msg m
  s.run m cs

/-- #46: a signer saved from pasted keys, opened, renamed on submit and on leaving, a duplicate and a bad paste
refused, and one an account still uses removed (the app allows it: "Accounts already built with it are not
changed"), the Signers list checked after each step. -/
def testSignersAddOpenRenameRemove : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  backendRef.set phone.backend
  let sh ← Shell.new
  let bobPhone ← keyExpression ms[2]!
  let bobLedger ← keyExpression (← master 0xD4)
  let carolKey ← keyExpression (← master 0xE5)
  let fp (k : String) := keyFingerprint k .signet
  let m : Model := { stage := .ready, active := true, walletID := some "w", settings := { network := .signet } }
  let shown := rendered { m with routes := [.settings] }
  check "Settings: the Signers row, no count for this phone alone" (contains shown "signersButton" &&
    contains shown "Hardware wallets and keys" && signersSummary m.multisig == "")
  let (m, _) ← sh.tap (.signer .openSigners) m
  check "Signers: opens with the overview" (m.routes == [.signers] && m.multisig.keyExpression.isSome && m.multisig.signers.isEmpty)
  let list := rendered m
  check "Signers: this phone's key, Pair a Ledger, Save keys someone sent"
    (contains list "signersOwnFingerprint" && contains list (m.multisig.ownFingerprint.getD "?") &&
     contains list "signersPairLedgerButton" && contains list "signersAddKeysButton" && !contains list "signerRow-")
  -- Save keys someone sent: Bob's phone and Ledger, pasted together
  let (m, _) ← sh.tap (.signer .openKeysAdd) m
  check "Save keys: the screen, Save off" (m.routes == [.signers, .signerKeysAdd] && !m.signerKeys.canSave .signet &&
    contains (rendered m) "Save keys")
  let (m, _) ← sh.tap (.signer (.setKeysName "Bob")) m
  sh.clipboard.set "tpubnonsense"
  let (bad, _) ← sh.tap (.signer .pasteKeys) m
  check "Save keys: a paste that is no key says why, and Save stays off"
    (bad.signerKeys.text == "tpubnonsense" && contains (rendered bad) "signerKeysError" && (stepSigner .saveKeys bad).2.isEmpty)
  sh.clipboard.set s!" {bobPhone}\n{bobLedger} "
  let (m, _) ← sh.tap (.signer .pasteKeys) bad
  let shown := rendered m
  check "Save keys: both keys, one signer" (contains shown (fp bobPhone) && contains shown (fp bobLedger) &&
    contains shown "2 keys that always sign together: one signer.")
  let (m, _) ← sh.tap (.signer .saveKeys) m
  let some bob := m.multisig.signers.find? (·.name == "Bob") | check "Save keys: Bob saved" false; return
  check "Save keys: back on the list, Bob in it" (m.routes == [.signers] && bob.keys == [bobPhone, bobLedger] && !bob.isLedger &&
    contains (rendered m) s!"signerRow-{bob.id}" && contains (rendered m) "one signer")
  -- the same key again is refused on the screen
  let (m, _) ← sh.tap (.signer .openKeysAdd) m
  let (m, _) ← sh.tap (.signer (.setKeysName "Bob again")) m
  sh.clipboard.set bobLedger
  let (m, _) ← sh.tap (.signer .pasteKeys) m
  let (m, _) ← sh.tap (.signer .saveKeys) m
  check "Save keys: a key already saved is refused, on the screen" (m.routes.getLast? == some .signerKeysAdd && !m.signerKeys.saving &&
    m.signerKeys.error == some "That key is already saved as Bob." && contains (rendered m) "That key is already saved as Bob.")
  let (m, _) ← sh.tap (.signer .pop) m
  check "Save keys: Back" (m.routes == [.signers] && m.multisig.signers.length == 1)
  -- Carol, one key
  let (m, _) ← sh.tap (.signer .openKeysAdd) m
  let (m, _) ← sh.tap (.signer (.setKeysName "Carol")) m
  sh.clipboard.set carolKey
  let (m, _) ← sh.tap (.signer .pasteKeys) m
  let (m, _) ← sh.tap (.signer .saveKeys) m
  let some carol := m.multisig.signers.find? (·.name == "Carol") | check "Save keys: Carol saved" false; return
  check "Signers: Bob and Carol" (m.multisig.signers.map (·.name) == ["Bob", "Carol"] && contains (rendered m) s!"signerRow-{carol.id}")
  -- open Bob: his name, his keys, Remove
  let (m, _) ← sh.tap (.signer (.openSigner bob.id)) m
  let detail := rendered m
  check "Bob: the detail screen" (m.routes == [.signers, .signer bob.id] && m.signerDetail.name == "Bob" &&
    contains detail "signerNameField" && contains detail bobPhone && contains detail bobLedger &&
    contains detail "2 keys that sign together, someone sent you." && contains detail "signerRemoveButton")
  -- rename on submit, then on leaving
  let (m, _) ← sh.tap (.signer (.setSignerName "Bob and his Ledger")) m
  let (m, _) ← sh.tap (.signer .renameSigner) m
  check "rename: on submit" (((m.signer? bob.id).map (·.name)) == some "Bob and his Ledger")
  check "rename: the same name again asks nothing" (stepSigner .renameSigner m).2.isEmpty
  for name in ["", "  ", "two\nlines"] do
    check s!"rename: an unusable name ({name.length} characters) asks nothing" (stepSigner .renameSigner (stepSigner (.setSignerName name) m).1).2.isEmpty
  let (m, _) ← sh.tap (.signer (.setSignerName "Robert")) m
  let (m, _) ← sh.tap (.signer .pop) m
  check "rename: on leaving, back on the list" (m.routes == [.signers] && ((m.signer? bob.id).map (·.name)) == some "Robert" &&
    contains (rendered m) "Robert" && m.signerDetail.id.isEmpty)
  check "rename: written" (((← phone.signers).find? (·.id == bob.id)).map (·.name) == some "Robert")
  -- an account that uses Carol's key, then Carol removed
  let (accountID, descriptor) ← phone.buildWith "With Carol" 2 [carolKey]
  let (m, _) ← sh.run m [.multisigOverview m.generation]
  check "account: built with Carol" ((m.multisigInfo? accountID).any (·.signerExpressions.contains carolKey))
  let (m, _) ← sh.tap (.signer (.openSigner carol.id)) m
  check "Carol: the screen says accounts keep her key" (contains (rendered m) "Accounts already built with it are not changed.")
  let (m, _) ← sh.tap (.signer .removeSigner) m
  check "remove: back on the list, without Carol" (m.routes == [.signers] && (m.signer? carol.id).isNone &&
    !contains (rendered m) s!"signerRow-{carol.id}" && m.multisig.signers.map (·.name) == ["Robert"])
  let some account := m.multisigInfo? accountID | check "remove: the account stays" false; return
  check "remove: the account is unchanged" (account.descriptor == descriptor && account.policy == some "2 of 2" &&
    account.signerExpressions.contains carolKey)
  check "remove: and on disk" ((← phone.record accountID).descriptor == descriptor && (← phone.signers).map (·.name) == ["Robert"])
  -- a signer that is gone: the screen says so, and removing it again shows the backend's refusal
  let (gone, _) ← sh.tap (.signer (.openSigner carol.id)) m
  check "gone: the screen says so" (contains (rendered gone) "This signer is no longer on this phone.")
  let (gone, _) ← sh.tap (.signer .removeSigner) gone
  check "gone: removing it again is refused, on the screen" (gone.signerDetail.error.isSome &&
    contains (rendered gone) (gone.signerDetail.error.getD "?") && gone.routes.getLast? == some (.signer carol.id))
  -- the backend's answers for another wallet are dropped; a save that lands elsewhere keeps the screen
  let (other, _) := m.switchNetwork .mainnet
  let other := { other with routes := [.signers, .signer bob.id] }
  let (other, cs) := onHost (.signerRemoved m.generation bob.id) other
  check "another wallet: a removal is dropped" (other.routes == [.signers, .signer bob.id] && cs.isEmpty)
  let (other, cs) := onHost (.signerRenamed m.generation bob.id) other
  check "another wallet: a rename is dropped" cs.isEmpty
  let (saved, cs) := onHost (.signerSaved m.generation "x") m
  check "a save that lands on the list: the list stays, read again" (saved.routes == [.signers] && cs.any (· matches .multisigOverview _))
  let _ := other
  backendRef.set Backend.pending

/-! ## An account's own screens, as a person uses them (#65) -/

/-- The home of a phone with the overview loaded, `phone` the backend the app's `perform` runs on. -/
def Phone.openApp (p : Phone) (sh : Shell) : IO Model := do
  backendRef.set p.backend
  let m : Model := { stage := .ready, active := true, walletID := some "w", settings := { network := .signet } }
  return (← sh.run m [.multisigOverview m.generation]).1

/-- A spend or a payment in a block, as the filter scan hands it to the account store. -/
def Phone.seeBlock (p : Phone) (height : UInt32) (txs : Array Transaction) : IO Unit :=
  discard <| p.multisig.applyMatch (fakeMatch height (#[coinbaseAt height] ++ txs)) signet

/-- This phone broadcast `tx`: its coins are reserved, nothing is in a block. -/
def Phone.recordBroadcast (p : Phone) (id : String) (tx : Transaction) (change : Option UInt32) : IO Unit := do
  let done ← p.multisig.withStore fun s => s.recordSpend p.multisig.host.keys p.multisig.host.writeData id tx change
  check "the spend touched a live coin" done

/-- Remove account, then Remove on the confirmation. -/
def Shell.remove (s : Shell) (m : Model) : IO Model := do
  let (m, _) ← s.tap (.multisig .askRemove) m
  return (← s.tap (.multisig .remove) m).1

/-- A funds guard: a removed account is not scanned, and adding it again does not find coins it already had. So
Remove is refused, on the screen, while anything may still arrive or be taken back: a coin, a spend only in
the mempool, the change a confirmed spend left, and a confirmed spend a reorg undid. -/
def testAnAccountGoesOnlyWhenEverySpendIsInABlock : IO Unit := do
  let phone ← phoneWith 0xA1
  let other ← phoneWith 0xC3
  let sh ← Shell.new
  let (id, descriptor) ← phone.buildWith "Joint" 2 [← other.keyExpression]
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  let m ← phone.openApp sh
  let (m, _) ← sh.tap (.multisig (.openAccount id)) m
  let refused (name : String) (m : Model) : IO Unit := do
    check s!"{name}: refused, on the screen" (m.multisigAccountError == some Real.accountHoldsCoinsText &&
      contains (rendered m) "still holds coins" && m.routes.getLast? == some (.multisigAccount id) && m.confirm.isNone)
    check s!"{name}: the account stays" (((← phone.accounts).any (·.id == id)) && (← phone.record id).descriptor == descriptor)
  -- a coin
  let height := (← phone.record id).createdAtHeight + 1
  let funding := fundingTx 0x41 (← spk account 0)
  phone.seeBlock height #[funding]
  let m ← sh.remove m
  refused "a coin" m
  -- spending it, with change: reserved, in no block, and the change on its way
  let first := spend #[⟨funding.txid, 0⟩]
    #[{ value := 40_000, scriptPubKey := elsewhere }, { value := 19_000, scriptPubKey := ← spk account 0 1 }]
  phone.recordBroadcast id first (some 0)
  check "the coin is reserved, in no block" ((spentOf (← phone.record id) ⟨funding.txid, 0⟩) == marker first.txid none)
  let m ← sh.remove m
  refused "a spend with change, in no block" m
  -- in a block, but its change is a coin of its own
  phone.seeBlock (height + 1) #[first]
  check "the spend is in a block" ((spentOf (← phone.record id) ⟨funding.txid, 0⟩) == marker first.txid (some (height + 1)))
  let m ← sh.remove m
  refused "the change of a confirmed spend" m
  -- the change spent with none left: the only coin is spent, in no block
  let second := spend #[⟨first.txid, 1⟩] #[{ value := 18_000, scriptPubKey := elsewhere }]
  phone.recordBroadcast id second none
  check "every coin is spent, the last in no block" ((← phone.record id).utxos.isEmpty && (← phone.record id).allUtxos.all (·.isSpent))
  let m ← sh.remove m
  refused "the last coin spent only in the mempool" m
  -- in a block, and a reorg takes that block back
  phone.seeBlock (height + 2) #[second]
  phone.multisig.rollBack (height + 1)
  let m ← sh.remove m
  refused "a spend a reorg took back" m
  -- the same spend in the new chain: nothing left
  phone.seeBlock (height + 2) #[second]
  let (m, cs) := step (.multisig .askRemove) m
  check "Remove asks first" (m.confirm == some (.removeMultisig id) && cs.isEmpty && (← phone.accounts).any (·.id == id))
  let (m, _) ← sh.tap (.multisig .remove) m
  check "every spend in a block: the account goes" (m.multisigAccountError.isNone && m.routes.getLast? != some (.multisigAccount id) &&
    (m.multisigInfo? id).isNone && !(← phone.accounts).any (·.id == id))
  failsStarting "and it is gone from the store" (phone.record id) ""
  phone.backend.removeMultisigAccount id
  -- an account that never held a coin goes at once
  let (empty, _) ← phone.buildWith "Empty" 2 [← keyExpression (← master 0xD4)]
  let (m, _) ← sh.run m [.multisigOverview m.generation]
  let (m, _) ← sh.tap (.multisig (.openAccount empty)) m
  let m ← sh.remove m
  check "an account with no coins goes" (m.multisigAccountError.isNone && (m.multisigInfo? empty).isNone)

/-- Join an account: the screen checks what is pasted, says why not, and saves only what it checked. -/
def testJoiningAnAccountFromAPastedDescriptor : IO Unit := do
  let phone ← phoneWith 0xA1
  let other ← phoneWith 0xC3
  let sh ← Shell.new
  let (id, descriptor) ← other.buildWith "Theirs" 2 [← phone.keyExpression]
  let (_, withoutUs) ← other.buildWith "Not ours" 2 [← keyExpression (← master 0xD4)]
  let m ← phone.openApp sh
  let (m, _) ← sh.tap (.multisig .openAdd) m
  let (m, _) ← sh.tap (.multisig (.setName "Household")) m
  let savesNothing (name : String) (m : Model) : IO Unit := do
    check s!"{name}: Save stays off" (!m.multisigAdd.canSave && (stepMultisig .save m).2.isEmpty)
    check s!"{name}: nothing added" (← phone.accounts).isEmpty
  check "nothing pasted: nothing to check" (m.multisigAdd.check.isNone)
  savesNothing "nothing pasted" m
  sh.clipboard.set "tr(nonsense)"
  let (bad, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "not a descriptor: the screen says so" (bad.multisigAdd.descriptor == "tr(nonsense)" &&
    (bad.multisigAdd.validation.any (· matches .error _)))
  savesNothing "not a descriptor" bad
  sh.clipboard.set withoutUs
  let (stranger, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "no key of this phone: refused with the reason" ((stranger.multisigAdd.validation.any fun
    | .error e => e == Real.notASignerText | .ok _ => false) && contains (rendered stranger) "No key of this descriptor")
  savesNothing "no key of this phone" stranger
  sh.clipboard.set s!"  {descriptor}\n"
  let (good, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "the shared text, spaces and all: checked" ((good.multisigAdd.validation.any fun
    | .ok c => c.policy == "2 of 2" | .error _ => false) && good.multisigAdd.canSave)
  let (unnamed, _) ← sh.tap (.multisig (.setName "")) good
  savesNothing "no name" unnamed
  let (edited, _) := stepMultisig (.setDescriptor (descriptor ++ "x")) good
  check "edited: the check no longer counts" (edited.multisigAdd.validation.isNone && !edited.multisigAdd.canSave)
  -- Save
  let (m, _) ← sh.tap (.multisig .save) good
  let some joined := m.multisigInfo? id | check "joined: the account is listed" false; return
  check "joined: the same account, the name given here" (joined.name == "Household" && joined.descriptor == descriptor)
  check "joined: back from the form" (m.routes.getLast? != some .multisigAdd && !m.multisigAdd.saving)
  check "joined: on disk" ((← phone.record id).name == "Household")
  -- again: the form keeps the text and says why
  let (m, _) ← sh.tap (.multisig .openAdd) m
  let (m, _) ← sh.tap (.multisig (.setName "Again")) m
  sh.clipboard.set descriptor
  let (m, _) ← sh.tap (.multisig .pasteDescriptor) m
  let (m, _) ← sh.tap (.multisig .save) m
  check "joined twice: refused on the form" (m.routes.getLast? == some .multisigAdd && !m.multisigAdd.saving && m.multisigAdd.error.isSome &&
    contains (rendered m) (m.multisigAdd.error.getD "?"))
  check "joined twice: one account, its name kept" ((← phone.accounts).map (·.name) == ["Household"])

/-- A co-signer's key given by itself is their own extended key's child at receive index 8, so at that one
index two of the account's keys are the same key and the account has no address
(`SegwitMultisigAccount.usable`). Joining cannot see it. The account goes on working around the place: every
other script is watched, a payment past it is credited, the address shown steps over it and New address goes
on from the one shown. Before, an account like this could not list its scripts once the watched indices
reached the place, and the scan stopped for every account with it. -/
def testASegwitAccountWithNoAddressAtOneIndexGoesOnWorking : IO Unit := do
  let phone ← phoneWith 0xA1
  let theirs ← master 0xC3
  let spoiled : UInt32 := 8
  let child ← needE "their child" (·.name) ((← accountKey theirs).derivedPath #[0, spoiled])
  let descriptor := s!"wsh(sortedmulti(2,{hex child.publicKey},{← phone.keyExpression},{← keyExpression theirs}))"
  let account ← need "the account" (SegwitMultisigAccount.parse descriptor signet)
  let script (index : UInt32) (choice : Nat := 0) : IO ByteArray :=
    need s!"script {index}/{choice}" (account.scriptPubKey index choice)
  check "the account has no address there" ((account.usable 0 spoiled) matches .ok none)
  -- the store: the scripts around the place, and a payment past it
  let (store, _) ← S.open (← memoryKeys) none
  let added ← need "add" (store.step fun st => st.add store.keys writeAtomically "Exchange" (.segwit account) 100)
  let watched ← need "the scripts to watch" store.watch
  check "39 scripts for the first 20 indices: every place but that one"
    (watched.size == 39 && watched.contains (← script 7) && watched.contains (← script 9) &&
      watched.contains (← script spoiled 1) && !watched.contains ByteArray.empty)
  discard <| need "apply 101" (store.apply (block 101 #[payment (← script 9) 9_000 (foreign 0x51)]))
  let current ← store.fetch added.id
  check "a payment past the place is credited and moves the counter on" (current.balance == 9_000 && current.nextReceiveIndex == 10)
  check "and the window with it: 59 scripts for 30 indices" ((← need "watch again" store.watch).size == 59)
  -- the phone: the address shown, and New address
  let id ← phone.join "Exchange" descriptor
  let shown : IO (Option MultisigInfo) := do return (← phone.accounts).find? (·.id == id)
  check "the first address is index 0's" (((← shown).bind (·.receiveAddress)) == (account.address 0).toOption)
  for _ in [0:8] do Real.newMultisigReceiveAddress phone.multisig id
  check "eight addresses on, the counter stands at the place" ((← phone.record id).nextReceiveIndex == spoiled)
  check "the address shown is the next index's"
    (((← shown).map (·.nextReceiveIndex)) == some 9 && ((← shown).bind (·.receiveAddress)) == (account.address 9).toOption &&
      (account.address 9).toOption.isSome)
  Real.newMultisigReceiveAddress phone.multisig id
  check "New address goes on from the one shown"
    ((← phone.record id).nextReceiveIndex == 10 && ((← shown).bind (·.receiveAddress)) == (account.address 10).toOption)
  check "the phone's scan has every script but that place's: 59 for 30 indices"
    ((← phone.multisig.watchScriptsIO signet).size == 59)

/-- New address: the account's next address, the one every co-signer derives, kept across a restart. -/
def testNewAddressMovesTheAccountOn : IO Unit := do
  let phone ← phoneWith 0xA1
  let sh ← Shell.new
  let (id, descriptor) ← phone.buildWith "Joint" 2 [← keyExpression (← master 0xD4)]
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  let m ← phone.openApp sh
  check "New address asks nothing away from the account" (stepMultisig .newAddress m).2.isEmpty
  let (m, _) ← sh.tap (.multisig (.openAccount id)) m
  let shown (m : Model) : Option MultisigInfo := m.multisigInfo? id
  let first := (account.address 0).toOption
  let second := (account.address 1).toOption
  check "the first address" (((shown m).bind (·.receiveAddress)) == first && first.isSome && first != second)
  check "the account page shows it" (contains (rendered m) (first.getD "?") && contains (rendered m) "multisigNewAddressButton")
  let (m, _) ← sh.tap (.multisig .newAddress) m
  check "the next address" (((shown m).bind (·.receiveAddress)) == second && ((shown m).map (·.nextReceiveIndex)) == some 1)
  check "the page moves on" (contains (rendered m) (second.getD "?") && !contains (rendered m) (first.getD "?"))
  check "kept on disk" ((← phone.record id).nextReceiveIndex == 1)
  let (m, _) ← sh.tap (.multisig .newAddress) m
  check "and again" (((shown m).bind (·.receiveAddress)) == (account.address 2).toOption)

/-- The collection page, from the account page's "Payment awaiting signatures" to Discard, which frees the
account for another payment; the receipt the same page shows once a payment went. -/
def testACollectionPageShowsItsDraftAndDiscardsIt : IO Unit := do
  let phone ← phoneWith 0xA1
  let sh ← Shell.new
  let (id, descriptor) ← phone.buildWith "Joint" 2 [← keyExpression (← master 0xD4)]
  let account ← need "account" (MultisigAccount.parse descriptor signet)
  phone.seeBlock ((← phone.record id).createdAtHeight + 1) #[fundingTx 0x42 (← spk account 0)]
  let destination ← destinationOf (← master 0xE5) 0
  Real.createDraft phone.env phone.multisig id destination 20_000 2.0 false
  let some filed := (← phone.record id).draft | check "the draft is filed" false; return
  let m ← phone.openApp sh
  let (m, _) ← sh.tap (.multisig (.openAccount id)) m
  check "the account page leads to the draft, not to Send" (contains (rendered m) "multisigDraftButton" && !contains (rendered m) "multisigSendButton")
  let (m, cs) := step (.multisig (.openPSBT id)) m
  let page := rendered m
  check "the collection page" (m.routes.getLast? == some (.multisigPSBT id) && cs.isEmpty && multisigPSBTTitle m id == "Awaiting signatures" &&
    contains page "Awaiting signatures" && contains page "PSBT to share" && contains page filed.psbtBase64 && contains page "multisigDiscardDraftButton")
  check "it reviews the spend" (((m.multisigInfo? id).bind (·.draft)).map (·.signatures) == some "0 of 2")
  -- Discard asks first
  let (m, cs) := step (.multisig (.askDiscard id)) m
  check "Discard asks first" (m.confirm == some (.discardDraft id) && cs.isEmpty && (← phone.record id).draft.isSome)
  let (m, left) ← sh.tap (.multisig .discard) m
  check "discarded: on disk and on the screen" ((← phone.record id).draft.isNone && m.confirm.isNone && ((m.multisigInfo? id).bind (·.draft)).isNone)
  check "discarded: the wallet refreshes" (left.any fun | .refresh _ => true | _ => false)
  check "the page has nothing left to collect" (multisigPSBTTitle m id == "Payment" && !contains (rendered m) "multisigDiscardDraftButton")
  check "the coin is free" ((← phone.record id).balance == 60_000 && !(← phone.record id).utxos.any (·.isSpent))
  let (back, _) := stepMultisig .pop m
  check "the account can pay again" (contains (rendered back) "multisigSendButton")
  Real.createDraft phone.env phone.multisig id destination 25_000 2.0 false
  check "another payment can start" (← phone.record id).draft.isSome
  failsWith "a second payment while one waits" (Real.createDraft phone.env phone.multisig id destination 25_000 2.0 false) Real.draftInProgressText
  Real.discardDraft phone.env phone.multisig id
  failsWith "signing when nothing waits" (phone.backend.signDraft id) Real.noDraftText
  -- a file holding a draft that is no PSBT never gets in, so the steps that read one never meet it
  let junk : MultisigSpendDraft := { psbtBase64 := "not a psbt", createdAtHeight := 0 }
  match ← (Real.fileDraft phone.multisig id (some junk)).toBaseIO with
  | .ok _ => check "a draft that is no PSBT is refused" false
  | .error _ => check "a draft that is no PSBT is refused" (← phone.record id).draft.isNone
  -- the receipt
  let sent := { m with collect := { m.collect with broadcastTxid := some "aa11" } }
  check "the receipt" (multisigPSBTTitle sent id == "Payment" && contains (rendered sent) "Payment sent" && contains (rendered sent) "aa11")

/-! ## A SegWit v0 account: `wsh(sortedmulti(2, FIXED, this phone, another phone))` -/

/-- The fixed key's private half: a test key, written here on purpose. In the wallet this kind of account is
for, that half is in a key service and never anywhere else. -/
def segwitFixedSecret : ByteArray := sha256 "winnow multisig-app-test fixed key".toUTF8

/-- A payment built somewhere else, as its builder's wallet sends it: BIP174 version 0, each coin stated by
amount and script (which the phone holds to its own record), nothing signed. -/
def pastedPayment (tx : Transaction) (coins : Array WalletUTXO) : IO String := do
  let pairs (fields : List (UInt8 × ByteArray)) : Array PSBT.KeyValue :=
    PSBT.sortPairs (fields.map fun (type, value) => PSBT.KeyValue.make type .empty value).toArray
  let psbt : PSBT :=
    { globals := pairs [(PSBT.GlobalType.version, u32LE 2), (PSBT.GlobalType.txVersion, i32LE tx.version),
        (PSBT.GlobalType.fallbackLocktime, u32LE tx.locktime), (PSBT.GlobalType.inputCount, compactSize tx.inputs.size.toUInt64),
        (PSBT.GlobalType.outputCount, compactSize tx.outputs.size.toUInt64)]
      inputs := tx.inputs.map fun input =>
        let stated := match coins.find? (·.outpoint == input.previousOutput) with
          | some coin => [(PSBT.InType.witnessUTXO, Wire.appendVarData (i64LE coin.amount) coin.scriptPubKey)]
          | none => []
        ⟨pairs ([(PSBT.InType.previousTxid, input.previousOutput.txid), (PSBT.InType.outputIndex, u32LE input.previousOutput.vout),
          (PSBT.InType.sequence, u32LE input.sequence)] ++ stated)⟩
      outputs := tx.outputs.map fun o => ⟨pairs [(PSBT.OutType.amount, i64LE o.value), (PSBT.OutType.script, o.scriptPubKey)]⟩ }
  needE "the PSBT as version 0" (·.name) psbt.base64V0

/-- A person joins an account whose payments someone else builds: pasted into "Join an account", its address
shown, a coin found, no Send offered, and then a pasted PSBT checked (what leaves, what comes back to an
address the builder chose, the fee), signed here, completed by the fixed key's signature arriving in another
copy, and finalized. -/
def testASegwitAccountIsJoinedAndAPastedPaymentSignedHere : IO Unit := do
  let phone ← phoneWith 0xA1
  let other ← phoneWith 0xC3
  let stranger ← phoneWith 0xD4
  let sh ← Shell.new
  let fixed ← needE "the fixed key" (·.name) (Keys.publicKeyOf segwitFixedSecret)
  let descriptor := s!"wsh(sortedmulti(2,{hex fixed},{← phone.keyExpression},{← other.keyExpression}))"
  let account ← need "the account" (SegwitMultisigAccount.parse descriptor signet)
  let id := account.id
  -- Join an account
  let m ← phone.openApp sh
  let (m, _) ← sh.tap (.multisig .openAdd) m
  check "the form takes either kind" (contains (rendered m) "Paste the account (tr(…) or wsh(…))")
  let (m, _) ← sh.tap (.multisig (.setName "Exchange")) m
  sh.clipboard.set s!"wsh(sortedmulti(2,{hex fixed},{← other.keyExpression},{← stranger.keyExpression}))"
  let (without, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "an account with no key of this phone: refused with the reason"
    (without.multisigAdd.validation.any fun | .error e => e == Real.notASignerText | .ok _ => false)
  sh.clipboard.set (s!"wsh(sortedmulti(2,{hex fixed},{hex fixed},{← phone.keyExpression}))")
  let (twice, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "a key listed twice: refused" (twice.multisigAdd.validation.any (· matches .error _) && !twice.multisigAdd.canSave)
  sh.clipboard.set descriptor
  let (m, _) ← sh.tap (.multisig .pasteDescriptor) m
  check "the pasted account is read: 2 of 3, a SegWit v0 address, no recovery path, no Ledger"
    (m.multisigAdd.validation.any fun
      | .ok c => c.policy == "2 of 3" && c.firstAddress.any (·.startsWith "tb1q") && c.recovery.isNone &&
          c.ledgerName.isNone && c.warning.isNone
      | .error _ => false)
  let (m, _) ← sh.tap (.multisig .save) m
  let some joined := m.multisigInfo? id | check "joined: the account is listed" false; return
  check "joined: under its canonical descriptor, as an account this phone builds no payments for"
    (joined.descriptor == account.serialized && joined.name == "Exchange" && !joined.buildsPayments &&
      joined.policy == some "2 of 3" && joined.threshold == 2 && joined.signerCount == 3 && joined.recovery.isNone &&
      joined.signerExpressions.isEmpty && !joined.needsLedgerRegistration)
  let first ← need "the first address" (account.address 0)
  let (m, _) ← sh.tap (.multisig (.openAccount id)) m
  let page := rendered m
  check "the account page: its address, a PSBT to paste, and no Send"
    (contains page first && contains page Ids.multisigPastePSBTButton && contains page Ids.multisigPaymentsElsewhere &&
      !contains page Ids.multisigSendButton)
  let (afterSend, cmds) := step (.multisig (.sendFrom id)) m
  check "Send from it opens nothing" (cmds.isEmpty && !afterSend.hasSheet .send)
  check "the builder does not offer it as a member" (!pickerAccountEligible joined true)
  failsWith "a phone with none of its keys cannot join" (stranger.join "Exchange" descriptor) Real.notASignerText
  check "the other phone joins the same account" ((← other.join "Exchange" descriptor) == id)
  -- A coin at the first address reaches both phones.
  let height := (← phone.record id).createdAtHeight + 1
  let funding := fundingTx 0x51 (← need "the first script" (account.scriptPubKey 0 0))
  for p in [phone, other] do p.seeBlock height #[funding]
  let record ← phone.record id
  check "the coin is credited" (record.balance == 60_000 && record.nextReceiveIndex == 1) s!"{record.balance}"
  check "the overview shows it at receive 0"
    ((((← phone.accounts).find? (·.id == id)).map fun a => a.balance == 60_000 && a.coins.any (contains ·.line "receive 0")) == some true)
  let destination ← destinationOf (← master 0xE5) 0
  failsWith "this phone builds no payment from it"
    (Real.createDraft phone.env phone.multisig id destination 20_000 2.0 false) Real.paymentsMadeElsewhereText
  -- A payment built elsewhere: 30,000 out, 29,000 back to change address 3 (the builder's choice, not this
  -- phone's next), 1,000 to the miner.
  let change ← need "change address 3" (account.scriptPubKey 3 1)
  let tx := spend #[⟨funding.txid, 0⟩] #[{ value := 30_000, scriptPubKey := elsewhere }, { value := 29_000, scriptPubKey := change }]
  let proposal ← pastedPayment tx record.utxos
  let lying ← pastedPayment tx (record.utxos.map fun coin => { coin with amount := coin.amount - 5_000 })
  match ← (phone.backend.adoptDraft id lying).toBaseIO with
  | .ok _ => check "a PSBT that states a smaller coin is refused" false
  | .error e => check "a PSBT that states a smaller coin is refused" (contains (toString e) "wrong amount" && (← phone.record id).draft.isNone)
  phone.backend.adoptDraft id proposal
  let draft (p : Phone) : IO (Option MultisigScreen) := do
    return ((← p.accounts).find? (·.id == id)).bind fun a => a.draft.bind (·.screen)
  let some shown ← draft phone | check "the pasted payment is reviewed" false; return
  check "what leaves, what comes back, and the fee"
    (shown.outputs.map (fun o => (o.owned, o.amount)) == [(false, 30_000), (true, 29_000)] && shown.inputTotal == 60_000 && shown.fee == 1_000)
  check "nobody has signed: one way to spend, 0 of 2, and this phone's signature wanted"
    (shown.signatures == [(false, 0, 2)] && shown.progress.phoneHolds && shown.progress.phoneUnsigned &&
      !shown.progress.ledgerHolds && !shown.progress.complete)
  phone.backend.signDraft id
  let some signed ← draft phone | check "the signed payment is reviewed" false; return
  check "signed here: 1 of 2" (signed.signatures == [(false, 1, 2)] && !signed.progress.phoneUnsigned && !signed.progress.complete)
  -- The fixed key's signature arrives in a copy of the PSBT that does not have this phone's.
  let unsigned ← needE "the transaction" (·.name) (← needE "the proposal" (·.name) (PSBT.ofBase64 proposal)).unsignedTransaction
  let (_, digest) ← need "what the input's signature commits to" (account.signingContext unsigned 0 record.utxos[0]!)
  let signature ← need "the fixed key signs" (SegwitMultisigAccount.partialSignature segwitFixedSecret fixed digest aux0)
  let theirs := (← needE "the proposal" (·.name) (PSBT.ofBase64 proposal)).modifyInput 0 (·.setPartialSignature fixed signature)
  phone.backend.adoptDraft id (← needE "their copy" (·.name) theirs.base64V0)
  let some complete ← draft phone | check "the combined payment is reviewed" false; return
  check "combined with the fixed key's signature: 2 of 2, ready to finalize"
    (complete.signatures == [(false, 2, 2)] && complete.progress.complete)
  -- Finalizing, as "Finalize and broadcast" does before it announces the transaction.
  let record ← phone.record id
  let (_, full) ← Real.draftPSBT record
  let (_, final) ← need "finalize"
    (AnyMultisigAccount.finalizeSpend (.segwit account) full record.utxos (Real.ownedCoordinates record) height)
  check "the transaction is the one pasted, with a witness of two signatures and the script"
    (final.txid == tx.txid && final.inputs.all (·.witness.size == 4))
  check "the change is found where the builder put it" ((← Real.changeIndexOf (.segwit account) record final) == some 3)
  discard <| phone.multisig.withStore fun s => do
    s.recordSpend phone.multisig.host.keys phone.multisig.host.writeData id final (some 3) height
  let sent ← phone.record id
  check "sent: the coin is in flight, the change pending at change 3, the draft gone, the next change address past it"
    (sent.draft.isNone && sent.nextChangeIndex == 4 && sent.balance == 29_000 &&
      sent.utxos.any (fun coin => coin.chain == .change && coin.index == 3 && coin.height == 0))
  -- The block that takes it reaches both phones: the one that signed and the one that did not.
  for p in [phone, other] do p.seeBlock (height + 1) #[final]
  for (name, p) in [("the phone that signed", phone), ("the phone that did not", other)] do
    let r ← p.record id
    check s!"confirmed on {name}: 29,000 at change 3" (r.balance == 29_000 &&
      r.utxos.any (fun coin => coin.chain == .change && coin.index == 3 && coin.height == height + 1)) s!"{r.balance}"
  -- A backup carries the account and a restore takes it.
  let restored ← phone.multisig.withStore fun s => do
    let records ← s.backupRecords
    return (← s.restore phone.multisig.host.keys phone.multisig.host.writeData records, records)
  check "the account is in the backup and restores" (restored.any (·.id == id) && ((← phone.record id).balance == 29_000))
  let bundle : ImportBundle := { network := "signet", lastKnownHeight := height.toNat.toUInt32 + 1, vaults := some restored }
  check "a wallet bundle with it reads back"
    (match ImportBundle.decode bundle.serialized with | .ok b => (b.vaults.map (·.size)) == some restored.size | .error _ => false)

/-- The builder: a member and a key removed, this phone coming back as a member when the account it came in
with goes, and the threshold following the members. -/
def testTheBuilderRemovesMembersAndKeys : IO Unit := do
  let phone ← phoneWith 0xA1
  let sh ← Shell.new
  let bobPhone ← keyExpression (← masters)[2]!
  let bobLedger ← keyExpression (← master 0xD4)
  let carolKey ← keyExpression (← master 0xE5)
  let danKey ← keyExpression (← master 0xD5)
  let bob ← phone.backend.addSignerKeys "Bob" s!"{bobPhone}\n{bobLedger}"
  let carol ← phone.backend.addSignerKeys "Carol" carolKey
  let (pair, _) ← phone.buildWith "Pair" 2 [danKey]
  let m ← phone.openApp sh
  let phoneKey ← phone.keyExpression
  let (m, _) := stepMultisig .openBuild m
  let keysOf (m : Model) := m.multisigBuild.members.map (·.keys.map (·.key))
  check "the builder starts with this phone" (keysOf m == [[phoneKey]])
  let pick (m : Model) (msg : MultisigMsg) : Model :=
    let (m, _) := stepMultisig (.openPicker none) m
    (stepMultisig msg m).1
  let m := pick m (.pickSigner bob)
  let m := pick m (.pickSigner carol)
  check "Bob and Carol join" (keysOf m == [[phoneKey], [bobPhone, bobLedger], [carolKey]])
  let (m, _) := stepMultisig (.setThreshold 3) m
  check "3 of 3" (m.multisigBuild.shownThreshold == 3)
  -- a key out of a member; the last key takes the member with it
  let (one, _) := stepMultisig (.removeMemberKey 1 1) m
  check "Bob loses his Ledger" (keysOf one == [[phoneKey], [bobPhone], [carolKey]] && one.multisigBuild.shownThreshold == 3)
  let (gone, _) := stepMultisig (.removeMemberKey 1 0) one
  check "his last key: the member goes, the threshold follows" (keysOf gone == [[phoneKey], [carolKey]] && gone.multisigBuild.shownThreshold == 2)
  -- a member goes; this phone is not added twice
  let (noBob, _) := stepMultisig (.removeMember 1) m
  check "Bob goes as one" (keysOf noBob == [[phoneKey], [carolKey]] && noBob.multisigBuild.shownThreshold == 2)
  -- an account as a member brings this phone's key with it; removing it brings the phone back
  let withPair := pick noBob (.pickAccount pair)
  check "the account takes this phone's key" (keysOf withPair == [[carolKey], [phoneKey, danKey]] ||
    keysOf withPair == [[carolKey], [danKey, phoneKey]]) s!"{keysOf withPair}"
  let (back, _) := stepMultisig (.removeMember 1) withPair
  check "removing it: this phone is a member again" (keysOf back == [[phoneKey], [carolKey]])
  -- this phone cannot be taken out: the screen needs its key among the members
  let (kept, _) := stepMultisig (.removeMember 0) back
  check "this phone's own member, removed: it comes back" (keysOf kept == [[phoneKey], [carolKey]])

/-- #69: what an account refuses, in the words the app shows. Send, From: the account, refuses an address
that is none and one of another network (`addressErrorText`), and more than it holds; the PSBT screen refuses
pasted text that is no PSBT, one cut short, a PSBT from another account and a co-signer's copy that disagrees
about a coin (`psbtErrorText`, the combiner's refusals among them). -/
def testRefusedAddressesAndPSBTsFromAnAccount : IO Unit := do
  let phone ← phoneWith 0xA1
  let ms ← masters
  let (id, d) ← phone.buildWith "Shared" 2 [← keyExpression ms[1]!]
  let (savingsID, savingsD) ← phone.buildWith "Savings" 2 [← keyExpression ms[2]!]
  let height := (← phone.record id).createdAtHeight + 1
  let mut seed : UInt8 := 0x61
  for descriptor in [d, savingsD] do
    let account ← need "account" (MultisigAccount.parse descriptor signet)
    discard <| phone.multisig.applyMatch (block height #[fundingTx seed (← spk account 0)]) signet
    seed := seed + 1
  check "both accounts are funded" ((← phone.record id).balance == 60_000 && (← phone.record savingsID).balance == 60_000)
  let destination ← accountDestination
  failsWith "an account refuses an address that is none" (phone.backend.previewSend (accountInputs id "hello" 1_000))
    "That address is invalid or unsupported by Winnow."
  failsWith "an account refuses another network's address"
    (phone.backend.previewSend (accountInputs id "bc1qar0srrr7xfkvy5l643lydnw9re59gtzzwf5mdq" 1_000))
    "That address belongs to a different Bitcoin network."
  failsWith "an account refuses more than it holds" (phone.backend.previewSend (accountInputs id destination 60_000))
    "Insufficient funds for this payment and its fee."
  -- the PSBT screen, this phone's spend in hand
  let mine ← Real.createMultisigSpend phone.env phone.multisig id destination 25_000 2.0 false
  let paste (text : String) := Real.addPastedPSBT phone.env phone.multisig id (some mine.psbt) text
  failsWith "pasted text that is no PSBT" (paste "hello") "That text is not a valid PSBT."
  failsWith "a PSBT cut short after its magic" (paste "cHNidP8=")
    "The PSBT contains invalid transaction data."
  let savings ← Real.createMultisigSpend phone.env phone.multisig savingsID destination 25_000 2.0 false
  failsWith "a PSBT from another account is not combined" (paste savings.psbt)
    "The PSBT's input or output count does not match its transaction."
  -- a co-signer's copy that says the coin holds one sat more
  let psbt ← needE "this phone's PSBT" unnamed (PSBT.ofBase64 mine.psbt)
  let input := psbt.inputs[0]!
  let some k := input.pairs.findIdx? (·.key == ByteArray.mk #[PSBT.InType.witnessUTXO]) | throw (IO.userError "no witness UTXO")
  let pair := input.pairs[k]!
  let changedPair : PSBT.KeyValue := { pair with value := pair.value.set! 0 (pair.value[0]! + 1) }
  let changedInput : PSBT.Input := { input with pairs := input.pairs.set! k changedPair }
  let disagreeing : PSBT := { psbt with inputs := psbt.inputs.set! 0 changedInput }
  failsWith "a copy that disagrees about a coin is not combined" (paste disagreeing.base64)
    "The PSBTs disagree about a field and cannot be combined safely."
  check "the account's spend in hand still reviews" ((← Real.reviewMultisigPSBT phone.env phone.multisig id mine.psbt).screen.isSome)

/-- Two wallets kept on one device, each holding one key of a 2-of-2, and a third that holds none. From the
open wallet the account is not watch-only; the open wallet signs with its own button and the other with its
own, one read of the Keychain for the one wallet named; a wallet that is not kept, or whose key is not the
account's, is refused before anything is read. An account only the other wallet's key is in is not watch-only
either: its payment is filed unsigned and signed with that wallet's key. -/
def testAnotherWalletOnTheDeviceSignsWithItsOwnKey : IO Unit := do
  let net := (← tempFile "x").parent.get! / "signet"
  IO.FS.createDirAll net
  let secrets ← IO.mkRef ({} : Keys.InMemorySecrets)
  let inner := Winnow.inMemoryKeyStore secrets
  -- every read of a wallet's secret is noted (the sealed stores' own keys are not wallets' secrets)
  let loads ← IO.mkRef (#[] : Array String)
  let ks : Keys.KeyStore IO := { inner with load := fun id => do
    unless id.startsWith "store-key." do (loads.modify (·.push id) : IO Unit)
    inner.load id }
  let make (dir : System.FilePath) (byte : UInt8) : IO Wallet := do
    IO.FS.createDirAll dir
    match ← (Wallet.create .signet ks (some (dir / "wallet.json")) (entropy := some (zeros 16 byte))).run with
    | .ok w => pure w
    | .error e => throw (IO.userError s!"Wallet.create: {e.name}")
  let second := System.FilePath.mk (Real.slotDir net.toString "1")
  let third := System.FilePath.mk (Real.slotDir net.toString "2")
  let a ← make net 0xA1
  let b ← make second 0xC3
  let c ← make third 0xD4
  let (backend, env, multisig) ← Backend.realWithMultisig { keyStore := ks, fetch := fun _ => throw (.other "offline") }
  stackedPhones.modify (·.push { backend, env, multisig })
  let opened (dir : System.FilePath) : IO Unit := do
    unless (← backend.openWallet .signet dir.toString) matches .opened _ do throw (IO.userError s!"did not open {dir}")
    Real.buildStackIfNeeded env
  let infoOf (id : String) : IO MultisigInfo := do
    let some i := (← backend.multisigOverview).accounts.find? (·.id == id) | throw (IO.userError s!"no account {id}")
    return i
  let fund (d : String) (id : String) (seed : UInt8) : IO Unit := do
    let account ← need "account" (MultisigAccount.parse d signet)
    let height := (← Real.record multisig id).createdAtHeight + 1
    let funding := spend #[⟨zeros 32 seed, 0⟩] #[{ value := 60_000, scriptPubKey := ← spk account 0 }]
    discard <| multisig.applyMatch (block height #[funding]) signet
  -- the second wallet: its key, and an account only it and someone else are in
  opened second
  let keyB ← Real.multisigKeyExpression env
  let (theirs, theirsDescriptor, _) ← backend.createMultisigAccount "Second's" 2 [([keyB], none), ([← keyExpression (← masters)[1]!], none)] none
  let theirsRecord ← Real.record multisig theirs
  -- the first wallet, open: an account of the two wallets kept here
  opened net
  let keyA ← Real.multisigKeyExpression env
  let (both, bothDescriptor, _) ← backend.createMultisigAccount "Both" 2 [([keyA], none), ([keyB], none)] none
  check "an account of two wallets kept here is not watch-only" (!(← infoOf both).watchOnly)
  fund bothDescriptor both 0x46
  let inputs := accountInputs both (← accountDestination) 25_000
  let preview ← backend.previewSend inputs
  discard <| backend.signAndDraft inputs preview
  let screen (id : String) : IO MultisigScreen := do
    let some s := (← infoOf id).draft.bind (·.screen) | throw (IO.userError "no signing screen")
    return s
  let held (sc : MultisigScreen) := sc.heldKeys.map fun k => (k.walletID, k.unsigned)
  let slotB := Real.slotOf second.toString
  let slotC := Real.slotOf third.toString
  check "the open wallet has signed, and the other wallet kept here is still to sign"
    ((← screen both).signatures == [(false, 1, 2)] && held (← screen both) == [(b.id, true)])
    (reprStr (← screen both).heldKeys)
  -- the screen and its messages: a way to the other wallet, which signs with its own key once it is open
  let m : Model := { stage := .ready, walletID := some a.id, multisig := ← backend.multisigOverview, routes := [.multisigPSBT both] }
  let page := rendered m
  check "the page offers to switch to the other wallet to sign, by its name, beside this phone's signature"
    (contains page (Ids.multisigSwitchToSign b.id) && contains page s!"Switch to Wallet {b.id} and sign" && contains page Ids.multisigSignButton)
  let (tapped, cs) := step (.multisig (.switchToSign both slotB)) m
  check "its tap hands the payment over to that wallet" (cs.any fun cmd => cmd matches .handOverDraft _ _ _ _)
  let (_, cs) := step (.multisig (.switchToSign both slotC)) m
  check "a wallet the page does not offer is not handed anything" cs.isEmpty
  let (switching, cs) := onHost (.handedOver tapped.generation tapped.collect.epoch both slotB) { tapped with active := true }
  check "handed over, the other wallet is opened, and its page for the account waits"
    (switching.pendingAccount == some both && cs.any fun cmd => cmd matches .openSlot _ _ (some _))
  loads.set #[]
  failsWith "a wallet not kept here is refused" (backend.handOverDraft both "99") Real.notHeldText
  failsWith "a wallet kept here whose key is not the account's is refused" (backend.handOverDraft both slotC) Real.notASignerText
  backend.handOverDraft both slotB
  check "…and handing over reads nothing of the Keychain" ((← loads.get).isEmpty) s!"{← loads.get}"
  -- the other wallet open: the account is there, with the payment, and it adds its own signature
  opened second
  -- a switch leaves no wallet open for a moment, and a refresh can review the payment just then
  let wallet := (← env.get).wallet
  env.modify (·.withWallet none)
  check "with no wallet open the payment cannot be reviewed" ((← infoOf both).draft.bind (·.reviewError) == some "No wallet is open.")
  env.modify (·.withWallet wallet)
  check "…and once the wallet is open it is reviewed again" ((← screen both).progress.phoneUnsigned)
  check "in the other wallet, the account is there with the payment and its first signature"
    ((← screen both).signatures == [(false, 1, 2)] && (← screen both).progress.phoneUnsigned)
  backend.signDraft both
  check "it signs with one read, of its own secret" ((← loads.get) == #[b.id]) s!"{← loads.get}"
  let done ← screen both
  check "both signatures: the payment is complete" (done.signatures == [(false, 2, 2)] && done.progress.complete)
    (reprStr done.signatures)
  -- an account only the second wallet's key is in, seen from the first (as it arrives from another device)
  opened net
  multisig.withStore fun s => do return (← s.admit multisig.host.keys multisig.host.writeData theirsRecord, ())
  check "an account another wallet kept here holds a key of is not watch-only" (!(← infoOf theirs).watchOnly)
  check "…it is not this wallet's: it says where it signs" (!(← infoOf theirs).signsHere && (← infoOf theirs).signsIn == some s!"Wallet {b.id}")
  fund theirsDescriptor theirs 0x47
  -- the same block reaches the second wallet's copy (one pass scans for both)
  opened second
  fund theirsDescriptor theirs 0x47
  opened net
  let inputs := accountInputs theirs (← accountDestination) 20_000
  let preview ← backend.previewSend inputs
  loads.set #[]
  discard <| backend.signAndDraft inputs preview
  check "its payment is filed unsigned by the open wallet, which holds no key of it, with nothing read"
    ((← screen theirs).signatures == [(false, 0, 2)] && !(← screen theirs).progress.phoneHolds && (← loads.get).isEmpty)
    (reprStr (← screen theirs).signatures)
  let m : Model := { stage := .ready, walletID := some a.id, multisig := ← backend.multisigOverview, routes := [.multisigPSBT theirs] }
  check "its page offers to switch to the other wallet and not this phone's signature"
    (contains (rendered m) (Ids.multisigSwitchToSign b.id) && !contains (rendered m) Ids.multisigSignButton && !contains (rendered m) Ids.multisigWatchOnlyNote)
  backend.handOverDraft theirs slotB
  opened second
  backend.signDraft theirs
  check "…and that wallet signs it" ((← screen theirs).signatures == [(false, 1, 2)] && (← loads.get) == #[b.id])
  -- with the second wallet gone from the device, the account is only watched
  Real.deleteWallet env (expected := some b.id)
  opened net
  check "once that wallet is deleted from the device, the account is watch-only" ((← infoOf theirs).watchOnly)
  check "…and the first wallet's own account is as it was" (!(← infoOf both).watchOnly)

def accountTests : List (String × IO Unit) :=
  [ ("testAnotherWalletOnTheDeviceSignsWithItsOwnKey", withStacksStopped testAnotherWalletOnTheDeviceSignsWithItsOwnKey)
  , ("testAnAccountGoesOnlyWhenEverySpendIsInABlock", testAnAccountGoesOnlyWhenEverySpendIsInABlock)
  , ("testJoiningAnAccountFromAPastedDescriptor", testJoiningAnAccountFromAPastedDescriptor)
  , ("testOnePhraseOnTwoNetworksKeepsItsKeyUntilTheLastWalletGoes", testOnePhraseOnTwoNetworksKeepsItsKeyUntilTheLastWalletGoes)
  , ("testTwoWalletsAreKeptSideBySideOnOneNetwork", testTwoWalletsAreKeptSideBySideOnOneNetwork)
  , ("testASegwitAccountIsJoinedAndAPastedPaymentSignedHere", testASegwitAccountIsJoinedAndAPastedPaymentSignedHere)
  , ("testASegwitAccountWithNoAddressAtOneIndexGoesOnWorking", testASegwitAccountWithNoAddressAtOneIndexGoesOnWorking)
  , ("testNewAddressMovesTheAccountOn", testNewAddressMovesTheAccountOn)
  , ("testACollectionPageShowsItsDraftAndDiscardsIt", testACollectionPageShowsItsDraftAndDiscardsIt)
  , ("testTheBuilderRemovesMembersAndKeys", testTheBuilderRemovesMembersAndKeys)
  , ("testRefusedAddressesAndPSBTsFromAnAccount", testRefusedAddressesAndPSBTsFromAnAccount) ]

def screenTests : List (String × IO Unit) :=
  [ ("testSignersAddOpenRenameRemove", testSignersAddOpenRenameRemove) ]

def pureTests : List (String × IO Unit) :=
  [ ("testPaymentsMergeWalletAndAccountRowsAndFoldTransfers", testPaymentsMergeWalletAndAccountRowsAndFoldTransfers)
  , ("testAReviewForTheWalletNeverSignsForAnAccount", testAReviewForTheWalletNeverSignsForAnAccount)
  , ("testTheDraftRowShowsTheLeafClosestToFinishing", testTheDraftRowShowsTheLeafClosestToFinishing)
  , ("testTheOneHomeShowsAccountsAndActs", testTheOneHomeShowsAccountsAndActs)
  , ("testSettingsPushesOnTheOneStack", testSettingsPushesOnTheOneStack)
  , ("testOneSendForAccounts", testOneSendForAccounts)
  , ("testPlainCreateAndJoinWording", testPlainCreateAndJoinWording)
  , ("testTheBuilderStartsAtAnyTwoMembers", testTheBuilderStartsAtAnyTwoMembers)
  , ("testAnswersFinishAcrossTheBackground", testAnswersFinishAcrossTheBackground)
  , ("testOnMultisigHostGuards", testOnMultisigHostGuards)
  , ("testOnSyncAndSendHostGuards", testOnSyncAndSendHostGuards) ]

/-! ## More protection as the balance grows, and a Ledger nearby (#97) -/

/-- A ready signet home holding `balance` in the wallet and `accounts` in its accounts. -/
def protectModel (balance : Int) (accounts : Int := 0) : Model :=
  { stage := .ready, active := true, walletID := some "w", settings := { network := .signet },
    status := { balance, accountsBalance := accounts } }

def pairedNano : SignerInfo :=
  { id := "ledger-1", isLedger := true, name := "Nano X", keys := ["[aabbccdd/48'/1'/0'/2']tpubLedger/<0;1>/*"], keysText := "aabbccdd" }

/-- B4: the hardware wallet card at 0.1 BTC and the multi-party card at 0.5 BTC, neither a sat below; each
gone once its protection exists or it is dismissed (saved, so a relaunch keeps it), and each action opening
its flow. -/
def testBalanceCardsAtAndBelowTheirThresholds : IO Unit := do
  check "the thresholds: 0.1 and 0.5 BTC" (hardwareWalletThresholdSats == 10_000_000 && multipartyThresholdSats == 50_000_000)
  let below := protectModel (hardwareWalletThresholdSats - 1)
  check "a sat below 0.1 BTC: no card" (!below.showsHardwareCard && !contains (rendered below) Ids.hardwareWalletCard &&
    !contains (rendered below) Ids.multipartyCard)
  let atHardware := protectModel hardwareWalletThresholdSats
  check "at 0.1 BTC: the hardware wallet card" (atHardware.showsHardwareCard && contains (rendered atHardware) Ids.hardwareWalletCard &&
    contains (rendered atHardware) "This is more than a phone should hold alone" && contains (rendered atHardware) Ids.dismissHardwareCard)
  check "at 0.1 BTC: not the multi-party one" (!atHardware.showsMultipartyCard && !contains (rendered atHardware) Ids.multipartyCard)
  check "the accounts' coins count toward it" (protectModel (hardwareWalletThresholdSats - 5) 5).showsHardwareCard
  check "not before the wallet is open" (!{ atHardware with stage := .onboarding }.showsHardwareCard)
  let belowBig := protectModel (multipartyThresholdSats - 1)
  check "a sat below 0.5 BTC: no multi-party card" (!belowBig.showsMultipartyCard && !contains (rendered belowBig) Ids.multipartyCard)
  let big := protectModel multipartyThresholdSats
  check "at 0.5 BTC: both cards" (contains (rendered big) Ids.multipartyCard && contains (rendered big) Ids.hardwareWalletCard &&
    contains (rendered big) "Large amounts invite wrench attacks" && contains (rendered big) Ids.dismissMultipartyCard)
  -- a paired Ledger ends the first card; an account someone else holds a key of ends the second
  let withLedger := { big with multisig := { keyExpression := some "phoneKey", signers := [pairedNano] } }
  check "a paired Ledger: no hardware wallet card" (!withLedger.showsHardwareCard && withLedger.showsMultipartyCard)
  let mine : MultisigInfo := { id := "a", name := "Mine", descriptor := "", balance := 0,
                               signerExpressions := ["phoneKey", pairedNano.keys.head!] }
  let ownOnly := { withLedger with multisig := { withLedger.multisig with accounts := [mine] } }
  check "an account of this phone and its Ledger is not multi-party" ownOnly.showsMultipartyCard
  let shared := { withLedger with multisig := { withLedger.multisig with accounts := [{ mine with signerExpressions := ["phoneKey", "bobKey"] }] } }
  check "an account with someone else's key: no multi-party card" (!shared.showsMultipartyCard && !contains (rendered shared) Ids.multipartyCard)
  -- dismissed for good
  let (d, cs) := step (.home (.dismissCard true)) big
  check "dismiss: the hardware wallet card goes, saved and journaled"
    (d.settings.hardwareCardDismissed && !contains (rendered d) Ids.hardwareWalletCard && contains (rendered d) Ids.multipartyCard &&
     cs.any (· matches .saveSettings _) && cs.any (· matches .journal "card.dismissed" _))
  let (d, _) := step (.home (.dismissCard false)) d
  check "dismiss: then the multi-party one" (d.settings.multipartyCardDismissed && !contains (rendered d) Ids.multipartyCard)
  let relaunched : Except String Settings := Lean.fromJson? (Lean.toJson d.settings)
  check "dismissed: remembered across a relaunch" (match relaunched with
    | .ok s => s.hardwareCardDismissed && s.multipartyCardDismissed | .error _ => false)
  let older : Except String Settings := Lean.fromJson? (Lean.Json.mkObj [("network", Lean.toJson Network.signet)])
  check "an older settings file: neither dismissed" (match older with
    | .ok s => !s.hardwareCardDismissed && !s.multipartyCardDismissed && s.ledgersNotNow.isEmpty && !s.bluetoothIntroShown | .error _ => false)
  -- the actions
  let (p, _) := step (.home .protectWithLedger) big
  check "Protect it with a Ledger: the Ledger card" (p.topSheet == some .ledgerNearby && contains (rendered p) "Protect with a Ledger" &&
    contains (rendered p) Ids.ledgerSetUpButton)
  let (b, _) := step (.home .buildWithOthers) big
  check "Build an account with other people's keys: the builder" (b.routes == [.multisigBuild])

def nano : NearbyLedger := { id := "nano-1", name := "Nano X 1A2B", rssi := some (-60) }

/-- B3: the home scans once it appears and every 30 s while no Ledger is paired, and only with nothing over
it; a Nano in range presents the medium card, and Not now is remembered for that device only. -/
def testLedgerCardScansPresentsAndRemembersNotNow : IO Unit := do
  check "the card's title: the model, not the id suffix" (ledgerTitle "Nano X 1A2B" == "Ledger Nano X" &&
    ledgerTitle "Nano S Plus" == "Ledger Nano S Plus" && ledgerTitle "Ledger Stax" == "Ledger Stax")
  let (m, cs) := (protectModel 0).startLedgerScan
  let g := m.generation
  check "the home starts the scan, its first tick 2 s in" (cs matches [.timer 2000 (.ledgerScanDue _ true)])
  check "once per generation" m.startLedgerScan.2.isEmpty
  check "a tick: a scan, and the next tick in 30 s" ((onHost (.ledgerScanDue g true) m).2 matches [.scanLedgers _, .timer 30000 (.ledgerScanDue _ true)])
  check "over another screen: no scan, still ticking" ((onHost (.ledgerScanDue g true) { m with routes := [.settings] }).2 matches [.timer 30000 _])
  check "in the background: no scan" ((onHost (.ledgerScanDue g false) { m with active := false }).2.isEmpty)
  check "a stale tick: nothing" (onHost (.ledgerScanDue (g + 1) true) m).2.isEmpty
  let paired := { m with multisig := { signers := [pairedNano] } }
  check "a paired Ledger: no scan" (onHost (.ledgerScanDue g false) paired).2.isEmpty
  check "a paired Ledger: a late answer shows nothing" (onHost (.ledgersNearby g [nano]) paired).1.sheets.isEmpty
  check "nothing in range: nothing" ((onHost (.ledgersNearby g []) m).1.sheets.isEmpty)
  let (n, cs) := onHost (.ledgersNearby g [nano]) m
  check "a Nano in range: the card, journaled" (n.topSheet == some .ledgerNearby && (n.nearbyLedger.map (·.id)) == some nano.id &&
    cs.any (· matches .journal "ledger.nearby" _))
  let shown := rendered n
  check "the card: Ledger Nano X nearby, use it to protect this wallet, Set up and Not now"
    (contains shown "Ledger Nano X nearby." && contains shown "Use it to protect this wallet" &&
     contains shown Ids.ledgerSetUpButton && contains shown Ids.ledgerNotNowButton && contains shown Ids.ledgerNearbyCard)
  check "the card: a medium sheet" (contains shown "\"medium\"")
  check "a tick while it shows: no second scan" ((onHost (.ledgerScanDue g true) n).2 matches [.timer 30000 _])
  let (x, cs) := step (.ledgerCard .notNow) n
  check "Not now: closed, that Nano remembered and saved"
    (x.sheets.isEmpty && x.settings.ledgersNotNow == [nano.id] && x.nearbyLedger.isNone && cs.any (· matches .saveSettings _))
  check "Not now: that Nano does not ask again" (onHost (.ledgersNearby g [nano]) x).1.sheets.isEmpty
  let other : NearbyLedger := { id := "nano-2", name := "Nano X 9F00", rssi := none }
  check "another Nano still asks" (((onHost (.ledgersNearby g [nano, other]) x).1.nearbyLedger.map (·.id)) == some other.id)
  -- going to the background ends this generation's chain; coming back starts the next
  let (bg, _) := onHost (.scene false) m
  check "the background: the old chain's next tick does nothing" (onHost (.ledgerScanDue g true) bg).2.isEmpty
  let (back, cs) := onHost (.scene true) bg
  check "coming back: a new chain" (back.generation != g && cs.any (· matches .timer 2000 (.ledgerScanDue _ true)))
  -- a setup that went to the background mid-way still hears the overview it asked for
  let creating := { n with ledgerSetup := some { step := .creating pairedNano.id }, multisig := { keyExpression := some "phoneKey" } }
  let (creating, _) := onHost (.scene false) creating
  check "across the background: the overview in flight is dropped"
    ((onHost (.multisig g { keyExpression := some "phoneKey", signers := [pairedNano] }) creating).2.isEmpty)
  let (creating, cs) := onHost (.scene true) creating
  check "coming back: asked again" (cs.any (· matches .multisigOverview _))
  let (after, cs) := onHost (.multisig creating.generation { keyExpression := some "phoneKey", signers := [pairedNano] }) creating
  check "across the background: the account is still created" (after.multisigBuild.creating && cs.any (· matches .createMultisigAccount ..))

/-- Onboarding ends with the Bluetooth card, once: Continue asks iOS (`ble.state`) and then scans; Not now asks
nothing. -/
def testOnboardingEndsWithTheBluetoothCard : IO Unit := do
  let (m, cs) := (protectModel 0).endOnboarding
  check "the Bluetooth card, remembered as shown" (m.topSheet == some .bluetoothIntro && m.settings.bluetoothIntroShown &&
    cs.any (· matches .saveSettings _))
  check "it says why" (contains (rendered m) Ids.bluetoothIntroCard && contains (rendered m) Ids.allowBluetoothButton &&
    contains (rendered m) Ids.skipBluetoothButton && contains (rendered m) "\"medium\"")
  check "no scan while it shows" ((onHost (.ledgerScanDue m.generation true) m).2 matches [.timer 30000 _])
  let (a, cs) := step (.ledgerCard .allowBluetooth) m
  check "Continue: closes, asks iOS, then scans" (a.sheets.isEmpty && cs.any (· matches .askBluetooth) &&
    cs.any (· matches .timer 1500 (.ledgerScanDue _ false)))
  let (s, cs) := step (.ledgerCard .skipBluetooth) m
  check "Not now: closes, asks nothing" (s.sheets.isEmpty && !cs.any (· matches .askBluetooth))
  check "the next onboarding end: no card" ((a.endOnboarding).1.sheets.isEmpty)

/-- The commands the Ledger setup runs, each one answer (`answersTo` and the Ledger's). -/
def setupAnswers : Cmd → Option Nat
  | .scanLedgers .. | .pairLedger .. | .createMultisigAccount .. | .registerLedger .. | .verifyLedgerAddress .. => some 1
  | c => answersTo c

/-- B3/B5: from the card to a verified 2-of-2, through the app's own `perform` on a phone whose Ledger is the
simulator, advertising: Set up pairs it, creates this phone + the Ledger, registers the account on the
Ledger and shows its first receive address on both screens; They match opens the account, and the scan stops. -/
def testLedgerCardSetsUpAVerifiedTwoOfTwo : IO Unit := do
  let phone ← phoneWith 0xA1
  let device ← simulator 0xB2
  phone.useLedger device
  let phone := { phone with backend := { phone.backend with scanLedgers := pure [Real.simulatedAdvertisement] } }
  let sh ← Shell.new setupAnswers
  let m ← phone.openApp sh
  let (m, _) := m.startLedgerScan
  let (m, cs) := onHost (.ledgerScanDue m.generation true) m
  let (m, _) ← sh.run m cs
  check "the simulated Ledger advertising: the card" (m.topSheet == some .ledgerNearby && contains (rendered m) "Ledger Nano X nearby.")
  let (m, _) ← sh.tap (.ledgerCard .setUp) m
  check "Set up: this phone and the Ledger, or a recovery key too" (contains (rendered m) Ids.ledgerSetupRecoveryToggle &&
    contains (rendered m) "Every payment needs this phone and the Ledger." && contains (rendered m) Ids.ledgerSetupStartButton)
  let (bad, _) ← sh.tap (.ledgerCard (.setWithRecoveryKey true)) m
  let (bad, _) ← sh.tap (.ledgerCard .start) bad
  check "a recovery key asked for but not pasted: says so, nothing runs" (((bad.ledgerSetup.bind (·.error)) == some "Paste the recovery key first.") &&
    (← phone.backend.multisigOverview).signers.isEmpty)
  let (m, _) ← sh.tap (.ledgerCard .start) m
  let some s := m.ledgerSetup | check "set up: still on the card" false; return
  let id := match s.step with | .done id => id | _ => ""
  check "set up: paired, created, registered, the address shown" (!id.isEmpty && s.error.isNone) s!"{s.error}"
  let record ← phone.record id
  let account ← need "account" (MultisigAccount.parse record.descriptor signet)
  check "a 2-of-2 of this phone and the Ledger" (account.threshold == 2 && account.signers.size == 2 && !account.isNested &&
    (← phone.backend.multisigOverview).ledgers.length == 1)
  check "registered on the Ledger" ((← device.get).registeredNames == #[ledgerSetupAccountName] && record.ledger.isSome)
  let first := (account.address 0).toOption.getD "?"
  check "the Ledger showed the first receive address" ((← device.get).displayedAddresses == #[first] && s.address == some first)
  let shown := rendered m
  check "the phone shows the same one, and They match" (contains shown Ids.ledgerSetupAddress && contains shown first &&
    contains shown Ids.ledgerAddressesMatchButton)
  let (m, cs) := step (.ledgerCard .addressesMatch) m
  check "They match: the card closes on the account, journaled" (m.sheets.isEmpty && m.routes == [.multisigAccount id] &&
    m.ledgerSetup.isNone && cs.any (· matches .journal "ledger.setup" _))
  let (m, _) ← sh.run m cs
  check "a Ledger paired: no more scanning" (!{ m with routes := [] }.wantsLedgerScan)
  backendRef.set Backend.pending

/-- Every branch of `Model.advanceSetup` and `stepLedgerCard`: stale generations, missing/keyless signers,
in-flight creating guard, registration error/none/ok/fail, address verification ok/fail, `.failed` per step,
recovery-key validation, and Bluetooth skip/notNow edge paths. -/
def testAdvanceSetupGuards : IO Unit := do
  let base := { protectModel 0 with
    multisig := { keyExpression := some "phoneKey", signers := [pairedNano] } }
  let g := base.generation
  let (switched, _) := base.switchNetwork .mainnet
  let stepOf (m : Model) : Option LedgerSetupStep := m.ledgerSetup.map (·.step)
  -- advanceSetup with ledgerSetup = none is a no-op
  check "advanceSetup: none is a no-op" ((base.advanceSetup (.ledgerPaired g "ledger-1")).2.isEmpty)
  -- .pairing: stale dropped; current advances to .creating; .failed (.multisig .ledgerPair) sets error; unrelated failure ignored
  let pairing := { base with ledgerSetup := some { step := .pairing } }
  check "advanceSetup.pairing: other wallet dropped" (stepOf (({ switched with ledgerSetup := pairing.ledgerSetup }).advanceSetup (.ledgerPaired g "ledger-1")).1 == some .pairing)
  check "advanceSetup.pairing: paired advances to creating" (stepOf (pairing.advanceSetup (.ledgerPaired g "ledger-1")).1 == some (.creating "ledger-1"))
  check "advanceSetup.pairing: ledgerPair failure records error" ((pairing.advanceSetup (.failed g (.multisig .ledgerPair) false "bt off")).1.ledgerSetup.bind (·.error) == some "bt off")
  check "advanceSetup.pairing: unrelated failure ignored" ((pairing.advanceSetup (.failed g (.multisig .build) false "other")).1.ledgerSetup.bind (·.error)).isNone
  check "advanceSetup.pairing: other wallet failure ignored" ((({ switched with ledgerSetup := pairing.ledgerSetup }).advanceSetup (.failed g (.multisig .ledgerPair) false "bt off")).1.ledgerSetup.bind (·.error)).isNone
  -- .creating: stale/error/missing signer/empty keys/already creating all guard; ready signer emits .createMultisigAccount; build failure clears creating and sets error
  let creating := { base with ledgerSetup := some { step := .creating "ledger-1" } }
  check "advanceSetup.creating: other wallet dropped" (({ switched with ledgerSetup := creating.ledgerSetup }).advanceSetup (.multisig g base.multisig)).2.isEmpty
  check "advanceSetup.creating: existing error blocks" (({ creating with ledgerSetup := some { step := .creating "ledger-1", error := some "err" } }).advanceSetup (.multisig g base.multisig)).2.isEmpty
  check "advanceSetup.creating: missing signer waits" (({ creating with multisig := { base.multisig with signers := [] } }).advanceSetup (.multisig g {})).2.isEmpty
  check "advanceSetup.creating: signer with no keys waits" (({ creating with multisig := { base.multisig with signers := [{ pairedNano with keys := [] }] } }).advanceSetup (.multisig g {})).2.isEmpty
  check "advanceSetup.creating: already creating does not duplicate" (({ creating with multisigBuild := { creating := true } }).advanceSetup (.multisig g base.multisig)).2.isEmpty
  let (creatingStarted, creatingCs) := creating.advanceSetup (.multisig g base.multisig)
  check "advanceSetup.creating: starts createMultisigAccount" (creatingStarted.multisigBuild.creating && creatingCs.any (· matches .createMultisigAccount ..))
  let (creatingFail, _) := ({ creating with multisigBuild := { creating := true } }).advanceSetup (.failed g (.multisig .build) false "build failed")
  check "advanceSetup.creating: build failure clears creating and sets error"
    (!creatingFail.multisigBuild.creating && creatingFail.ledgerSetup.bind (·.error) == some "build failed")
  -- .multisigCreated during .creating: other wallet dropped; ok -> verifying; error -> registering with error; none -> registering
  check "advanceSetup.multisigCreated: other wallet dropped"
    (stepOf (({ switched with ledgerSetup := creating.ledgerSetup }).advanceSetup (.multisigCreated g "a1" "tr(…)" none)).1 == some (.creating "ledger-1"))
  let (crOk, crOkCs) := creatingStarted.advanceSetup (.multisigCreated g "a1" "tr(…)" (some (.ok "Nano X")))
  check "advanceSetup.multisigCreated: ok registration goes to verifying"
    (!crOk.multisigBuild.creating && stepOf crOk == some (.verifying "a1") && crOkCs.any (· matches .verifyLedgerAddress ..))
  let (crErr, crErrCs) := creatingStarted.advanceSetup (.multisigCreated g "a1" "tr(…)" (some (.error "denied")))
  check "advanceSetup.multisigCreated: error registration stops at registering with error"
    (stepOf crErr == some (.registering "a1") && crErr.ledgerSetup.bind (·.error) == some "denied" && crErrCs.isEmpty)
  let (crNone, crNoneCs) := creatingStarted.advanceSetup (.multisigCreated g "a1" "tr(…)" none)
  check "advanceSetup.multisigCreated: none registration runs registerLedger"
    (stepOf crNone == some (.registering "a1") && crNoneCs.any (· matches .registerLedger ..))
  -- .registering: wrong wallet/id dropped; ok -> verifying; error -> failWith
  let registering := { base with ledgerSetup := some { step := .registering "a1" } }
  check "advanceSetup.registering: wrong wallet or id dropped"
    ((({ switched with ledgerSetup := registering.ledgerSetup }).advanceSetup (.ledgerRegistered g "a1" (.ok ()))).2.isEmpty &&
     (registering.advanceSetup (.ledgerRegistered g "other" (.ok ()))).2.isEmpty)
  let (rgOk, rgOkCs) := registering.advanceSetup (.ledgerRegistered g "a1" (.ok ()))
  check "advanceSetup.registering: ok advances to verifying" (stepOf rgOk == some (.verifying "a1") && rgOkCs.any (· matches .verifyLedgerAddress ..))
  let (rgErr, _) := registering.advanceSetup (.ledgerRegistered g "a1" (.error "user rejected"))
  check "advanceSetup.registering: error records message" (rgErr.ledgerSetup.bind (·.error) == some "user rejected")
  -- .verifying: wrong wallet/id dropped; ok -> done; error -> failWith
  let verifying := { base with ledgerSetup := some { step := .verifying "a1" } }
  check "advanceSetup.verifying: wrong wallet or id dropped"
    (stepOf (({ switched with ledgerSetup := verifying.ledgerSetup }).advanceSetup (.ledgerAddressShown g "a1" 0 (.ok "tb1p"))).1 == some (.verifying "a1") &&
     stepOf (verifying.advanceSetup (.ledgerAddressShown g "other" 0 (.ok "tb1p"))).1 == some (.verifying "a1"))
  let (vrOk, _) := verifying.advanceSetup (.ledgerAddressShown g "a1" 0 (.ok "tb1pVerify"))
  check "advanceSetup.verifying: ok advances to done with address"
    (stepOf vrOk == some (.done "a1") && vrOk.ledgerSetup.bind (·.address) == some "tb1pVerify")
  let (vrErr, _) := verifying.advanceSetup (.ledgerAddressShown g "a1" 0 (.error "cancelled"))
  check "advanceSetup.verifying: error records message" (vrErr.ledgerSetup.bind (·.error) == some "cancelled")
  -- wildcard event in advanceSetup
  check "advanceSetup: unrelated event no-op" ((verifying.advanceSetup .sceneInactive).2.isEmpty)
  -- stepLedgerCard edge branches: recovery key toggle/paste/empty/invalid, busy start, addressesMatch when not done, notNow with no nearbyLedger, skipBluetooth
  let (withSetup, _) := step (.ledgerCard .setUp) base
  let (recOn, _) := step (.ledgerCard (.setWithRecoveryKey true)) withSetup
  let (recEmpty, _) := step (.ledgerCard .start) recOn
  check "stepLedgerCard: empty recovery key prompts to paste" (recEmpty.ledgerSetup.bind (·.error) == some "Paste the recovery key first.")
  let (recBad, _) := step (.ledgerCard .start) { recOn with ledgerSetup := some { step := .choose, withRecoveryKey := true, recoveryKey := "not-a-key" } }
  check "stepLedgerCard: invalid recovery key sets error" (recBad.ledgerSetup.bind (·.error)).isSome
  check "stepLedgerCard: pasteRecoveryKey asks clipboard" ((step (.ledgerCard .pasteRecoveryKey) recOn).2 matches [.paste .setupRecoveryKey])
  check "stepLedgerCard: start while busy is ignored" ((step (.ledgerCard .start) pairing).2.isEmpty)
  check "stepLedgerCard: start without setup is ignored" ((step (.ledgerCard .start) base).2.isEmpty)
  check "stepLedgerCard: addressesMatch before done is ignored" ((step (.ledgerCard .addressesMatch) verifying).2.isEmpty)
  check "stepLedgerCard: notNow without nearbyLedger clears setup" ((step (.ledgerCard .notNow) withSetup).1.ledgerSetup.isNone)
  check "stepLedgerCard: skipBluetooth closes intro sheet" ((step (.ledgerCard .skipBluetooth) { base with sheets := [.bluetoothIntro] }).1.sheets.isEmpty)

def protectTests : List (String × IO Unit) :=
  [ ("testBalanceCardsAtAndBelowTheirThresholds", testBalanceCardsAtAndBelowTheirThresholds)
  , ("testLedgerCardScansPresentsAndRemembersNotNow", testLedgerCardScansPresentsAndRemembersNotNow)
  , ("testOnboardingEndsWithTheBluetoothCard", testOnboardingEndsWithTheBluetoothCard)
  , ("testLedgerCardSetsUpAVerifiedTwoOfTwo", testLedgerCardSetsUpAVerifiedTwoOfTwo)
  , ("testAdvanceSetupGuards", testAdvanceSetupGuards) ]

/-! ## Stores the Swift app left (`StoreSeal.setAsideSwiftEra`) -/

/-- The Keychain as the shell shows it: every item is bytes; `load` answers text items only, so the Swift
app's raw store key reads as absent, as `keychain.get` answers it no `value`; `loadBytes` sees every item.
A second item under a taken account fails as `SecItemAdd` does. -/
def shellLikeKeychain (ref : IO.Ref (Std.HashMap String ByteArray)) : Keys.KeyStore IO where
  store secret id := do
    if let some b := (← ref.get)[id]? then
      throw (if (String.fromUTF8? b).isSome then .alreadyExists id else .keychain (-25299))
    ref.modify (·.insert id secret.serialized)
  load id := do
    let some b := (← ref.get)[id]? | throw (.notFound id)
    let some t := String.fromUTF8? b | throw (.notFound id)
    match Keys.WalletSecret.parse t.toUTF8 with | .ok s => pure s | .error e => throw e
  delete id := ref.modify (·.erase id)
  loadBytes id := do return (← ref.get)[id]?
  storeBytes b id := do
    if (← ref.get).contains id then throw (.alreadyExists id)
    ref.modify (·.insert id b)

/-- A raw 32-byte key that is not UTF-8, as the Swift app's are in practice. -/
def swiftKey : IO ByteArray := do return (← IO.getRandomBytes 32).set! 0 0xFF

/-- What the Swift app left for `store`: its raw key in the Keychain and the file sealed under it. -/
def leaveSwiftStore (ref : IO.Ref (Std.HashMap String ByteArray)) (store : String) (payload : ByteArray)
    (path : System.FilePath) : IO (ByteArray × ByteArray) := do
  let key ← swiftKey
  ref.modify (·.insert s!"{accountPrefix}{store}.signet" key)
  let file := SealedStoreFile.sealed payload store signet key
  IO.FS.writeBinFile path file
  return (key, file)

/-- An upgraded phone: the Swift app's multisig accounts, signers and people are set aside, file and key,
and each store starts empty and takes changes, where before it read as damage and refused them (Pair a
Ledger: "Winnow could not safely read its signers"). -/
def testSwiftEraStoresAreSetAsideAndStartEmpty : IO Unit := do
  let ref ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let keys := StoreKeyVault.ofKeyStore (shellLikeKeychain ref)
  let a ← twoOfTwo
  let record := recordOf a #[← coin a 80_000]
  let url ← tempFile "multisig.json"
  let (key, file) ← leaveSwiftStore ref MultisigStore.storeName (MultisigStore.encode #[record]) url
  let (store, opened) ← S.open keys (some url)
  check "swift-era multisig: opens as a new store" (opened == .missing && !(← store.ref.get).isDamaged)
  check "swift-era multisig: no accounts" ((← store.all).isEmpty)
  let aside := url.withFileName "multisig.swift-era.json"
  check "swift-era multisig: the file is set aside unchanged"
    (!(← url.pathExists) && (← aside.pathExists) && (← IO.FS.readBinFile aside) == file)
  let held ← ref.get
  check "swift-era multisig: the key is kept beside, not deleted"
    (held["store-key.swift-era.multisig.signet"]? == some key && !held.contains "store-key.multisig.signet")
  need "swift-era multisig: an account can be added" (store.restore #[record])
  let (reopened, again) ← S.open keys (some url)
  check "swift-era multisig: the new store reopens loaded" (again == .loaded && (← reopened.all) == #[record])
  check "swift-era multisig: its key is this app's" ((← ref.get)["store-key.multisig.signet"]?.map (·.size) != some 32)
  check "swift-era multisig: the set-aside file is left alone" ((← IO.FS.readBinFile aside) == file)

  let signersURL ← tempFile "signers.json"
  discard <| leaveSwiftStore ref SignerStore.storeName (SignerStore.encode #[]) signersURL
  let (signers, signersOpened) ← SignerStore.configure keys (some signersURL) signet
  check "swift-era signers: opens as a new store" (signersOpened == .missing && !signers.isDamaged)
  check "swift-era signers: set aside" (← (signersURL.withFileName "signers.swift-era.json").pathExists)
  let bob ← keyExpression (← masters)[2]!
  let added ← (signers.addKeys keys writeAtomically "Bob" #[bob] "local-bob" 0).run
  check "swift-era signers: a signer can be saved" added.toBool

  let peopleURL ← tempFile "people.json"
  discard <| leaveSwiftStore ref PeopleStore.storeName (PeopleStore.encode #[] #[]) peopleURL
  let (people, peopleOpened) ← PeopleStore.configure keys (some peopleURL) signet
  check "swift-era people: opens as a new store" (peopleOpened == .missing && !people.isDamaged)
  check "swift-era people: set aside" (← (peopleURL.withFileName "people.swift-era.json").pathExists)

/-- A set-aside stopped after the key moved and before the file did finishes at the next open. -/
def testAnInterruptedSetAsideFinishes : IO Unit := do
  let ref ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let keys := StoreKeyVault.ofKeyStore (shellLikeKeychain ref)
  let url ← tempFile "multisig.json"
  let (key, file) ← leaveSwiftStore ref MultisigStore.storeName (MultisigStore.encode #[]) url
  ref.modify fun m => (m.erase "store-key.multisig.signet").insert "store-key.swift-era.multisig.signet" key
  let (store, opened) ← S.open keys (some url)
  check "interrupted: opens as a new store" (opened == .missing && !(← store.ref.get).isDamaged)
  let aside := url.withFileName "multisig.swift-era.json"
  check "interrupted: the file is set aside" (!(← url.pathExists) && (← IO.FS.readBinFile aside) == file)

/-- Only the Swift app's key is set aside: a store this app sealed whose file was changed still reads as
damage, and its file and key stay where they are. -/
def testATamperedFileUnderThisAppsKeyIsStillDamage : IO Unit := do
  let ref ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let keys := StoreKeyVault.ofKeyStore (shellLikeKeychain ref)
  let a ← twoOfTwo
  let url ← tempFile "multisig.json"
  let (store, _) ← S.open keys (some url)
  need "seal a store" (store.restore #[recordOf a #[← coin a 80_000]])
  let sealed ← IO.FS.readBinFile url
  let tampered := sealed.set! (sealed.size - 2) (sealed[sealed.size - 2]! ^^^ 0x01)
  IO.FS.writeBinFile url tampered
  let before ← ref.get
  let (_, opened) ← S.open keys (some url)
  check "tampered: reads as damage" (match opened with | .damaged _ => true | _ => false)
  check "tampered: the file stays" ((← IO.FS.readBinFile url) == tampered &&
    !(← (url.withFileName "multisig.swift-era.json").pathExists))
  check "tampered: the key stays" ((← ref.get)["store-key.multisig.signet"]? == before["store-key.multisig.signet"]? &&
    !(← ref.get).contains "store-key.swift-era.multisig.signet")

def testMultisigDraftAndPreviewEdgeCases : IO Unit := do
  -- draftError & draftPSBT on missing draft
  let rWallet ← (Real.draftError (.inl WalletError.accountKeyMismatch) : IO Unit).toBaseIO
  let rPsbt ← (Real.draftError (.inr PSBTError.invalidMagic) : IO Unit).toBaseIO
  check "draftError surfaces WalletError and PSBTError descriptions"
    (rWallet matches .error _ && rPsbt matches .error _)
  let a ← twoOfTwo
  let rec0 := recordOf a #[← coin a 80_000]
  check "draftPSBT refuses record without draft"
    (match ← (Real.draftPSBT rec0).toBaseIO with
     | .error e => toString e == Real.noDraftText
     | _ => false)
  let phone ← phoneWith 0xA1
  check "draftDetails returns none without draft" ((← Real.draftDetails phone.env phone.multisig rec0).isNone)
  -- draftDetails returns reviewError for corrupt base64 draft and caches the result
  let badDraft : MultisigSpendDraft := { psbtBase64 := "not-valid-base64!!!", createdAtHeight := 1 }
  let recBad := { rec0 with draft := some badDraft }
  let d1 ← Real.draftDetails phone.env phone.multisig recBad
  let d2 ← Real.draftDetails phone.env phone.multisig recBad
  check "draftDetails returns reviewError on corrupt base64 and hits cache"
    ((d1.bind (·.info.reviewError)).isSome && (d2.bind (·.info.reviewError)) == (d1.bind (·.info.reviewError)))
  -- previewAccountSend & signAndDraft & broadcastMultisigSpend refusal paths
  let (pairId, _) ← phone.buildWith "Pair" 2 [← keyExpression (← master 0xD4)]
  let noAcct ← (Real.previewAccountSend phone.env phone.multisig { destination := "tb1q", amount := "1000" }).toBaseIO
  let badRate ← (Real.previewAccountSend phone.env phone.multisig { accountID := some pairId, destination := "tb1q", amount := "1000", override := "0" }).toBaseIO
  let spSend ← (Real.previewAccountSend phone.env phone.multisig { accountID := some pairId, destination := "tsp1qqqq", amount := "1000", priority := 1 }).toBaseIO
  check "previewAccountSend refuses missing accountID, zero override rate, and silent payment code"
    (noAcct matches .error _ && badRate matches .error _ && spSend matches .error _)
  let emptyPreview : Preview :=
    { destination := "", amount := 0, fee := 0, feeRateMilli := 0, inputCount := 0, change := none, locktimeLagsTip := false }
  let noRev ← (Real.signAndDraft phone.env phone.multisig { accountID := some pairId } emptyPreview).toBaseIO
  let badBcast ← (Real.broadcastMultisigSpend phone.env phone.multisig pairId "not-psbt").toBaseIO
  check "signAndDraft and broadcastMultisigSpend refuse invalid/missing preview or PSBT"
    (noRev matches .error _ && badBcast matches .error _)

/-! ## main -/

def storeTests : List (String × IO Unit) :=
  [ ("testSwiftEraStoresAreSetAsideAndStartEmpty", testSwiftEraStoresAreSetAsideAndStartEmpty)
  , ("testAnInterruptedSetAsideFinishes", testAnInterruptedSetAsideFinishes)
  , ("testATamperedFileUnderThisAppsKeyIsStillDamage", testATamperedFileUnderThisAppsKeyIsStillDamage)
  , ("testMultisigDraftAndPreviewEdgeCases", testMultisigDraftAndPreviewEdgeCases)
  , ("testBackupPreservesAccountsAndRejectsChangedOwnership", testBackupPreservesAccountsAndRejectsChangedOwnership)
  , ("testBackupCarriesPendingAccountPayments", testBackupCarriesPendingAccountPayments)
  , ("testPaymentsSpendsAndRollbacks", testPaymentsSpendsAndRollbacks)
  , ("testARollbackKeepsTheInputsOfAFallenSpendReserved", testARollbackKeepsTheInputsOfAFallenSpendReserved)
  , ("testARollbackKeepsAReservedCoinFromAFallenBlock", testARollbackKeepsAReservedCoinFromAFallenBlock)
  , ("testZeroValueOutputIsIgnoredAndTheScanMovesOn", testZeroValueOutputIsIgnoredAndTheScanMovesOn)
  , ("testALosingInFlightSpendReleasesItsCoinsAndDropsItsChange", testALosingInFlightSpendReleasesItsCoinsAndDropsItsChange)
  , ("testLookaheadFindsPaymentsUpToTheGapLimitAhead", testLookaheadFindsPaymentsUpToTheGapLimitAhead)
  , ("testTamperedUnsealedAndOversizedFilesAreRefusedAndKept", testTamperedUnsealedAndOversizedFilesAreRefusedAndKept)
  , ("testAnAccountFileWhoseKeyIsLockedIsReadAgainAndNeverScannedWithout", testAnAccountFileWhoseKeyIsLockedIsReadAgainAndNeverScannedWithout)
  , ("testADamagedAccountFileStopsTheScanUntilItIsSetAside", testADamagedAccountFileStopsTheScanUntilItIsSetAside)
  , ("testDuplicateWrongNetworkAndBadNamesAreRefused", testDuplicateWrongNetworkAndBadNamesAreRefused)
  , ("testDraftsFollowTheirCoinsAndAnAbandonedSpendFreesThem", testDraftsFollowTheirCoinsAndAnAbandonedSpendFreesThem)
  , ("testADraftConfirmedByACoSignerPaysItsPerson", testADraftConfirmedByACoSignerPaysItsPerson) ]

def hasText (hay needle : String) : Bool := (hay.splitOn needle).length > 1

/-- The firmware and Bitcoin app checks (not from upstream): what pairing reads from the Ledger's home
screen and Bitcoin app, what registration and signing refuse, and what the lists say of a key. -/
def testFirmwareIsReadBeforeTheKey : IO Unit := do
  let nanoX : UInt32 := 0x3300_0004
  let stax : UInt32 := 0x3320_0004
  let unknownModel : UInt32 := 0x3399_0004
  let strict (byte : UInt8) (os : String) (app : String := "2.6.0") (target : UInt32 := nanoX) : IO (IO.Ref Ledger.Simulator) := do
    IO.mkRef ((((Ledger.Simulator.new (← master byte)).atHome (opens := false)).withFirmware { targetID := target, os }).withAppVersion app)
  let message (act : IO String) : IO String := do
    try discard act; pure "" catch e => pure (toString e)
  -- a Nano X below 2.8.2 (such as 2.8.0) gives no key
  let phone ← phoneWith 0xA7
  let old ← strict 0xB7 "2.8.0"
  phone.useLedger old
  let refusal ← message (phone.backend.pairLedger "Nano X")
  check "an outdated Nano X OS (2.8.0) is refused, with both versions"
    (hasText refusal "Nano X, OS 2.8.0: too old" && hasText refusal "2.8.2") refusal
  check "…and no signer is filed" (← phone.signers).isEmpty
  old.modify (·.openBitcoin)
  check "…nor from its Bitcoin app afterwards" ((← message (phone.backend.pairLedger "Nano X")) == Real.firmwareFirstText && (← phone.signers).isEmpty)
  -- an outdated Stax (1.8.0 < 1.11.2) is also refused now that Stax has a published OS floor
  let oldStax ← strict 0xB7 "1.8.0" "2.6.0" stax
  phone.useLedger oldStax
  let staxRefusal ← message (phone.backend.pairLedger "Stax")
  check "an outdated Stax OS (1.8.0) is refused, naming 1.11.2"
    (hasText staxRefusal "Stax, OS 1.8.0: too old" && hasText staxRefusal "1.11.2") staxRefusal
  -- the Bitcoin app alone cannot vouch for the firmware
  let fresh ← phoneWith 0xA8
  let inApp ← IO.mkRef (Ledger.Simulator.new (← master 0xB8))
  fresh.useLedger inApp
  check "a Ledger with its Bitcoin app open and no firmware read is asked for its home screen"
    ((← message (fresh.backend.pairLedger "Nano X")) == Real.firmwareFirstText && (← fresh.signers).isEmpty)
  -- current OS (2.8.2) + outdated Bitcoin app (2.5.1): OS passes tap 1, Bitcoin app is blocked on tap 2
  let oldApp ← strict 0xB8 "2.8.2" "2.5.1"
  fresh.useLedger oldApp
  let firstOldApp ← message (fresh.backend.pairLedger "Nano X")
  check "first tap with OS 2.8.2 passes and asks for Bitcoin app 2.6.0+"
    (hasText firstOldApp "Nano X, OS 2.8.2: checked." && hasText firstOldApp "2.6.0") firstOldApp
  oldApp.modify (·.openBitcoin)
  let appRefusal ← message (fresh.backend.pairLedger "Nano X")
  check "second tap refuses outdated Bitcoin app 2.5.1 before filing any key"
    (hasText appRefusal "Bitcoin Test app 2.5.1: too old" && hasText appRefusal "2.6.0" && (← fresh.signers).isEmpty) appRefusal
  -- single-tap simulator auto-open also blocks outdated Bitcoin app 2.5.1
  let autoOldApp ← IO.mkRef ((((Ledger.Simulator.new (← master 0xB8)).atHome).withFirmware { targetID := nanoX, os := "2.8.2" }).withAppVersion "2.5.1")
  fresh.useLedger autoOldApp
  let autoRefusal ← message (fresh.backend.pairLedger "Nano X")
  check "auto-open pairing refuses outdated Bitcoin app 2.5.1"
    (hasText autoRefusal "Bitcoin Test app 2.5.1: too old" && (← fresh.signers).isEmpty) autoRefusal
  -- two taps: current OS (2.8.2), then current Bitcoin app (2.6.0)
  let current ← strict 0xB8 "2.8.2" "2.6.0"
  fresh.useLedger current
  let first ← message (fresh.backend.pairLedger "Nano X")
  check "first tap: the firmware is read and the Bitcoin app asked for"
    (hasText first "Nano X, OS 2.8.2: checked." && hasText first "Now open the Bitcoin app" && (← fresh.signers).isEmpty) first
  current.modify (·.openBitcoin)
  let id ← fresh.backend.pairLedger "Nano X"
  let some paired := (← fresh.signers).find? (·.id == id) | throw (IO.userError "no Ledger")
  check "second tap: the key, filed with both OS and Bitcoin app read before it"
    (paired.standing == .checked && paired.firmware == some "Nano X, OS 2.8.2, Bitcoin app 2.6.0" && !paired.standing.needsAttention)
  let (account, _, _) ← fresh.backend.createMultisigAccount "Checked" 2 ([[← fresh.keyExpression], paired.keys].map (·, none)) none
  check "an account with a checked Ledger carries no caution"
    (((← fresh.accounts).find? (·.id == account)).map (·.ledgerCaution) == some none)
  -- signing and registering refuse an outdated Bitcoin app (< 2.6.0) even on an already-paired account
  let rec ← fresh.record account
  let acct ← need "account" (MultisigAccount.make (← needE "desc" unnamed (Descriptor.parse rec.descriptor)) signet)
  let h := rec.createdAtHeight + 1
  discard <| fresh.multisig.applyMatch (fakeMatch h #[coinbaseAt h, fundingTx 0x44 (← spk acct 0)]) signet
  let dest ← do
    let d ← needE "dest desc" unnamed (Descriptor.parse s!"tr({← keyExpression (← masters)[2]!})")
    pure ((← needE "derived" unnamed (d.derived 0 signet))[0]!.address)
  let created ← Real.createMultisigSpend fresh.env fresh.multisig account dest 40_000 2.0 false
  current.modify (·.withAppVersion "2.5.1")
  let signRefusal ← do
    try discard <| Real.signMultisigSpendWithLedger fresh.env fresh.multisig account created.psbt; pure ""
    catch e => pure (toString e)
  check "signing refuses Bitcoin app 2.5.1 before signing"
    (hasText signRefusal "Bitcoin Test app 2.5.1: too old" && hasText signRefusal "2.6.0") signRefusal
  let regRefusal ← do
    try discard <| Real.registerLedger fresh.env fresh.multisig account; pure ""
    catch e => pure (toString e)
  check "policy registration refuses Bitcoin app 2.5.1"
    (hasText regRefusal "Bitcoin Test app 2.5.1: too old" && hasText regRefusal "2.6.0") regRefusal
  -- updating Bitcoin app to 2.6.0 lets the spend sign cleanly (even if OS record is older)
  current.modify (·.withAppVersion "2.6.0")
  let signed ← Real.signMultisigSpendWithLedger fresh.env fresh.multisig account created.psbt
  check "signing succeeds once Bitcoin app is 2.6.0" ((← screenOf signed).signatures == [(false, 1, 2)])
  -- the check lapses
  fresh.multisig.firmwareChecked.modify (·.map fun (f, at') => (f, at' - Real.firmwareCheckSeconds - 1))
  check "an old home-screen answer does not stand for a key read now"
    ((← message (fresh.backend.pairLedger "Nano X")) == Real.firmwareFirstText)
  -- a Stax at 1.11.2 + Bitcoin app 2.6.0 is checked; an unknown future model is unjudged on OS
  let other ← phoneWith 0xA9
  other.useLedger (← IO.mkRef (((Ledger.Simulator.new (← master 0xB9)).atHome).withFirmware { targetID := stax, os := "1.11.2" }))
  let staxID ← other.backend.pairLedger "Stax"
  let some staxSigner := (← other.signers).find? (·.id == staxID) | throw (IO.userError "no Stax")
  check "a Stax at 1.11.2 + Bitcoin app 2.6.0 is checked"
    (staxSigner.standing == .checked && staxSigner.firmware == some "Stax, OS 1.11.2, Bitcoin app 2.6.0")
  other.useLedger (← IO.mkRef (((Ledger.Simulator.new (← master 0xBB)).atHome).withFirmware { targetID := unknownModel, os := "1.0.0" }))
  let unkID ← other.backend.pairLedger "Future Ledger"
  let some unk := (← other.signers).find? (·.id == unkID) | throw (IO.userError "no unknown Ledger")
  check "an unlisted future model is paired and said to be unjudged on OS"
    (unk.standing == .unjudged && unk.firmware == some "Ledger, OS 1.0.0, Bitcoin app 2.6.0" &&
      hasText (unk.standing.caption unk.firmware) "could not judge")
  -- an existing signer saved with OS 2.8.0 (e.g. before the floor moved to 2.8.2) now surfaces as outdated
  check "saved OS 2.8.0 without bitcoinApp reads as outdated (2.8.2)"
    (Real.ledgerStanding (some { targetID := nanoX, os := "2.8.0", checkedAt := 10 }) == .outdated "2.8.2" &&
      (Real.ledgerStanding (some { targetID := nanoX, os := "2.8.0", checkedAt := 10 })).needsAttention)
  check "saved Bitcoin app 2.5.1 on current OS reads as appOutdated (2.6.0)"
    (Real.ledgerStanding (some { targetID := nanoX, os := "2.8.2", bitcoinApp := some "2.5.1", checkedAt := 10 }) == .appOutdated "2.6.0" &&
      (Real.ledgerStanding (some { targetID := nanoX, os := "2.8.2", bitcoinApp := some "2.5.1", checkedAt := 10 })).needsAttention)
  -- a key filed before Winnow read firmware
  let earlier ← phoneWith 0xAA
  let device ← IO.mkRef (Ledger.Simulator.new (← master 0xBA))
  let (expression, fingerprint) ← match ← (Ledger.Program.runIO (Ledger.Simulator.transport device) (Ledger.Multisig.signerExpression signet)).run with
    | .ok r => pure r
    | .error e => throw (IO.userError e.description)
  let filed ← earlier.multisig.withSigners fun s =>
    s.addLedger earlier.multisig.signers.keys earlier.multisig.signers.writeData "Nano X" expression fingerprint "before-the-check" 0
  earlier.useLedger device
  let some before := (← earlier.signers).find? (·.id == filed.id) | throw (IO.userError "no earlier Ledger")
  check "a Ledger paired before the check: never checked" (before.standing == .unchecked && before.firmware.isNone && before.standing.needsAttention)
  let (legacy, _, registration) ← earlier.backend.createMultisigAccount "Earlier" 2 ([[← earlier.keyExpression], before.keys].map (·, none)) none
  check "it still registers and signs once Bitcoin app is 2.6.0+: sweeps are not blocked" (registration matches some (.ok _))
  let caution := ((← earlier.accounts).find? (·.id == legacy)).bind (·.ledgerCaution)
  check "its account says so" (caution == some "Firmware never checked. Pair this Ledger again from its home screen.") s!"{caution}"
  let shown := (LeanNative.Html.toWire (.col (multisigAccountSections { (default : Model) with multisig := ← earlier.backend.multisigOverview } legacy))).toJson.compress
  check "…on its screen, with the way to a new key" (hasText shown "Firmware never checked" && hasText shown "Move to a new Ledger key")
  check "a 2-of-2 is told there is no rush" (hasText shown "alone spends nothing" && hasText shown "Don't panic" &&
    (((← earlier.accounts).find? (·.id == legacy)).bind (·.ledgerAlone)).isNone)
  -- an account one key can spend is the exception
  let (single, _, _) ← earlier.backend.createMultisigAccount "One key" 1 ([[← earlier.keyExpression], before.keys].map (·, none)) none
  check "a 1-of-2 is told to move first" ((((← earlier.accounts).find? (·.id == single)).bind (·.ledgerAlone)).any (hasText · "Move this account first"))
  let (lapsing, _, _) ← earlier.backend.createMultisigAccount "Lapsing" 2 ([[← earlier.keyExpression], before.keys].map (·, none)) (some (.fewerSigners 1 144))
  let lapsingInfo := (← earlier.accounts).find? (·.id == lapsing)
  check "so is a 2-of-2 whose recovery path is any one signer" ((lapsingInfo.bind (·.ledgerAlone)).any (hasText · "144 blocks")) s!"{lapsingInfo.map (·.ledgerAlone)}"
  let urgent := (LeanNative.Html.toWire (.col (multisigAccountSections { (default : Model) with multisig := ← earlier.backend.multisigOverview } single))).toJson.compress
  check "…and its screen does not say there is no rush" (!hasText urgent "no rush" && hasText urgent "Move this account first")
  let guide := (LeanNative.Html.toWire (.col ledgerMoveSections)).toJson.compress
  check "the guide opens with why there is time, and names the exception" (hasText guide "Don't panic" && hasText guide "can move nothing" && hasText guide "move that one first")
  device.modify (·.atHome)
  let again ← earlier.backend.pairLedger "Nano X"
  let some after := (← earlier.signers).find? (·.id == again) | throw (IO.userError "no Ledger after")
  check "pairing it again reads OS and Bitcoin app, and the key stays marked as older than the check"
    (again == filed.id && after.standing == .predates && after.firmware == some "Nano X, OS 2.8.2, Bitcoin app 2.6.0" && after.standing.needsAttention)
  check "…and so does its account" ((((← earlier.accounts).find? (·.id == legacy)).bind (·.ledgerCaution)).any (hasText · "paired before Winnow checked firmware"))
  device.modify (·.atHome)
  discard <| earlier.backend.pairLedger "Nano X"
  check "a third pairing does not clear the mark" (((← earlier.signers).find? (·.id == again)).map (·.standing) == some .predates)
  -- the guide
  let (m, _) := stepSigner .openLedgerMove { (default : Model) with routes := [.signers] }
  check "the guide opens over the list and pops back" (m.routes == [.signers, .ledgerMove] && (stepSigner .pop m).1.routes == [.signers])
  check "the guide moves the coins out before the Ledger is reset" (ledgerMoveSteps.length == 6 &&
    (ledgerMoveSteps.findIdx? (hasText · "whole balance")).any fun send => (ledgerMoveSteps.findIdx? (hasText · "reset it")).any (send < ·))

/-- Hardware-integrity fault detection, wrong-device separation, persistent tamper quarantine, unreadable
firmware fail-closed pairing, and generalized `ledgerAlone` warnings (clean-firmware & nested accounts). -/
def testLedgerIntegrityAndTamperQuarantine : IO Unit := do
  let nanoX : UInt32 := 0x3300_0004
  let message (act : IO String) : IO String := do
    try discard act; pure "" catch e => pure (toString e)
  -- 1. Unreadable / >32-char OS version fails closed at pairing without filing a signer
  let p0 ← phoneWith 0xD1
  let badOS := "2.8.3-" ++ String.ofList (List.replicate 27 'a')
  p0.useLedger (← IO.mkRef (((Ledger.Simulator.new (← master 0xE1)).atHome (opens := false)).withFirmware { targetID := nanoX, os := badOS }))
  let badRefusal ← message (p0.backend.pairLedger "Nano X")
  check "over-32-char OS version is refused at pairing without echoing untrusted string"
    (hasText badRefusal "could not read that version" && !hasText badRefusal "aaaaaaaaaa" && (← p0.signers).isEmpty) badRefusal
  -- 2. Wrong connected Ledger fails cleanly without quarantining the paired Ledger
  let phone ← phoneWith 0xD2
  let realMaster ← master 0xE2
  let otherMaster ← master 0xE3
  let realDev ← IO.mkRef (Ledger.Simulator.new realMaster).atHome
  let otherDev ← IO.mkRef (Ledger.Simulator.new otherMaster)
  phone.useLedger realDev
  let (acctID, _, _) ← phone.buildWithLedger "Vault"
  let rec ← phone.record acctID
  let acct ← need "account" (MultisigAccount.make (← needE "desc" unnamed (Descriptor.parse rec.descriptor)) signet)
  let h := rec.createdAtHeight + 1
  discard <| phone.multisig.applyMatch (fakeMatch h #[coinbaseAt h, fundingTx 0x55 (← spk acct 0)]) signet
  let dest ← do
    let d ← needE "dest desc" unnamed (Descriptor.parse s!"tr({← keyExpression (← masters)[2]!})")
    pure ((← needE "derived" unnamed (d.derived 0 signet))[0]!.address)
  let created ← Real.createMultisigSpend phone.env phone.multisig acctID dest 40_000 2.0 false
  phone.useLedger otherDev
  let wrongVerify ← message (Real.verifyLedgerAddress phone.env phone.multisig acctID 0)
  check "wrong Ledger on verifyLedgerAddress reports fingerprint mismatch"
    (hasText wrongVerify "is not the Ledger registered for this account") wrongVerify
  let wrongSign ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  check "wrong Ledger on signMultisigSpendWithLedger reports fingerprint mismatch"
    (hasText wrongSign "is not the Ledger registered for this account") wrongSign
  let some stillClean := (← phone.signers).find? (·.isLedger) | throw (IO.userError "no Ledger")
  check "wrong connected Ledger does not quarantine the paired Ledger" (stillClean.standing == .checked && !stillClean.standing.isTampered)
  -- 2b. Unidentified / rogue device sending a malformed first reply must NOT quarantine the paired Ledger
  phone.multisig.ledger.set (pure { exchange := fun _ => pure (ByteArray.mk #[0xFF, 0x90, 0x00]), close := pure () })
  let rogueVerify ← message (Real.verifyLedgerAddress phone.env phone.multisig acctID 0)
  check "malformed reply before identity check fails closed on verifyLedgerAddress" (!rogueVerify.isEmpty) rogueVerify
  let rogueSign ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  check "malformed reply before identity check fails closed on signMultisigSpendWithLedger" (!rogueSign.isEmpty) rogueSign
  let some stillCleanAfterRogue := (← phone.signers).find? (·.isLedger) | throw (IO.userError "no Ledger")
  check "malformed reply from unidentified device does not quarantine the paired Ledger"
    (stillCleanAfterRogue.standing == .checked && !stillCleanAfterRogue.standing.isTampered)
  -- 2b2. Wrong-network Bitcoin app ("Bitcoin" mainnet app open while verifying a signet account) fails
  --      with an ordinary app-switch message and does NOT quarantine the honest Ledger!
  let wrongNetDev ← IO.mkRef (Ledger.Simulator.new realMaster .mainnet)
  phone.useLedger wrongNetDev
  let wrongNetVerify ← message (Real.verifyLedgerAddress phone.env phone.multisig acctID 0)
  check "wrong-network Bitcoin app on verifyLedgerAddress asks for Bitcoin Test"
    (hasText wrongNetVerify "Open the Bitcoin Test app") wrongNetVerify
  let wrongNetSign ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  check "wrong-network Bitcoin app on signMultisigSpendWithLedger asks for Bitcoin Test"
    (hasText wrongNetSign "Open the Bitcoin Test app") wrongNetSign
  let some stillCleanAfterWrongNet := (← phone.signers).find? (·.isLedger) | throw (IO.userError "no Ledger")
  check "wrong-network Bitcoin app does not quarantine the honest Ledger"
    (stillCleanAfterWrongNet.standing == .checked && !stillCleanAfterWrongNet.standing.isTampered)
  -- 2b3. Device that answers readBitcoinApp (0xB0 0x01) cleanly but sends a malformed reply on
  --      masterFingerprint (reaches line 988) still does NOT quarantine the paired Ledger
  phone.multisig.ledger.set (pure {
    exchange := fun apdu => do
      if apdu.size ≥ 2 && apdu[0]! == 0xB0 && apdu[1]! == 0x01 then
        let app := "Bitcoin Test".toUTF8
        let ver := "2.6.0".toUTF8
        pure (ByteArray.mk #[0x01, app.size.toUInt8] ++ app ++ ByteArray.mk #[ver.size.toUInt8] ++ ver ++ ByteArray.mk #[0x90, 0x00])
      else
        pure (ByteArray.mk #[0xFF, 0x90, 0x00])
    close := pure ()
  })
  let badFpSign ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  check "malformed masterFingerprint after valid readBitcoinApp fails closed"
    (hasText badFpSign "a fingerprint that is not four bytes") badFpSign
  let some stillCleanAfterBadFp := (← phone.signers).find? (·.isLedger) | throw (IO.userError "no Ledger")
  check "malformed masterFingerprint before identity check does not quarantine paired Ledger"
    (stillCleanAfterBadFp.standing == .checked && !stillCleanAfterBadFp.standing.isTampered)
  -- 2c. SignerStore.mutate enforces maximumFileBytes (including seal overhead): exact limit fits, +1 byte refuses
  let exactStore : RecordsReal.SignerStore := { records := #[], path := none, network := signet }
  let baseKey := (← keyExpression (← masters)[2]!)
  let xpubOnly := baseKey.splitOn "]" |>.getLast!
  let sampleRec (padLen : Nat) : SignerRecord := {
    id := "exact-id", kind := .keys, name := "Exact",
    keys := #[s!"[aabbccdd/{String.ofList (List.replicate padLen '0')}86h/1h/0h]{xpubOnly}"],
    addedAt := 0.0
  }
  let baseEncodedSize := (RecordsReal.SignerStore.encode #[sampleRec 0]).size
  let maxPayload := RecordsReal.SignerStore.maximumFileBytes - (RecordsReal.SealedStoreFile.«prefix».size + 65)
  let exactPad := maxPayload - baseEncodedSize
  let keysMem ← memoryKeys
  let exactDir ← IO.FS.createTempDir
  let exactPath := exactDir / RecordsReal.SignerStore.fileName
  let exactStoreFile : RecordsReal.SignerStore := { records := #[], path := some exactPath, network := signet }
  let exactRes ← (exactStoreFile.mutate keysMem RecordsReal.writeAtomically #[sampleRec exactPad]).run
  check "SignerStore.mutate accepts payload at exact sealed maximumFileBytes boundary"
    (match exactRes with | .ok _ => true | .error _ => false)
  let diskExactBytes ← IO.FS.readBinFile exactPath
  check "sealed file on disk is exact maximumFileBytes" (diskExactBytes.size == RecordsReal.SignerStore.maximumFileBytes)
  let (reloadedExact, _) ← RecordsReal.SignerStore.configure keysMem (some exactPath) signet
  check "exact-limit sealed file reloads cleanly via SignerStore.configure"
    (!reloadedExact.isDamaged && reloadedExact.records.size == 1)
  let overRes ← (exactStore.mutate keysMem (fun _ _ => pure ()) #[sampleRec (exactPad + 1)]).run
  check "SignerStore.mutate refuses payload 1 byte past sealed maximumFileBytes"
    (match overRes with | .error (.signers (.invalidState r)) => hasText r "signer file too large" | _ => false)
  let exactBackupRes ← (RecordsReal.SignerStore.validateBackup #[sampleRec exactPad] signet).run
  check "SignerStore.validateBackup accepts backup at exact sealed maximumFileBytes boundary"
    (match exactBackupRes with | .ok _ => true | .error _ => false)
  let overBackupRes ← (RecordsReal.SignerStore.validateBackup #[sampleRec (exactPad + 1)] signet).run
  check "SignerStore.validateBackup refuses backup 1 byte past sealed maximumFileBytes"
    (match overBackupRes with | .error (.signers (.invalidState r)) => hasText r "invalid cloud signer list" | _ => false)
  -- 2c2. End-to-end pair -> sealed signers.json -> SignerStore.configure reload preserves full firmware record
  --      (including wall-clock checkedAt Float round-trip)
  let some memRec := (← phone.multisig.signers.all).find? (·.isLedger) | throw (IO.userError "no paired Ledger in memory")
  let reloadedPair ← RecordsReal.SignerHost.new phone.multisig.signers.keys
  reloadedPair.configure signet ((← phone.multisig.signers.read).path.bind (·.parent))
  let some pairedOnDisk := (← reloadedPair.all).find? (·.isLedger) | throw (IO.userError "no paired Ledger on disk")
  check "paired Ledger firmware survives sealed signers.json write and SignerStore.configure reload verbatim"
    (pairedOnDisk.firmware == memRec.firmware &&
      pairedOnDisk.firmware.any fun f => f.os == "2.8.2" && f.bitcoinApp == some "2.6.0")
  -- 2c3. requireUntamperedLedger fails closed on a damaged signer store, setAsideDamagedSigners recovers it,
  --      and stopOnIntegrityFault surfaces an explicit persistence-failure warning if quarantine cannot be saved
  let damagedPhone ← phoneWith 0xD3
  let damagedDir ← IO.FS.createTempDir
  IO.FS.writeFile (damagedDir / RecordsReal.SignerStore.fileName) "not-a-valid-sealed-file"
  damagedPhone.multisig.signers.configure signet (some damagedDir)
  let dmgCheck ← message (do Real.requireUntamperedLedger damagedPhone.multisig 0xAABBCCDD; pure "")
  check "requireUntamperedLedger fails closed when signers.json is damaged"
    (hasText dmgCheck "could not be read") dmgCheck
  let persistFailMsg ← message (do
    discard <| (Real.stopOnIntegrityFault damagedPhone.env damagedPhone.multisig (some 0xAABBCCDD)
      (.mismatch "a Ledger signature does not verify") : IO Unit)
    pure "")
  check "stopOnIntegrityFault explicitly warns when quarantine persistence fails"
    (hasText persistFailMsg "could not save the block") persistFailMsg
  damagedPhone.backend.setAsideDamagedSigners
  let postSetAsideStore ← damagedPhone.multisig.signers.read
  check "setAsideDamagedSigners clears damaged state and restores readability"
    (!postSetAsideStore.isDamaged && (← damagedPhone.multisig.signers.notice.get).isNone)
  -- Locked-Keychain (unavailable) state is distinct from damage and asks to unlock Winnow
  let lockedKeys : RecordsReal.StoreKeyVault := {
    key := fun _ => throw (.keyVault (.keychain (-25308))),
    establishKey := fun _ => throw (.keyVault (.keychain (-25308))),
    discardKey := fun _ => pure ()
  }
  let unavailApp ← Real.MultisigApp.new lockedKeys
  unavailApp.signers.configure signet (some exactDir)
  let unavailStore ← unavailApp.signers.read
  check "locked Keychain marks signer store unavailable rather than damaged"
    (unavailStore.unavailable && !unavailStore.isDamaged && (← unavailApp.signers.notice.get).isNone)
  let unavailCheck ← message (do Real.requireUntamperedLedger unavailApp 0xAABBCCDD; pure "")
  check "requireUntamperedLedger treats unavailable (locked Keychain) distinctly from damage"
    (hasText unavailCheck "Unlock Winnow first") unavailCheck
  -- 2c4. Multiple Ledger records sharing masterFingerprint: second quarantined record still blocks
  let dupApp ← Real.MultisigApp.new keysMem
  let dupKey := (← keyExpression realMaster)
  let dupStore : RecordsReal.SignerStore := {
    records := #[
      { id := "dup-1", kind := .ledger, name := "Clean", keys := #[dupKey], masterFingerprint := some 0x11223344, addedAt := 0.0 },
      { id := "dup-2", kind := .ledger, name := "Blocked", keys := #[dupKey], masterFingerprint := some 0x11223344, addedAt := 1.0, tampered := some "bad sig" }
    ],
    path := none, network := signet
  }
  dupApp.signers.state.atomically (set dupStore)
  let dupCheck ← message (do Real.requireUntamperedLedger dupApp 0x11223344; pure "")
  check "requireUntamperedLedger catches a quarantined second record with the same masterFingerprint"
    (hasText dupCheck "stopped using") dupCheck
  let paddedZeros := String.ofList (List.replicate (RecordsReal.SignerStore.maximumFileBytes + 1024) '0')
  let hugeKey := s!"[aabbccdd/{paddedZeros}86h/1h/0h]{xpubOnly}"
  let hugeErr ← message (do discard <| Real.addSignerKeys phone.env phone.multisig "Oversized" hugeKey; pure "")
  check "oversized signer record is refused before writing signers.json"
    (hasText hugeErr "signer file too large") hugeErr
  let reloadedClean ← RecordsReal.SignerHost.new phone.multisig.signers.keys
  reloadedClean.configure signet ((← phone.multisig.signers.read).path.bind (·.parent))
  check "signers.json remains readable after oversized write refusal"
    ((← reloadedClean.all).any (·.isLedger))
  -- 3. Clean-firmware 1-of-2 and nested 1-key-branch accounts both surface `ledgerAlone`
  let thirdKey ← keyExpression (← masters)[2]!
  let fourthKey ← keyExpression (← master 0xE4)
  phone.useLedger realDev
  let (cleanOne, _, _) ← phone.backend.createMultisigAccount "Clean One" 1 ([[← phone.keyExpression], stillClean.keys].map (·, none)) none
  let some cleanOneInfo := (← phone.accounts).find? (·.id == cleanOne) | throw (IO.userError "no Clean One")
  check "clean-firmware 1-of-2 warns via ledgerAlone even with no ledgerCaution"
    (cleanOneInfo.ledgerCaution.isNone && cleanOneInfo.ledgerAlone.any (hasText · "without this phone"))
  let cleanOneView := (LeanNative.Html.toWire (.col (multisigAccountSections { (default : Model) with multisig := ← phone.backend.multisigOverview } cleanOne))).toJson.compress
  check "clean-firmware 1-of-2 renders multisigLedgerAlone on account screen"
    (hasText cleanOneView Ids.multisigLedgerAlone && hasText cleanOneView "without this phone")
  let (nestedUnsafe, _, _) ← phone.backend.createMultisigAccount "Nested Unsafe" 2
    [([← phone.keyExpression, thirdKey], some 2), (stillClean.keys, none), ([fourthKey], none)]
    (some (.fewerSigners 1 144))
  let (nestedSafe, _, _) ← phone.backend.createMultisigAccount "Nested Safe" 1
    [([← phone.keyExpression] ++ stillClean.keys, some 2), ([thirdKey, fourthKey], some 2)] none
  check "nested account where Ledger spends alone on recovery leaf sets ledgerAlone"
    (((← phone.accounts).find? (·.id == nestedUnsafe)).bind (·.ledgerAlone) |>.any (hasText · "144 blocks"))
  check "nested account where Ledger requires phone co-signature clears ledgerAlone"
    (((← phone.accounts).find? (·.id == nestedSafe)).bind (·.ledgerAlone) |>.isNone)
  -- 4. Active hostile device quarantines persistently across reload, blocks ops, and renders stop guidance
  phone.useLedger realDev (relabelsLeaves := true)
  let tamperErr ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  check "hostile signature triggers immediate integrity stop"
    (hasText tamperErr "failed an integrity check" && hasText tamperErr "blocked from further signing") tamperErr
  let some quarantined := (← phone.signers).find? (·.isLedger) | throw (IO.userError "no Ledger")
  check "signer standing is now .tampered" (quarantined.standing.isTampered && quarantined.standing.needsAttention)
  -- Reload SignerStore from disk to confirm quarantine persists across app restarts
  let reloaded ← RecordsReal.SignerHost.new phone.multisig.signers.keys
  reloaded.configure signet ((← phone.multisig.signers.read).path.bind (·.parent))
  let some diskRec := (← reloaded.all).find? (·.isLedger) | throw (IO.userError "no reloaded Ledger")
  check "tamper quarantine persists through sealed signers.json reload"
    (diskRec.tampered == some "a Ledger signature does not verify")
  -- Subsequent verify, sign, and re-pair are all blocked immediately
  phone.useLedger realDev
  let blkVerify ← message (Real.verifyLedgerAddress phone.env phone.multisig acctID 0)
  let blkSign ← message (do discard <| Real.signMultisigSpendWithLedger phone.env phone.multisig acctID created.psbt; pure "")
  realDev.modify (·.atHome)
  let blkPair ← message (phone.backend.pairLedger "Nano X")
  let myKey ← phone.keyExpression
  let blkCreate ← message (do
    discard <| phone.backend.createMultisigAccount "Blocked New" 2 ([[myKey], quarantined.keys].map (·, none)) none
    pure "")
  check "quarantined Ledger is blocked from verify, sign, re-pairing, and creating new accounts"
    (hasText blkVerify "stopped using" && hasText blkSign "stopped using" &&
      hasText blkPair "stopped using" && hasText blkCreate "stopped using")
  let carol ← phone.backend.addSignerKeys "Carol" fourthKey
  let ov ← phone.backend.multisigOverview
  let pickerHtml := (LeanNative.Html.toWire (signerPickerSheet { (default : Model) with multisig := ov } [])).toJson.compress
  check "quarantined Ledger row is disabled in signerPickerSheet"
    (hasText pickerHtml s!"\"enabled\":false,\"id\":\"signerPick-{quarantined.id}\"") pickerHtml
  check "ordinary signer row stays enabled in signerPickerSheet (positive control)"
    (hasText pickerHtml s!"\"enabled\":true,\"id\":\"signerPick-{carol}\"") pickerHtml
  -- UI renders Stop using this Ledger button and dedicated tamper screen
  let acctHtml := (LeanNative.Html.toWire (.col (multisigAccountSections { (default : Model) with multisig := ov } acctID))).toJson.compress
  let detailHtml := (LeanNative.Html.toWire (.col (signerDetailSections { (default : Model) with multisig := ov } quarantined.id))).toJson.compress
  let guideHtml := (LeanNative.Html.toWire (.col ledgerTamperedSections)).toJson.compress
  check "UI surfaces Stop using this Ledger button and guidance instead of Move guide"
    (hasText acctHtml Ids.ledgerTamperedButton && !hasText acctHtml Ids.ledgerMoveButton
      && hasText detailHtml Ids.ledgerTamperedButton && hasText guideHtml "24 recovery words")
  let (m, _) := stepSigner .openLedgerTampered { (default : Model) with routes := [.signers] }
  check "tamper guidance screen pushes and pops cleanly"
    (m.routes == [.signers, .ledgerTampered] && (stepSigner .pop m).1.routes == [.signers])

def main : IO UInt32 := runMain "multisig-app-test" do
  let root ← IO.FS.createTempDir
  tempRoot.set root
  IO.println s!"multisig-app-test in {root}"
  IO.println "MultisigStoreTests"
  for (name, t) in storeTests do runTest name t
  IO.println "MultisigAccountFlowTests"
  for (name, t) in flowTests do runTest name t
  IO.println "LedgerPairingTests, LedgerBluetoothTests"
  for (name, t) in ledgerTests do runTest name t
  runTest "testFirmwareIsReadBeforeTheKey" testFirmwareIsReadBeforeTheKey
  runTest "testLedgerIntegrityAndTamperQuarantine" testLedgerIntegrityAndTamperQuarantine
  IO.println "SignerRosterTests"
  for (name, t) in signerTests do runTest name t
  IO.println "NestedMultisigFlowTests"
  for (name, t) in nestedTests do runTest name t
  IO.println "MultisigAccountFlowTests (one wallet)"
  for (name, t) in oneWalletTests do runTest name t
  IO.println "HistoryDisplayTests, SendReviewBindingTests, draft rows"
  for (name, t) in pureTests do runTest name t
  IO.println "SignersView, SignerDetailView, SignerKeysAddView"
  for (name, t) in screenTests do runTest name t
  IO.println "MultisigAccountView, MultisigAddView, MultisigPSBTView, MultisigBuildView"
  for (name, t) in accountTests do runTest name t
  IO.println "Balance cards, the Ledger nearby card and its setup (#97)"
  for (name, t) in protectTests do runTest name t
  try IO.FS.removeDirAll root catch _ => pure ()
