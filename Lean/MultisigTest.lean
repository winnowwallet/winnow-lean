import Winnow
import Lean.Data.Json
import TestKit.Check
import TestKit.Fixtures

/-! `multisig-test`: upstream 1cf93fb's multisig tests, ported.

* `Tests/WalletCoreTests/MultisigAccountTests.swift` (all 16 tests but the bundle one, which is in
  `bundleAccounts` here too),
* `Tests/WalletCoreTests/TimelockedMultisigTests.swift` (all 10),
* the script-path half of `SighashBIP341Tests.swift` over `bip341-scriptpath-test-vectors.json` (shape,
  sighash, signatures, BIP387 witness), since `Multisig.parse` and `Signer.multisigWitness` changed,
* `core-timelocked-multisig.json` (Bitcoin Core 31.1's checksums and addresses),
* upstream d2ca878's `NestedMultisigTests.swift` (#256): all ten tests without a Ledger here, the three
  with simulated Ledgers in `ledger-test`,
* upstream d2ca878's `HistoryLedgerTests.swift` (#259, all four) and `ImportBundleTests.signers`, with
  the account record's spend records (an old record encoding byte for byte, the v0 draft) and the new
  bundle bounds,
* upstream d2ca878's `WalletCursorTests.swift` (all six).

Fixtures as `Tests/Support/TestKeys.swift`: masters from BIP39 over 16 repeated bytes (0xA1, 0xB2, 0xC3;
0x0D a stranger; 0xD4–0xD6 recovery keys), signet keys at m/86'/1'/0', `testChainTip` 840 000, BIP340
auxiliary randomness zero. Run from `Lean/` (reads `Vectors/`). Exits 1 on any failure. -/

open Winnow Keys
open Tx (BitcoinNetwork)
open MultisigAccount (OutputCoordinate SpendPath RecoveryPlan)
open TestKit

/-- A failure of the account's own rules (`refused … (matching := accountError)`). -/
def accountError : MultisigFailure → Bool | .account _ => true | _ => false

def refusedWith {α} (name : String) (r : MAM α) (expected : MultisigAccountError) : TM Unit :=
  match r with
  | .ok _ => check name false "accepted"
  | .error (.account e) => check name (e == expected) s!"got {e.description}"
  | .error e => check name false s!"got {e.name}"

/-! ## Fixtures -/

def testChainTip : UInt32 := 840_000
def owned : Array OutputCoordinate := #[{ choice := 1, index := 0 }]

/-- `masters` in the order the account lists their keys. -/
def inSignerOrder (ms : Array HDKey) (a : MultisigAccount) : TM (Array HDKey) := do
  let listed := a.signers.filterMap fun s => (MultisigAccount.extendedKey? s).map (·.1.publicKey)
  let keyed ← ms.mapM fun m => do
    let pub := (← accountKey m).publicKey
    return (m, (listed.findIdx? (· == pub)).getD 1_000_000)
  return (keyed.toList.mergeSort (fun a b => a.2 ≤ b.2)).toArray.map (·.1)

def accountWith (threshold : Int := 2) (count : Nat := 3) : TM (MultisigAccount × Array HDKey) := do
  let ms := (← masters).extract 0 count
  let d ← need "descriptor" (MultisigAccount.makeDescriptor threshold (← ms.mapM keyExpression) none .signet)
  let a ← need "account" (MultisigAccount.make d .signet)
  return (a, ← inSignerOrder ms a)

def funding (a : MultisigAccount) (amount : Int64) (chain : AddressChain := .receive) (index : UInt32 := 0)
    (height : UInt32 := 100) (txidByte : UInt8 := 0x5A) : TM WalletUTXO := do
  return { txid := ByteArray.mk (Array.replicate 32 txidByte), vout := 0, amount,
           scriptPubKey := ← need "spk" (a.scriptPubKey index chain.rawValue), chain, index, height }

def spend (a : MultisigAccount) (u : WalletUTXO) (amount : Int64 := 50_000) (tip : UInt32 := testChainTip)
    (path : SpendPath := .signers) : MAM PSBT :=
  a.createSpend #[u] #[{ amount, scriptPubKey := destination }] 0 2 tip path (0.5, 0.5)

def sign (a : MultisigAccount) (p : PSBT) (key : HDKey) (known : Array WalletUTXO) (tip : UInt32 := testChainTip) :
    MAM PSBT := a.sign p key known owned tip aux0

def finalize (a : MultisigAccount) (p : PSBT) (known : Array WalletUTXO) (tip : UInt32 := testChainTip) :
    MAM Transaction := return (← a.finalizeSpend p known owned tip).2

def sameP (a b : PSBT) : Bool := a.serialized == b.serialized

def suffixBytes (b : ByteArray) (n : Nat) : ByteArray := b.extract (b.size - n) b.size

/-- BIP342 multi_a validation replayed for input 0 of a finalized spend: the control block commits the
leaf to the spent output key, then each witness item is verified against its key. The valid count. -/
def verifiedSignatures (tx : Transaction) (spent : SighashBIP341.SpentOutput) : TM Nat := do
  let some input := tx.inputs[0]? | throw "no input"
  let w := input.witness
  unless w.size ≥ 2 do throw "short witness"
  let leafScript := w[w.size - 2]!
  let some cb := Tx.Taproot.ControlBlock.parse? w[w.size - 1]! | throw "control block"
  let root := cb.path.foldl Taproot.branchHash (Taproot.leafHash cb.leafVersion leafScript)
  let (outputKey, parity) ← needE "tweak" (·.name) (Taproot.tweakedOutputKey cb.internalKey (some root))
  check "replay: output key" (outputKey == suffixBytes spent.scriptPubKey 32)
  check "replay: parity" (cb.outputKeyParity == parity)
  let some (_, keys) := Multisig.parse ⟨leafScript⟩ | throw "leaf does not parse"
  let sighash ← needE "sighash" (·.name)
    (SighashBIP341.sighash tx 0 #[spent] .default (some (SighashBIP341.ScriptPath.ofLeaf ⟨leafScript⟩)))
  let mut valid := 0
  for h : position in [0:keys.size] do
    let item := w[keys.size - 1 - position]!
    if !item.isEmpty then
      if (schnorrVerify keys[position] sighash (item.extract 0 64)).toOption.getD false then valid := valid + 1
  return valid

def witnessSize (w : Array ByteArray) : Nat :=
  let compact := fun (v : Nat) => if v < 0xFD then 1 else 3
  compact w.size + w.foldl (fun t x => t + compact x.size + x.size) 0

def hexOf (s : String) : TM ByteArray := match Wire.dataOfHex? s with | some b => pure b | none => throw s!"hex {s}"

/-! ## MultisigAccountTests -/

def twoOfThree : TM Unit := do
  let (account, ms) ← accountWith
  check "2of3: threshold" (account.threshold == 2)
  check "2of3: signers" (account.signers.size == 3)
  let address ← need "address" (account.address 0)
  check "2of3: tb1p address" (address.startsWith "tb1p")
  check "2of3: watch scripts" ((← need "watch" (account.watchScripts 2)).size == 4)
  let reparsed ← need "reparse" (MultisigAccount.parse account.descriptor.serialized .signet)
  check "2of3: reparsed address" ((← need "address" (reparsed.address 0)) == address)
  let utxo ← funding account 100_000
  let created ← need "create" (spend account utxo)
  let input := created.inputs[0]!
  let (internal0, _) ← need "taproot" (MultisigAccount.lift (·.name) (account.descriptor.resolvedTaproot 0 0))
  let (internal1, _) ← need "taproot" (MultisigAccount.lift (·.name) (account.descriptor.resolvedTaproot 0 1))
  check "2of3: input internal key" (input.tapInternalKey == some internal0)
  check "2of3: one leaf" (input.tapLeafScripts.size == 1)
  check "2of3: no signatures" input.tapScriptSignatures.isEmpty
  check "2of3: three origins" (input.tapBIP32Derivation.size == 3)
  check "2of3: one leaf hash each" (input.tapBIP32Derivation.all (·.2.leafHashes.size == 1))
  let changeScript ← need "spk" (account.scriptPubKey 0 1)
  let some change := created.outputs.find? (·.script == some changeScript) | throw "no change output"
  check "2of3: change tap tree" ((change.tapTree.map (·.size)) == some 1)
  check "2of3: change internal key" (change.tapInternalKey == some internal1)
  check "2of3: change origins" (change.tapBIP32Derivation.size == 3)
  let base64 := created.base64
  check "2of3: base64 round trip" (match PSBT.ofBase64 base64 with | .ok p => sameP p created | .error _ => false)
  let wrongCoin := { utxo with amount := utxo.amount + 1 }
  refused "2of3: review refuses a wrong coin" (sign account created ms[0]! #[wrongCoin]) (matching := accountError)
  let partialC ← need "sign C" (sign account created ms[2]! #[utxo])
  let partialA ← need "sign A" (sign account created ms[0]! #[utxo])
  check "2of3: one signature" (partialA.inputs[0]!.tapScriptSignatures.size == 1)
  check "2of3: approvals A" ((← need "approvals" (account.approvals partialA #[utxo])) == #[0])
  let combined ← need "combine" (MultisigAccount.lift (·.name) (partialC.combined #[partialA]))
  check "2of3: approvals A+C" ((← need "approvals" (account.approvals combined #[utxo])) == #[0, 2])
  -- A hostile combiner appends an unrelated leaf.
  let some realLeaf := combined.inputs[0]!.tapLeafScripts[0]? | throw "no leaf"
  let bogus : PSBT.TapLeafScript :=
    { controlBlock := { leafVersion := realLeaf.leafVersion, outputKeyParity := false,
                        internalKey := ByteArray.mk (Array.replicate 32 0), path := #[] },
      script := realLeaf.script, leafVersion := realLeaf.leafVersion }
  let hostile := combined.modifyInput 0 (·.setTapLeafScripts #[bogus, realLeaf])
  refused "2of3: hostile leaf refused" (finalize account hostile #[utxo]) (matching := accountError)
  let generic ← need "generic finalize" (MultisigAccount.lift (·.name) hostile.finalize)
  let genericTx ← need "extract" (MultisigAccount.lift (·.name) generic.extractedTransaction)
  check "2of3: generic finalizer picks the committing leaf" ((← verifiedSignatures genericTx utxo.spentOutput) == 2)
  let signed ← need "finalize" (finalize account combined #[utxo])
  check "2of3: two valid signatures" ((← verifiedSignatures signed utxo.spentOutput) == 2)
  let witness := signed.inputs[0]!.witness
  check "2of3: witness items" (witness.size == 5)
  let estimate ← need "witness bytes" (account.witnessBytesPerInput)
  check "2of3: estimate covers witness" (estimate ≥ (1 + witness.foldl (fun t x => t + 1 + x.size) 0 : Nat))

def everyPairCanSpend : TM Unit := do
  let (account, ms) ← accountWith
  let utxo ← funding account 100_000
  for (i, j) in [(0, 1), (0, 2), (1, 2)] do
    let psbt ← need "sign" (do sign account (← spend account utxo) ms[i]! #[utxo])
    refused s!"pairs: {i} alone cannot finalize" (finalize account psbt #[utxo])
    let both ← need "sign" (sign account psbt ms[j]! #[utxo])
    let tx ← need "finalize" (finalize account both #[utxo])
    check s!"pairs: {i}+{j}" ((← verifiedSignatures tx utxo.spentOutput) == 2)

def threeOfThree : TM Unit := do
  let (account, ms) ← accountWith 3
  let utxo ← funding account 100_000
  let mut psbt ← need "create" (spend account utxo)
  for m in ms.extract 0 2 do psbt ← need "sign" (sign account psbt m #[utxo])
  refused "3of3: two refused" (finalize account psbt #[utxo])
  psbt ← need "sign" (sign account psbt ms[2]! #[utxo])
  let tx ← need "finalize" (finalize account psbt #[utxo])
  check "3of3: three valid" ((← verifiedSignatures tx utxo.spentOutput) == 3)

def accountKeySigning : TM Unit := do
  let (account, ms) ← accountWith
  let accountKey ← accountKey ms[1]!
  check "account key: hasSigner" (account.hasSigner accountKey)
  check "account key: includes" (account.includes accountKey.neutered)
  let stranger ← master 0x0D
  check "account key: stranger" (!account.hasSigner stranger)
  let utxo ← funding account 100_000 .change 7
  let psbt ← need "sign" (do sign account (← spend account utxo) accountKey #[utxo])
  check "account key: approvals" ((← need "approvals" (account.approvals psbt #[utxo])) == #[1])
  refusedWith "account key: stranger noSignerKey" (sign account psbt stranger #[utxo]) (.noSignerKey 0)

def forgedApprovalNotCounted : TM Unit := do
  let (account, ms) ← accountWith
  let utxo ← funding account 100_000
  let psbt ← need "sign" (do sign account (← spend account utxo) ms[0]! #[utxo])
  let leafHash := psbt.inputs[0]!.tapLeafScripts[0]!.leafHash
  let two ← need "pub" (MultisigAccount.lift (·.name) (Descriptor.publicKey account.signers[2]! 0 0))
  let forged := psbt.modifyInput 0 fun i =>
    i.setTapScriptSignatures (i.tapScriptSignatures.push
      ({ publicKey := two.extract 1 33, leafHash }, ByteArray.mk (Array.replicate 64 0x42)))
  check "forged: approvals" ((← need "approvals" (account.approvals forged #[utxo])) == #[0])
  refused "forged: finalize refused" (finalize account forged #[utxo])

def permutations : List (List Nat) := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

def signerOrderDoesNotMatter : TM Unit := do
  let expressions ← (← masters).mapM keyExpression
  let built ← permutations.mapM fun order =>
    need "descriptor" (MultisigAccount.makeDescriptor 2 (order.toArray.map (expressions[·]!)) none .signet)
  let texts := built.map (·.serialized)
  check "order: one descriptor" (texts.all (· == texts.head!))
  let account ← need "account" (MultisigAccount.make built.head! .signet)
  let reversed := expressions.reverse
  let leaf := s!"sortedmulti_a(2,{",".intercalate reversed.toList})"
  let draft ← needE "draft" (·.name) (Descriptor.parse s!"tr({hex Taproot.unspendableInternalKey},{leaf})")
  let olderKey ← need "nums" (MultisigAccount.unspendableKeyExpression (draft.allKeys.extract 1 draft.allKeys.size) .signet)
  let older ← need "older" (MultisigAccount.parse s!"tr({olderKey},{leaf})" .signet)
  check "order: older descriptor differs" (older.descriptor.serialized != account.descriptor.serialized)
  check "order: older addresses differ" ((← need "a" (older.address 0)) != (← need "a" (account.address 0)))
  let reparsed ← need "reparse" (MultisigAccount.parse older.descriptor.serialized .signet)
  check "order: older keeps its addresses" ((← need "a" (reparsed.address 0)) == (← need "a" (older.address 0)))

def changeByScriptOnly : TM Unit := do
  let (account, _) ← accountWith
  let utxo ← funding account 100_000
  let psbt ← need "create" (spend account utxo)
  let review ← need "review" (account.reviewSpend psbt #[utxo] owned testChainTip)
  check "change: one owned" ((review.outputs.filter (·.isAccountOwned)).size == 1)
  check "change: fee" (review.fee == review.inputTotal - review.outputTotal)
  let unowned ← need "review" (account.reviewSpend psbt #[utxo] #[] testChainTip)
  check "change: none owned without coordinates" (unowned.outputs.all (!·.isAccountOwned))
  let changeScript ← need "spk" (account.scriptPubKey 0 1)
  let some changeIndex := psbt.outputs.findIdx? (·.script == some changeScript) | throw "no change"
  let paymentIndex := 1 - changeIndex
  let derivation := psbt.outputs[changeIndex]!.tapBIP32Derivation
  let relabelled := { psbt with outputs := psbt.outputs.modify paymentIndex (·.setTapBIP32Derivation derivation) }
  let review2 ← need "review" (account.reviewSpend relabelled #[utxo] owned testChainTip)
  check "change: a copied label is not ownership" (!review2.outputs[paymentIndex]!.isAccountOwned)

def reviewRefusals : TM Unit := do
  let (account, _) ← accountWith
  let utxo ← funding account 100_000
  let psbt ← need "create" (spend account utxo)
  refused "review: unknown coin" (account.reviewSpend psbt #[] owned testChainTip) (matching := accountError)
  let none2 := psbt.modifyInput 0 (·.setSighashType (some 2))
  refused "review: SIGHASH_NONE" (account.reviewSpend none2 #[utxo] owned testChainTip) (matching := accountError)
  let young := { utxo with isCoinbase := true, height := testChainTip - 10 }
  refused "review: immature coinbase" (account.reviewSpend psbt #[young] owned testChainTip) (matching := accountError)
  let mature := { young with height := testChainTip - Wallet.coinbaseMaturity }
  check "review: mature coinbase" (account.reviewSpend psbt #[mature] owned testChainTip).toBool
  -- #92's finding 12: a coinbase coin short of its hundred blocks is not offered to a spend, so the largest
  -- coin being one does not stop the others from paying
  let beside := { utxo with vout := utxo.vout + 7 }
  check "create: an immature coinbase coin is not among the coins to spend"
    (match account.spendableCoins #[{ young with amount := 900_000 }, beside] .signers testChainTip with
     | .ok (coins, _) => coins.map (·.vout) == #[beside.vout] | .error _ => false)
  check "create: a mature one is"
    (match account.spendableCoins #[mature, beside] .signers testChainTip with
     | .ok (coins, _) => coins.size == 2 | .error _ => false)
  -- #92's finding 11: BIP370's per-input locktimes decide the transaction's locktime, and are refused unread
  let timed := psbt.modifyInput 0 (·.set (PSBT.KeyValue.make 0x12 .empty (ByteArray.mk #[0xF4, 0x01, 0, 0])))
  check "psbt: a required height locktime on an input is refused, not signed past"
    (match timed.unsignedTransaction with | .error (.malformed _) => true | _ => false)
  check "psbt: without one, the transaction is read" psbt.unsignedTransaction.toBool
  -- found by `winnowwallet/winnow-stitch` (STITCH++): an account with no recovery leaf never asked for the transaction, so its
  -- review took a PSBT that signing then refused
  refused "review: a PSBT with no transaction to sign" (account.reviewSpend timed #[utxo] owned testChainTip)
  refused "review: creator refuses a big fee"
    (account.createSpend #[utxo] #[{ amount := 50_000, scriptPubKey := destination }] 0 100 testChainTip)

def realInternalKeyRefused : TM Unit := do
  let ms ← masters
  let signers ← ms.mapM keyExpression
  let internalKey := hex (← needE "key" (·.name) (ms[0]!.derived "m/86'/1'/0'/0/0")).publicKey
  refused "internal: a real key" (MultisigAccount.parse s!"tr({internalKey},sortedmulti_a(2,{",".intercalate signers.toList}))" .signet)
    (matching := accountError)
  refused "internal: a signer" (MultisigAccount.parse s!"tr({signers[0]!},sortedmulti_a(2,{signers[1]!},{signers[2]!}))" .signet)
    (matching := accountError)

def unspendableXpubInternalKey : TM Unit := do
  let (account, _) ← accountWith
  let .trTree internalKey _ := account.descriptor.expression | throw "expected a tree"
  let .extended xpub keyNetwork := internalKey.base | throw "expected an extended internal key"
  check "nums xpub: no origin" internalKey.origin.isNone
  check "nums xpub: suffix" (internalKey.derivation.elements == MultisigAccount.signerSuffix)
  check "nums xpub: testnet" (keyNetwork == .testnet)
  check "nums xpub: H" (xpub.publicKey == ByteArray.mk #[0x02] ++ Taproot.unspendableInternalKey)
  check "nums xpub: depth 0" (xpub.depth == 0 && xpub.parentFingerprint == 0 && xpub.childIndex == 0)
  let concatenated := account.signers.foldl (fun acc s => match s.base with
    | .extended k _ => acc ++ k.publicKey | _ => acc) ByteArray.empty
  check "nums xpub: chain code" (xpub.chainCode == sha256 concatenated)
  let (first, _) ← need "t" (MultisigAccount.lift (·.name) (account.descriptor.resolvedTaproot 0 0))
  let (second, _) ← need "t" (MultisigAccount.lift (·.name) (account.descriptor.resolvedTaproot 1 0))
  check "nums xpub: a child of H" (first != Taproot.unspendableInternalKey)
  check "nums xpub: children differ" (first != second)
  let reparsed ← need "reparse" (MultisigAccount.parse account.descriptor.serialized .signet)
  check "nums xpub: round trip" ((← need "a" (reparsed.address 3 1)) == (← need "a" (account.address 3 1)))

def unspendableXpubLookAlikesRefused : TM Unit := do
  let ms ← masters
  let signers ← ms.mapM keyExpression
  let leaf := s!"sortedmulti_a(2,{",".intercalate signers.toList})"
  let chainCode := ByteArray.mk (Array.replicate 32 0x42)
  let nums : HDKey := { depth := 0, parentFingerprint := 0, childIndex := 0, chainCode, privateKey := none,
                        publicKey := ByteArray.mk #[0x02] ++ Taproot.unspendableInternalKey }
  let held ← accountKey ms[0]!
  let realKey : HDKey := { nums with publicKey := held.publicKey }
  check "look-alikes: any chain code on H" (MultisigAccount.parse s!"tr({nums.serialized .testnet}/<0;1>/*,{leaf})" .signet).toBool
  let refusedKeys := [s!"{realKey.serialized .testnet}/<0;1>/*", s!"[00000000]{nums.serialized .testnet}/<0;1>/*",
    s!"{nums.serialized .testnet}/0/*", nums.serialized .testnet, s!"{nums.serialized .mainnet}/<0;1>/*"]
  for (k, n) in refusedKeys.zipIdx do
    refused s!"look-alikes: refused {n}" (MultisigAccount.parse s!"tr({k},{leaf})" .signet) (matching := accountError)

def repeatedSignerRefused : TM Unit := do
  let ms ← masters
  let first ← keyExpression ms[0]!
  let second ← keyExpression ms[1]!
  refused "repeat: same key twice" (MultisigAccount.makeDescriptor 2 #[first, first, second] none .signet) (matching := accountError)
  let relabelled := "[00000001" ++ String.ofList (first.toList.dropWhile (· != '/'))
  refused "repeat: relabelled" (MultisigAccount.makeDescriptor 2 #[first, relabelled, second] none .signet) (matching := accountError)
  check "repeat: distinct accepted" (MultisigAccount.makeDescriptor 2 (← ms.mapM keyExpression) none .signet).toBool

def suffixPinned : TM Unit := do
  let ms ← masters
  let bare ← ms.mapM bareKeyExpression
  for suffix in ["/0/*", "/<0;1>/0", "/*", "", "/<1;0>/*", "/<0;1>/*'"] do
    refused s!"suffix: {suffix}"
      (MultisigAccount.makeDescriptor 2 #[bare[0]! ++ "/<0;1>/*", bare[1]! ++ "/<0;1>/*", bare[2]! ++ suffix] none .signet)

def signerKeyShape : TM Unit := do
  let ms ← masters
  let m := ms[0]!
  let other ← keyExpression ms[1]!
  let account ← accountKey m
  let fp := Descriptor.hex8 m.fingerprint
  let bad := [s!"[{fp}/86'/1'/0']{account.serialized .testnet}/<0;1>/*", s!"{account.neutered.serialized .testnet}/<0;1>/*",
    s!"[{fp}/86'/1']{account.neutered.serialized .testnet}/<0;1>/*"]
  for (b, n) in bad.zipIdx do
    refused s!"key shape: refused {n}" (MultisigAccount.makeDescriptor 1 #[b, other] none .signet)
  refused "key shape: other network" (MultisigAccount.makeDescriptor 1 #[← keyExpression m, other] none .mainnet) (matching := accountError)

def shapeRefusals : TM Unit := do
  let signers ← (← masters).mapM keyExpression
  let nums := hex Taproot.unspendableInternalKey
  refused "shape: threshold 0" (MultisigAccount.makeDescriptor 0 signers none .signet)
  refused "shape: threshold 4" (MultisigAccount.makeDescriptor 4 signers none .signet)
  refused "shape: one signer" (MultisigAccount.makeDescriptor 1 #[signers[0]!] none .signet) (matching := accountError)
  refused "shape: a pk leaf beside"
    (MultisigAccount.parse s!"tr({nums},\{sortedmulti_a(1,{signers[0]!},{signers[1]!}),pk({signers[2]!})})" .signet) (matching := accountError)
  let unsorted ← need "unsorted" (MultisigAccount.parse s!"tr({nums},multi_a(2,{",".intercalate signers.toList}))" .signet)
  check "shape: multi_a accepted, unsorted" (!unsorted.isSorted)

def recordCoding : TM Unit := do
  let (account, _) ← accountWith
  let coin ← funding account 5_000
  let record : MultisigAccountRecord :=
    { id := account.id, name := "Household", descriptor := account.descriptor.serialized,
      createdAtHeight := 100, nextReceiveIndex := 3, allUtxos := #[coin] }
  let text := SwiftJSON.write record.toJV
  let keys : List String := match SwiftJSON.parse? text with
    | some (.obj kvs) => (kvs.map fun (kv : String × SwiftJSON.JV) => kv.1).toList
    | _ => []
  let expected := ["id", "name", "descriptor", "createdAtHeight", "nextReceiveIndex", "nextChangeIndex", "utxos"]
  check "record: JSON keys" (keys.length == expected.length && expected.all keys.contains) s!"{keys}"
  check "record: round trip" (match SwiftJSON.decodeText text MultisigAccountRecord.ofJV with | .ok r => r == record | .error _ => false)
  check "record: balance" (record.balance == 5_000)
  let registration : LedgerRegistration :=
    { policyName := "Household", policyID := ByteArray.mk (Array.replicate 32 1),
      hmac := ByteArray.mk (Array.replicate 32 2), masterFingerprint := 0xF5ACC2FD,
      keyPath := #[0x8000_0057, 0x8000_0001, 0x8000_0000] }
  let withLedger := { record with ledger := some registration }
  check "record: ledger round trip"
    (match SwiftJSON.decodeText (SwiftJSON.write withLedger.toJV) MultisigAccountRecord.ofJV with
     | .ok r => r == withLedger | .error _ => false)

def bundleAccounts : TM Unit := do
  let (account, ms) ← accountWith
  let coin ← funding account 5_000
  let record : MultisigAccountRecord :=
    { id := account.id, name := "Household", descriptor := account.descriptor.serialized,
      createdAtHeight := 90, nextReceiveIndex := 1, allUtxos := #[coin] }
  let bundle : ImportBundle := { network := "signet", lastKnownHeight := 200 }
  check "bundle: no vaults key without accounts" (!(bundle.serialized.splitOn "vaults").length > 1)
  let withAccount := { bundle with vaults := some #[record] }
  check "bundle: account restores"
    (match ImportBundle.decode withAccount.serialized with | .ok b => b.vaults == some #[record] | .error _ => false)
  let keys ← ms.mapM bareKeyExpression
  let muSig2 := { record with descriptor := s!"tr(musig({keys[0]!},{keys[1]!})/<0;1>/*)" }
  for (vs, n) in [(#[muSig2], 1), (#[record, muSig2], 2)] do
    check s!"bundle: MuSig2 refused {n}"
      (match ImportBundle.decode { bundle with vaults := some vs }.serialized with
       | .error e => e.name == "unsupportedWalletData" | .ok _ => false)
  check "bundle: mainnet refused"
    (match ImportBundle.decode { withAccount with network := "mainnet" }.serialized with
     | .error e => e.name == "unsupportedWalletData" | .ok _ => false)
  check "bundle: too many accounts"
    (match ImportBundle.decode { bundle with vaults := some (Array.replicate (ImportBundle.maximumVaults + 1) record) }.serialized with
     | .error (.wallet _) => true | _ => false)

/-! ## TimelockedMultisigTests -/

def coreVectors : TM Unit := do
  let text ← IO.FS.readFile "Vectors/core-timelocked-multisig.json"
  let json ← needE "json" id (Lean.Json.parse text)
  let cases ← needE "cases" id (json.getObjValAs? (Array Lean.Json) "cases")
  check "core: four cases" (cases.size == 4)
  for c in cases do
    let name ← needE "name" id (c.getObjValAs? String "name")
    let descriptor ← needE "descriptor" id (c.getObjValAs? String "descriptor")
    let checksum ← needE "checksum" id (c.getObjValAs? String "checksum")
    let d ← needE s!"{name} parse" (·.name) (Descriptor.parse descriptor)
    check s!"core {name}: checksum" (d.serialized == descriptor ++ "#" ++ checksum) d.serialized
    let addresses ← needE "addresses" id (c.getObjVal? "addresses")
    for choice in [0, 1] do
      let expected ← needE "choice" id (addresses.getObjValAs? (Array String) (toString choice))
      for (address, index) in expected.toList.zipIdx do
        let derived ← needE "derive" (·.name) (d.derived index.toUInt32 .regtest)
        check s!"core {name}: {choice}/{index}" (derived[choice]!.address == address)

def leafPolicies : TM Unit := do
  let keys := (List.range 3).toArray.map fun i => ByteArray.mk (Array.replicate 32 (i + 1).toUInt8)
  for blocks in ([1, 16, 17, 144, 4320, 65535, 0x7FFF_FFFF] : List UInt32) do
    let multi ← needE "multi" (·.name) (Multisig.timelockedMultiScript 2 keys blocks)
    check s!"policy: multi {blocks}" (Multisig.parsePolicy multi == some { threshold := 2, keys, relativeLock := some blocks })
    check s!"policy: multi {blocks} is not plain" (Multisig.parse multi).isNone
    let single ← needE "single" (·.name) (Multisig.timelockedKeyScript keys[0]! blocks)
    check s!"policy: pk {blocks}" (Multisig.parsePolicy single == some { threshold := 1, keys := #[keys[0]!], relativeLock := some blocks })
  check "policy: older(0) refused" (match Multisig.timelockedKeyScript keys[0]! 0 with | .error .invalidTimelock => true | _ => false)
  let five ← needE "five" (·.name) (Multisig.timelockedKeyScript keys[0]! 5)
  let nonMinimal := five.bytes.extract 0 34 ++ ByteArray.mk #[0x01, 0x05] ++ five.bytes.extract 35 five.bytes.size
  check "policy: non-minimal lock" (Multisig.parsePolicy ⟨nonMinimal⟩).isNone
  check "policy: trailing opcode" (Multisig.parsePolicy ⟨five.bytes.push Script.Op.checkSig⟩).isNone
  check "bip68: equal" (RelativeLock.isSatisfied 10 10 2)
  check "bip68: more" (RelativeLock.isSatisfied 10 11 2)
  check "bip68: fewer" (!RelativeLock.isSatisfied 10 9 2)
  check "bip68: version 1" (!RelativeLock.isSatisfied 10 10 1)
  check "bip68: disabled" (!RelativeLock.isSatisfied 10 0xFFFF_FFFD 2)
  check "bip68: time flag" (!RelativeLock.isSatisfied 10 (10 ||| 0x40_0000) 2)

def tfunding (a : MultisigAccount) (amount : Int64) (index : UInt32 := 0) (height : UInt32) : TM WalletUTXO :=
  funding a amount .receive index height (0x5B + index.toUInt8)

def tspend (a : MultisigAccount) (u : WalletUTXO) (tip : UInt32) (path : SpendPath) : MAM PSBT :=
  spend a u 40_000 tip path

def recoveryKeyOrderDoesNotMatter : TM Unit := do
  let signers ← (← masters).mapM keyExpression
  let others ← (#[0xD4, 0xD5, 0xD6] : Array UInt8).mapM fun b => do keyExpression (← master b)
  let separate ← [others, others.reverse, #[others[1]!, others[2]!, others[0]!]].mapM fun ks => do
    return (← need "d" (MultisigAccount.makeDescriptor 2 (signers.extract 0 2) (some (.separateKeys 2 ks 144)) .signet)).serialized
  check "recovery order: separate keys" (separate.all (· == separate.head!))
  let reused ← [signers, signers.reverse].mapM fun ss => do
    return (← need "d" (MultisigAccount.makeDescriptor 2 ss (some (.fewerSigners 1 10)) .signet)).serialized
  check "recovery order: reused signers" (reused.all (· == reused.head!))

def fewerSigners : TM Unit := do
  let unordered ← masters
  let d ← need "d" (MultisigAccount.makeDescriptor 2 (← unordered.mapM keyExpression) (some (.fewerSigners 1 10)) .signet)
  let account ← need "account" (MultisigAccount.make d .signet)
  let ms ← inSignerOrder unordered account
  let some recovery := account.recovery | throw "no recovery"
  check "fewer: recovery shape" (recovery.threshold == 1 && recovery.blocks == 10 && recovery.keys.size == 3)
  let reparsed ← need "reparse" (MultisigAccount.parse d.serialized .signet)
  check "fewer: round trip" ((← need "a" (reparsed.address 2)) == (← need "a" (account.address 2)))
  let coin ← tfunding account 100_000 0 100
  let now ← need "create" (tspend account coin 101 .signers)
  check "fewer: two leaves" (now.inputs[0]!.tapLeafScripts.size == 2)
  let some changeTree := now.outputs.findSome? (·.tapTree) | throw "no change tree"
  let changeLeaves := (← need "leaves" (account.leaves 1 0)).map (·.script)
  check "fewer: change tree right leaf first" (changeTree.map (·.2.2) == changeLeaves.reverse)
  check "fewer: change tree depth/version" (changeTree.all fun (d, v, _) => d == 1 && v == 0xC0)
  let now ← need "sign 0" (sign account now ms[0]! #[coin] 101)
  check "fewer: one signer cannot finalize" (!now.finalize.toBool)
  let now ← need "sign 2" (sign account now ms[2]! #[coin] 101)
  check "fewer: approvals" ((← need "ap" (account.approvals now #[coin])) == #[0, 2])
  check "fewer: no recovery approvals" ((← need "ap" (account.approvals now #[coin] .recovery)).isEmpty)
  let fast ← need "finalize" (finalize account now #[coin] 101)
  check "fewer: default sequence" (fast.inputs[0]!.sequence == TransactionBuilder.defaultSequence)
  check "fewer: five witness items" (fast.inputs[0]!.witness.size == 5)
  check "fewer: estimate covers signers' witness"
    ((witnessSize fast.inputs[0]!.witness : Int) ≤ (← need "w" (account.witnessBytesPerInput .signers)))
  check "fewer: unlock height 110" (account.recoveryUnlockHeight coin == some 110)
  check "fewer: unlock boundary" (!account.isUnlockedForRecovery coin 108 && account.isUnlockedForRecovery coin 109)
  refused "fewer: young coin refused" (tspend account coin 108 .recovery) (matching := accountError)
  let later ← need "create recovery" (tspend account coin 109 .recovery)
  check "fewer: review path recovery"
    ((← need "review" (account.reviewSpend later #[coin] owned 109)).path == .recovery)
  refused "fewer: review at 108 refused" (account.reviewSpend later #[coin] owned 108) (matching := accountError)
  let later ← need "sign 1" (sign account later ms[1]! #[coin] 109)
  check "fewer: recovery approvals" ((← need "ap" (account.approvals later #[coin] .recovery)) == #[1])
  let slow ← need "finalize slow" (finalize account later #[coin] 109)
  check "fewer: sequence 10" (slow.inputs[0]!.sequence == 10)
  let leaves ← need "leaves" (account.leaves 0 0)
  let some recoveryLeaf := leaves.find? (·.isRecovery) | throw "no recovery leaf"
  let w := slow.inputs[0]!.witness
  check "fewer: recovery leaf in witness" (w[w.size - 2]! == recoveryLeaf.script)
  check "fewer: estimate covers recovery witness"
    ((witnessSize w : Int) ≤ (← need "w" (account.witnessBytesPerInput .recovery)))

def separateKey : TM Unit := do
  let ms ← masters
  let recoveryMaster ← master 0xD4
  let d ← need "d" (MultisigAccount.makeDescriptor 2 (← (ms.extract 0 2).mapM keyExpression)
    (some (.separateKeys 1 #[← keyExpression recoveryMaster] 144)) .signet)
  check "separate: pk leaf" ((d.serialized.splitOn "and_v(v:pk(").length > 1)
  let account ← need "account" (MultisigAccount.make d .signet)
  check "separate: hasSigner" (account.hasSigner recoveryMaster)
  let coin ← tfunding account 80_000 0 500
  let now ← need "create" (tspend account coin 600 .signers)
  refused "separate: recovery key signs nothing on the signers' path" (sign account now recoveryMaster #[coin] 600)
  let later ← need "create" (tspend account coin 643 .recovery)
  let later ← need "sign" (sign account later recoveryMaster #[coin] 643)
  let tx ← need "finalize" (finalize account later #[coin] 643)
  check "separate: sequence 144" (tx.inputs[0]!.sequence == 144)
  check "separate: three witness items" (tx.inputs[0]!.witness.size == 3)

def surplusRecoverySignatureLeftOut : TM Unit := do
  let ms ← masters
  let exprs ← ms.mapM keyExpression
  let account ← need "account" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 3 exprs (some (.fewerSigners 1 10)) .signet) .signet)
  let coin ← tfunding account 100_000 0 100
  let mut later ← need "create" (tspend account coin 109 .recovery)
  for m in ms.extract 0 2 do later ← need "sign" (sign account later m #[coin] 109)
  check "surplus: two recovery approvals" ((← need "ap" (account.approvals later #[coin] .recovery)) == #[0, 1])
  let tx ← need "finalize" (finalize account later #[coin] 109)
  let w := tx.inputs[0]!.witness
  let some recoveryLeaf := (← need "leaves" (account.leaves 0 0)).find? (·.isRecovery) | throw "no recovery leaf"
  check "surplus: recovery leaf" (w[w.size - 2]! == recoveryLeaf.script)
  check "surplus: exactly one signature" (((w.extract 0 3).filter (!·.isEmpty)).size == 1)

def bip326OldCoins : TM Unit := do
  let ms ← masters
  let recoveryMaster ← master 0xD4
  let exprs ← (ms.extract 0 2).mapM keyExpression
  let recoveryExpr ← keyExpression recoveryMaster
  let account ← need "account" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 2 exprs (some (.separateKeys 1 #[recoveryExpr] 144)) .signet) .signet)
  let coins := #[← tfunding account 60_000 1 1, ← tfunding account 60_000 2 2]
  let mut psbt ← need "create" (account.createSpend coins #[{ amount := 100_000, scriptPubKey := destination }] 0 2 200 .signers (0.5, 0.5))
  let tx ← need "tx" (MultisigAccount.lift (·.name) psbt.unsignedTransaction)
  for h : k in [0:tx.inputs.size] do
    let some c := coins.find? (·.outpoint == tx.inputs[k].previousOutput) | throw "coin"
    psbt := psbt.modifyInput k (·.setSequence (some (200 - c.height + 1)))
  check "bip326: review path recovery" ((← need "review" (account.reviewSpend psbt coins owned 200)).path == .recovery)
  for m in ms.extract 0 2 do psbt ← need "sign" (sign account psbt m coins 200)
  let finished ← need "finalize" (finalize account psbt coins 200)
  for input in finished.inputs do
    let w := input.witness
    check "bip326: signers' leaf finishes" (((Multisig.parsePolicy ⟨w[w.size - 2]!⟩).bind (·.relativeLock)).isNone)

def timelockedReviewRefusals : TM Unit := do
  let ms ← masters
  let exprs ← ms.mapM keyExpression
  let account ← need "account" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 2 exprs (some (.fewerSigners 1 10)) .signet) .signet)
  let first ← tfunding account 60_000 0 100
  let second ← tfunding account 60_000 1 100
  let mixed ← need "create" (account.createSpend #[first, second] #[{ amount := 100_000, scriptPubKey := destination }] 0 2 200
    .recovery (0.5, 0.5))
  let rebuilt := mixed.modifyInput 1 fun i =>
    ⟨(i.pairs.filter (·.type != PSBT.InType.sequence)).push (PSBT.KeyValue.make PSBT.InType.sequence .empty (ByteArray.mk #[0xFD, 0xFF, 0xFF, 0xFF]))⟩
  check "tl review: mixed is the signers' path"
    ((← need "review" (account.reviewSpend rebuilt #[first, second] owned 200)).path == .signers)
  let stripped ← need "create" (tspend account first 200 .signers)
  let stripped := stripped.modifyInput 0 fun i => i.setTapLeafScripts (i.tapLeafScripts.extract 0 1)
  refused "tl review: a missing leaf" (account.reviewSpend stripped #[first] owned 200) (matching := accountError)

def topOfHeightRange : TM Unit := do
  let ms ← masters
  let exprs ← ms.mapM keyExpression
  let account ← need "account" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 2 exprs (some (.fewerSigners 1 10)) .signet) .signet)
  let coin ← tfunding account 60_000 0 (0xFFFF_FFFF - 4)
  check "top: no unlock height" (account.recoveryUnlockHeight coin).isNone
  let psbt ← need "create" (tspend account coin 200 .signers)
  let psbt := psbt.modifyInput 0 (·.setSequence (some 10))
  refusedWith "top: past the last block height" (account.reviewSpend psbt #[coin] owned 0xFFFF_FFFF)
    (.invalidSpend "input 1 unlocks for recovery only past the last block height")
  let coinbase := { coin with isCoinbase := true }
  let psbt := psbt.modifyInput 0 (·.setSequence (some TransactionBuilder.defaultSequence))
  refusedWith "top: coinbase maturity" (account.reviewSpend psbt #[coinbase] owned 0xFFFF_FFFF)
    (.invalidSpend "input 1 spends a coinbase that matures in 95 blocks")

def admissionRefusals : TM Unit := do
  let ms ← masters
  let signers ← ms.mapM keyExpression
  let bare ← ms.mapM bareKeyExpression
  let other ← keyExpression (← master 0xD4)
  let primary := s!"sortedmulti_a(2,{",".intercalate signers.toList})"
  let nums := hex Taproot.unspendableInternalKey
  let otherBare := String.ofList (other.toList.take (other.length - 8))
  let bare0 := bare[0]!
  let refusedLeaves := [
    s!"and_v(v:pk({other}),older(65536))",
    s!"and_v(v:pk({other}),older(4194314))",
    s!"and_v(v:pk({signers[0]!}),older(10))",
    s!"and_v(v:pk({otherBare}/<2;3>/*),older(10))",
    s!"and_v(v:multi_a(1,{bare0}/<2;3>/*,{bare0}/<2;3>/*),older(10))",
    s!"and_v(v:pk([deadbeef{String.ofList (bare0.toList.drop 9)}/<2;3>/*),older(10))",
    s!"and_v(v:pk({bare0.replace "/86'/" "/87'/"}/<2;3>/*),older(10))",
    s!"multi_a(1,{other})"]
  check "admission: positive control"
    (MultisigAccount.parse s!"tr({nums},\{{primary},and_v(v:pk({other}),older(10))})" .signet).toBool
  for (leaf, n) in refusedLeaves.zipIdx do
    refused s!"admission: refused {n}" (MultisigAccount.parse s!"tr({nums},\{{primary},{leaf}})" .signet)
  refusedWith "admission: bare recovery key"
    (MultisigAccount.parse s!"tr({nums},\{{primary},and_v(v:pk({nums}),older(10))})" .signet)
    (.invalidDescriptor "every recovery key must be an extended public key")
  refused "admission: a timelocked leaf alone" (MultisigAccount.parse s!"tr({nums},and_v(v:pk({other}),older(10)))" .signet)
  check "admission: older(0) is invalidTimelock"
    (match Descriptor.parse s!"tr({nums},\{{primary},and_v(v:pk({other}),older(0))})" with
     | .error .invalidTimelock => true | _ => false)
  refused "admission: recovery threshold 4" (MultisigAccount.makeDescriptor 2 signers (some (.fewerSigners 4 10)) .signet)

/-! ## BIP341 script-path vectors (`SighashBIP341Tests`, script-path half) -/

def scriptPathVectors : TM Unit := do
  let json ← needE "json" id (Lean.Json.parse (← IO.FS.readFile "Vectors/bip341-scriptpath-test-vectors.json"))
  let given ← needE "given" id (json.getObjVal? "given")
  let tx ← needE "tx" (·.name) (Transaction.decode (← hexOf (← needE "raw" id (given.getObjValAs? String "rawUnsignedTx"))))
  let utxos ← needE "utxos" id (given.getObjValAs? (Array Lean.Json) "utxosSpent")
  let spent ← utxos.mapM fun u => do
    return ({ amount := Int64.ofInt (← needE "amount" id (u.getObjValAs? Int "amountSats")),
              scriptPubKey := ← hexOf (← needE "spk" id (u.getObjValAs? String "scriptPubKey")) } : SighashBIP341.SpentOutput)
  let internalKey ← hexOf (← needE "ik" id (given.getObjValAs? String "internalKey"))
  let leafKeys ← (← needE "lk" id (given.getObjValAs? (Array String) "leafKeys")).mapM hexOf
  let threshold ← needE "t" id (given.getObjValAs? Int "threshold")
  check "vectors: NUMS internal key" (internalKey == Taproot.unspendableInternalKey)
  let inputs ← needE "inputs" id (json.getObjValAs? (Array Lean.Json) "inputSpending")
  for entry in inputs do
    let g ← needE "g" id (entry.getObjVal? "given")
    let inter ← needE "i" id (entry.getObjVal? "intermediary")
    let expected ← needE "e" id (entry.getObjVal? "expected")
    let index ← needE "index" id (g.getObjValAs? Nat "txinIndex")
    let leafScript ← hexOf (← needE "leaf" id (g.getObjValAs? String "leafScript"))
    let cbBytes ← hexOf (← needE "cb" id (g.getObjValAs? String "controlBlock"))
    let some cb := Tx.Taproot.ControlBlock.parse? cbBytes | throw "control block"
    let hashType : SighashBIP341.HashType := ⟨(← needE "ht" id (g.getObjValAs? Nat "hashType")).toUInt8⟩
    let annex ← match g.getObjValAs? String "annex" with
      | .ok s => some <$> hexOf s
      | .error _ => pure none
    let secrets ← (← needE "secrets" id (g.getObjValAs? (Array String) "signingSecrets")).mapM hexOf
    let sigMsg ← hexOf (← needE "sigMsg" id (inter.getObjValAs? String "sigMsg"))
    let sigHash ← hexOf (← needE "sigHash" id (inter.getObjValAs? String "sigHash"))
    let sigObj ← needE "sigs" id (expected.getObjVal? "signatures")
    let sigPairs ← match sigObj with
      | .obj kvs => kvs.toArray.mapM fun ⟨k, v⟩ => do return (← hexOf k, ← hexOf (← needE "sig" id v.getStr?))
      | _ => throw "signatures"
    let witness ← (← needE "w" id (expected.getObjValAs? (Array String) "witness")).mapM fun s =>
      pure ((Wire.dataOfHex? s).getD .empty)
    let label := s!"input {index} hashType {hashType.rawValue}"
    let some (t, ks) := Multisig.parse ⟨leafScript⟩ | throw s!"{label}: leaf does not parse"
    check s!"vectors {label}: leaf shape" (t == threshold && ks == leafKeys && cb.internalKey == internalKey)
    let committed := Tx.Taproot.tweakedOutputKey internalKey (some (Tx.Taproot.leafHash Tx.Taproot.leafVersion ⟨leafScript⟩))
    check s!"vectors {label}: commitment"
      (committed == some (suffixBytes spent[index]!.scriptPubKey 32, cb.outputKeyParity))
    let sp := some (SighashBIP341.ScriptPath.ofLeaf ⟨leafScript⟩)
    check s!"vectors {label}: sigMsg" ((SighashBIP341.signatureMessage tx index spent hashType sp annex).toOption == some sigMsg)
    check s!"vectors {label}: sigHash" ((SighashBIP341.sighash tx index spent hashType sp annex).toOption == some sigHash)
    for secret in secrets do
      let xonly ← needE "x" (fun _ => "key") (do pure (xonlyBytes (← pointOfSecret (← secretOf secret))))
      let some (_, expectedSig) := sigPairs.find? (·.1 == xonly) | throw "missing signature"
      check s!"vectors {label}: signature verifies"
        ((schnorrVerify xonly sigHash (expectedSig.extract 0 64)).toOption.getD false)
      let mine := Signer.scriptPathSignature tx index spent ⟨leafScript⟩ Tx.Taproot.leafVersion hashType annex secret aux0
      check s!"vectors {label}: signature reproduced" (mine.toOption == some expectedSig)
    match Signer.multisigWitness sigPairs ⟨leafScript⟩ cb with
    | .ok w =>
      check s!"vectors {label}: witness" (w == witness)
      check s!"vectors {label}: layout" (w.size == leafKeys.size + 2 && w[leafKeys.size]! == leafScript &&
        w.back? == some cb.serialized && w[1]! == .empty)
    | .error e => check s!"vectors {label}: witness" false e.name


/-! ## HistoryOutputTests (wallet sends record their outputs) -/

def p2trDestination : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0x99)

def fakeMatch (height : UInt32) (txs : Array Transaction) : Net.BlockMatch :=
  let header := Net.BlockHeader.mk' 2 (ByteArray.mk (Array.replicate 32 0)) (ByteArray.mk (Array.replicate 32 0xAA))
    (1_700_000_000 + height) 0x207F_FFFF 0
  let block : Net.Block := { header, transactions := txs }
  { height, blockHash := block.hash, block }

def coinbaseInput : Transaction.Input :=
  { previousOutput := ⟨ByteArray.mk (Array.replicate 32 0), 0xFFFF_FFFF⟩, scriptSig := ByteArray.mk #[0x01], sequence := 0xFFFF_FFFF }

/-- Deterministic draws: the locktime draw 0.5 (`randomness: { 0.5 }`), change last, zero aux. -/
def pinned : Randomness :=
  { entropy := pure (ByteArray.mk (Array.replicate 16 0)), draw := pure 0.5, changePosition := fun n => pure n,
    auxRand := pure aux0 }

def newKeyStore : IO (KeyStore IO) := do return inMemoryKeyStore (← IO.mkRef {})

/-- `fundedWallet(coins: [(.receive, 0, 150_000, 100)])`: the test mnemonic, creation height 100, one coin,
matured. -/
def fundedWallet (keyStore : KeyStore IO) (storagePath : Option System.FilePath := none) : TM Wallet := do
  let w ← need "create" (Wallet.create .signet keyStore storagePath (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let funding : Transaction := { version := 2, inputs := #[coinbaseInput], outputs := #[{ value := 150_000, scriptPubKey := script }], locktime := 0 }
  discard (need "fund" (w.apply (fakeMatch 100 #[funding])))
  need "mature" (w.recordScanHeight (100 + Wallet.coinbaseMaturity))
  return w

def makeFakeSegwitTx (value : Int64 := 50_000) : Transaction :=
  { version := 2,
    inputs := #[{ previousOutput := ⟨ByteArray.mk (Array.replicate 32 0x11), 0⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD,
                  witness := #[ByteArray.mk #[0x30, 0x44, 0x02, 0x20], ByteArray.mk (Array.replicate 33 0x02)] }],
    outputs := #[{ value, scriptPubKey := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0x77) }], locktime := 0 }

def tempPath (name : String) : IO System.FilePath := do
  let dir : System.FilePath := s!"/tmp/winnow-multisig-test-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  return dir / name

/-! ## SilentPaymentSendTests (BIP352 sends from the wallet) -/

/-- The wallet funded with one matured coin of `amount` at receive 0, and that coin's txid. -/
def fundedWalletWith (amount : Int64) : TM (Wallet × ByteArray) := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let funding : Transaction := { version := 2, inputs := #[coinbaseInput], outputs := #[{ value := amount, scriptPubKey := script }], locktime := 0 }
  discard (need "fund" (w.apply (fakeMatch 100 #[funding])))
  need "mature" (w.recordScanHeight (100 + Wallet.coinbaseMaturity))
  return (w, funding.txid)

/-- m/86'/1'/0'/0/0 of the test mnemonic, BIP86-tweaked: derived here, not by the wallet. -/
def tweakedReceiveKey0 : TM ByteArray := do
  let words ← needE "mnemonic" (fun _ => "bip39") (BIP39.mnemonic (ByteArray.mk (Array.replicate 16 0)))
  let key ← needE "derive" (·.name) (do (← HDKey.ofSeed (BIP39.seed words)).derived "m/86'/1'/0'/0/0")
  needE "tweak" (·.name) (BIP86.tweakedPrivateKey key.privateKey.get!)

/-- A throwaway code (valid keys, secrets thrown away). -/
def spRecipient (mainnet : Bool := false) : TM SilentPaymentAddress := do
  let key : TM ByteArray := do
    let mut s ← IO.getRandomBytes 32
    while !isValidSecret s do s ← IO.getRandomBytes 32
    needE "pub" (·.name) (publicKeyOf s)
  needE "code" (·.name) (SilentPaymentAddress.make (← key) (← key) (SilentPayment.hrp mainnet))

def expectedSPScripts (w : Wallet) (funding : ByteArray) (recipients : List SilentPaymentAddress) : TM (List ByteArray) := do
  let input : SilentPaymentSending.Input :=
    { txid := funding, vout := 0, prevoutScriptPubKey := ← need "spk" (w.scriptPubKey .receive 0), privateKey := ← tweakedReceiveKey0 }
  needE "derive" (·.name) (SilentPaymentSending.outputScripts [input] recipients)

def silentPaymentSend : TM Unit := do
  let (w, funding) ← fundedWalletWith 150_000
  let address ← spRecipient
  let prepared ← need "send" (w.buildSend #[] 2 testChainTip (silentPayments := #[{ amount := 100_000, address }]))
  let tx := prepared.built.transaction
  check "sp send: one signed input" (tx.inputs.size == 1 && tx.inputs[0]!.witness.size == 1)
  check "sp send: change" prepared.built.changeAmount.isSome
  let expected ← expectedSPScripts w funding [address]
  check "sp send: pays the independently derived script" (tx.outputs.any fun o => o.value == 100_000 && o.scriptPubKey == expected[0]!)
  check "sp send: a P2TR script, not the change" (expected[0]!.size == 34 && expected[0]! != (← need "spk" (w.scriptPubKey .change 0)))
  check "sp send: the review gate gets the same script"
    (prepared.resolvedSilentPayments.map (fun p => (p.amount, p.scriptPubKey)) == #[((100_000 : Int64), expected[0]!)])
  need "commit" (w.commit prepared)
  let some outputs := ((← w.history).back?).bind (·.outputs) | throw "no outputs"
  check "sp send: the history names the code"
    (outputs.external.size == 1 && outputs.external[0]!.scriptPubKey == expected[0]! &&
     outputs.external[0]!.silentPaymentAddress == address.encoded.toOption)

def silentPaymentSameCodeTwice : TM Unit := do
  let (w, funding) ← fundedWalletWith 250_000
  let address ← spRecipient
  let tx := (← need "send" (w.buildSend #[] 2 testChainTip
    (silentPayments := #[{ amount := 100_000, address }, { amount := 50_000, address }]))).built.transaction
  let expected ← expectedSPScripts w funding [address, address]
  check "sp twice: distinct scripts" (expected[0]! != expected[1]!)
  check "sp twice: both paid" (tx.outputs.any (fun o => o.value == 100_000 && o.scriptPubKey == expected[0]!) &&
    tx.outputs.any (fun o => o.value == 50_000 && o.scriptPubKey == expected[1]!))

def silentPaymentMixed : TM Unit := do
  let (w, _) ← fundedWalletWith 250_000
  let address ← spRecipient
  let tx := (← need "send" (w.buildSend #[{ amount := 40_000, scriptPubKey := p2trDestination }] 2 testChainTip
    (silentPayments := #[{ amount := 100_000, address }]))).built.transaction
  check "sp mixed: the ordinary payment" (tx.outputs.any fun o => o.value == 40_000 && o.scriptPubKey == p2trDestination)
  check "sp mixed: the silent payment" (tx.outputs.any fun o => o.value == 100_000 && o.scriptPubKey != p2trDestination)
  check "sp mixed: every input signed" (tx.inputs.all (·.witness.size == 1))

def silentPaymentValidation : TM Unit := do
  let (w, _) ← fundedWalletWith 150_000
  let mainnet ← spRecipient (mainnet := true)
  let code := mainnet.encoded.toOption.getD ""
  check "sp validation: a mainnet code is refused on signet"
    (match SilentPayment.ofCode 1_000 code .signet with | .error (.wrongHRP "tsp" "sp") => true | _ => false)
  let signet ← spRecipient
  check "sp validation: a signet code is accepted" (SilentPayment.ofCode 1_000 (signet.encoded.toOption.getD "") .signet).toBool
  check "sp validation: an empty send is refused"
    (match ← (w.buildSend #[] 2 testChainTip (silentPayments := #[])).run with
     | .error (.wallet .noPayments) => true | _ => false)

def sendRecordsItsOutputs : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  let some paid := signed.outputs.findIdx? (·.scriptPubKey == p2trDestination) | throw "no payment"
  let some change := signed.outputs.findIdx? (·.scriptPubKey != p2trDestination) | throw "no change"
  let some outputs := ((← w.history).find? (·.txid == signed.txid)).bind (·.outputs) | throw "no outputs"
  check "history: external" (outputs.external == #[{ vout := paid.toUInt32, amount := 100_000, scriptPubKey := p2trDestination }])
  check "history: change" (outputs.change == #[change.toUInt32])
  discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
  let some confirmed := (← w.history).find? (·.txid == signed.txid) | throw "no entry"
  check "history: confirmed height" (confirmed.height == 150)
  check "history: no longer bumpable" (← w.feeBumpableTxids).isEmpty
  check "history: outputs kept" (confirmed.outputs == some outputs)

/-- A send confirmed, then its block lost to a longer chain: the send is back in the mempools (`HistoryLedger.rewind`
re-pends it), so its change is a pending coin again, as before a block took it, and is not dropped with the block
(the journey `reorgBackToPending` found the balance at 0 until the send confirmed again). -/
def aReorgKeepsASendsChange : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  let pending ← w.balance
  discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
  check "reorg send: confirmed, the change counted" ((← w.balance) == pending) s!"{← w.balance} {pending}"
  need "roll back" (w.rollBack 149)
  check "reorg send: pending again" (((← w.history).find? (·.txid == signed.txid)).map (·.height) == some 0)
  check "reorg send: its change still counted" ((← w.balance) == pending) s!"{← w.balance} {pending}"
  check "reorg send: the change a pending coin" ((← w.allUtxos).any fun u => u.txid == signed.txid && u.height == 0 && u.spent.isNone)
  discard (need "confirm again" (w.apply (fakeMatch 151 #[signed])))
  check "reorg send: confirmed again, the change once" ((← w.balance) == pending &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).size == 1 &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).all (·.height == 151))

/-- A send confirmed, its block lost, and the chain that won has another spend of its coin (the person's other
device, say). The send is pending again without a pending record (`rollBack`), so the coin it holds is what names
it: it loses as any pending send does, its change goes, and nothing stays reserved by it. -/
def aReorgedSendThatLoses : TM Unit := do
  let (w, fundingTxid) ← fundedWalletWith 150_000
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
  need "roll back" (w.rollBack 149)
  check "reorg loser: pending again with its change, and no pending record"
    ((← w.balance) > 0 && (← w.state).pendingSends.isEmpty) s!"{← w.balance}"
  let winner : Transaction := { version := 2, locktime := 0
                                inputs := #[{ previousOutput := ⟨fundingTxid, 0⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }]
                                outputs := #[{ value := 149_000, scriptPubKey := p2trDestination }] }
  discard (need "the other spend confirms" (w.apply (fakeMatch 150 #[winner])))
  check "reorg loser: its change is no coin of the wallet's"
    ((← w.balance) == 0 && !(← w.allUtxos).any (·.txid == signed.txid)) s!"{← w.balance}"
  check "reorg loser: marked replaced by the spend that won"
    (((← w.history).find? (·.txid == signed.txid)).bind (·.replacedBy) == some winner.txid)
  check "reorg loser: no coin is still reserved by a pending transaction"
    ((← w.state).allUtxos.all fun u => !(u.spent.any (·.height.isNone)))

/-- A payment received and spent on, both in blocks a longer chain took: the send is pending on a coin this chain
may never confirm (the payment double-spent in the blocks that won), so its change is no coin of the wallet's
until a block has the send again. When the chain does confirm both, the change is there once. -/
def aReorgedSendOfAFallenCoin : TM Unit := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let payment : Transaction := { makeFakeSegwitTx with outputs := #[{ value := 150_000, scriptPubKey := script }] }
  discard (need "paid" (w.apply (fakeMatch 149 #[payment])))
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
  let change ← w.balance
  check "fallen coin: the send's change is the balance" (change > 0 && change < 50_000) s!"{change}"
  need "roll back" (w.rollBack 148)
  check "fallen coin: the send is pending again"
    (((← w.history).find? (·.txid == signed.txid)).map (·.height) == some 0)
  check "fallen coin: its change is not counted, nor the payment it spent"
    ((← w.balance) == 0 && (← w.spendableUtxos).isEmpty) s!"{← w.balance}"
  check "fallen coin: the payment's coin stays held by the send"
    ((← w.allUtxos).any fun u => u.txid == payment.txid && u.height == 0 && u.spent.any (·.spentBy == signed.txid))
  discard (need "paid again" (w.apply (fakeMatch 149 #[payment])))
  check "fallen coin: the payment back in a block, still spent by the send" ((← w.balance) == 0) s!"{← w.balance}"
  discard (need "confirm again" (w.apply (fakeMatch 150 #[signed])))
  check "fallen coin: both confirmed again, the change once" ((← w.balance) == change &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).size == 1 &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).all (·.height == 150)) s!"{← w.balance} {change}"

/-- A send that is pending when a fork takes the coin it spent: no block has had it yet, or (`confirmedFirst`)
one had and a shallower fork put it back. It is pending on a coin nobody holds, as `aReorgedSendOfAFallenCoin`'s
is, and its change is no coin of the wallet's until a block has it. Found by `winnowwallet/winnow-stitch` (STITCH++), which reorganises
under sends at every point of their lives. -/
def aPendingSendOfAFallenCoin (confirmedFirst : Bool) : TM Unit := do
  let name := if confirmedFirst then "fallen coin, re-pended earlier" else "fallen coin, never in a block"
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let payment : Transaction := { makeFakeSegwitTx with outputs := #[{ value := 150_000, scriptPubKey := script }] }
  discard (need "paid" (w.apply (fakeMatch 149 #[payment])))
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  let change ← w.balance
  check s!"{name}: the send's change is the balance" (change > 0 && change < 50_000) s!"{change}"
  if confirmedFirst then
    discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
    need "roll back" (w.rollBack 149)
    check s!"{name}: pending again on a coin that is there, its change counted" ((← w.balance) == change) s!"{← w.balance}"
  need "roll back" (w.rollBack 148)
  check s!"{name}: the send is still pending"
    (((← w.history).find? (·.txid == signed.txid)).map (·.height) == some 0)
  check s!"{name}: its change is not counted, nor the payment it spent"
    ((← w.balance) == 0 && (← w.spendableUtxos).isEmpty) s!"{← w.balance}"
  check s!"{name}: the payment's coin stays held by the send"
    ((← w.allUtxos).any fun u => u.txid == payment.txid && u.spent.any (·.spentBy == signed.txid))
  need "roll back again" (w.rollBack 148)
  check s!"{name}: the same fork again changes nothing" ((← w.balance) == 0)
  discard (need "paid again" (w.apply (fakeMatch 149 #[payment])))
  check s!"{name}: the payment back in a block, still spent by the send" ((← w.balance) == 0) s!"{← w.balance}"
  discard (need "confirm" (w.apply (fakeMatch 150 #[signed])))
  check s!"{name}: both in blocks, the change once" ((← w.balance) == change &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).size == 1 &&
    ((← w.allUtxos).filter (·.txid == signed.txid)).all (·.height == 150)) s!"{← w.balance} {change}"

/-- A block has a spend of the wallet's coin that the wallet did not make (the same keys elsewhere) and that
leaves the miner far more than any wallet pays. The fee rate of a spend of the wallet's coins is a sample for
the next send; one the stored state would refuse must not be kept, or the file the wallet then writes is one
it cannot open. Found by `winnowwallet/winnow-stitch` (STITCH++). -/
def anOverpayingSpendLeavesAReadableState : TM Unit := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let payment : Transaction :=
    { makeFakeSegwitTx with outputs := #[{ value := 1_000_000, scriptPubKey := script }, { value := 2_000_000, scriptPubKey := script }] }
  discard (need "paid" (w.apply (fakeMatch 149 #[payment])))
  let spendOf (vout : UInt32) (left : Int64) : Transaction :=
    { version := 2, locktime := 0, outputs := #[{ value := left, scriptPubKey := p2trDestination }]
      inputs := #[{ previousOutput := ⟨payment.txid, vout⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }] }
  let readsBack : TM Bool := do
    let state ← w.state
    return match state.encode with
      | .ok text => (WalletState.decode text).toOption == some state
      | .error _ => false
  discard (need "an ordinary spend" (w.apply (fakeMatch 150 #[spendOf 0 999_000])))
  check "fee samples: an ordinary spend of the wallet's coin is one" ((← w.state).observedFeeRates.size == 1)
  discard (need "an overpaying spend" (w.apply (fakeMatch 151 #[spendOf 1 1_000_000])))
  check "fee samples: one above what the state reads back is not kept" ((← w.state).observedFeeRates.size == 1)
    s!"{(← w.state).observedFeeRates}"
  check "fee samples: the state written is read back the same" (← readsBack)

def sendToOwnAddressIsNotExternal : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let ours ← need "spk" (w.scriptPubKey .receive 1)
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := ours }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let signed := prepared.built.transaction
  check "own: two outputs" (signed.outputs.size == 2)
  let some outputs := ((← w.history).find? (·.txid == signed.txid)).bind (·.outputs) | throw "no outputs"
  check "own: no external" outputs.external.isEmpty
  check "own: one change" (outputs.change.size == 1)

def feeBumpRecordsItsOutputs : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let original ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit original)
  let txid := original.built.transaction.txid
  let rate ← need "rate" (w.pendingFeeRate txid)
  let replacement ← need "bump" (w.buildFeeBump txid (rate + 1))
  need "commit bump" (w.commitFeeBump replacement)
  let signed := replacement.built.transaction
  let some outputs := ((← w.history).find? (·.txid == signed.txid)).bind (·.outputs) | throw "no outputs"
  check "bump: external amount" (outputs.external.map (·.amount) == #[100_000])
  check "bump: external script" ((outputs.external[0]?.map (·.scriptPubKey)) == some p2trDestination)
  check "bump: change" (outputs.change.size == 1)

/-- #92's finding 5: a send of two coins, bumped, then beaten by another spend of one of them. The bump took the
original's place in the pending sends, so the coins' reservations have to name it too, or the other coin stays
reserved by a transaction nothing knows any more. -/
def aBumpedSendThatLoses : TM Unit := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let funding : Transaction := { version := 2, inputs := #[coinbaseInput], locktime := 0
                                 outputs := #[{ value := 100_000, scriptPubKey := script }, { value := 60_000, scriptPubKey := script }] }
  discard (need "fund" (w.apply (fakeMatch 100 #[funding])))
  need "mature" (w.recordScanHeight (100 + Wallet.coinbaseMaturity))
  let original ← need "send" (w.buildSend #[{ amount := 130_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit original)
  let originalTxid := original.built.transaction.txid
  check "bumped: the payment needs both coins" (original.built.transaction.inputs.size == 2)
  let rate ← need "rate" (w.pendingFeeRate originalTxid)
  let replacement ← need "bump" (w.buildFeeBump originalTxid (rate + 1))
  need "commit bump" (w.commitFeeBump replacement)
  let bumpedTxid := replacement.built.transaction.txid
  let reservedBy (s : WalletState) : Array ByteArray :=
    (s.allUtxos.filter (·.txid == funding.txid)).filterMap fun u => u.spent.map (·.spentBy)
  check "bumped: both coins are reserved by the replacement, not the original"
    (reservedBy (← w.state) == #[bumpedTxid, bumpedTxid])
  let winner : Transaction := { version := 2, locktime := 0
                                inputs := #[{ previousOutput := ⟨funding.txid, 1⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }]
                                outputs := #[{ value := 59_000, scriptPubKey := p2trDestination }] }
  discard (need "confirm" (w.apply (fakeMatch 150 #[winner])))
  check "bumped: the coin the other spend left is spendable again" ((← w.balance) == 100_000) s!"{← w.balance}"
  check "bumped: nothing is pending" (← w.state).pendingSends.isEmpty
  check "bumped: no coin is still reserved by a pending transaction"
    ((← w.state).allUtxos.all fun u => !(u.spent.any (·.height.isNone)))

/-- #92's finding 13: a pending payment in a backup lists its coins in its inputs' order, and its fee is what
they leave. A fee bump signs input k with coin k, so another order would make a replacement no node takes. -/
def aPendingSendInABackupIsHeldToItsTransaction : TM Unit := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let funding : Transaction := { version := 2, inputs := #[coinbaseInput], locktime := 0
                                 outputs := #[{ value := 100_000, scriptPubKey := script }, { value := 60_000, scriptPubKey := script }] }
  discard (need "fund" (w.apply (fakeMatch 100 #[funding])))
  need "mature" (w.recordScanHeight (100 + Wallet.coinbaseMaturity))
  let send ← need "send" (w.buildSend #[{ amount := 130_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit send)
  let backup ← need "export" w.exportBundle
  let decoded ← needE "decode" (·.name) (ImportBundle.decode backup.serialized)
  check "pending in a backup: one payment of two coins" ((decoded.pendingSends.map (·.selected.size)) == #[2])
  let imports (b : ImportBundle) : TM (Option String) := do
    match ← (Wallet.importing b (← newKeyStore) none pinned).run with
    | .ok _ => return none
    | .error (.wallet e) => return some e.description
    | .error e => return some e.name
  check "pending in a backup: as exported, it imports" ((← imports decoded).isNone) s!"{← imports decoded}"
  let reordered := { decoded with pendingSends := decoded.pendingSends.map fun p => { p with selected := p.selected.reverse } }
  check "pending in a backup: its coins in another order are refused"
    ((← imports reordered) == some (WalletError.invalidBundle "pending payment: its coins are not in its inputs' order").description)
    s!"{← imports reordered}"
  let cheaper := { decoded with pendingSends := decoded.pendingSends.map fun p => { p with fee := p.fee + 1 } }
  check "pending in a backup: a fee its coins and outputs do not leave is refused"
    ((← imports cheaper) == some (WalletError.invalidBundle "pending payment: its fee is not what its coins and outputs leave").description)
    s!"{← imports cheaper}"

def recordedOutputsRoundTrip : TM Unit := do
  let path ← tempPath "history-outputs-wallet.json"
  let keyStore ← newKeyStore
  let w ← fundedWallet keyStore (some path)
  let prepared ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit prepared)
  let text ← IO.FS.readFile path
  let scriptHex : Option String := do
    let .obj top ← SwiftJSON.parse? text | none
    let (_, .arr entries) ← top.find? (·.1 == "history") | none
    let .obj last ← entries.back? | none
    let (_, .obj recorded) ← last.find? (·.1 == "outputs") | none
    let (_, .arr external) ← recorded.find? (·.1 == "external") | none
    let .obj first ← external[0]? | none
    let (_, .str s) ← first.find? (·.1 == "scriptPubKey") | none
    some s
  check "file: script as hex" (scriptHex == some (hex p2trDestination))
  let reopened ← need "open" (Wallet.open path keyStore pinned)
  let some entry := (← reopened.history).find? (·.txid == prepared.built.transaction.txid) | throw "no entry"
  check "file: outputs reopen" (entry.outputs == ((← w.history).back?.bind (·.outputs)))
  check "file: amount" ((entry.outputs.bind (·.external[0]?)).map (·.amount) == some 100_000)

def backupCompatibility : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let send ← need "send" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit send)
  discard (need "confirm" (w.apply (fakeMatch 150 #[send.built.transaction])))
  let backup ← need "export" w.exportBundle
  let decoded ← needE "decode" (·.name) (ImportBundle.decode backup.serialized)
  let restored ← need "import" (Wallet.importing decoded (← newKeyStore) none pinned)
  let some entry := (← restored.history).find? (·.txid == send.built.transaction.txid) | throw "no entry"
  check "backup: recipient script" ((entry.outputs.bind (·.external[0]?)).map (·.scriptPubKey) == some p2trDestination)
  check "backup: block hash" entry.blockHash.isSome
  let legacy := { entry with outputs := none }
  match SwiftJSON.decodeText (SwiftJSON.write legacy.toJV) HistoryEntry.ofJV with
  | .ok old =>
    check "backup: legacy outputs absent" old.outputs.isNone
    check "backup: legacy raw transaction" (old.rawTransaction == entry.rawTransaction)
  | .error e => check "backup: legacy decodes" false e

/-- A block spends one of a pending send's coins (SEC-039; the journey `spentElsewhere` has Core do this to the
app): the send can never confirm, so it goes, with the change it promised and a send of that change, and its
other coin comes back. -/
def aLosingPendingSend : TM Unit := do
  let w ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)
  let script ← need "spk" (w.scriptPubKey .receive 0)
  let funding : Transaction := { version := 2, inputs := #[coinbaseInput], locktime := 0
                                 outputs := #[{ value := 100_000, scriptPubKey := script }, { value := 60_000, scriptPubKey := script }] }
  discard (need "fund" (w.apply (fakeMatch 100 #[funding])))
  need "mature" (w.recordScanHeight (100 + Wallet.coinbaseMaturity))
  let first ← need "send" (w.buildSend #[{ amount := 130_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit first)
  let firstTx := first.built.transaction
  check "the payment needs both coins" (firstTx.inputs.size == 2)
  let chained ← need "send its change" (w.buildSend #[{ amount := 10_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  need "commit" (w.commit chained)
  let chainedTx := chained.built.transaction
  check "the second payment spends the first's change" (chainedTx.inputs.any (·.previousOutput.txid == firstTx.txid))
  let winner : Transaction := { version := 2, locktime := 0
                                inputs := #[{ previousOutput := ⟨funding.txid, 1⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }]
                                outputs := #[{ value := 59_000, scriptPubKey := p2trDestination }] }
  let effect ← need "confirm" (w.apply (fakeMatch 150 #[winner]))
  check "conflict: the coin it left is spendable" ((← w.balance) == 100_000) s!"{← w.balance}"
  check "conflict: nothing is pending" (← w.state).pendingSends.isEmpty
  check "conflict: the relay is told to stop, for both"
    (effect.discardedReplacements.contains firstTx.txid && effect.discardedReplacements.contains chainedTx.txid)
  check "conflict: the losers' outputs never existed"
    (!(← w.allUtxos).any fun u => u.txid == firstTx.txid || u.txid == chainedTx.txid)
  let row (txid : ByteArray) : TM (Option HistoryEntry) := do return (← w.history).find? (·.txid == txid)
  check "conflict: the first stays listed, replaced" (((← row firstTx.txid).bind (·.replacedBy)) == some winner.txid)
  check "conflict: the second stays listed, replaced" (((← row chainedTx.txid).bind (·.replacedBy)) == some winner.txid)
  check "conflict: the winner's row has what it took and its exact fee"
    (((← row winner.txid).map fun e => (e.spent, e.fee)) == some (60_000, some 1_000))
  -- the winner is back in every mempool (`HistoryLedger.rewind`): its coin stays reserved, the losers stay gone
  need "reorg" (w.rollBack 149)
  check "reorg: the winner waits, its coin reserved" ((← w.balance) == 100_000 && ((← row winner.txid).map (·.height)) == some 0)
  check "reorg: the losers do not come back" (((← row firstTx.txid).bind (·.replacedBy)) == some winner.txid && (← w.state).pendingSends.isEmpty)
  discard (need "confirm again" (w.apply (fakeMatch 150 #[winner])))
  check "reorg: the winner confirms on the new branch" ((← w.balance) == 100_000 && ((← row winner.txid).map (·.height)) == some 150)

def invalidMetadata : TM Unit := do
  let recipient : HistoryEntry.ExternalOutput := { vout := 0, amount := 50_000, scriptPubKey := p2trDestination }
  let invalid : List HistoryEntry.Outputs := [
    { external := #[recipient, recipient] }, { external := #[recipient], change := #[0] },
    { change := #[2, 1] }, { change := #[1, 1] },
    { external := #[{ recipient with amount := -1 }] }, { external := #[{ recipient with scriptPubKey := .empty }] },
    { external := #[{ recipient with amount := bitcoinAmountMaximum }, { recipient with vout := 1, amount := 1 }] },
    { external := #[{ recipient with silentPaymentAddress := some "sp1qnotacode" }] }]
  for (outputs, n) in invalid.zipIdx do
    let entry : HistoryEntry := { txid := ByteArray.mk (Array.replicate 32 0x11), height := 1, received := 0, spent := 50_000,
                                  outputs := some outputs }
    check s!"invalid metadata {n} refused" (SwiftJSON.decodeText (SwiftJSON.write entry.toJV) HistoryEntry.ofJV).toOption.isNone
  let tx := makeFakeSegwitTx
  let entry : HistoryEntry := { txid := tx.txid, height := 1, received := 0, spent := 50_000,
                                rawTransaction := some (tx.serialized false), outputs := some { external := #[recipient] } }
  check "invalid metadata: contradicts the bytes" entry.transaction.toOption.isNone

def contradictedImportedMetadataIsDropped : TM Unit := do
  let path ← tempPath "contradicted-outputs-wallet.json"
  let keyStore ← newKeyStore
  let tx := makeFakeSegwitTx
  let source ← need "source" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0))) 400 0 pinned)
  let wrongClaim : HistoryEntry.Outputs :=
    { external := #[{ vout := 0, amount := tx.outputs[0]!.value + 1, scriptPubKey := tx.outputs[0]!.scriptPubKey }] }
  let claimed : ImportBundle.KnownTransaction :=
    { txid := displayHex tx.txid, height := 0, received := 0, spent := 0, outputs := some wrongClaim }
  let bundle : ImportBundle :=
    { network := "signet", descriptor := some source.descriptor.serialized,
      mnemonic := some "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about",
      lastKnownHeight := 500, transactions := #[claimed] }
  let w ← need "import" (Wallet.importing bundle keyStore (some path) pinned)
  check "imported: metadata without bytes accepted" (((← w.history)[0]?.bind (·.outputs)).isSome)
  discard (need "confirm" (w.apply (fakeMatch 600 #[tx])))
  let some confirmed := (← w.history).find? (·.txid == tx.txid) | throw "no entry"
  check "imported: confirmed" (confirmed.height == 600)
  check "imported: bytes" confirmed.rawTransaction.isSome
  check "imported: contradicted breakdown dropped" confirmed.outputs.isNone
  let reopened ← need "open" (Wallet.open path keyStore pinned)
  let some entry := (← reopened.history).find? (·.txid == tx.txid) | throw "no entry"
  check "imported: reopened without outputs" entry.outputs.isNone
  check "imported: transaction" ((entry.transaction.toOption.bind id).map (·.txid) == some tx.txid)

/-! ## Cards (issue #94): a wallet issues a card per person, finds what is paid to it, and spends it

The payer in these tests holds only what a card carries, as text: the code made for them. Every script it pays
is derived from that text by `SilentPaymentPairing`, which `card-keys-test` holds to an independent
implementation. A card of 0.9.12, which carried the wallet's two keys and a tweak and paid the wallet's own spend
key, is the payer of `legacyScript`. -/

def testWords : String := "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"

/-- A key store as the app's Keychain is once the wallet's secret asks for the person: items kept as bytes
beside the secrets, and a switch that refuses every `load`, as a sync pass with nobody there is refused. -/
def guardedKeyStore : IO (KeyStore IO × IO.Ref Bool × IO.Ref (Std.HashMap String ByteArray)) := do
  let items ← IO.mkRef ({} : Std.HashMap String ByteArray)
  let refused ← IO.mkRef false
  let inner := inMemoryKeyStore (← IO.mkRef {})
  let store : KeyStore IO :=
    { inner with
      load := fun id => do
        if (← refused.get) then throw (.keychain (-25308))
        inner.load id
      delete := fun id => do
        inner.delete id
        items.modify (·.erase id)
      loadBytes := fun id => do return (← items.get)[id]?
      storeBytes := fun bytes id => do
        if (← items.get).contains id then throw (.alreadyExists id)
        items.modify (·.insert id bytes) }
  return (store, refused, items)

/-- A wallet of the test mnemonic with nothing in it, scanning from 100. -/
def emptyWallet (keyStore : KeyStore IO) (storagePath : Option System.FilePath := none) : TM Wallet :=
  need "create" (Wallet.create .signet keyStore storagePath (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)

/-- What a card carries, as the text its person holds: the code. -/
def cardText (c : CardCode) : TM String := needE "encode" (·.name) c.encoded

/-- What the payer does with a card's text: the script of payment `i`. -/
def payerScript (text : String) (i : UInt32) : TM ByteArray :=
  needE "the payer derives the script" id (PersonPayTo.cardScript text i .signet)

/-- The wallet's own two keys as its file records them, and those keys read. -/
def ownKeys (w : Wallet) : TM (String × SilentPaymentAddress) := do
  let some text := (← w.state).silentPaymentAddress | throw "the wallet records no keys"
  return (text, ← needE "the wallet's keys" (·.name) (SilentPaymentAddress.parse text))

/-- What the payer of a 0.9.12 card did: with the wallet's two keys and the card's tweak as text, the script of
payment `i`, which is to the wallet's own spend key. -/
def legacyScript (w : Wallet) (card : UInt32) (i : UInt32) : TM ByteArray := do
  let some c := (← w.cards).find? (·.index == card) | throw s!"no card {card}"
  let payTo ← needE "a 0.9.12 card is read" id (PersonPayTo.ofCard (← ownKeys w).1 (hex c.tweak) .signet)
  needE "its payer derives the script" id (payTo.scriptPubKeyAt i .signet)

/-- The script the wallet watches for payment `i` of a card under `keys`, as the card's person would derive it:
the tweak times the keys' scan key, and the card's own spend key or the keys'. -/
def scriptUnder (keys : SilentPaymentAddress) (c : IssuedCard) (i : UInt32) : TM ByteArray := do
  let secret ← needE "shared secret" (·.name) (SilentPaymentPairing.sharedSecretOf keys.scanKey c.tweak)
  needE "script" (·.name)
    (SilentPaymentPairing.codeScript { sharedSecret := secret, spendKey := c.spendKey.getD keys.spendKey, hrp := keys.hrp } i)

/-- A payment from outside the wallet (its one input is nobody's coin here; `marker` tells two apart). -/
def outsidePayment (marker : UInt8) (outputs : Array (Int64 × ByteArray)) : Transaction :=
  { version := 2, locktime := 0,
    inputs := #[{ previousOutput := ⟨ByteArray.mk (Array.replicate 32 marker), 0⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }],
    outputs := outputs.map fun (value, scriptPubKey) => { value, scriptPubKey } }

/-- Every input carries one BIP340 signature that verifies, under BIP341's key-path sighash, for the key in the
script of the coin it spends. -/
def keyPathSignaturesVerify (tx : Transaction) (coins : Array WalletUTXO) : Bool := Id.run do
  let mut spent : Array SighashBIP341.SpentOutput := #[]
  for input in tx.inputs do
    let some coin := coins.find? (·.outpoint == input.previousOutput) | return false
    spent := spent.push coin.spentOutput
  for h : k in [0:tx.inputs.size] do
    let witness := tx.inputs[k].witness
    let some signature := witness[0]? | return false
    unless witness.size == 1 && signature.size == 64 do return false
    let .ok sighash := SighashBIP341.sighash tx (Int.ofNat k) spent | return false
    unless (schnorrVerify (spent[k]!.scriptPubKey.extract 2 34) sighash signature).toOption == some true do return false
  return true

def cardsAreIssued : TM Unit := do
  let path ← tempPath "cards-wallet.json"
  let keyStore ← newKeyStore
  let w ← emptyWallet keyStore (some path)
  check "cards: a wallet that issued none writes no cards" (((← IO.FS.readFile path).splitOn "\"cards\"").length == 1)
  let (first, card0) ← need "issue" w.issueCard
  let (second, card1) ← need "issue again" w.issueCard
  check "cards: indices count up" (first == 0 && second == 1)
  let (keysText, own) ← ownKeys w
  let issued ← w.cards
  check "cards: a code has a card's prefix for a test network and is version 1, not a silent payment address"
    (card0.hrp == "twinnowcard" && ((card0.encoded.toOption.getD "").startsWith "twinnowcard1p") &&
     !SilentPaymentAddress.looksLikeCode (card0.encoded.toOption.getD ""))
  check "cards: the wallet's own two keys are recorded under the same prefix, as version 0"
    (keysText.startsWith "twinnowcard1q" && !SilentPaymentAddress.looksLikeCode keysText)
  check "cards: two cards have no key in common, with each other or with the wallet"
    (card0.sharedSecret != card1.sharedSecret && card0.spendKey != card1.spendKey &&
     [card0, card1].all fun c => c.sharedSecret != own.scanKey && c.spendKey != own.spendKey)
  -- the same card, derived here from the phrase and not by the wallet
  let master ← needE "master" (·.name) (HDKey.ofSeed (BIP39.seed testWords))
  let scan ← needE "scan" (·.name) (master.derived "m/352'/1'/0'/1'/0")
  let spend ← needE "spend" (·.name) (master.derived "m/352'/1'/0'/0'/0")
  check "cards: the recorded keys are the phrase's BIP352 scan and spend keys"
    (own.scanKey == scan.publicKey && own.spendKey == spend.publicKey)
  check "cards: card 0's tweak is the hash of the scan private key and 0"
    (some issued[0]!.tweak == scan.privateKey.map fun b => taggedHash "Winnow/SilentPayment/Pairing" (b ++ ByteArray.mk #[0, 0, 0, 0]))
  check "cards: card 0's shared secret is that tweak times the scan key"
    ((SilentPaymentPairing.sharedSecretOf scan.publicKey issued[0]!.tweak).toOption == some card0.sharedSecret)
  check "cards: card 0's spend key is the spend key under BIP352's label 1, card 1's under label 2"
    ([(card0, 1), (card1, 2)].all fun ((c : CardCode), (m : UInt32)) =>
      (scan.privateKey.bind fun b => (SilentPaymentPairing.labelAt b m).toOption.bind fun l =>
        (SilentPaymentPairing.labelledSpendKey spend.publicKey l).toOption) == some c.spendKey)
  check "cards: the wallet records each card's spend key, and that it is the only one the card is paid to"
    (issued.map (·.spendKey) == #[some card0.spendKey, some card1.spendKey] && issued.all (!·.plainToo))
  check "cards: a card is read back without a key" ((← (w.card 0).run).toOption == some card0)
  check "cards: a card that was not issued" (match ← (w.card 9).run with | .error (.named "unknownCard") => true | _ => false)
  check "cards: written to the wallet file before the code is answered" (((← IO.FS.readFile path).splitOn "\"cards\"").length == 2)
  let reopened ← need "open" (Wallet.open path keyStore pinned)
  check "cards: a reopened wallet has them" ((← reopened.cards) == (← w.cards) && (← reopened.cards).size == 2)
  check "cards: and issues the next index" ((← (reopened.issueCard).run).toOption.map (·.1) == some 2)
  -- no key, no card
  let watchOnly ← need "watch-only" (Wallet.importing
    { network := "signet", descriptor := some w.descriptor.serialized, lastKnownHeight := 100 } (← newKeyStore) none pinned)
  check "cards: a wallet without its key issues none" ((← watchOnly.issueCard.run).toOption.isNone && (← watchOnly.cards).isEmpty)
  -- BIP352's keys are below the master key: an account key alone has none
  let ms ← masters
  let accountOnly ← need "account-key wallet" (Wallet.createFromAccountKey (← accountKey ms[0]!) ms[0]!.fingerprint .signet (← newKeyStore) none 100 0 pinned)
  check "cards: a wallet that holds only its account key is told it cannot make one"
    (match ← accountOnly.issueCard.run with | .error (.named "cardsNeedThePhrase") => true | _ => false)
  -- restored from a backup, neither looks for cards it could not have made
  check "cards: restored, a wallet without its key begins no search"
    ((← watchOnly.beginCardRestore.run).toOption == some false && (← watchOnly.cardRestoreFrom).isNone && (← watchOnly.cards).isEmpty)
  check "cards: restored, a wallet with only its account key begins no search"
    ((← accountOnly.beginCardRestore.run).toOption == some false && (← accountOnly.cardRestoreFrom).isNone && (← accountOnly.cards).isEmpty)
  check "cards: and records nothing" ((← accountOnly.cards).isEmpty && (← accountOnly.state).silentPaymentAddress.isNone)

def aCardIsPaidAndSpent : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let (_, card) ← need "issue" w.issueCard
  let text ← cardText card
  let script0 ← payerScript text 0
  let script1 ← payerScript text 1
  let script21 ← payerScript text 21
  let script25 ← payerScript text 25
  let cursors := ((← w.nextReceiveIndex), (← w.nextChangeIndex))
  check "card: the first payments are watched, one past the window is not"
    (let watched := (← need "watch" w.watchScripts); watched.contains script0 && watched.contains script1 && !watched.contains script21)
  -- one transaction pays index 0, index 1, and index 25, which is outside the 20 past the last one seen
  let paid := outsidePayment 0x31 #[(70_000, script0), (30_000, script1), (9_000, script25)]
  let effect ← need "apply" (w.apply (fakeMatch 150 #[paid]))
  check "card: both payments in the window are credited" (effect.received.size == 2 && (← w.balance) == 250_000) s!"{← w.balance}"
  check "card: each coin records its card and its payment index"
    (effect.received.map (fun u => (u.card, u.chain, u.index)) == #[(some 0, .receive, 0), (some 0, .receive, 1)])
  check "card: the card's cursor moved, the wallet's address cursors did not"
    ((← w.cards).map (·.nextIndex) == #[2] && ((← w.nextReceiveIndex), (← w.nextChangeIndex)) == cursors)
  check "card: the window moved with it" ((← need "watch" w.watchScripts).contains script21)
  let again ← need "apply again" (w.apply (fakeMatch 150 #[paid]))
  check "card: the same block again credits nothing" (again.received.isEmpty && (← w.balance) == 250_000)
  -- the wallet's own receive address in the same transaction as a card payment
  let own ← need "spk" (w.scriptPubKey .receive 1)
  let mixed := outsidePayment 0x32 #[(5_000, own), (6_000, script21)]
  discard (need "apply" (w.apply (fakeMatch 151 #[mixed])))
  check "card: an address and a card in one transaction" ((← w.balance) == 261_000 && (← w.cards).map (·.nextIndex) == #[22])
  -- a spend that needs every coin: the descriptor's and the card's
  let prepared ← need "send" (w.buildSend #[{ amount := 258_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  let tx := prepared.built.transaction
  let coins ← w.utxos
  check "card: the spend takes the card's coins too" (tx.inputs.size == 5 && prepared.selected.any (·.card.isSome))
  check "card: every input's signature verifies for its coin's key" (keyPathSignaturesVerify tx coins)
  let origins := prepared.selected.zip prepared.built.psbt.inputs
  check "card: a card's input carries no BIP32 origin, an address's does"
    (origins.all fun (coin, input) => input.tapBIP32Derivation.isEmpty == coin.card.isSome)
  need "commit" (w.commit prepared)
  let rate ← need "rate" (w.pendingFeeRate tx.txid)
  let bump ← need "bump" (w.buildFeeBump tx.txid (rate + 1))
  check "card: a fee bump of that spend signs for the same coins" (keyPathSignaturesVerify bump.built.transaction coins)
  need "commit bump" (w.commitFeeBump bump)
  discard (need "confirm" (w.apply (fakeMatch 152 #[bump.built.transaction])))
  check "card: spent, the change is what is left" ((← w.utxos).all (·.card.isNone) && (← w.balance) == (bump.built.changeAmount.getD 0))
  let some entry := (← w.history).find? (·.txid == bump.built.transaction.txid) | throw "no entry"
  check "card: the spend confirmed" (entry.height == 152 && (← w.state).pendingSends.isEmpty)

def aCardPaymentSurvivesAReorg : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let (_, card) ← need "issue" w.issueCard
  let text ← cardText card
  let paid := outsidePayment 0x41 #[(40_000, ← payerScript text 3)]
  discard (need "apply" (w.apply (fakeMatch 150 #[paid])))
  check "card reorg: credited" ((← w.balance) == 190_000 && (← w.cards).map (·.nextIndex) == #[4])
  need "roll back" (w.rollBack 149)
  check "card reorg: the fork takes the payment away" ((← w.balance) == 150_000 && !(← w.history).any (·.txid == paid.txid))
  check "card reorg: its script is still watched" ((← need "watch" w.watchScripts).contains (← payerScript text 3))
  discard (need "apply" (w.apply (fakeMatch 151 #[paid])))
  check "card reorg: found again, once" ((← w.balance) == 190_000 &&
    ((← w.utxos).filter (·.card.isSome)).map (fun u => (u.index, u.height)) == #[(3, 151)])

def aSilentPaymentFromACardCoin : TM Unit := do
  let w ← emptyWallet (← newKeyStore)
  let (_, card) ← need "issue" w.issueCard
  let text ← cardText card
  let script ← payerScript text 4
  let paid := outsidePayment 0x51 #[(150_000, script)]
  discard (need "apply" (w.apply (fakeMatch 150 #[paid])))
  let address ← spRecipient
  let prepared ← need "send" (w.buildSend #[] 2 testChainTip (silentPayments := #[{ amount := 100_000, address }]))
  -- the input's key, derived here: the spend private key from the phrase, plus the card's label, plus the
  -- payment's tweak
  let node ← needE "node" (·.name) (do (← HDKey.ofSeed (BIP39.seed testWords)).derived "m/352'/1'/0'/0'/0")
  let scanNode ← needE "scan node" (·.name) (do (← HDKey.ofSeed (BIP39.seed testWords)).derived "m/352'/1'/0'/1'/0")
  let label ← needE "label" (·.name) (SilentPaymentPairing.labelAt scanNode.privateKey.get! 1)
  let tweak ← needE "tweak" (·.name) (SilentPaymentPairing.codeOutputTweak card 4)
  let secret ← needE "sum" (·.name)
    (do return (← privateAdd (← privateAdd (← secretOf node.privateKey.get!) label) tweak).bytes)
  let input : SilentPaymentSending.Input := { txid := paid.txid, vout := 0, prevoutScriptPubKey := script, privateKey := secret }
  let expected ← needE "derive" (·.name) (SilentPaymentSending.outputScripts [input] [address])
  check "card: a silent payment from a card's coin pays the script BIP352 derives from that coin's key"
    (prepared.built.transaction.outputs.any fun o => o.value == 100_000 && o.scriptPubKey == expected[0]!)
  check "card: and is signed for it" (keyPathSignaturesVerify prepared.built.transaction (← w.utxos))

def cardsInABackup : TM Unit := do
  let keyStore ← newKeyStore
  let w ← fundedWallet keyStore
  check "card backup: a wallet without cards writes version 2" ((← need "export" w.exportBundle).version == 2)
  let (_, card) ← need "issue" w.issueCard
  discard (need "issue" w.issueCard)
  let text ← cardText card
  let paid := outsidePayment 0x61 #[(70_000, ← payerScript text 0), (30_000, ← payerScript text 6)]
  discard (need "apply" (w.apply (fakeMatch 150 #[paid])))
  let backup ← need "export" (w.exportBundle (includeMnemonic := true))
  let (keysText, own) ← ownKeys w
  check "card backup: version 4, with the wallet's keys, the cards and each coin's card"
    (backup.version == 4 && backup.cards == (← w.cards) && backup.silentPaymentAddress == some keysText &&
     backup.cards.all (·.spendKey.isSome) && (backup.utxos.filter (·.card == some 0)).map (·.index) == #[0, 6])
  let decoded ← needE "decode" (·.name) (ImportBundle.decode backup.serialized)
  check "card backup: the file reads back the same" (decoded == backup)
  let imports (b : ImportBundle) (store : Option (KeyStore IO) := none) : TM (Except String Wallet) := do
    let store ← match store with | some s => pure s | none => newKeyStore
    match ← (Wallet.importing b store none pinned).run with
    | .ok restored => return .ok restored
    | .error (.wallet e) => return .error e.description
    | .error e => return .error e.name
  let refusedFor (b : ImportBundle) (reason : String) : TM Bool := do
    return (← imports b).toOption.isNone && (match ← imports b with
      | .error got => got == (WalletError.invalidBundle reason).description
      | .ok _ => false)
  let .ok restored ← imports decoded | throw s!"import: {(← imports decoded).toOption.isNone}"
  check "card backup: the restored wallet has the address, the cards, their cursors and the coins"
    ((← restored.cards) == (← w.cards) && (← restored.cards).map (·.nextIndex) == #[7, 0] && (← restored.balance) == 250_000 &&
     (← restored.state).silentPaymentAddress == some keysText)
  let prepared ← need "send" (restored.buildSend #[{ amount := 240_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "card backup: and spends them" (keyPathSignaturesVerify prepared.built.transaction (← restored.utxos))
  check "card backup: a later payment to the card is found"
    ((← need "watch" restored.watchScripts).contains (← payerScript text 26))
  -- what a bundle may not claim
  let other ← need "other" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0x5A))) 100 0 pinned)
  discard (need "issue" other.issueCard)
  let foreign := (← other.cards)[0]!
  let (foreignKeysText, foreignKeys) ← ownKeys other
  let withCards (f : Array IssuedCard → Array IssuedCard) : ImportBundle := { decoded with cards := f decoded.cards }
  check "card backup: a tweak the phrase does not derive is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with tweak := foreign.tweak }) "card 1 is not this wallet's")
  check "card backup: a spend key the phrase does not derive is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with spendKey := foreign.spendKey }) "card 1's spend key is not this wallet's")
  check "card backup: another card's spend key is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with spendKey := cs[0]!.spendKey }) "the bundle's cards are malformed or repeat")
  check "card backup: a spend key that is no point is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with spendKey := some (ByteArray.mk (Array.replicate 33 0)) }) "the bundle's cards are malformed or repeat")
  check "card backup: a card said to be paid to the wallet's key too, with no key of its own, is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with spendKey := none, plainToo := true }) "the bundle's cards are malformed or repeat")
  check "card backup: another wallet's silent payment address is refused"
    (← refusedFor { decoded with silentPaymentAddress := some foreignKeysText } "the silent payment address is not this wallet's")
  check "card backup: cards without an address are refused"
    (← refusedFor { decoded with silentPaymentAddress := none } "the bundle's cards have no silent payment address")
  check "card backup: an address that is not one is refused"
    (← refusedFor { decoded with silentPaymentAddress := some "tsp1qqnotanaddress" } "the bundle's silent payment address is not a card address of this network")
  let ownAsPlain : Option String := (decoded.silentPaymentAddress.bind fun text => (SilentPaymentAddress.parse text).toOption).bind
    fun own => ({ own with hrp := "tsp" } : SilentPaymentAddress).encoded.toOption
  let plainRefused ← refusedFor { decoded with silentPaymentAddress := ownAsPlain }
    "the bundle's silent payment address is not a card address of this network"
  check "card backup: the wallet's own keys written as a silent payment address are refused"
    (((ownAsPlain.map (·.startsWith "tsp1")) == some true) && plainRefused)
  check "card backup: the address in the backup has the card's prefix"
    ((decoded.silentPaymentAddress.map (·.startsWith "twinnowcard1")) == some true)
  check "card backup: the same card twice is refused"
    (← refusedFor (withCards fun cs => cs.push cs[0]!) "the bundle's cards are malformed or repeat")
  check "card backup: a zero tweak is refused"
    (← refusedFor (withCards fun cs => cs.modify 1 fun c => { c with tweak := ByteArray.mk (Array.replicate 32 0) }) "the bundle's cards are malformed or repeat")
  let cardCoin := (decoded.utxos.find? (·.card.isSome)).get!
  let retouched (f : ImportBundle.UTXO → ImportBundle.UTXO) : ImportBundle :=
    { decoded with utxos := decoded.utxos.map fun u => if u.txid == cardCoin.txid && u.vout == cardCoin.vout then f u else u }
  let name := s!"{cardCoin.txid}:{cardCoin.vout}"
  check "card backup: a coin whose script is not its card's is refused"
    (← refusedFor (retouched fun u => { u with index := u.index + 1 }) s!"utxo {name} scriptPubKey does not match its card")
  check "card backup: a coin of a card the bundle does not list is refused"
    (← refusedFor (retouched fun u => { u with card := some 5 }) s!"utxo {name} names a card the bundle does not list")
  check "card backup: a card's coin on the change chain is refused"
    (← refusedFor (retouched fun u => { u with chain := 1 }) "a card's coin on chain 1")
  check "card backup: a card's coin claimed for the descriptor is refused"
    (← refusedFor (retouched fun u => { u with card := none }) s!"utxo {name} scriptPubKey does not match the descriptor")
  check "card backup: a version 2 file that names a card is refused"
    (match ImportBundle.decode { decoded with version := 2 }.serialized with
     | .error (.wallet (.invalidBundle "a version 2 bundle cannot carry cards")) => true | _ => false)
  check "card backup: a version 3 file whose card has a spend key of its own is refused"
    (match ImportBundle.decode { decoded with version := 3 }.serialized with
     | .error (.wallet (.invalidBundle "a version 3 bundle cannot carry a card's spend key")) => true | _ => false)
  check "card backup: a version this build does not know is refused"
    ((← imports { decoded with version := 5 }).toOption.isNone)
  -- without the phrase the address and the cards are claims: they are watched, and signing holds the address
  -- to the key
  let ordinary := decoded.utxos.filter (·.card.isNone)
  let forged := { decoded with mnemonic := none, utxos := ordinary, silentPaymentAddress := some foreignKeysText }
  let .ok watching ← imports forged (some keyStore) | throw "a bundle without the phrase imports"
  let forgedScript ← scriptUnder foreignKeys decoded.cards[1]! 0
  discard (need "apply" (watching.apply (fakeMatch 160 #[outsidePayment 0x62 #[(500_000, forgedScript)]])))
  check "card backup: a claimed address is watched" ((← watching.balance) == 650_000) s!"{← watching.balance}"
  check "card backup: and a coin paid to an address the key does not derive is not signed for"
    (match ← (watching.buildSend #[{ amount := 600_000, scriptPubKey := p2trDestination }] 2 testChainTip).run with
     | .error (.wallet .accountKeyMismatch) => true | _ => false)
  -- a tweak is not a secret of the wallet's: any tweak under its own address pays a coin its spend key signs for
  let claimedCards := decoded.cards.modify 1 fun c => { c with tweak := foreign.tweak }
  let stranger := { decoded with mnemonic := none, utxos := ordinary, cards := claimedCards }
  let .ok adopting ← imports stranger (some keyStore) | throw "a bundle with a claimed tweak imports"
  let strangerScript ← scriptUnder own claimedCards[1]! 2
  discard (need "apply" (adopting.apply (fakeMatch 160 #[outsidePayment 0x63 #[(500_000, strangerScript)]])))
  let adopted ← need "send" (adopting.buildSend #[{ amount := 600_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "card backup: a claimed tweak under the wallet's own address is watched and its coin spent"
    ((← adopting.balance) == 650_000 && keyPathSignaturesVerify adopted.built.transaction (← adopting.utxos))

def aPhraseAloneFindsItsCards : TM Unit := do
  let w ← emptyWallet (← newKeyStore)
  let mut codes : Array String := #[]
  for _ in [0:3] do
    codes := codes.push (← cardText (← need "issue" w.issueCard).2)
  let paid := outsidePayment 0x71 #[(10_000, ← payerScript codes[2]! 0), (20_000, ← payerScript codes[2]! 3), (30_000, ← payerScript codes[0]! 1)]
  discard (need "apply" (w.apply (fakeMatch 150 #[paid])))
  -- the same phrase on another phone: no wallet file, no backup
  let rebuilt ← emptyWallet (← newKeyStore)
  check "phrase: a rebuilt wallet knows no card" ((← rebuilt.cards).isEmpty)
  discard (need "apply" (rebuilt.apply (fakeMatch 150 #[paid])))
  check "phrase: and so finds none of the payments" ((← rebuilt.balance) == 0)
  check "phrase: it records the first cards it could have issued"
    ((← need "restore" rebuilt.restoreCards) && (← rebuilt.cards).size == Wallet.cardLookahead.toNat)
  check "phrase: they are the cards that were issued, under the same keys"
    (((← rebuilt.cards).extract 0 3).map (fun c => (c.tweak, c.spendKey)) == (← w.cards).map (fun c => (c.tweak, c.spendKey)) &&
     (← rebuilt.state).silentPaymentAddress == (← w.state).silentPaymentAddress)
  check "phrase: not knowing which form each was handed out in, it takes payments to the wallet's own spend key for them too"
    ((← rebuilt.cards).all (fun c => c.plainToo && c.spendKey.isSome) && (← w.cards).all (!·.plainToo))
  discard (need "apply" (rebuilt.apply (fakeMatch 150 #[paid])))
  check "phrase: the block scanned again credits all three payments" ((← rebuilt.balance) == 60_000)
  check "phrase: finding card 2 paid, it looks further" ((← need "restore" rebuilt.restoreCards) && (← rebuilt.cards).size == 23)
  check "phrase: until nothing more is found" (!(← need "restore" rebuilt.restoreCards))
  let prepared ← need "send" (rebuilt.buildSend #[{ amount := 55_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "phrase: the rebuilt wallet spends them" (keyPathSignaturesVerify prepared.built.transaction (← rebuilt.utxos))
  -- a card 0.9.12 handed out paid the wallet's own spend key: the phrase cannot say which cards those were
  let old := outsidePayment 0x72 #[(7_000, ← legacyScript rebuilt 1 5)]
  check "phrase: a card's script in 0.9.12's form is not its script in the code's form"
    ((← legacyScript rebuilt 1 5) != (← payerScript codes[1]! 5))
  discard (need "apply" (rebuilt.apply (fakeMatch 151 #[old])))
  check "phrase: a payment to a card in 0.9.12's form is found by the rebuilt wallet"
    ((← rebuilt.balance) == 67_000 && ((← rebuilt.cards).find? (·.index == 1)).map (·.nextIndex) == some 6)
  discard (need "apply" (w.apply (fakeMatch 151 #[old])))
  check "phrase: the wallet that issued that card as a code does not take it" ((← w.balance) == 60_000)
  let everything ← need "send" (rebuilt.buildSend #[{ amount := 64_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "phrase: the rebuilt wallet spends coins of both forms in one transaction"
    (everything.selected.size == 4 && keyPathSignaturesVerify everything.built.transaction (← rebuilt.utxos))
  check "phrase: a new card takes an index none of them could have had"
    ((← (rebuilt.issueCard).run).toOption.map (·.1) == some 23)
  -- the same search as a restore from a backup runs it: begun before the scan, ended when a round adds none
  let restored ← emptyWallet (← newKeyStore)
  check "restore: before it begins, the wallet wants the cards it could have made"
    ((← restored.wantsMoreCards) && (← restored.cardRestoreFrom).isNone)
  let startsAt := (← restored.state).nextScanHeight
  check "restore: begun, the first cards are recorded and the search is marked from the next height to scan"
    ((← need "begin" restored.beginCardRestore) && (← restored.cards).size == Wallet.cardLookahead.toNat &&
     (← restored.cardRestoreFrom) == some startsAt)
  check "restore: with none of them paid it wants no more" (!(← restored.wantsMoreCards))
  discard (need "apply" (restored.apply (fakeMatch 150 #[paid])))
  check "restore: one of them paid, it wants more, and says so without a key"
    ((← restored.balance) == 60_000 && (← restored.wantsMoreCards))
  let marked ← restored.state
  check "restore: the mark is in the wallet's file, and reads back"
    (match marked.encode.toOption.bind fun t => (WalletState.decode t).toOption with
     | some read => read.cardRestoreFrom == some startsAt && read == marked
     | none => false)
  check "restore: the next round records the cards past the one paid"
    ((← need "restore" restored.restoreCards) && (← restored.cards).size == 23 && !(← restored.wantsMoreCards))
  need "end" restored.endCardRestore
  check "restore: ended, the mark is gone and the cards stay"
    ((← restored.cardRestoreFrom).isNone && (← restored.cards).size == 23 &&
     ((← restored.state).encode.toOption.map fun t => (t.splitOn "cardRestoreFrom").length) == some 1)
  check "restore: a wallet that never restored has no mark in its file"
    (((← w.state).encode.toOption.map fun t => (t.splitOn "cardRestoreFrom").length) == some 1)
  check "restore: a backup does not carry the mark"
    (match ← (restored.exportBundle true).run with
     | .ok bundle => (bundle.serialized.splitOn "cardRestoreFrom").length == 1 && bundle.cards.size == 23
     | .error _ => false)
  -- the same search under a key store that gives up the wallet's secret only to a person: what a sync pass
  -- needs of it, the scan private key, is kept apart while the search lasts
  let (guarded, refused, items) ← guardedKeyStore
  let searching ← emptyWallet guarded
  let searchID := Wallet.cardSearchKeyID searching.id
  check "search key: there is none before a restore begins" (← items.get).isEmpty
  check "search key: beginning keeps the scan private key, and that item alone"
    ((← need "begin" searching.beginCardRestore) && (← items.get).size == 1 &&
     ((← items.get)[searchID]?.map (·.size)) == some 32)
  discard (need "apply" (searching.apply (fakeMatch 150 #[paid])))
  refused.set true
  check "search key: with the secret refused, the next round still records the cards past the one paid"
    ((← need "restore" searching.restoreCards) && (← searching.cards).size == 23)
  check "search key: they are the cards the secret gives" ((← searching.cards) == (← restored.cards))
  check "search key: it issues nothing, which takes the secret"
    ((← (searching.issueCard).run).toOption.isNone && (← searching.cards).size == 23)
  need "end" searching.endCardRestore
  check "search key: the search over, it is removed" (← items.get).isEmpty
  -- a search key that is not this wallet's scan key, or none (a search begun before there was one), is not
  -- a reason to guess: the round waits for the secret
  let (guarded, refused, items) ← guardedKeyStore
  let waiting ← emptyWallet guarded
  discard (need "begin" waiting.beginCardRestore)
  discard (need "apply" (waiting.apply (fakeMatch 150 #[paid])))
  refused.set true
  items.modify (·.insert (Wallet.cardSearchKeyID waiting.id) (ByteArray.mk (Array.replicate 32 7)))
  check "search key: another key is not used, and the round fails with the secret refused"
    ((← (waiting.restoreCards).run).toOption.isNone && (← waiting.cards).size == Wallet.cardLookahead.toNat)
  items.modify (·.erase (Wallet.cardSearchKeyID waiting.id))
  check "search key: without one the round fails the same way"
    ((← (waiting.restoreCards).run).toOption.isNone && (← waiting.cards).size == Wallet.cardLookahead.toNat)
  refused.set false
  check "search key: with the secret, the round records the right cards"
    ((← need "restore" waiting.restoreCards) && (← waiting.cards) == (← restored.cards))

def cardsInTheWalletFile : TM Unit := do
  let w ← fundedWallet (← newKeyStore)
  let (_, card) ← need "issue" w.issueCard
  let text ← cardText card
  discard (need "apply" (w.apply (fakeMatch 150 #[outsidePayment 0x81 #[(40_000, ← payerScript text 2)]])))
  let s ← w.state
  let reads (candidate : WalletState) : Option WalletState := (candidate.encode.toOption.bind fun t => (WalletState.decode t).toOption)
  check "card file: the state reads back the same" (reads s == some s)
  check "card file: a coin of a card the file does not list is damage" ((reads { s with cards := #[] }).isNone)
  check "card file: cards without the address they pay are damage" ((reads { s with silentPaymentAddress := none }).isNone)
  check "card file: an address that is not one is damage" ((reads { s with silentPaymentAddress := some "tsp1qqnotanaddress" }).isNone)
  check "card file: the wallet's keys are kept with the card's prefix" ((s.silentPaymentAddress.map (·.startsWith "twinnowcard1q")) == some true)
  check "card file: a card's spend key is in the file" (((s.encode.toOption.getD "").splitOn "\"spendKey\"").length == 2)
  check "card file: a spend key that is no point is damage"
    ((reads { s with cards := s.cards.map fun c => { c with spendKey := some (ByteArray.mk (Array.replicate 33 0)) } }).isNone)
  check "card file: a card paid to the wallet's key too, with no key of its own, is damage"
    ((reads { s with cards := s.cards.map fun c => { c with spendKey := none, plainToo := true } }).isNone)
  -- the one day cards wrote the keys as a silent payment address: the same keys, read into the card's form
  let own := (← ownKeys w).2
  let rewritten (prefix_ : String) : Option String := ({ own with hrp := prefix_ } : SilentPaymentAddress).encoded.toOption
  check "card file: the address written as a silent payment address is read into the card's form"
    ((rewritten "tsp").isSome && reads { s with silentPaymentAddress := rewritten "tsp" } == some s)
  check "card file: an address with another network's prefix is damage"
    ((reads { s with silentPaymentAddress := rewritten "winnowcard" }).isNone && (reads { s with silentPaymentAddress := rewritten "sp" }).isNone)
  check "card file: a card with a zero tweak is damage"
    ((reads { s with cards := s.cards.map fun c => { c with tweak := ByteArray.mk (Array.replicate 32 0) } }).isNone)
  check "card file: a card with a short tweak is damage"
    ((reads { s with cards := s.cards.map fun c => { c with tweak := c.tweak.extract 0 31 } }).isNone)
  check "card file: the same card twice is damage" ((reads { s with cards := s.cards ++ s.cards }).isNone)
  check "card file: a cursor that leaves no lookahead is damage"
    ((reads { s with cards := s.cards.map fun c => { c with nextIndex := 0x8000_0000 } }).isNone)
  check "card file: a card's coin on the change chain is damage"
    ((reads { s with allUtxos := s.allUtxos.map fun u => if u.card.isSome then { u with chain := .change } else u }).isNone)
  check "card file: a legacy tweak is still refused"
    ((WalletState.decode ((s.encode.toOption.getD "").replace "\"card\":0" "\"card\":0,\"silentPaymentTweak\":\"00\"")).toOption.isNone)

/-- A card's ordinary address, for a payer that reads no card: the card's next unpaid payment. -/
def aCardsOrdinaryAddress : TM Unit := do
  let w ← emptyWallet (← newKeyStore)
  let (_, card) ← need "issue" w.issueCard
  discard (need "issue another" w.issueCard)
  let text ← cardText card
  let addressOf (script : ByteArray) : Option String := AddressDecoder.address script .signet
  let (first, index) ← need "address" (w.nextCardAddress 0)
  check "address: the card's first payment, as its person's code derives it"
    (index == 0 && some first == addressOf (← payerScript text 0) && first.startsWith "tb1p")
  check "address: asked again before it is paid, the same" ((← (w.nextCardAddress 0).run).toOption == some (first, 0))
  check "address: another card's is another" ((← (w.nextCardAddress 1).run).toOption.any (·.1 != first))
  check "address: a card that was not issued has none"
    (match ← (w.nextCardAddress 9).run with | .error (.named "unknownCard") => true | _ => false)
  -- an exchange pays the address: nothing of Winnow's is in the payment
  let script ← needE "the address's script" (·.name) (AddressDecoder.scriptPubKey first .signet)
  discard (need "apply" (w.apply (fakeMatch 150 #[outsidePayment 0xA1 #[(55_000, script)]])))
  check "address: paid from outside, the coin is the card's"
    ((← w.balance) == 55_000 && (← w.utxos).map (fun u => (u.card, u.index)) == #[(some 0, 0)])
  let (second, next) ← need "address" (w.nextCardAddress 0)
  check "address: once paid, it is the next payment's" (next == 1 && second != first && some second == addressOf (← payerScript text 1))
  -- an exchange that kept the first address pays it again
  discard (need "apply" (w.apply (fakeMatch 151 #[outsidePayment 0xA2 #[(5_000, script)]])))
  check "address: paid again at the old address, the payment is found and the address does not go back"
    ((← w.balance) == 60_000 && (← (w.nextCardAddress 0).run).toOption == some (second, 1))
  -- the person's own Winnow, which counts for itself, pays further on
  discard (need "apply" (w.apply (fakeMatch 152 #[outsidePayment 0xA3 #[(1_000, ← payerScript text 3)]])))
  check "address: after their Winnow paid payment 3, it is payment 4's" ((← (w.nextCardAddress 0).run).toOption.map (·.2) == some 4)
  check "address: the other card's has not moved" ((← (w.nextCardAddress 1).run).toOption.map (·.2) == some 0)
  -- more than any two of the three coins hold
  let prepared ← need "send" (w.buildSend #[{ amount := 60_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "address: what was paid to it is spent" (prepared.selected.size == 3 && keyPathSignaturesVerify prepared.built.transaction (← w.utxos))
    s!"{prepared.selected.size} coins"

/-- A wallet file as 0.9.12 wrote it: its card has no spend key of its own, and is paid to the wallet's. The
card keeps paying the same scripts, is handed out again as a code that pays them, and its coins are spent. -/
def aCardFrom0912 : TM Unit := do
  let path ← tempPath "cards-0912-wallet.json"
  let keyStore ← newKeyStore
  let fresh ← emptyWallet keyStore (some path)
  discard (need "issue" fresh.issueCard)
  let now ← fresh.state
  let asWritten : WalletState := { now with cards := now.cards.map fun (c : IssuedCard) => { c with spendKey := none } }
  let some text := asWritten.encode.toOption | throw "encode"
  IO.FS.writeFile path text
  check "0.9.12 file: it names no spend key" ((text.splitOn "spendKey").length == 1 && (text.splitOn "plainToo").length == 1)
  let w ← need "open" (Wallet.open path keyStore pinned)
  let (keysText, own) ← ownKeys w
  check "0.9.12 file: the card is read as one paid to the wallet's own spend key"
    ((← w.cards).map (fun c => (c.index, c.spendKey, c.plainToo)) == #[(0, none, false)])
  let old ← legacyScript w 0 0
  let code ← need "the card, read back" (w.card 0)
  check "0.9.12 file: handed out again, its code carries the wallet's spend key and pays what the old card paid"
    (code.spendKey == own.spendKey && (← payerScript (← cardText code) 0) == old && (← payerScript (← cardText code) 9) == (← legacyScript w 0 9))
  check "0.9.12 file: that code is what a payer makes of the old card"
    ((PersonPayTo.ofCard keysText (hex (← w.cards)[0]!.tweak) .signet).toOption == some (.card (← cardText code)))
  let labelled ← needE "master" (·.name) (HDKey.ofSeed (BIP39.seed testWords)) >>= fun master =>
    needE "the code a new card would have" (·.name) (SilentPaymentPairing.issueCode master 1 "twinnowcard" 0)
  let unlabelled ← need "watch" w.watchScripts
  check "0.9.12 file: its scripts are watched, and those of a code it never handed out are not"
    (unlabelled.contains old && !unlabelled.contains (← payerScript (← cardText labelled) 0))
  discard (need "apply" (w.apply (fakeMatch 150 #[outsidePayment 0x91 #[(90_000, old), (10_000, ← payerScript (← cardText labelled) 0)]])))
  check "0.9.12 file: a payment to the old card is credited, one to the other form is not"
    ((← w.balance) == 90_000 && (← w.cards).map (·.nextIndex) == #[1])
  let prepared ← need "send" (w.buildSend #[{ amount := 80_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  check "0.9.12 file: its coin is spent" (keyPathSignaturesVerify prepared.built.transaction (← w.utxos))
  check "0.9.12 file: its ordinary address is the next payment of the old card"
    ((← (w.nextCardAddress 0).run).toOption == (AddressDecoder.address (← legacyScript w 0 1) .signet).map (·, 1))
  let backup ← need "export" (w.exportBundle (includeMnemonic := true))
  check "0.9.12 file: its backup is the version 0.9.12 wrote" (backup.version == 3 && backup.cards == (← w.cards))
  let restored ← need "import" (Wallet.importing (← needE "decode" (·.name) (ImportBundle.decode backup.serialized)) (← newKeyStore) none pinned)
  check "0.9.12 file: restored from that backup, the card and its coin are there"
    ((← restored.balance) == 90_000 && ((← restored.cards).find? (·.index == 0)).map (fun c => (c.spendKey, c.plainToo)) == some (none, false))
  -- the next card is a code with a spend key of its own, and the backup says so by its version
  let (index, next) ← need "issue the next" w.issueCard
  check "0.9.12 file: the next card has a spend key of its own"
    (index == 1 && next.spendKey != own.spendKey && ((← w.cards).find? (·.index == 1)).bind (·.spendKey) == some next.spendKey)
  check "0.9.12 file: and from then the backup is version 4" ((← need "export" w.exportBundle).version == 4)

/-! ## KeyStoreTests.accountSerialization and the account-key wallet (AccountKeyCustodyTests, signing) -/

def parsesTo (b : ByteArray) (expected : Except KeyStoreError WalletSecret) : Bool :=
  match WalletSecret.parse b, expected with
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def accountSecrets : TM Unit := do
  let words := "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"
  let m ← needE "master" (·.name) (HDKey.ofSeed (BIP39.seed words))
  let key := (← needE "account" (·.name) (BIP86.accountKey m 1 0)).serialized .testnet
  let secret := WalletSecret.accountKey key 0x73c5da0a
  check "secret: account bytes" (secret.serialized == s!"account/1\n73c5da0a\n{key}".toUTF8)
  check "secret: account round trip" (parsesTo secret.serialized (.ok secret))
  check "secret: mnemonic bytes" ((WalletSecret.mnemonic words).serialized == s!"mnemonic\n{words}".toUTF8)
  check "secret: xprv bytes" ((WalletSecret.masterKey key).serialized == s!"xprv\n{key}".toUTF8)
  for (bad, n) in ["account/1", "account/1\n73c5da0a", s!"account/1\n73C5DA0A\n{key}", s!"account/1\n73c5da0\n{key}",
      s!"account/1\n73c5da0a\n{key}\nextra", s!"account/1x\n73c5da0a\n{key}", s!"account/\n73c5da0a\n{key}",
      s!"account/1 \n73c5da0a\n{key}"].zipIdx do
    check s!"secret: malformed {n}" (parsesTo bad.toUTF8 (.error .malformedSecret))
  check "secret: version 2" (parsesTo s!"account/2\n73c5da0a\n{key}".toUTF8 (.error (.unsupportedSecretVersion "account/2")))
  check "secret: version 2, payload not echoed" (parsesTo s!"account/2{key}".toUTF8 (.error (.unsupportedSecretVersion "account/2")))

/-- An account-key wallet signs its own sends and, as a multisig signer, an account's spend. -/
def accountKeyWallet : TM Unit := do
  let ms ← masters
  let accountKey ← accountKey ms[0]!
  let keyStore ← newKeyStore
  let w ← need "create" (Wallet.createFromAccountKey accountKey ms[0]!.fingerprint .signet keyStore none 100 0 pinned)
  let words ← needE "mnemonic" (fun _ => "bip39") (BIP39.mnemonic (ByteArray.mk (Array.replicate 16 0xA1)))
  let fromSeed ← need "create" (Wallet.create .signet (← newKeyStore) none (some (ByteArray.mk (Array.replicate 16 0xA1))) 100 0 pinned)
  check "account wallet: same descriptor as the seed wallet" (w.descriptor.serialized == fromSeed.descriptor.serialized) words
  let signing ← need "signing key" w.multisigSigningKey
  check "account wallet: signing key" (signing.publicKey == accountKey.publicKey && signing.isPrivate)
  let (account, _) ← accountWith
  check "account wallet: signs as a signer" (account.hasSigner signing)
  let wrong ← TestKit.accountKey ms[1]!
  match ← (Wallet.createFromAccountKey wrong.neutered 0 .signet (← newKeyStore) none 100 0 pinned).run with
  | .error (.wallet .accountKeyMismatch) => check "account wallet: public key refused" true
  | _ => check "account wallet: public key refused" false

/-! ## FeeResolutionTests (the pure parts; `livePoolMajority` needs the pool's floor aggregation, not ported) -/

def feeResolution : TM Unit := do
  let r := FeePolicy.resolution (estimated := some 10) (observed := #[5]) (floor := some 200) (peerFloorCap := some 120)
  check "fee: capped floor rate" (r.rate == 120 && r.clampedFloor == some 200)
  let o := FeePolicy.resolution (override := some 250) (floor := some 200) (peerFloorCap := some 120)
  check "fee: override above floor" (o.rate == 250 && o.clampedFloor.isNone)
  let ob := FeePolicy.resolution (observed := #[300]) (floor := some 200) (peerFloorCap := some 120)
  check "fee: observed above floor" (ob.rate == 300 && ob.clampedFloor.isNone)
  check "fee: estimate cannot undercut median" ((FeePolicy.resolution (estimated := some 1) (observed := #[10, 30])).rate == 20)
  check "fee: higher estimate" ((FeePolicy.resolution (estimated := some 40) (observed := #[10, 30])).rate == 40)
  check "fee: override wins" ((FeePolicy.resolution (override := some 1) (estimated := some 40) (observed := #[30])).rate == 1)
  check "fee: preset" ((FeePolicy.resolution .high).rate == 12)
  let nan : Float := 0.0 / 0.0
  let inf : Float := 1.0 / 0.0
  for (rate, n) in [nan, inf, -inf, -1, 0, 10_001].zipIdx do
    let q := FeePolicy.resolution (override := some rate) (estimated := some rate) (observed := #[rate, 7])
      (floor := some rate) (peerFloorCap := some 120)
    check s!"fee: invalid rate {n} falls through" (q.rate == 7 && q.clampedFloor.isNone)
    check s!"fee: invalid rate {n} not accepted" (!FeePolicy.acceptsRate rate)
  let none0 := FeePolicy.resolution .low (floor := some 2_000) (peerFloorCap := some 0)
  check "fee: cap zero" (none0.rate == 2 && none0.clampedFloor == some 2_000)
  check "fee: negative cap is zero" (FeePolicy.resolution .low (floor := some 2_000) (peerFloorCap := some (-5)) == none0)
  let huge := FeePolicy.resolution .low (floor := some 2_000) (peerFloorCap := some 1e9)
  check "fee: huge cap" (huge.rate == 2_000 && huge.clampedFloor.isNone)
  check "fee: uncapped" ((FeePolicy.resolution .low (floor := some 2_000) (peerFloorCap := none)).rate == 2_000)
  check "fee: accepts 1 and 10000" (FeePolicy.acceptsRate 1 && FeePolicy.acceptsRate 10_000)
  let d := FeePolicy.resolution (floor := some 200)
  check "fee: default cap" (d.rate == 120 && d.clampedFloor == some 200)
  check "fee: default uncapped" ((FeePolicy.resolution (floor := some 200) (peerFloorCap := none)).rate == 200)
  check "fee: resolve is uncapped" (FeePolicy.resolve (floor := some 200) == 200)
  check "fee: resolve override" (FeePolicy.resolve (override := some 300) (floor := some 200) == 300)
  check "fee: seat majority, lone peer" (FeePolicy.seatMajorityFloor #[200] 3 == none)
  check "fee: seat majority 2" (FeePolicy.seatMajorityFloor #[2, 200] 3 == some 2)
  check "fee: seat majority 3" (FeePolicy.seatMajorityFloor #[2, 3, 200] 3 == some 3)
  check "fee: one seat" (FeePolicy.seatMajorityFloor #[200] 1 == some 200)
  check "fee: no seats" (FeePolicy.seatMajorityFloor #[] 0 == none)
  check "fee: NaN counts as zero" (FeePolicy.seatMajorityFloor #[nan, 200] 3 == none)
  for badCap in [nan, inf, -inf] do
    let uncappedByNonFinite := FeePolicy.resolution .low (floor := some 2_000) (peerFloorCap := some badCap)
    check "fee: non-finite cap is uncapped" (uncappedByNonFinite.rate == 2_000 && uncappedByNonFinite.clampedFloor.isNone)

/-! ## NestedMultisigTests (upstream d2ca878, #256; the three Ledger cases are in `ledger-test`) -/

def hasText (s t : String) : Bool := (s.splitOn t).length > 1
def sortedNats (xs : Array Nat) : List Nat := xs.toList.mergeSort

/-- Members of a nested test account: the masters, the members' key expressions, the account. -/
structure Family where
  masters : Array HDKey
  members : Array (Array String)
  account : MultisigAccount

/-- The signers' leaf whose keys are exactly these masters', by position. -/
def Family.leafOf (f : Family) (holders : List Nat) : TM SpendPath := do
  let wanted := MultisigAccount.asSet (← holders.toArray.mapM fun h => return (← accountKey f.masters[h]!).publicKey)
  let some position := f.account.signersLeaves.findIdx? fun leaf =>
      MultisigAccount.asSet (leaf.keys.map MultisigAccount.identity) == wanted
    | throw s!"no leaf of {holders}"
  return .signers position

/-- The pairs `holder`'s key takes in the leaves it sits in, signers' or recovery, in tree order. -/
def Family.appearances (f : Family) (holder : Nat) : TM (Array Nat) := do
  let id := (← accountKey f.masters[holder]!).publicKey
  return (f.account.allKeys.filter (MultisigAccount.identity · == id)).filterMap
    (MultisigAccount.appearance? ·.derivation.elements)

/-- Member A holds two keys (a phone and its Ledger, both software here), B and C one each. -/
def nestedFamily (threshold : Int := 2) (recovery : Option RecoveryPlan := none) : TM Family := do
  let ms ← #[0xA1, 0xB2, 0xC3, 0xD4].mapM master
  let keys ← ms.mapM keyExpression
  let members := #[#[keys[0]!, keys[1]!], #[keys[2]!], #[keys[3]!]]
  let d ← need "nested descriptor" (MultisigAccount.makeNestedDescriptor (members.map .all) threshold recovery .signet)
  return { masters := ms, members, account := ← need "nested account" (MultisigAccount.make d .signet) }

/-- Member A is a 2-of-3 account (masters 0, 1 and 2), B and C one key each (3 and 4). -/
def estate (threshold : Int := 2) (recovery : Option RecoveryPlan := none) : TM Family := do
  let ms ← #[0xA1, 0xB2, 0xC3, 0xD4, 0xE5].mapM master
  let keys ← ms.mapM keyExpression
  let members : Array MultisigAccount.Member :=
    #[{ keys := keys.extract 0 3, threshold := 2 }, .all #[keys[3]!], .all #[keys[4]!]]
  let d ← need "estate descriptor" (MultisigAccount.makeNestedDescriptor members threshold recovery .signet)
  return { masters := ms, members := members.map (·.keys), account := ← need "estate account" (MultisigAccount.make d .signet) }

def nfunding (a : MultisigAccount) : TM WalletUTXO := funding a 100_000 .receive 0 100 0x6E

def nspend (a : MultisigAccount) (coin : WalletUTXO) (path : SpendPath := .signers) (tip : UInt32 := 101) : MAM PSBT :=
  a.createSpend #[coin] #[{ amount := 40_000, scriptPubKey := destination }] 0 2 tip path (0.5, 0.5)

/-- The paths among `paths` with their threshold of verified signatures. -/
def finished (a : MultisigAccount) (p : PSBT) (coin : WalletUTXO) (paths : Array SpendPath) : TM (Array SpendPath) :=
  paths.filterM fun path => do return ((← need "ap" (a.approvals p #[coin] path)).size : Int) ≥ a.thresholdOn path

def nestedBuilder : TM Unit := do
  let f ← nestedFamily
  let a := f.account
  check "nested builder: nested" a.isNested
  check "nested builder: three leaves" (a.signersLeaves.size == 3)
  check "nested builder: leaf sizes" (sortedNats (a.signersLeaves.map (·.keys.size)) == [2, 3, 3])
  check "nested builder: each leaf needs every key, sorted" (a.signersLeaves.all fun l => l.threshold == l.keys.size && l.isSorted)
  check "nested builder: four signers, no recovery" (a.signers.size == 4 && a.recovery.isNone)
  check "nested builder: summary" (a.policySummary == "2 of 3 members") a.policySummary
  let some members := a.members | throw "no members"
  check "nested builder: members" (members.threshold == 2 && sortedNats (members.groups.map (·.size)) == [1, 1, 2])
  -- Each key sits in two leaves: on /<0;1>/* first, /<2;3>/* after.
  let mut appearances : Array (ByteArray × Array Nat) := #[]
  for leaf in a.signersLeaves do
    for key in leaf.keys do
      let some n := MultisigAccount.appearance? key.derivation.elements | throw "a key on no pair"
      let id := MultisigAccount.identity key
      appearances := match appearances.findIdx? (·.1 == id) with
        | some j => appearances.modify j fun (k, ns) => (k, ns.push n)
        | none => appearances.push (id, #[n])
  check "nested builder: pairs in turn" (appearances.size == 4 && appearances.all (·.2 == #[0, 1]))
  let text := a.descriptor.serialized
  check "nested builder: text" (text.startsWith "tr(tpub" && hasText text "{{sortedmulti_a(" && hasText text "/<2;3>/*") text
  let again ← need "reparse" (MultisigAccount.parse text .signet)
  check "nested builder: round trip" (again.signersLeaves == a.signersLeaves)
  check "nested builder: same addresses" ((← need "a" (again.address 3 1)) == (← need "a" (a.address 3 1)))
  check "nested builder: includes" (a.includes (← accountKey f.masters[3]!).neutered)
  check "nested builder: hasSigner" (a.hasSigner f.masters[1]!)

def nestedOrderDoesNotMatter : TM Unit := do
  let f ← nestedFamily
  let keys := f.members
  let shuffled := #[keys[2]!, #[keys[0]![1]!, keys[0]![0]!], keys[1]!]
  let other ← need "other" (MultisigAccount.makeNestedDescriptor (shuffled.map .all) 2 none .signet)
  check "nested order: one descriptor" (other.serialized == f.account.descriptor.serialized)
  let flat ← need "flat" (MultisigAccount.makeNestedDescriptor (#[#[keys[0]![0]!], keys[1]!, keys[2]!].map .all) 2 none .signet)
  let plain ← need "plain" (MultisigAccount.makeDescriptor 2 #[keys[0]![0]!, keys[1]![0]!, keys[2]![0]!] none .signet)
  check "nested order: single-key members are the ordinary account" (flat.serialized == plain.serialized)
  check "nested order: not nested" (!(← need "flat account" (MultisigAccount.make flat .signet)).isNested)

def thresholdMember : TM Unit := do
  let e ← estate
  let a := e.account
  check "threshold member: nested, seven leaves" (a.isNested && a.signersLeaves.size == 7)
  check "threshold member: leaf sizes" (sortedNats (a.signersLeaves.map (·.keys.size)) == [2, 3, 3, 3, 3, 3, 3])
  check "threshold member: each leaf needs every key" (a.signersLeaves.all fun l => l.threshold == l.keys.size && l.isSorted)
  check "threshold member: five signers" (a.signers.size == 5 && a.recovery.isNone)
  check "threshold member: summary" (a.policySummary == "2 of 3 members, one of them 2 of 3") a.policySummary
  let some members := a.members | throw "no members"
  check "threshold member: members" (members.threshold == 2 && sortedNats (members.groups.map (·.size)) == [1, 1, 3])
  check "threshold member: thresholds" (sortedNats members.thresholds == [1, 1, 2])
  let some family := members.thresholdGroups[0]? | throw "no threshold group"
  check "threshold member: one threshold group of three" (members.thresholdGroups.size == 1 && members.groups[family]!.size == 3)
  let familyKeys ← (e.masters.extract 0 3).mapM fun m => return (← accountKey m).publicKey
  check "threshold member: the family's keys"
    (MultisigAccount.asSet (members.groups[family]!.map MultisigAccount.identity) == MultisigAccount.asSet familyKeys)
  for pair in [[0, 1], [0, 2], [1, 2]] do
    discard (e.leafOf (pair ++ [3]))
    discard (e.leafOf (pair ++ [4]))
  discard (e.leafOf [3, 4])
  for holder in [0:5] do
    check s!"threshold member: holder {holder} takes four pairs" ((← e.appearances holder) == #[0, 1, 2, 3])
  let again ← need "reparse" (MultisigAccount.parse a.descriptor.serialized .signet)
  check "threshold member: round trip" (again.signersLeaves == a.signersLeaves && again.members == some members)
  check "threshold member: same addresses" ((← need "a" (again.address 2 1)) == (← need "a" (a.address 2 1)))
  check "threshold member: control block depths"
    (sortedNats ((← need "leaves" (a.leaves 0 0)).map (·.controlBlock.path.size)) == [2, 3, 3, 3, 3, 3, 3])

def thresholdOrderDoesNotMatter : TM Unit := do
  let e ← estate
  let keys := e.members
  let shuffled : Array MultisigAccount.Member :=
    #[.all keys[2]!, { keys := #[keys[0]![2]!, keys[0]![0]!, keys[0]![1]!], threshold := 2 }, .all keys[1]!]
  let other ← need "other" (MultisigAccount.makeNestedDescriptor shuffled 2 none .signet)
  check "threshold order: one descriptor" (other.serialized == e.account.descriptor.serialized)
  let whole ← need "whole" (MultisigAccount.makeNestedDescriptor #[{ keys := keys[0]!, threshold := 3 }, .all keys[1]!, .all keys[2]!] 2 none .signet)
  let plainNested ← need "plain nested" (MultisigAccount.makeNestedDescriptor (keys.map .all) 2 none .signet)
  check "threshold order: a member needing every key is the plain nested account" (whole.serialized == plainNested.serialized)
  check "threshold order: three leaves" ((← need "whole account" (MultisigAccount.make whole .signet)).signersLeaves.size == 3)
  let both ← need "both" (do
    MultisigAccount.make (← MultisigAccount.makeNestedDescriptor #[{ keys := keys[0]!, threshold := 2 }, .all keys[1]!] 2 none .signet) .signet)
  check "threshold order: the family and B" (both.signersLeaves.size == 3 && both.policySummary == "2 of 2 members, one of them 2 of 3")
    both.policySummary
  check "threshold order: thresholds" ((both.members.map (·.thresholds)) == some #[2, 1] || (both.members.map (·.thresholds)) == some #[1, 2])

def nestedBuilderRefusals : TM Unit := do
  let pairs ← (Array.range 15).mapM fun i => do keyExpression (← master (0x10 + i.toUInt8))
  let members := (Array.range 7).map fun i => #[pairs[2 * i]!, pairs[2 * i + 1]!]
  refusedWith "nested refusals: 35 leaves" (MultisigAccount.makeNestedDescriptor (members.map .all) 4 none .signet)
    (.invalidDescriptor "these members would make 35 leaves, and an account has at most 32")
  let six ← need "six" (do MultisigAccount.make (← MultisigAccount.makeNestedDescriptor ((members.extract 0 6).map .all) 3 none .signet) .signet)
  check "nested refusals: 3 of 6 pairs, 20 leaves" (six.signersLeaves.size == 20 && (six.members.map (·.threshold)) == some 3)
  let triples : Array MultisigAccount.Member := (Array.range 5).map fun i => { keys := pairs.extract (3 * i) (3 * i + 3), threshold := 2 }
  let threeFamilies ← need "three families" (do
    MultisigAccount.make (← MultisigAccount.makeNestedDescriptor (triples.extract 0 3) 2 none .signet) .signet)
  check "nested refusals: three families, 27 leaves"
    (threeFamilies.signersLeaves.size == 27 && threeFamilies.policySummary == "2 of 3 members, three of them 2 of 3")
    threeFamilies.policySummary
  check "nested refusals: three groups of three" ((threeFamilies.members.map (·.groups.map (·.size))) == some #[3, 3, 3])
  refusedWith "nested refusals: 36 leaves"
    (MultisigAccount.makeNestedDescriptor (triples.extract 0 3) 2 (some (.fewerSigners 1 10)) .signet)
    (.invalidDescriptor "these members would make 36 leaves, and an account has at most 32")
  refusedWith "nested refusals: 270 leaves" (MultisigAccount.makeNestedDescriptor triples 3 none .signet)
    (.invalidDescriptor "these members would make 270 leaves, and an account has at most 32")
  check "nested refusals: leafCount saturates" (MultisigAccount.leafCount (Array.replicate 15 6_435) 8 == MultisigAccount.intMax)
  refusedWith "nested refusals: member threshold above its keys"
    (MultisigAccount.makeNestedDescriptor #[{ keys := pairs.extract 0 3, threshold := 4 }, .all #[pairs[3]!]] 2 none .signet)
    (.invalidDescriptor "a member's threshold must be between one and its number of keys")
  refused "nested refusals: one member alone, one key signing"
    (MultisigAccount.makeNestedDescriptor #[{ keys := pairs.extract 0 3, threshold := 1 }, .all #[pairs[3]!, pairs[4]!]] 1 none .signet)
    (matching := accountError)
  let anyFamily ← need "any family" (do
    MultisigAccount.make (← MultisigAccount.makeNestedDescriptor #[{ keys := pairs.extract 0 3, threshold := 2 }, .all #[pairs[3]!, pairs[4]!]] 1 none .signet) .signet)
  check "nested refusals: one of two members" (anyFamily.signersLeaves.size == 4 && anyFamily.policySummary == "1 of 2 members, one of them 2 of 3")
    anyFamily.policySummary
  let separate ← nestedFamily (recovery := some (.separateKeys 1 #[← keyExpression (← master 0xE5)] 10))
  check "nested refusals: a separate recovery key" ((separate.account.recovery.map (·.keys.size)) == some 1 && separate.account.signersLeaves.size == 3)
  check "nested refusals: four leaves" ((← need "leaves" (separate.account.leaves 0 0)).size == 4)
  let f ← nestedFamily
  refused "nested refusals: a member's key as the separate recovery key"
    (MultisigAccount.makeNestedDescriptor (f.members.map .all) 2 (some (.separateKeys 1 #[f.members[1]![0]!] 10)) .signet) (matching := accountError)
  refused "nested refusals: a key in two members"
    (MultisigAccount.makeNestedDescriptor (#[#[pairs[0]!, pairs[1]!], #[pairs[1]!]].map .all) 1 none .signet) (matching := accountError)
  refused "nested refusals: one member"
    (MultisigAccount.makeNestedDescriptor (#[#[pairs[0]!, pairs[1]!]].map .all) 1 none .signet) (matching := accountError)
  refused "nested refusals: one of three, one-key members"
    (MultisigAccount.makeNestedDescriptor (#[#[pairs[0]!, pairs[1]!], #[pairs[2]!], #[pairs[3]!]].map .all) 1 none .signet) (matching := accountError)
  let anyPair ← need "any pair" (do MultisigAccount.make (← MultisigAccount.makeNestedDescriptor ((members.extract 0 3).map .all) 1 none .signet) .signet)
  check "nested refusals: any one of three pairs" (anyPair.signersLeaves.size == 3 && (anyPair.members.map (·.threshold)) == some 1)
  let everyone ← need "everyone" (do MultisigAccount.make (← MultisigAccount.makeNestedDescriptor ((members.extract 0 2).map .all) 2 none .signet) .signet)
  check "nested refusals: every member is the ordinary account"
    (!everyone.isNested && everyone.threshold == 4 && everyone.signers.size == 4)
  let flat ← need "flat" (MultisigAccount.makeDescriptor 4 (pairs.extract 0 4) none .signet)
  check "nested refusals: the same descriptor" (everyone.descriptor.serialized == flat.serialized)

def nestedAdmissionRefusals : TM Unit := do
  let ms ← #[0xA1, 0xB2, 0xC3].mapM master
  let keys ← ms.mapM bareKeyExpression
  let nums := hex Taproot.unspendableInternalKey
  let k0 := keys[0]!
  let k1 := keys[1]!
  let k2 := keys[2]!
  let good := s!"tr({nums},\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<2;3>/*,{k2}/<0;1>/*)})"
  let a ← need "good" (MultisigAccount.parse good .signet)
  check "nested admission: summary" (a.isNested && a.policySummary == "2 of 2 members, one of them 1 of 2") a.policySummary
  check "nested admission: members"
    ((a.members.map (·.groups.map (·.size))) == some #[1, 2] && (a.members.map (·.thresholds)) == some #[1, 1])
  let shapeless := s!"tr({nums},\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(3,{k0}/<2;3>/*,{k1}/<2;3>/*,{k2}/<0;1>/*)})"
  let odd ← need "shapeless" (MultisigAccount.parse shapeless .signet)
  check "nested admission: not a tree of members" (odd.isNested && odd.members.isNone && odd.policySummary == "2 signing groups")
    odd.policySummary
  let relabelled := "[deadbeef" ++ String.ofList (k0.toList.drop 9)
  let refusedTrees := [
    s!"\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<0;1>/*,{k2}/<0;1>/*)}",
    s!"\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<4;5>/*,{k2}/<0;1>/*)}",
    s!"\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<2;3>/*,{k1}/<2;3>/*)}",
    s!"\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),multi_a(1,{k2}/<0;1>/*)}",
    s!"\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{relabelled}/<2;3>/*,{k2}/<0;1>/*)}",
    s!"\{\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),and_v(v:pk({k2}/<0;1>/*),older(10))},and_v(v:pk({k2}/<2;3>/*),older(20))}",
    s!"\{\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),and_v(v:pk({k2}/<0;1>/*),older(10))},and_v(v:pk({k2}/<2;3>/*),older(10))}",
    s!"\{\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),and_v(v:pk({k2}/<0;1>/*),older(10))},and_v(v:pk({k0}/<4;5>/*),older(10))}"]
  for (tree, n) in refusedTrees.zipIdx do
    refused s!"nested admission: refused {n}" (MultisigAccount.parse s!"tr({nums},{tree})" .signet) (matching := accountError)
  let withRecovery := s!"tr({nums},\{\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<2;3>/*,{k2}/<0;1>/*)},and_v(v:pk({k0}/<4;5>/*),older(10))})"
  let recovering ← need "with recovery" (MultisigAccount.parse withRecovery .signet)
  check "nested admission: a recovery leaf beside two signers' leaves"
    ((recovering.recovery.map (·.blocks)) == some 10 && recovering.signersLeaves.size == 2)
  check "nested admission: leaf kinds" ((← need "leaves" (recovering.leaves 0 0)).map (·.isRecovery) == #[false, false, true])
  let twoLeaves := s!"tr({nums},\{\{sortedmulti_a(2,{k0}/<0;1>/*,{k1}/<0;1>/*),sortedmulti_a(2,{k0}/<2;3>/*,{k2}/<0;1>/*)},\{and_v(v:pk({k0}/<4;5>/*),older(10)),and_v(v:multi_a(2,{k1}/<2;3>/*,{k2}/<2;3>/*),older(10))}})"
  let twice ← need "two recovery leaves" (MultisigAccount.parse twoLeaves .signet)
  check "nested admission: two recovery leaves" (twice.recoveryLeaves.size == 2 && twice.recoveryPaths == #[.recovery, .recovery 1])
  check "nested admission: the second recovery leaf" ((twice.keysOn (.recovery 1)).size == 2 && twice.thresholdOn (.recovery 1) == 2)
  check "nested admission: recovery members"
    ((twice.recoveryMembers.map (·.threshold)) == some 1 && (twice.recoveryMembers.map (·.groups.map (·.size))) == some #[1, 2])
  check "nested admission: every key, no third recovery leaf" (twice.allKeys.size == 7 && (twice.keysOn (.recovery 2)).isEmpty)
  check "nested admission: path text" ((SpendPath.recovery 1).description == "recovery(1)" && (SpendPath.recovery).isRecovery)

def nestedSpends : TM Unit := do
  let f ← nestedFamily
  let a := f.account
  let coin ← nfunding a
  let mut psbt ← need "create" (nspend a coin)
  check "nested spends: three leaves on the input" (psbt.inputs[0]!.tapLeafScripts.size == 3)
  let some changeTree := psbt.outputs.findSome? (·.tapTree) | throw "no change tree"
  let leaves ← need "leaves" (a.leaves 1 0)
  check "nested spends: change tree scripts" (changeTree.map (·.2.2) == (leaves.map (·.script)).reverse)
  check "nested spends: change tree depths" (changeTree.map (·.1.toNat) == (leaves.map (·.controlBlock.path.size)).reverse)
  check "nested spends: depths" (sortedNats (changeTree.map (·.1.toNat)) == [1, 2, 2])
  let ab ← f.leafOf [0, 1, 2]
  let ac ← f.leafOf [0, 1, 3]
  let bc ← f.leafOf [2, 3]
  let ap (p : PSBT) (path : SpendPath) : TM (Array Nat) := need "ap" (a.approvals p #[coin] path)
  psbt ← need "sign 0" (sign a psbt f.masters[0]! #[coin] 101)
  check "nested spends: A's phone on both of A's leaves"
    ((← ap psbt ab).size == 1 && (← ap psbt ac).size == 1 && (← ap psbt bc).isEmpty)
  check "nested spends: nothing finishes" (!psbt.finalize.toBool)
  psbt ← need "sign 1" (sign a psbt f.masters[1]! #[coin] 101)
  check "nested spends: one whole member is one member" ((← ap psbt ab).size == 2 && !psbt.finalize.toBool)
  psbt ← need "sign 2" (sign a psbt f.masters[2]! #[coin] 101)
  check "nested spends: B completes A and B" ((← ap psbt ab).size == 3 && (← ap psbt bc).size == 1)
  let tx ← need "finalize" (finalize a psbt #[coin] 101)
  let w := tx.inputs[0]!.witness
  check "nested spends: three signatures" (w.size == 5 && (w.extract 0 3).all (·.size == 64))
  let receiveLeaves ← need "leaves" (a.leaves 0 0)
  let some abLeaf := receiveLeaves.find? (·.path == ab) | throw "no ab leaf"
  check "nested spends: the A-and-B leaf" (w[3]! == abLeaf.script)
  check "nested spends: its control block" (w[4]!.size == 33 + 32 * abLeaf.controlBlock.path.size)
  check "nested spends: estimate covers it" ((witnessSize w : Int) ≤ (← need "w" (a.witnessBytesPerInput .signers)))
  let mut other ← need "create" (nspend a coin)
  for holder in [2, 3] do other ← need "sign" (sign a other f.masters[holder]! #[coin] 101)
  check "nested spends: B and C" ((← ap other bc) == #[0, 1])
  let second ← need "finalize" (finalize a other #[coin] 101)
  let some bcLeaf := receiveLeaves.find? (·.path == bc) | throw "no bc leaf"
  check "nested spends: B and C's witness" (second.inputs[0]!.witness.size == 4 && second.inputs[0]!.witness[2]! == bcLeaf.script)

def thresholdMemberSpends : TM Unit := do
  let e ← estate
  let a := e.account
  let coin ← nfunding a
  let mut psbt ← need "create" (nspend a coin)
  check "threshold spends: seven leaves on the input" (psbt.inputs[0]!.tapLeafScripts.size == 7)
  let signAs (holder : Nat) (p : PSBT) : TM PSBT := need s!"sign {holder}" (sign a p e.masters[holder]! #[coin] 101)
  psbt ← signAs 0 psbt
  psbt ← signAs 3 psbt
  check "threshold spends: one family key and B finish nothing" ((← finished a psbt coin a.signersPaths).isEmpty && !psbt.finalize.toBool)
  let mut familyOnly ← need "create" (nspend a coin)
  for holder in [0, 1, 2] do familyOnly ← signAs holder familyOnly
  check "threshold spends: the whole family alone finishes nothing"
    ((← finished a familyOnly coin a.signersPaths).isEmpty && !familyOnly.finalize.toBool)
  psbt ← signAs 1 psbt
  let complete ← finished a psbt coin a.signersPaths
  check "threshold spends: exactly the leaf of those keys and B" (complete == #[← e.leafOf [0, 1, 3]])
  let tx ← need "finalize" (finalize a psbt #[coin] 101)
  let w := tx.inputs[0]!.witness
  check "threshold spends: three signatures" (w.size == 5 && (w.extract 0 3).all (·.size == 64))
  let some leaf := (← need "leaves" (a.leaves 0 0)).find? (·.path == complete[0]!) | throw "no leaf"
  check "threshold spends: that leaf's script" (w[3]! == leaf.script)
  check "threshold spends: estimate covers it" ((witnessSize w : Int) ≤ (← need "w" (a.witnessBytesPerInput .signers)))
  let mut generous ← need "create" (nspend a coin)
  for holder in [0, 1, 2, 4] do generous ← signAs holder generous
  check "threshold spends: three leaves could finish" ((← finished a generous coin a.signersPaths).size == 3)
  check "threshold spends: one leaf's three signatures" ((← need "finalize" (finalize a generous #[coin] 101)).inputs[0]!.witness.size == 5)

def fewerMembersRecovery : TM Unit := do
  let e ← estate (recovery := some (.fewerSigners 1 10))
  let a := e.account
  check "fewer members: 7 and 5 leaves" (a.signersLeaves.size == 7 && a.recoveryLeaves.size == 5)
  check "fewer members: every recovery leaf after 10, every key" (a.recoveryLeaves.all fun r => r.blocks == 10 && r.threshold == r.keys.size)
  check "fewer members: recovery leaf sizes" (sortedNats (a.recoveryLeaves.map (·.keys.size)) == [1, 1, 2, 2, 2])
  check "fewer members: leaf kinds"
    ((← need "leaves" (a.leaves 0 0)).map (·.isRecovery) == Array.replicate 7 false ++ Array.replicate 5 true)
  let some members := a.recoveryMembers | throw "no recovery members"
  check "fewer members: recovery members"
    (members.threshold == 1 && members.groups.size == 3 && sortedNats members.thresholds == [1, 1, 2])
  check "fewer members: summary" (a.policySummary == "2 of 3 members, one of them 2 of 3") a.policySummary
  check "fewer members: a family key's pairs" ((← e.appearances 0) == #[0, 1, 2, 3, 4, 5])
  check "fewer members: B's pairs" ((← e.appearances 3) == #[0, 1, 2, 3, 4])
  let again ← need "reparse" (MultisigAccount.parse a.descriptor.serialized .signet)
  check "fewer members: round trip" (again.recoveryLeaves == a.recoveryLeaves && again.recoveryMembers == some members)
  let text := a.descriptor.serialized
  check "fewer members: text" (hasText text "and_v(v:multi_a(2," && hasText text "/<10;11>/*")
  let coin ← nfunding a
  refused "fewer members: no recovery yet" (nspend a coin .recovery) (matching := accountError)
  let recoverySpend : TM PSBT := need "create recovery" (nspend a coin .recovery 109)
  let signAs (holder : Nat) (p : PSBT) : TM PSBT := need s!"sign {holder}" (sign a p e.masters[holder]! #[coin] 109)
  let mut later ← recoverySpend
  check "fewer members: review path" ((← need "review" (a.reviewSpend later #[coin] owned 109)).path == .recovery)
  check "fewer members: twelve leaves on the input" (later.inputs[0]!.tapLeafScripts.size == 12)
  later ← signAs 2 later
  let holding ← a.recoveryPaths.filterM fun path => return !(← need "ap" (a.approvals later #[coin] path)).isEmpty
  check "fewer members: one family key on its two recovery leaves" (holding.size == 2)
  check "fewer members: neither complete" ((← finished a later coin a.recoveryPaths).isEmpty && !later.finalize.toBool)
  later ← signAs 1 later
  let complete ← finished a later coin a.recoveryPaths
  check "fewer members: exactly one recovery leaf" (complete.size == 1 && (a.keysOn complete[0]!).size == 2)
  check "fewer members: no signers' leaf" (← finished a later coin a.signersPaths).isEmpty
  let tx ← need "finalize" (finalize a later #[coin] 109)
  check "fewer members: sequence and witness" (tx.inputs[0]!.sequence == 10 && tx.inputs[0]!.witness.size == 4)
  check "fewer members: estimate covers it"
    ((witnessSize tx.inputs[0]!.witness : Int) ≤ (← need "w" (a.witnessBytesPerInput .recovery)))
  let mut bob ← recoverySpend
  bob ← signAs 3 bob
  let bobFingerprint := e.masters[3]!.fingerprint
  let some bobLeaf := a.recoveryPaths.find? fun path =>
      (a.keysOn path).size == 1 && ((a.keysOn path)[0]!.origin.map (·.fingerprint)) == some bobFingerprint
    | throw "no leaf of B's"
  check "fewer members: B alone recovers" ((← finished a bob coin a.recoveryPaths) == #[bobLeaf])
  check "fewer members: B's witness" ((← need "finalize" (finalize a bob #[coin] 109)).inputs[0]!.witness.size == 3)
  let mut twoMembers ← recoverySpend
  for holder in [3, 4] do twoMembers ← signAs holder twoMembers
  check "fewer members: two members after the delay" ((← finished a twoMembers coin a.signersPaths).size == 1)
  let pair ← estate (recovery := some (.fewerSigners 2 10))
  check "fewer members: two-member recovery"
    (pair.account.recoveryLeaves.size == 7 && (pair.account.recoveryMembers.map (·.threshold)) == some 2)

def nestedSeparateRecovery : TM Unit := do
  let recoveryMaster ← master 0xE5
  let f ← nestedFamily (recovery := some (.separateKeys 1 #[← keyExpression recoveryMaster] 10))
  let a := f.account
  let coin ← nfunding a
  refused "nested recovery: not yet" (nspend a coin .recovery) (matching := accountError)
  let later ← need "create" (nspend a coin .recovery 109)
  check "nested recovery: review path" ((← need "review" (a.reviewSpend later #[coin] owned 109)).path == .recovery)
  let later ← need "sign" (sign a later recoveryMaster #[coin] 109)
  check "nested recovery: approvals" ((← need "ap" (a.approvals later #[coin] .recovery)) == #[0])
  let tx ← need "finalize" (finalize a later #[coin] 109)
  check "nested recovery: sequence and witness" (tx.inputs[0]!.sequence == 10 && tx.inputs[0]!.witness.size == 3)

/-! ## HistoryLedgerTests (upstream d2ca878, #259) -/

def hlTransaction (outpoints : Array Transaction.Outpoint := #[]) (values : Array Int64) : Transaction :=
  { version := 2,
    inputs := outpoints.map fun o => { previousOutput := o, scriptSig := .empty, sequence := 0xFFFF_FFFD },
    outputs := values.zipIdx.map fun (value, position) =>
      { value, scriptPubKey := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 (position + 1).toUInt8) },
    locktime := 0 }

def historyExactFee : TM Unit := do
  let tx := hlTransaction (values := #[40_000, 9_000])
  check "history fee: exact" (HistoryLedger.exactFee 50_000 tx true == some 1_000)
  check "history fee: not every input ours" (HistoryLedger.exactFee 50_000 tx false).isNone
  check "history fee: nothing spent" (HistoryLedger.exactFee 0 tx true).isNone
  check "history fee: inputs below outputs" (HistoryLedger.exactFee 49_000 tx true).isNone

def historyRecord : TM Unit := do
  let tx := hlTransaction #[⟨ByteArray.mk (Array.replicate 32 1), 0⟩] #[40_000, 9_000]
  let block := ByteArray.mk (Array.replicate 32 0xbb)
  let (history, known) := HistoryLedger.record #[] tx tx.txid 500 block 40_000 0 none
  check "history record: appended, not known" (!known && history.size == 1)
  check "history record: height, block, no breakdown"
    (history[0]!.height == 500 && history[0]!.blockHash == some block && history[0]!.outputs.isNone)
  check "history record: bytes" (history[0]!.rawTransaction == some (tx.serialized false))
  check "history record: funding scripts" (history[0]!.fundingScripts == FundingSources.fundingScripts tx)
  let agreeing : HistoryEntry.Outputs :=
    { external := #[{ vout := 0, amount := 40_000, scriptPubKey := tx.outputs[0]!.scriptPubKey }], change := #[1] }
  let (pending, known) := HistoryLedger.record
    #[{ txid := tx.txid, height := 0, received := 9_000, spent := 50_000, fee := some 1_000, outputs := some agreeing }]
    tx tx.txid 501 block 0 50_000 (some 1_000)
  check "history record: a pending entry confirms in place" (known && pending.size == 1)
  check "history record: keeps an agreeing breakdown"
    (pending[0]!.height == 501 && pending[0]!.blockHash == some block && pending[0]!.outputs == some agreeing)
  check "history record: keeps its amounts"
    (pending[0]!.received == 9_000 && pending[0]!.spent == 50_000 && pending[0]!.fee == some 1_000)
  let contradicting : HistoryEntry.Outputs :=
    { external := #[{ vout := 0, amount := 1, scriptPubKey := tx.outputs[0]!.scriptPubKey }] }
  let (imported, _) := HistoryLedger.record
    #[{ txid := tx.txid, height := 0, received := 0, spent := 50_000, outputs := some contradicting }]
    tx tx.txid 501 block 0 50_000 none
  check "history record: contradicted metadata dropped" imported[0]!.outputs.isNone

def historyClassifyOutputs : TM Unit := do
  let tx := hlTransaction (values := #[40_000, 9_000, 0, 5_000])
  let outputs := HistoryLedger.classifyOutputs tx fun script =>
    if script == tx.outputs[1]!.scriptPubKey then some .change
    else if script == tx.outputs[3]!.scriptPubKey then some .receive
    else none
  check "history classify: change" (outputs.change == #[1])
  check "history classify: external, zero-value nobody's"
    (outputs.external == #[{ vout := 0, amount := 40_000, scriptPubKey := tx.outputs[0]!.scriptPubKey }])

def historyRewind : TM Unit := do
  let kept : HistoryEntry := { txid := ByteArray.mk (Array.replicate 32 1), height := 600, received := 1_000, spent := 0,
                               blockHash := some (ByteArray.mk (Array.replicate 32 6)) }
  let spender : HistoryEntry := { txid := ByteArray.mk (Array.replicate 32 2), height := 601, received := 0, spent := 1_000,
                                  blockHash := some (ByteArray.mk (Array.replicate 32 7)) }
  let receive : HistoryEntry := { txid := ByteArray.mk (Array.replicate 32 3), height := 602, received := 2_000, spent := 0 }
  let (history, repended) := HistoryLedger.rewind #[kept, spender, receive] 600
  check "history rewind: the spender re-pends" (repended == #[spender.txid])
  check "history rewind: the receive drops" (history.map (·.txid) == #[kept.txid, spender.txid])
  check "history rewind: below the fork untouched" (history[0]! == kept)
  check "history rewind: pending again"
    (history[1]!.height == 0 && history[1]!.blockHash.isNone && history[1]!.spent == 1_000)
  let (again, repended) := HistoryLedger.rewind history 600
  check "history rewind: a repeat changes nothing" (repended.isEmpty && again == history)

/-! ## Spend records on the account record (upstream d2ca878, #259) -/

def recordWithoutSpendsEncodesAsBefore : TM Unit := do
  let (account, _) ← accountWith
  let coin ← funding account 5_000
  let registration : LedgerRegistration :=
    { policyName := "Household", policyID := ByteArray.mk (Array.replicate 32 1),
      hmac := ByteArray.mk (Array.replicate 32 2), masterFingerprint := 0xF5ACC2FD,
      keyPath := #[0x8000_0057, 0x8000_0001, 0x8000_0000] }
  for (ledger, n) in [(none, "no Ledger"), (some registration, "a Ledger")] do
    let record : MultisigAccountRecord :=
      { id := account.id, name := "Household", descriptor := account.descriptor.serialized,
        createdAtHeight := 100, nextReceiveIndex := 3, nextChangeIndex := 1, allUtxos := #[coin], ledger }
    -- multisig.json as 1cf93fb wrote it: these keys and no others.
    let legacy := obj [("id", some (.str record.id)), ("name", some (.str record.name)),
      ("descriptor", some (.str record.descriptor)), ("createdAtHeight", some (SwiftJSON.ofInt 100)),
      ("nextReceiveIndex", some (SwiftJSON.ofInt 3)), ("nextChangeIndex", some (SwiftJSON.ofInt 1)),
      ("utxos", some (.arr #[coin.toJV])), ("ledger", ledger.map LedgerRegistration.toJV)]
    let old := SwiftJSON.write (.arr #[legacy])
    check s!"spend records: an old record encodes byte for byte ({n})" (SwiftJSON.write (.arr #[record.toJV]) == old)
    check s!"spend records: pretty form too ({n})" (SwiftJSON.writePretty "" record.toJV == SwiftJSON.writePretty "" legacy)
    match SwiftJSON.decodeText old (SwiftJSON.asArray MultisigAccountRecord.ofJV) with
    | .ok #[r] =>
      check s!"spend records: an old file reads with none of them ({n})" (r.history.isEmpty && r.draft.isNone && r.inFlight.isEmpty && r == record)
      check s!"spend records: and writes back the same bytes ({n})" (SwiftJSON.write (.arr #[r.toJV]) == old)
    | _ => check s!"spend records: an old file reads ({n})" false

def spendRecordsRoundTrip : TM Unit := do
  let (account, ms) ← accountWith
  let coin ← funding account 100_000
  let psbt ← need "create" (spend account coin)
  let draft ← needE "draft" (·.name) (MultisigSpendDraft.ofPSBT psbt 100 (some "carol") (some 4))
  let raw ← needE "base64" (fun _ => "base64") (match Base64.decode? draft.psbtBase64 with | some b => .ok b | none => .error ())
  -- Fixed upstream bug: the draft, which the app shares, is BIP174 v0 (PSBT_GLOBAL_UNSIGNED_TX first), not v2.
  check "draft: BIP174 v0 text" (raw.size > 7 && raw.extract 0 5 == ByteArray.mk #[0x70, 0x73, 0x62, 0x74, 0xFF]
    && raw[5]! == 0x01 && raw[6]! == 0x00)
  check "draft: not the v2 text" (draft.psbtBase64 != psbt.base64)
  let tx ← needE "unsigned" (·.name) psbt.unsignedTransaction
  check "draft: txid" (draft.txid.toOption == some tx.txid)
  check "draft: inputs" (draft.inputs.toOption == some #[coin.outpoint])
  check "draft: reads back as the same spend"
    (match draft.psbt with | .ok p => (p.unsignedTransaction.toOption.map (·.txid)) == some tx.txid | .error _ => false)
  let signed ← need "sign" (sign account psbt ms[0]! #[coin])
  let signedDraft ← needE "draft" (·.name) (MultisigSpendDraft.ofPSBT signed 100)
  check "draft: a signed copy keeps its signature in v0"
    (match signedDraft.psbt with
     | .ok p => (account.approvals p #[coin]).toOption == some #[0]
     | .error _ => false)
  let plain : MultisigSpendDraft := { psbtBase64 := "cHNidP8=", createdAtHeight := 7 }
  check "draft: optionals omitted" (SwiftJSON.write plain.toJV == "{\"createdAtHeight\":7,\"psbtBase64\":\"cHNidP8=\"}")
    (SwiftJSON.write plain.toJV)
  let huge : MultisigSpendDraft := { plain with psbtBase64 := String.ofList (List.replicate (MultisigSpendDraft.maximumBytes + 1) 'A') }
  check "draft: too large" (match huge.psbt with | .error (.inl (.invalidBundle _)) => true | _ => false)
  let sent := makeFakeSegwitTx
  let inFlight := InFlightSpend.ofTransaction sent 120
  check "in flight: bytes with the witness" (inFlight.rawTransaction == sent.serialized true && inFlight.txid == sent.txid)
  check "in flight: display-hex txid"
    (match inFlight.toJV with | .obj kvs => SwiftJSON.lookup kvs "txid" == some (.str (displayHex sent.txid)) | _ => false)
  let entry : HistoryEntry := { txid := sent.txid, height := 0, received := 0, spent := 50_000 }
  let record : MultisigAccountRecord :=
    { id := account.id, name := "Household", descriptor := account.descriptor.serialized, createdAtHeight := 100,
      allUtxos := #[coin], history := #[entry], draft := some draft, inFlight := #[inFlight] }
  let text := SwiftJSON.write record.toJV
  check "spend records: keys" (hasText text "\"history\":" && hasText text "\"draft\":" && hasText text "\"inFlight\":")
  check "spend records: round trip" ((SwiftJSON.decodeText text MultisigAccountRecord.ofJV).toOption == some record)
  let mismatched := { inFlight with txid := ByteArray.mk (Array.replicate 32 9) }
  let decodeOne (s : InFlightSpend) := SwiftJSON.decodeText (SwiftJSON.write s.toJV) InFlightSpend.ofJV
  check "in flight: refused unless the bytes are the transaction named"
    (match decodeOne mismatched with | .error e => e == "invalidBundle" | .ok _ => false)
  check "in flight: a short txid is refused"
    (match SwiftJSON.decodeText "{\"txid\":\"abcd\",\"rawTransaction\":\"\",\"broadcastHeight\":1}" InFlightSpend.ofJV with
     | .error e => e == "dataCorrupted" | .ok _ => false)
  check "in flight: too large"
    (match ({ inFlight with rawTransaction := ByteArray.mk (Array.replicate (InFlightSpend.maximumBytes + 1) 0) }).transaction with
     | .error (.inl (.invalidBundle _)) => true | _ => false)
  check "spend records: a record with a bad in-flight spend is refused"
    (match SwiftJSON.decodeText (SwiftJSON.write { record with inFlight := #[mismatched] }.toJV) MultisigAccountRecord.ofJV with
     | .error e => e == "invalidBundle" | .ok _ => false)

/-! ## ImportBundleTests.signers (upstream d2ca878) and the new bundle bounds -/

def bundleSigners : TM Unit := do
  let base : ImportBundle :=
    { network := "signet", lastKnownHeight := 500,
      transactions := #[{ txid := displayHex (ByteArray.mk (Array.replicate 32 0x50)), height := 490, received := 100_000, spent := 0 }] }
  let key ← keyExpression (← master 0xE5)
  let carol : SignerRecord :=
    { id := "carol", kind := .keys, name := "Carol", keys := #[key], addedAt := 1_700_000_000 - SignerRecord.unixEpochOffset }
  let bundle := { base with signers := some #[carol] }
  let text := bundle.serialized
  check "signers: carried" (hasText text "\"signers\"")
  check "signers: addedAt as Date's seconds since 2001" (hasText text "721692800") text
  check "signers: kind as its raw value, no fingerprint" (hasText text "\"keys\"" && !hasText text "masterFingerprint")
  check "signers: decoded" (match ImportBundle.decode text with | .ok b => b.signers == some #[carol] | .error _ => false)
  check "signers: absent from an older file"
    (match ImportBundle.decode base.serialized with | .ok b => b.signers.isNone | .error _ => false)
  let ledger : SignerRecord := { carol with id := "ledger", kind := .ledger, masterFingerprint := some 0xF5ACC2FD }
  check "signers: a Ledger's record round-trips"
    (match ImportBundle.decode { base with signers := some #[ledger] }.serialized with
     | .ok b => b.signers == some #[ledger] | .error _ => false)
  let brokenKeys : List (Array String) :=
    [#[], Array.replicate (SignerRecord.maximumKeysPerSigner + 1) key, #["tpubnonsense"], #[s!"sortedmulti_a(1,{key})"]]
  for (keys, n) in brokenKeys.zipIdx do
    let broken := { base with signers := some #[{ id := "x", kind := .keys, name := "X", keys, addedAt := 0 }] }
    check s!"signers: refused {n}" (match ImportBundle.decode broken.serialized with | .error (.wallet _) => true | _ => false)
  let crowd := { base with signers := some ((Array.range (SignerRecord.maximumSigners + 1)).map fun i =>
    { id := s!"s{i}", kind := .keys, name := s!"S{i}", keys := #[key], addedAt := 0 }) }
  check "signers: a list over the ceiling" (match ImportBundle.decode crowd.serialized with | .error (.wallet _) => true | _ => false)
  check "signers: an unknown network"
    (match ImportBundle.decode { bundle with network := "testnet4" }.serialized with
     | .error (.wallet (.invalidBundle r)) => r == "signers for an unknown network testnet4" | _ => false)
  check "signers: another network's keys" (match ImportBundle.decode { bundle with network := "mainnet" }.serialized with
     | .error (.wallet (.invalidBundle r)) => r == "a signer key does not parse for mainnet" | _ => false)
  check "signers: an empty list is fine anywhere"
    (match ImportBundle.decode { base with network := "testnet4", signers := some #[] }.serialized with | .ok _ => true | _ => false)
  check "signerKey: trims, and refuses a policy or whitespace inside"
    ((MultisigAccount.signerKey s!"  {key}\n" .signet).toBool && !(MultisigAccount.signerKey s!"{key} x" .signet).toBool)
  -- The account bounds: history entries, and a draft's size.
  let (account, _) ← accountWith
  let record : MultisigAccountRecord :=
    { id := account.id, name := "Household", descriptor := account.descriptor.serialized, createdAtHeight := 90 }
  let bigDraft : MultisigSpendDraft := { psbtBase64 := String.ofList (List.replicate (MultisigSpendDraft.maximumBytes + 1) 'A'), createdAtHeight := 1 }
  check "bundle: a draft too large"
    (match ImportBundle.decode { base with vaults := some #[{ record with draft := some bigDraft }] }.serialized with
     | .error (.wallet (.invalidBundle r)) => r == "too many multisig account transactions, or a draft too large" | _ => false)
  let entry : HistoryEntry := { txid := ByteArray.mk (Array.replicate 32 0x44), height := 3, received := 1, spent := 0 }
  let many := Array.replicate (ImportBundle.maximumEntries / 2 + 1) entry
  -- Compact JSON, so that 50,001 entries stay under the 8 MiB byte ceiling, which is checked first.
  let crowded := { base with vaults := some #[{ record with history := many }, { record with history := many }] }
  check "bundle: too many account transactions"
    (match ImportBundle.decode (SwiftJSON.write crowded.toJV) with
     | .error (.wallet (.invalidBundle r)) => r == "too many multisig account transactions, or a draft too large" | _ => false)
  check "bundle: within the bounds"
    (match ImportBundle.decode { base with vaults := some #[{ record with history := #[entry] }] }.serialized with
     | .ok b => (b.vaults.map (·.map (·.history.size))) == some #[1] | _ => false)

/-! ## WalletCursorTests (upstream d2ca878: wallet cursor reservations) -/

def testWallet (storagePath : Option System.FilePath := none) (keyStore : Option (KeyStore IO) := none) : TM Wallet := do
  let ks ← match keyStore with | some k => pure k | none => newKeyStore
  need "create" (Wallet.create .signet ks storagePath (some (ByteArray.mk (Array.replicate 16 0))) 100 0 pinned)

def failed {α} (x : WM α) : IO (Option String) := do
  match ← x.run with | .ok _ => return none | .error e => return some e.name

/-- Replaces the wallet file by a directory, so that every write of it fails. -/
def blockWrites (file : System.FilePath) : IO Unit := do
  IO.FS.removeFile file
  IO.FS.createDir file

def durableReservations : TM Unit := do
  let file ← tempPath "wallet.json"
  let store ← newKeyStore
  let w ← testWallet (some file) (some store)
  need "scan height" (w.recordScanHeight 500)
  need "advance" (w.advanceCursors (some 12) (some 8))
  let scripts ← need "watch" w.watchScripts
  for (chain, cursor) in [(AddressChain.receive, (12 : UInt32)), (.change, 8)] do
    let mut all := true
    for i in [0:(cursor + Wallet.gapLimit).toNat] do
      all := all && scripts.contains (← need "spk" (w.scriptPubKey chain i.toUInt32))
    check s!"cursors: every reserved {repr chain} address and its lookahead is watched" all
  let reopened ← need "open" (Wallet.open file store)
  check "cursors: reopened keeps both cursors and the scan height"
    ((← reopened.nextReceiveIndex) == 12 && (← reopened.nextChangeIndex) == 8 && (← reopened.nextScanHeight) == 500)
  check "cursors: the next fresh address is past the reservation"
    ((← need "fresh" reopened.freshReceiveAddress) == (← need "address" (w.address .receive 12)))
  let bundle ← need "export" reopened.exportBundle
  let restored ← need "import" (Wallet.importing bundle (← newKeyStore))
  check "cursors: a restored backup reissues no reserved address"
    ((← restored.nextReceiveIndex) == 13 && (← restored.nextChangeIndex) == 8 && (← restored.nextScanHeight) == 500)

def monotonicNoOp : TM Unit := do
  let file ← tempPath "wallet.json"
  let w ← testWallet (some file)
  need "advance" (w.advanceCursors (some 4) (some 9))
  blockWrites file
  -- a no-op works even when writing would fail
  check "cursors: omitted cursors write nothing" (← failed (w.advanceCursors)).isNone
  check "cursors: equal and lower cursors write nothing" (← failed (w.advanceCursors (some 4) (some 2))).isNone
  check "cursors: neither chain rewinds" ((← w.nextReceiveIndex) == 4 && (← w.nextChangeIndex) == 9)

def atomicFailure : TM Unit := do
  let file ← tempPath "wallet.json"
  let store ← newKeyStore
  let w ← testWallet (some file) (some store)
  let previous ← IO.FS.readBinFile file
  blockWrites file
  check "cursors: a failed write throws" (← failed (w.advanceCursors (some 12) (some 8))).isSome
  check "cursors: a failed write moves neither cursor" ((← w.nextReceiveIndex) == 0 && (← w.nextChangeIndex) == 0)
  IO.FS.removeDir file
  IO.FS.writeBinFile file previous
  let reopened ← need "open" (Wallet.open file store)
  check "cursors: the file kept the old cursors" ((← reopened.nextReceiveIndex) == 0 && (← reopened.nextChangeIndex) == 0)
  need "retry" (w.advanceCursors (some 12) (some 8))
  let retried ← need "open" (Wallet.open file store)
  check "cursors: the reservation can be retried" ((← retried.nextReceiveIndex) == 12 && (← retried.nextChangeIndex) == 8)

def invalidCursor : TM Unit := do
  for cursor in [HDKey.hardenedOffset - Wallet.gapLimit + 1, HDKey.hardenedOffset, (0xFFFF_FFFF : UInt32)] do
    let w ← testWallet
    let r1 ← failed (w.advanceCursors (some 3) (some cursor))
    check s!"cursors: change cursor {cursor} is invalidPath" (r1 == some "invalidPath") s!"{r1}"
    check s!"cursors: change cursor {cursor} changes nothing" ((← w.nextReceiveIndex) == 0 && (← w.nextChangeIndex) == 0)
    let r2 ← failed (w.advanceCursors (some cursor) (some 3))
    check s!"cursors: receive cursor {cursor} is invalidPath" (r2 == some "invalidPath") s!"{r2}"
    check s!"cursors: receive cursor {cursor} changes nothing" ((← w.nextReceiveIndex) == 0 && (← w.nextChangeIndex) == 0)

def concurrentReservations : TM Unit := do
  let w ← testWallet
  let tasks ← (List.range 20).mapM fun i =>
    let index : UInt32 := (i + 1).toUInt32
    IO.asTask (prio := .dedicated) (failed (w.advanceCursors (some index) (some (21 - index))))
  let results ← (tasks.mapM fun t => IO.ofExcept t.get : IO (List (Option String)))
  check "cursors: every concurrent reservation succeeds" (results.all (·.isNone))
  check "cursors: concurrent reservations keep each chain's highest cursor"
    ((← w.nextReceiveIndex) == 20 && (← w.nextChangeIndex) == 20)

def cursorPastTheWindowIsDamage : TM Unit := do
  let file ← tempPath "wallet.json"
  let store ← newKeyStore
  let w ← testWallet (some file) (some store)
  need "advance" (w.advanceCursors (some 3))
  let json : Lean.Json ← match Lean.Json.parse (← IO.FS.readFile file) with
    | .ok j => pure j | .error e => throw s!"wallet.json: {e}"
  IO.FS.writeFile file (json.setObjVal! "nextReceiveIndex" (0xFFFF_FFFF : Nat)).compress
  check "cursors: a state file past the gap-limit window does not open" (← failed (Wallet.open file store)).isSome
  let edge := HDKey.hardenedOffset - Wallet.gapLimit
  IO.FS.writeFile file (json.setObjVal! "nextReceiveIndex" edge.toNat).compress
  let reopened ← need "open" (Wallet.open file store)
  check "cursors: the window's last cursor opens" ((← reopened.nextReceiveIndex) == edge)

/-! ## What a reviewed send authorizes (`Wallet/SendAuthorization.lean`)

The check between a review and a signature (SEC-007, SEC-018), case by case. What it accepts in general is
proved (`Winnow.Proofs.Spend.authorizesTransaction_iff`); these are the cases a person would name. -/

def sendAuthorization : TM Unit := do
  let script (b : UInt8) : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 b)
  let outpoint (b : UInt8) (vout : UInt32) : Transaction.Outpoint := ⟨ByteArray.mk (Array.replicate 32 b), vout⟩
  let input (o : Transaction.Outpoint) : Transaction.Input := { previousOutput := o, scriptSig := .empty, sequence := 0xFFFF_FFFD }
  let pay (amount : Int64) (b : UInt8) : Payment := { amount, scriptPubKey := script b }
  let out (amount : Int64) (b : UInt8) : Transaction.Output := { value := amount, scriptPubKey := script b }
  let coins := #[outpoint 0x11 0, outpoint 0x22 3]
  let reviewed : ReviewedSend :=
    { payments := #[pay 60_000 0xA0, pay 60_000 0xA0, pay 5_000 0xB0], fee := 1_000, changeAmount := some 24_000,
      selected := coins, change := some (pay 24_000 0xC0) }
  let tx (outputs : Array Transaction.Output) (inputs := coins) : Transaction :=
    { version := 2, locktime := 0, inputs := inputs.map input, outputs }
  let outputs := #[out 60_000 0xA0, out 60_000 0xA0, out 5_000 0xB0, out 24_000 0xC0]
  let accepts (t : Transaction) (fee : Int64 := 1_000) (change : Option Int64 := some 24_000) (r := reviewed)
      (resolved : Array Payment := #[]) := r.authorizesTransaction t fee change resolved
  check "the reviewed send" (accepts (tx outputs))
  check "its outputs in another order" (accepts (tx #[out 24_000 0xC0, out 5_000 0xB0, out 60_000 0xA0, out 60_000 0xA0]))
  check "another fee: refused" (!accepts (tx outputs) (fee := 1_001))
  check "another change amount: refused" (!accepts (tx outputs) (change := some 23_999))
  check "no change amount: refused" (!accepts (tx outputs) (change := none))
  check "the coins in another order: refused" (!accepts (tx outputs (inputs := coins.reverse)))
  check "another coin: refused" (!accepts (tx outputs (inputs := #[outpoint 0x11 0, outpoint 0x22 4])))
  check "a coin more: refused" (!accepts (tx outputs (inputs := coins.push (outpoint 0x33 0))))
  check "a coin fewer: refused" (!accepts (tx outputs (inputs := #[outpoint 0x11 0])))
  check "a payment redirected: refused" (!accepts (tx #[out 60_000 0xA0, out 60_000 0xA1, out 5_000 0xB0, out 24_000 0xC0]))
  check "a payment reduced: refused" (!accepts (tx #[out 60_000 0xA0, out 59_999 0xA0, out 5_000 0xB0, out 24_000 0xC0]))
  check "one of two equal payments left out: refused" (!accepts (tx #[out 60_000 0xA0, out 5_000 0xB0, out 24_000 0xC0]))
  check "two equal payments merged into one: refused" (!accepts (tx #[out 120_000 0xA0, out 5_000 0xB0, out 24_000 0xC0]))
  check "an output added: refused" (!accepts (tx (outputs.push (out 1 0xD0))))
  check "the change to another script: refused" (!accepts (tx #[out 60_000 0xA0, out 60_000 0xA0, out 5_000 0xB0, out 24_000 0xC1]))
  check "no outputs: refused" (!accepts (tx #[]))
  -- a send with no change
  let exact : ReviewedSend := { reviewed with changeAmount := none, change := none, fee := 25_000 }
  let withoutChange := #[out 60_000 0xA0, out 60_000 0xA0, out 5_000 0xB0]
  check "a send with no change" (accepts (tx withoutChange) (fee := 25_000) (change := none) (r := exact))
  check "a change output where none was reviewed: refused" (!accepts (tx outputs) (fee := 25_000) (change := none) (r := exact))
  check "a change payment reviewed with no change amount: refused"
    (!accepts (tx outputs) (change := none) (r := { reviewed with changeAmount := none }))
  check "a change amount reviewed with no change payment: refused"
    (!accepts (tx withoutChange) (fee := 25_000) (change := some 24_000) (r := { exact with changeAmount := some 24_000 }))
  -- silent payments: the wallet hands over the scripts it derived, one per reviewed amount, in order
  let silent : ReviewedSend := { exact with payments := #[pay 5_000 0xB0], silentAmounts := #[60_000, 61_000], fee := 9_000 }
  let resolved := #[pay 60_000 0xE1, pay 61_000 0xE2]
  let silentOutputs := #[out 5_000 0xB0, out 60_000 0xE1, out 61_000 0xE2]
  check "silent payments at the scripts the wallet derived"
    (accepts (tx silentOutputs) (fee := 9_000) (change := none) (r := silent) (resolved := resolved))
  check "none resolved: refused" (!accepts (tx silentOutputs) (fee := 9_000) (change := none) (r := silent))
  check "one resolved for another amount: refused"
    (!accepts (tx silentOutputs) (fee := 9_000) (change := none) (r := silent) (resolved := #[pay 60_000 0xE1, pay 60_999 0xE2]))
  check "resolved in another order: refused"
    (!accepts (tx silentOutputs) (fee := 9_000) (change := none) (r := silent) (resolved := resolved.reverse))
  check "a silent output paid elsewhere than resolved: refused"
    (!accepts (tx #[out 5_000 0xB0, out 60_000 0xE1, out 61_000 0xE3]) (fee := 9_000) (change := none) (r := silent)
      (resolved := resolved))

/-! ## Coin selection adds up (`Wallet/CoinSelection.lean`)

The fee is `⌈vsize · rate / 1000⌉` in whole numbers, and what is selected is the payments, the fee and the
change. That it adds up for every input is proved (`Winnow.Proofs.Selection.select_conserves`); here are the
numbers a person can check by hand, and a sweep. A one-input, two-output P2TR spend is 154 vbytes. -/

instance : Describe CoinSelectionError := ⟨(·.name), fun e => s!"{e.name}: {e.description}"⟩

def coinSelection : TM Unit := do
  let script (b : UInt8) : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 b)
  let coin (amount : Int64) (b : UInt8) : WalletUTXO :=
    { txid := ByteArray.mk (Array.replicate 32 b), vout := 0, amount, scriptPubKey := script 0x01, chain := .receive,
      index := 0, height := 100 }
  let pay (amount : Int64) : Payment := { amount, scriptPubKey := script 0xA0 }
  let change := script 0xC0
  let pick (coins : Array WalletUTXO) (payments : Array Payment) (rate : Float) :=
    CoinSelection.select coins payments change rate
  let adds (s : Selection) (payments : Array Payment) : Bool :=
    s.selected.foldl (fun t u => t + u.amount.toInt) 0 ==
      payments.foldl (fun t p => t + p.amount.toInt) 0 + s.fee.toInt + (s.changeAmount.map (·.toInt)).getD 0
  check "a rate as sat/kvB: 2 → 2000, 1.1 → 1100, 0.07 → 70, 1.0005 → 1001"
    (CoinSelection.satPerKvB 2 == 2000 && CoinSelection.satPerKvB 1.1 == 1100 && CoinSelection.satPerKvB 0.07 == 70 &&
      CoinSelection.satPerKvB 1.0005 == 1001 && CoinSelection.satPerKvB 10_000 == 10_000_000)
  check "a fee is rounded up to a whole sat: 154 vB at 1.1 sat/vB is 170, at 1 is 154, 1 vB at 0.001 is 1"
    (CoinSelection.feeAt 154 1100 == 170 && CoinSelection.feeAt 154 1000 == 154 && CoinSelection.feeAt 1 1 == 1 &&
      CoinSelection.feeAt 0 5000 == 0)
  let one ← needE "one coin, 2 sat/vB" (·.name) (pick #[coin 100_000 0x11] #[pay 60_000] 2)
  check "one coin of 100,000 paying 60,000 at 2 sat/vB: fee 308, change 39,692"
    (one.selected.size == 1 && one.fee == 308 && one.changeAmount == some 39_692 && adds one #[pay 60_000])
  let fractional ← needE "1.1 sat/vB" (·.name) (pick #[coin 100_000 0x11] #[pay 60_000] 1.1)
  check "at 1.1 sat/vB: fee 170" (fractional.fee == 170 && fractional.changeAmount == some 39_830)
  -- change below dust (330 for P2TR) goes to the fee: 60,000 + 154 + 300 leaves 300 over
  let tight ← needE "no change" (·.name) (pick #[coin 60_454 0x11] #[pay 60_000] 1)
  check "change that would be dust is left to the fee: fee 454, no change"
    (tight.fee == 454 && tight.changeAmount.isNone && adds tight #[pay 60_000])
  let largest ← needE "largest first" (·.name)
    (pick #[coin 10_000 0x11, coin 70_000 0x22, coin 30_000 0x33] #[pay 60_000] 1)
  check "the largest coin first, and no more coins than are needed"
    (largest.selected.map (·.amount) == #[70_000] && adds largest #[pay 60_000])
  let two ← needE "two coins" (·.name) (pick #[coin 10_000 0x11, coin 70_000 0x22, coin 30_000 0x33] #[pay 80_000] 1)
  check "two coins when one does not cover it" (two.selected.map (·.amount) == #[70_000, 30_000] && adds two #[pay 80_000])
  refused "more than the wallet holds" (pick #[coin 10_000 0x11] #[pay 60_000] 1) "insufficientFunds"
  refused "a payment that is dust" (pick #[coin 10_000 0x11] #[pay 329] 1) "dustOutput"
  refused "a rate of zero" (pick #[coin 10_000 0x11] #[pay 5_000] 0) "invalidFeeRate"
  refused "a rate above 10,000 sat/vB" (pick #[coin 10_000 0x11] #[pay 5_000] 10_001) "invalidFeeRate"
  refused "no coins" (pick #[] #[pay 5_000] 1) "noUTXOs"
  -- a sweep: whatever is selected is the payments, the fee and the change, and the fee is the rate's
  let mut swept := 0
  let mut bad := 0
  for amount in [1_000, 5_000, 20_001, 60_000, 123_456, 250_000] do
    for milli in [1000, 1001, 1100, 2500, 7919, 33_333, 250_000] do
      for coins in [#[coin 300_000 0x11], #[coin 50_000 0x11, coin 40_000 0x22, coin 200_000 0x33],
                    #[coin 9_000 0x11, coin 9_000 0x22, coin 9_000 0x33, coin 9_000 0x44]] do
        let payments := #[pay amount, pay 700]
        match pick coins payments (milli.toFloat / 1000) with
        | .ok s =>
          swept := swept + 1
          let outputs : Array Transaction.Output := (payments.map fun p => { value := p.amount, scriptPubKey := p.scriptPubKey }) ++
            (if s.changeAmount.isSome then #[{ value := 0, scriptPubKey := change }] else #[])
          let exact := CoinSelection.feeAt (TransactionBuilder.signedVSize s.selected.size outputs) milli
          unless adds s payments && (if s.changeAmount.isSome then s.fee.toInt == exact else s.fee.toInt ≥ exact) do
            bad := bad + 1
        | .error _ => pure ()
  check s!"a sweep of {swept} selections: each adds up, at the rate asked for" (bad == 0 && swept ≥ 60) s!"{bad} bad of {swept}"

def spendReviewBoundaries : TM Unit := do
  let (account, ms) ← accountWith
  let exprs ← ms.mapM keyExpression
  let recAccount ← need "rec10" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 2 exprs (some (.fewerSigners 1 10)) .signet) .signet)
  let rec1Account ← need "rec1" (do
    MultisigAccount.make (← MultisigAccount.makeDescriptor 2 exprs (some (.fewerSigners 1 1)) .signet) .signet)
  let utxo ← funding account 100_000
  let recCoin ← funding recAccount 100_000 (height := 100)
  let rec1Coin ← funding rec1Account 100_000 (height := 100)

  -- Recovery unlock & unlock-height boundaries (unconfirmed, chainTip == height, chainTip < height, 2^32 - 1 vs 2^32)
  check "recovery: ordinary account without recovery never unlocks" (!account.isUnlockedForRecovery utxo testChainTip)
  check "recovery: unconfirmed coin is neither unlocked nor given an unlock height"
    (!recAccount.isUnlockedForRecovery { recCoin with height := 0 } 200 &&
     (recAccount.recoveryUnlockHeight { recCoin with height := 0 }).isNone)
  check "recovery: 1-block lock unlocks at coin height, never before coin height"
    (rec1Account.isUnlockedForRecovery rec1Coin 100 && !rec1Account.isUnlockedForRecovery rec1Coin 99)
  check "recovery: unlock height accepts UInt32.max and refuses 2^32 overflow"
    (recAccount.recoveryUnlockHeight { recCoin with height := 0xFFFF_FFFF - 10 } == some 0xFFFF_FFFF &&
     (recAccount.recoveryUnlockHeight { recCoin with height := 0xFFFF_FFFF - 9 }).isNone)

  let unconfCoin := { recCoin with height := 0 }
  let recPsbtBase ← need "rec spend" (tspend recAccount unconfCoin 200 .signers)
  let recPsbtUnconf := recPsbtBase.modifyInput 0 (·.setSequence (some 10))
  refusedWith "recovery: unconfirmed coin refuses with once-it-confirms message"
    (recAccount.reviewSpend recPsbtUnconf #[unconfCoin] owned 200)
    (.invalidSpend "input 1 unlocks for recovery only once it confirms")

  -- PSBT output builder & global txVersion helper
  let mkOut (amt : Int64) (spk : ByteArray) : PSBT.Output :=
    ⟨#[PSBT.KeyValue.make PSBT.OutType.amount .empty (i64LE amt),
       PSBT.KeyValue.make PSBT.OutType.script .empty spk]⟩
  let setWitnessAmount (i : PSBT.Input) (amt : Int64) (spk : ByteArray) : PSBT.Input :=
    i.set (PSBT.KeyValue.make PSBT.InType.witnessUTXO .empty (Wire.appendVarData (i64LE amt) spk))
  let setTxVer (p : PSBT) (v : Int32) : PSBT :=
    { p with globals := PSBT.setPair p.globals (PSBT.KeyValue.make PSBT.GlobalType.txVersion .empty (i32LE v)) }

  let basePsbt ← need "base spend" (spend account utxo)

  -- Exact 10% fee ceiling (10,000 of 100,000 accepted; 10,001 refused) and zero-fee (total == inputTotal) accepted
  let exact10Pct := { basePsbt with outputs := #[mkOut 90_000 destination] }
  let over10Pct := { basePsbt with outputs := #[mkOut 89_999 destination] }
  let zeroFee := { basePsbt with outputs := #[mkOut 100_000 destination] }
  check "fee ceiling: exact 10% fee is accepted"
    ((← need "10%" (account.reviewSpend exact10Pct #[utxo] #[] testChainTip)).fee == 10_000)
  refusedWith "fee ceiling: 1 sat over 10% is refused"
    (account.reviewSpend over10Pct #[utxo] #[] testChainTip)
    (.invalidSpend "the 10001-sat fee exceeds the 10% safety limit for these inputs")
  check "fee ceiling: zero-fee spend (outputTotal == inputTotal) is accepted"
    ((← need "0-fee" (account.reviewSpend zeroFee #[utxo] #[] testChainTip)).fee == 0)

  -- Leaf tampering in `sameLeaves` (script changed, controlBlock parity flipped, leafVersion changed)
  let origLeaves := basePsbt.inputs[0]!.tapLeafScripts
  let leaf0 := origLeaves[0]!
  let badScriptPsbt := basePsbt.modifyInput 0 (·.setTapLeafScripts #[{ leaf0 with script := leaf0.script.push 0x51 }])
  let badCbPsbt := basePsbt.modifyInput 0 (·.setTapLeafScripts
    #[{ leaf0 with controlBlock := { leaf0.controlBlock with outputKeyParity := !leaf0.controlBlock.outputKeyParity } }])
  let badVerPsbt := basePsbt.modifyInput 0 (·.setTapLeafScripts #[{ leaf0 with leafVersion := 0xC2 }])
  for (label, tampered) in [("script", badScriptPsbt), ("controlBlock", badCbPsbt), ("leafVersion", badVerPsbt)] do
    refusedWith s!"sameLeaves: tampered {label} is refused"
      (account.reviewSpend tampered #[utxo] owned testChainTip)
      (.invalidSpend "input 1 changes the spending policy")

  -- Input checks: missing witnessUTXO, zero-amount coin, exact coinbase maturity height, and maxMoney boundaries
  let missingWitness := basePsbt.modifyInput 0 (·.remove PSBT.InType.witnessUTXO)
  refusedWith "input: missing witnessUTXO is refused"
    (account.reviewSpend missingWitness #[utxo] owned testChainTip)
    (.invalidSpend "input 1 has the wrong amount or locking script")

  let zeroCoin := { utxo with amount := 0 }
  let zeroInPsbt := { (basePsbt.modifyInput 0 (setWitnessAmount · 0 utxo.scriptPubKey)) with outputs := #[mkOut 1 destination] }
  refusedWith "input: zero-satoshi coin is refused"
    (account.reviewSpend zeroInPsbt #[zeroCoin] #[] testChainTip)
    (.invalidSpend "input 1 has the wrong amount or locking script")

  let exactMatureHeight := testChainTip - Wallet.coinbaseMaturity + 1
  let exactMature := { utxo with isCoinbase := true, height := exactMatureHeight }
  let oneShort := { utxo with isCoinbase := true, height := exactMatureHeight + 1 }
  check "coinbase: exact maturity block (height + 99 == tip) is accepted"
    (account.reviewSpend basePsbt #[exactMature] owned testChainTip).isOk
  refusedWith "coinbase: 1 block short of maturity is refused"
    (account.reviewSpend basePsbt #[oneShort] owned testChainTip)
    (.invalidSpend "input 1 spends a coinbase that matures in 1 blocks")

  let maxSats := Int64.ofInt MultisigAccount.maxMoney
  let overMaxSats := Int64.ofInt (MultisigAccount.maxMoney + 1)
  let maxCoin := { utxo with amount := maxSats }
  let maxPsbt := { (basePsbt.modifyInput 0 (setWitnessAmount · maxSats utxo.scriptPubKey)) with
                   outputs := #[mkOut maxSats destination] }
  check "supply: exact maxMoney input and output are accepted"
    ((← need "maxMoney" (account.reviewSpend maxPsbt #[maxCoin] #[] testChainTip)).inputTotal == maxSats)

  let overMaxCoin := { utxo with amount := overMaxSats }
  let overMaxInPsbt := { (basePsbt.modifyInput 0 (setWitnessAmount · overMaxSats utxo.scriptPubKey)) with
                         outputs := #[mkOut maxSats destination] }
  refusedWith "supply: single input over maxMoney is refused"
    (account.reviewSpend overMaxInPsbt #[overMaxCoin] #[] testChainTip)
    (.invalidSpend "input 1 has the wrong amount or locking script")

  let utxo2 ← funding account 1 (index := 1) (txidByte := 0x5B)
  let twoInputsTx : Transaction :=
    { version := 2, locktime := 0
      inputs := #[{ previousOutput := maxCoin.outpoint, scriptSig := .empty, sequence := 0xFFFF_FFFD },
                  { previousOutput := utxo2.outpoint, scriptSig := .empty, sequence := 0xFFFF_FFFD }]
      outputs := #[{ value := maxSats, scriptPubKey := destination }] }
  let twoInPsbt ← need "psbt2" (MultisigAccount.lift (·.name) (PSBT.create twoInputsTx
    #[{ spentOutput := { amount := maxSats, scriptPubKey := maxCoin.scriptPubKey } },
      { spentOutput := { amount := 1, scriptPubKey := utxo2.scriptPubKey } }]
    #[{}]))
  let leaves0 ← need "l0" (account.leaves 0 0)
  let leaves1 ← need "l1" (account.leaves 0 1)
  let attach (p : PSBT) (k : Nat) (ls : Array MultisigAccount.Leaf) : PSBT :=
    p.modifyInput k fun i =>
      (i.setTapInternalKey (ls[0]?.map (·.internalKey))).setTapLeafScripts
        (ls.map fun l => { controlBlock := l.controlBlock, script := l.script, leafVersion := l.version })
  let twoInPsbt := attach (attach twoInPsbt 0 leaves0) 1 leaves1
  refusedWith "supply: sum of inputs exceeding maxMoney is refused"
    (account.reviewSpend twoInPsbt #[maxCoin, utxo2] #[] testChainTip)
    (.invalidSpend "input amounts exceed Bitcoin's supply")

  -- Output validation: zero amount, empty script, >maxMoney single output, >maxMoney sum of outputs
  let zeroOutPsbt := { basePsbt with outputs := #[mkOut 0 destination, mkOut 95_000 destination] }
  let emptyScriptPsbt := { basePsbt with outputs := #[mkOut 95_000 .empty] }
  let overMaxOutPsbt := { maxPsbt with outputs := #[mkOut overMaxSats destination] }
  let overMaxOutSumPsbt := { maxPsbt with outputs := #[mkOut maxSats destination, mkOut 1 destination] }
  for (label, badOut) in [("zero amount", zeroOutPsbt), ("empty script", emptyScriptPsbt), ("over maxMoney", overMaxOutPsbt)] do
    refusedWith s!"output: {label} is refused"
      (account.reviewSpend badOut (if label == "over maxMoney" then #[maxCoin] else #[utxo]) #[] testChainTip)
      (.invalidSpend "output 1 has an invalid amount or script")
  refusedWith "output: sum of outputs exceeding maxMoney is refused"
    (account.reviewSpend overMaxOutSumPsbt #[maxCoin] #[] testChainTip)
    (.invalidSpend "output amounts exceed Bitcoin's supply")

  -- Output candidates: receive choice 0 owned, out-of-range choices ignored, duplicates deduplicated, 1024 vs 1025 cap
  let recv3 ← need "recv3" (account.scriptPubKey 3 0)
  let toRecv3 := { basePsbt with outputs := #[mkOut 95_000 recv3] }
  let revRecv ← need "review recv3"
    (account.reviewSpend toRecv3 #[utxo] #[{ choice := 0, index := 3 }, { choice := 2, index := 0 }, { choice := -1, index := 0 }] testChainTip)
  check "candidates: receive coordinate (choice 0) is owned and invalid choices are ignored"
    (revRecv.outputs.size == 1 && revRecv.outputs[0]!.isAccountOwned)
  let dupCoords := Array.replicate 1_030 ({ choice := 1, index := 0 } : OutputCoordinate)
  check "candidates: duplicate coordinates deduplicate below the 1024 limit"
    ((← need "dedup" (MultisigAccount.outputCandidates dupCoords)).size == 1)
  let coords1024 := (Array.range 512).map (fun i => ({ choice := 0, index := i.toUInt32 } : OutputCoordinate)) ++
                    (Array.range 512).map (fun i => ({ choice := 1, index := i.toUInt32 } : OutputCoordinate))
  check "candidates: exact 1024 distinct coordinates are accepted"
    ((← need "1024" (MultisigAccount.outputCandidates coords1024)).size == 1_024)
  refusedWith "candidates: 1025 distinct coordinates are refused"
    (MultisigAccount.outputCandidates (coords1024.push { choice := 0, index := 999 }))
    (.invalidSpend "too many candidate account output paths")

  -- Output count bounds (0 refused, 1000 accepted, 1001 refused) and txVersion (1 & 2 accepted, 0 & 3 refused)
  refusedWith "reviewSpend: 0 outputs refused"
    (account.reviewSpend { basePsbt with outputs := #[] } #[utxo] #[] testChainTip)
    (.invalidSpend "it has no outputs or more than 1,000")
  let outs1000 := Array.replicate 1_000 (mkOut 100 destination)
  let outs1001 := Array.replicate 1_001 (mkOut 99 destination)
  check "reviewSpend: exact 1000 outputs accepted"
    ((← need "1000 outs" (account.reviewSpend { basePsbt with outputs := outs1000 } #[utxo] #[] testChainTip)).outputs.size == 1_000)
  refusedWith "reviewSpend: 1001 outputs refused"
    (account.reviewSpend { basePsbt with outputs := outs1001 } #[utxo] #[] testChainTip)
    (.invalidSpend "it has no outputs or more than 1,000")

  check "reviewSpend: txVersion 1 is accepted"
    (account.reviewSpend (setTxVer basePsbt 1) #[utxo] owned testChainTip).isOk
  refusedWith "reviewSpend: txVersion 0 is refused"
    (account.reviewSpend (setTxVer basePsbt 0) #[utxo] owned testChainTip)
    (.invalidSpend "transaction version 0 is not supported")
  refusedWith "reviewSpend: txVersion 3 is refused"
    (account.reviewSpend (setTxVer basePsbt 3) #[utxo] owned testChainTip)
    (.invalidSpend "transaction version 3 is not supported")

def multisigPolicyEdgeCases : TM Unit := do
  let k1 := ByteArray.mk (Array.replicate 32 0x11)
  let k2 := ByteArray.mk (Array.replicate 32 0x22)
  let badKey := ByteArray.mk (Array.replicate 31 0x11)
  -- Kill survivors in Multisig.lean: scriptNumber trailing zero & maxKeys = 999 vs 1000
  check "multisig: scriptNumber rejects non-minimal trailing zero byte"
    ((Multisig.scriptNumber (ByteArray.mk #[0x02, 0x11, 0x00]) 0).isNone)
  let s999 ← needE "s999" (·.name) (Multisig.script 1 (Array.replicate 999 k1) false)
  check "multisig: parsePolicy accepts maxKeys (999)" ((Multisig.parsePolicy s999).map (·.keys.size) == some 999)
  -- checkedKeys & checkLock
  check "multisig: checkedKeys refuses invalid threshold"
    ((Multisig.checkedKeys 0 #[k1] false matches .error .invalidThreshold) &&
     (Multisig.checkedKeys 2 #[k1] false matches .error .invalidThreshold))
  check "multisig: checkedKeys refuses too many keys"
    (Multisig.checkedKeys 1 (Array.replicate 1000 k1) false matches .error .tooManyKeys)
  check "multisig: checkedKeys refuses bad key length"
    (Multisig.checkedKeys 1 #[badKey] false matches .error .invalidKey)
  check "multisig: checkLock bounds (0 and 2^31 refused, 1 and 2^31-1 accepted)"
    ((Multisig.checkLock 0 matches .error .invalidTimelock) &&
     (Multisig.checkLock 0x8000_0000 matches .error .invalidTimelock) &&
     (Multisig.checkLock 1).toBool && (Multisig.checkLock 0x7FFF_FFFF).toBool)
  -- scriptNumber boundaries (OP_1..OP_16, multi-byte minimal vs negative/non-minimal/truncated)
  check "multisig: scriptNumber OP_16 and multi-byte minimal"
    (Multisig.scriptNumber (ByteArray.mk #[0x60]) 0 == some (16, 1) &&
     Multisig.scriptNumber (ByteArray.mk #[0x01, 0x11]) 0 == some (17, 2) &&
     Multisig.scriptNumber (ByteArray.mk #[0x02, 0x80, 0x00]) 0 == some (128, 3))
  check "multisig: scriptNumber rejects empty, negative, non-minimal high zero, and <=16 push"
    ((Multisig.scriptNumber .empty 0).isNone &&
     (Multisig.scriptNumber (ByteArray.mk #[0x01, 0x80]) 0).isNone &&
     (Multisig.scriptNumber (ByteArray.mk #[0x02, 0x01, 0x00]) 0).isNone &&
     (Multisig.scriptNumber (ByteArray.mk #[0x01, 0x10]) 0).isNone)
  -- parsePolicy negative shapes: timelocked pk edge cases
  let tlPk ← needE "tlPk" (·.name) (Multisig.timelockedKeyScript k1 144)
  check "parsePolicy: tlPk accepts canonical and rejects empty/wrong opcode/trailing/bad blocks"
    ((Multisig.parsePolicy tlPk).isSome &&
     (Multisig.parsePolicy ⟨.empty⟩).isNone &&
     (Multisig.parsePolicy ⟨tlPk.bytes.set! 33 Script.Op.checkSig⟩).isNone &&
     (Multisig.parsePolicy ⟨tlPk.bytes.set! (tlPk.bytes.size - 1) Script.Op.numEqual⟩).isNone &&
     (Multisig.parsePolicy ⟨tlPk.bytes.push 0x00⟩).isNone &&
     (Multisig.parsePolicy ⟨tlPk.bytes.extract 0 34 ++ ByteArray.mk #[0x04, 0x00, 0x00, 0x00, 0x00, Script.Op.checkSequenceVerify]⟩).isNone)
  -- parsePolicy multi_a edge cases
  let m12 ← needE "m12" (·.name) (Multisig.script 1 #[k1, k2] false)
  check "parsePolicy: multi_a rejects bad checkSigAdd, bad final op, trailing byte, threshold 0 or >keys"
    ((Multisig.parsePolicy m12).isSome &&
     (Multisig.parsePolicy ⟨m12.bytes.set! 67 Script.Op.checkSig⟩).isNone &&
     (Multisig.parsePolicy ⟨m12.bytes.set! (m12.bytes.size - 1) Script.Op.checkSig⟩).isNone &&
     (Multisig.parsePolicy ⟨m12.bytes.push Script.Op.numEqual⟩).isNone &&
     (Multisig.parsePolicy ⟨(m12.bytes.set! 68 0x00)⟩).isNone &&
     (Multisig.parsePolicy ⟨m12.bytes.set! 68 0x53⟩).isNone)
  let tlm ← needE "tlm" (·.name) (Multisig.timelockedMultiScript 1 #[k1, k2] 144)
  check "parsePolicy: timelocked multi_a rejects bad csv/trailing/zero blocks"
    ((Multisig.parsePolicy tlm).isSome &&
     (Multisig.parsePolicy ⟨tlm.bytes.push 0x00⟩).isNone &&
     (Multisig.parsePolicy ⟨tlm.bytes.set! (tlm.bytes.size - 1) Script.Op.numEqual⟩).isNone)
  -- RelativeLock disable/type flags on blocks param
  check "bip68: blocks with disable or time flag rejected"
    (!RelativeLock.isSatisfied 0x8000_0001 10 2 &&
     !RelativeLock.isSatisfied 0x0040_0001 10 2)

def psbtRolesEdgeCases : TM Unit := do
  let (account, ms) ← accountWith
  let utxo ← funding account 100_000
  let p0 ← need "p0" (spend account utxo)
  let tx ← needE "tx" (·.name) p0.unsignedTransaction
  let spk := utxo.scriptPubKey
  let inInfo : PSBT.InputInfo := { spentOutput := { amount := 100_000, scriptPubKey := spk } }
  let fakeKey : PSBT.TaprootKey :=
    { internalKey := ByteArray.mk (Array.replicate 32 0x22), masterFingerprint := 0x12345678, path := #[86, 1, 0] }
  -- PSBT.create count mismatches, negative amount, output key origins
  check "psbt create: mismatched input/output counts & negative amount refused"
    ((PSBT.create tx #[] #[{}]).isOk == false &&
     (PSBT.create tx #[inInfo] #[]).isOk == false &&
     (PSBT.create tx #[{ spentOutput := { amount := -1, scriptPubKey := spk } }] #[{}]).isOk == false)
  let outInfos := tx.outputs.map (fun _ => ({ key := some fakeKey } : PSBT.OutputInfo))
  let withKey ← needE "create with key" (·.name) (PSBT.create tx #[{ spentOutput := inInfo.spentOutput, key := some fakeKey }] outInfos)
  check "psbt create: accepts 0-satoshi witnessUTXO and attaches output key origin"
    (!withKey.outputs[0]!.tapBIP32Derivation.isEmpty &&
     (PSBT.create tx #[{ spentOutput := { amount := 0, scriptPubKey := spk } }] outInfos).isOk)
  -- attachScriptPaths validation & key origin overwrite
  let leaves := p0.inputs[0]!.tapLeafScripts
  let leaf0 := leaves[0]!
  check "attachScriptPaths: bad/boundary index and empty leaves refused"
    ((p0.attachScriptPaths p0.inputs.size #[(leaf0.controlBlock, ⟨leaf0.script⟩, leaf0.leafVersion)] #[]).isOk == false &&
     (p0.attachScriptPaths 5 #[] #[]).isOk == false &&
     (p0.attachScriptPaths 0 #[] #[]).isOk == false)
  let kOrig := ByteArray.mk (Array.replicate 32 0x33)
  let o1 : PSBT.KeyOrigin := { leafHashes := #[], masterFingerprint := 1, path := #[0] }
  let o2 : PSBT.KeyOrigin := { leafHashes := #[leaf0.leafHash], masterFingerprint := 2, path := #[1] }
  let attached ← needE "attach" (·.name)
    (withKey.attachScriptPaths 0 #[(leaf0.controlBlock, ⟨leaf0.script⟩, leaf0.leafVersion)] #[(kOrig, o1), (kOrig, o2)])
  check "attachScriptPaths: deduplicates/updates tapBIP32Derivation"
    ((attached.inputs[0]!.tapBIP32Derivation.filter (·.1 == kOrig)).size == 1)
  -- combined: mismatched input count, different unsignedTx, conflicting pairs
  let extraIn : PSBT := { p0 with inputs := p0.inputs.push p0.inputs[0]! }
  let diffLock := { p0 with globals := PSBT.setPair p0.globals (PSBT.KeyValue.make PSBT.GlobalType.fallbackLocktime .empty (u32LE 777)) }
  let conflictPair := p0.modifyInput 0 (·.set (PSBT.KeyValue.make 0xFD .empty (ByteArray.mk #[0x01])))
  let conflictPair2 := p0.modifyInput 0 (·.set (PSBT.KeyValue.make 0xFD .empty (ByteArray.mk #[0x02])))
  check "combined: count mismatch, diff tx, and conflict refused"
    ((PSBT.combined p0 #[extraIn]).toBool == false &&
     (PSBT.combined p0 #[diffLock]).toBool == false &&
     (PSBT.combined conflictPair #[conflictPair2]).toBool == false)
  -- validatedKeyPathWitness & validScriptPathSignatures negative cases
  let spent : Array SighashBIP341.SpentOutput := #[{ amount := 100_000, scriptPubKey := spk }]
  let zeroSig64 := ByteArray.mk (Array.replicate 64 0x00)
  let sig65Default := zeroSig64.push 0x00
  let sig65None := zeroSig64.push 0x02
  let nonP2TR : Array SighashBIP341.SpentOutput := #[{ amount := 100_000, scriptPubKey := ByteArray.mk (#[0x00, 0x14] ++ Array.replicate 20 0xAA) }]
  let nonCurveSig64 := ByteArray.mk (Array.replicate 64 0xFF)
  check "validatedKeyPathWitness: bad sig length, unsafe/0x00 sighash, non-P2TR, invalid & off-curve sig refused"
    (!(PSBT.validatedKeyPathWitness 0 (ByteArray.mk (Array.replicate 63 0)) tx spent).isOk &&
     (match PSBT.validatedKeyPathWitness 0 sig65Default tx spent with
      | .error (.psbt (.malformed msg)) => msg == "input 0 unsafe tap key sighash type" | _ => false) &&
     !(PSBT.validatedKeyPathWitness 0 sig65None tx spent).isOk &&
     !(PSBT.validatedKeyPathWitness 0 zeroSig64 tx nonP2TR).isOk &&
     !(PSBT.validatedKeyPathWitness 0 zeroSig64 tx spent).isOk &&
     !(PSBT.validatedKeyPathWitness 0 nonCurveSig64 tx spent).isOk)
  -- committingHashType exact error for 255 vs 256
  let psbt255 := p0.modifyInput 0 (·.setSighashType (some 255))
  check "committingHashType: 255 triggers non-DEFAULT/ALL message, not >255"
    (match PSBT.committingHashType psbt255.inputs[0]! with
     | .error (.psbt (.malformed msg)) => msg == "refusing non-DEFAULT/ALL sighash type 255" | _ => false)
  -- leafCommitsToOutput checks both key AND parity
  let flippedParityLeaf := { leaf0 with controlBlock := { leaf0.controlBlock with outputKeyParity := !leaf0.controlBlock.outputKeyParity } }
  check "leafCommitsToOutput rejects flipped outputKeyParity"
    (PSBT.leafCommitsToOutput leaf0 spk && !PSBT.leafCommitsToOutput flippedParityLeaf spk)
  -- signScriptPath deduplicates when signing twice with same key
  let signed1 ← need "sign1" (sign account p0 ms[0]! #[utxo])
  let signedAgain ← need "signAgain" (sign account signed1 ms[0]! #[utxo])
  check "signScriptPath deduplicates repeated signature for same key and leaf"
    (signedAgain.inputs[0]!.tapScriptSignatures.size == signed1.inputs[0]!.tapScriptSignatures.size)
  let bogusId : PSBT.TapScriptSignatureID := { publicKey := kOrig, leafHash := ByteArray.mk (Array.replicate 32 0x99) }
  let leafKey := signed1.inputs[0]!.tapScriptSignatures[0]!.1.publicKey
  let realSig := signed1.inputs[0]!.tapScriptSignatures[0]!.2
  let policy ← match Multisig.parsePolicy ⟨leaf0.script⟩ with | some pol => pure pol | none => throw "policy"
  let otherLeafKey := (policy.keys.find? (· != leafKey)).getD leafKey
  -- First test bogus/invalid signatures directly via a PSBT carrying each bad signature kind
  let junkBad := signed1.modifyInput 0 fun inp =>
    inp.setTapScriptSignatures #[
      (bogusId, zeroSig64),
      ({ publicKey := kOrig, leafHash := leaf0.leafHash }, zeroSig64),
      ({ publicKey := otherLeafKey, leafHash := leaf0.leafHash }, ByteArray.mk #[0x01, 0x02]),
      ({ publicKey := otherLeafKey, leafHash := leaf0.leafHash }, sig65None),
      ({ publicKey := leafKey, leafHash := leaf0.leafHash }, zeroSig64)
    ]
  check "validScriptPathSignatures rejects stranger, wrong-leaf, bad-len, unsafe-sighash, and invalid sig"
    ((junkBad.validScriptPathSignatures 0 leaf0 tx spent policy.keys).isEmpty)
  -- Duplicate valid entry on raw pairs exercises the `some j => valid.set! j` overwrite branch
  let dupPSBT : PSBT := { signed1 with inputs := #[⟨#[
    PSBT.KeyValue.make PSBT.InType.tapScriptSignature (leafKey ++ leaf0.leafHash) realSig,
    PSBT.KeyValue.make PSBT.InType.tapScriptSignature (leafKey ++ leaf0.leafHash) realSig
  ]⟩] }
  let validSigs := dupPSBT.validScriptPathSignatures 0 leaf0 tx spent policy.keys
  check "validScriptPathSignatures deduplicates valid signer"
    (validSigs.size == 1 && validSigs[0]!.1 == leafKey)
  -- finalize fails cleanly when missing/incomplete or invalid witness; extractedTransaction fails before finalize
  check "finalize & extractedTransaction error paths"
    (!(PSBT.finalize p0).isOk && !(PSBT.extractedTransaction p0).isOk &&
     !(PSBT.finalize { p0 with inputs := #[{ p0.inputs[0]! with pairs := p0.inputs[0]!.pairs.filter (·.type != PSBT.InType.tapLeafScript) }] }).isOk)

def coinSelectionAndBuilderBoundaries : TM Unit := do
  let p2tr := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0x01)
  let p2wpkh := ByteArray.mk (#[0x00, 0x14] ++ Array.replicate 20 0x02)
  let witnessV16 := ByteArray.mk (#[0x60, 0x20] ++ Array.replicate 32 0x03)
  let p2pkh := ByteArray.mk (#[0x76, 0xA9, 0x14] ++ Array.replicate 20 0x04 ++ #[0x88, 0xAC])
  check "dustThreshold across P2WPKH, P2TR, witness v16, P2PKH, empty"
    (CoinSelection.dustThreshold p2wpkh == 294 &&
     CoinSelection.dustThreshold p2tr == 330 &&
     CoinSelection.dustThreshold witnessV16 == 330 &&
     CoinSelection.dustThreshold p2pkh == 546 &&
     CoinSelection.dustThreshold .empty > 0)
  let mkCoin (amt : Int64) (b : UInt8 := 0x11) (vout : UInt32 := 0) (spk : ByteArray := p2tr) : WalletUTXO :=
    { txid := ByteArray.mk (Array.replicate 32 b), vout, amount := amt, scriptPubKey := spk, chain := .receive, index := 0, height := 100 }
  let pay1 : Payment := { amount := 50_000, scriptPubKey := p2tr }
  -- checkArguments & checkPayment errors
  refused "select: empty change script" (CoinSelection.select #[mkCoin 100_000] #[pay1] .empty 1) "emptyScript"
  refused "select: witness size 0" (CoinSelection.select #[mkCoin 100_000] #[pay1] p2tr 1 0) "invalidWitnessSize"
  refused "select: witness size > 100000" (CoinSelection.select #[mkCoin 100_000] #[pay1] p2tr 1 100_001) "invalidWitnessSize"
  refused "select: NaN rate" (CoinSelection.select #[mkCoin 100_000] #[pay1] p2tr (0.0 / 0.0)) "invalidFeeRate"
  refused "select: Inf rate" (CoinSelection.select #[mkCoin 100_000] #[pay1] p2tr (1.0 / 0.0)) "invalidFeeRate"
  refused "select: negative rate" (CoinSelection.select #[mkCoin 100_000] #[pay1] p2tr (-1.0)) "invalidFeeRate"
  refused "select: invalid payment amount <=0" (CoinSelection.select #[mkCoin 100_000] #[{ amount := 0, scriptPubKey := p2tr }] p2tr 1) "invalidAmount"
  refused "select: payment empty script" (CoinSelection.select #[mkCoin 100_000] #[{ amount := 1_000, scriptPubKey := .empty }] p2tr 1) "emptyScript"
  refused "select: payment sum overflow"
    (CoinSelection.select #[mkCoin bitcoinAmountMaximum] #[{ amount := bitcoinAmountMaximum, scriptPubKey := p2tr }, { amount := 1_000, scriptPubKey := p2tr }] p2tr 1)
    "amountOverflow"
  -- checkSpendableSet & checkStandardSize
  let badTxidCoin := { mkCoin 100_000 with txid := ByteArray.mk (Array.replicate 31 0x11) }
  refused "select: invalid outpoint txid len" (CoinSelection.select #[badTxidCoin] #[pay1] p2tr 1) "invalidOutpoint"
  refused "select: zero amount utxo" (CoinSelection.select #[mkCoin 0] #[pay1] p2tr 1) "invalidAmount"
  refused "select: empty spk utxo" (CoinSelection.select #[mkCoin 100_000 (spk := .empty)] #[pay1] p2tr 1) "emptyScript"
  refused "select: duplicate utxo" (CoinSelection.select #[mkCoin 100_000 0x11, mkCoin 50_000 0x11] #[pay1] p2tr 1) "duplicateUTXO"
  let manySmall := (Array.range 1_800).map fun i => mkCoin 10_000 ((i % 256).toUInt8) i.toUInt32
  refused "select: transactionTooLarge > 100k vbytes"
    (CoinSelection.select manySmall #[{ amount := 17_800_000, scriptPubKey := p2tr }] p2tr 1 66)
    "transactionTooLarge"
  -- Kill survivors in CoinSelection.lean: exact dust (330 ok), exact 100k vsize ok, satPerKvB 1.13==1130, take exact 1-coin boundary
  check "select: exact dust threshold (330 sats) accepted"
    ((CoinSelection.select #[mkCoin 100_000] #[{ amount := 330, scriptPubKey := p2tr }] p2tr 1).isOk)
  check "checkStandardSize: exact 100,000 vB accepted"
    ((CoinSelection.checkStandardSize 4 #[{ value := 1_000, scriptPubKey := p2tr }] 99_782).isOk)
  check "satPerKvB: 1.13 rounds to nearest 1130, not ceil 1131"
    (CoinSelection.satPerKvB 1.13 == 1130)
  check "select: exact single-coin match stops without taking second coin"
    (((CoinSelection.select #[mkCoin 50_154 0x11, mkCoin 5_000 0x22] #[pay1] p2tr 1).map (·.selected.size)).toOption == some 1)
  -- Kill survivors in SpendReview.lean: exact unknown-coin error text, resolvedSpan boundary (receive[64] != change[0]), nested m=0
  let (acctSR, _) ← accountWith
  let utxoSR ← funding acctSR 100_000
  let p0SR ← need "p0SR" (spend acctSR utxoSR)
  let change0Addr ← need "change0" (acctSR.address 0 1)
  let recv64Addr ← need "recv64" (acctSR.address MultisigAccount.resolvedSpan.toUInt32 0)
  check "SpendReview: receive[resolvedSpan] differs from change[0]" (recv64Addr != change0Addr)
  refusedWith "review: exact unknown coin input 1 message"
    (acctSR.reviewSpend p0SR #[] owned testChainTip)
    (.invalidSpend "input 1 is not an available coin of this account")
  let pairExprs ← (#[0x10, 0x11, 0x12, 0x13] : Array UInt8).mapM fun b => do keyExpression (← master b)
  refusedWith "nested: fewerSigners threshold 0 refused"
    (MultisigAccount.makeNestedDescriptor #[.all (pairExprs.extract 0 2), .all (pairExprs.extract 2 4)] 2 (some (.fewerSigners 0 10)) .signet)
    (.invalidDescriptor "the recovery threshold must be between one and the number of members")
  -- TransactionBuilder negative & boundary cases
  check "txBuilder.draw: NaN, negative, and >=1 clamped"
    (TransactionBuilder.draw (0.0 / 0.0) == 0 && TransactionBuilder.draw (-0.5) == 0 &&
     TransactionBuilder.draw 2.0 < 1.0)
  check "txBuilder.antiFeeSnipingLocktime: tip < lookback clamps to 0"
    (TransactionBuilder.antiFeeSnipingLocktime 10 0.05 0.5 == 0 &&
     TransactionBuilder.antiFeeSnipingLocktime 200 0.05 0.5 == 150)
  check "txBuilder.compactSizeLength all 4 tiers"
    (TransactionBuilder.compactSizeLength 0xFC == 1 &&
     TransactionBuilder.compactSizeLength 0xFD == 3 &&
     TransactionBuilder.compactSizeLength 0x1_0000 == 5 &&
     TransactionBuilder.compactSizeLength 0x1_0000_0000 == 9)
  let outp : Transaction.Outpoint := ⟨ByteArray.mk (Array.replicate 32 0x22), 0⟩
  let badOutp : Transaction.Outpoint := ⟨ByteArray.mk (Array.replicate 10 0x22), 0⟩
  check "txBuilder.build: noInputs, invalidOutpoint, duplicateInput"
    ((TransactionBuilder.build #[] #[pay1] matches .error .noInputs) &&
     (TransactionBuilder.build #[badOutp] #[pay1] matches .error .invalidOutpoint) &&
     (TransactionBuilder.build #[outp, outp] #[pay1] matches .error .duplicateInput))
  check "txBuilder.build: noOutputs, invalidAmount, emptyScript, amountOverflow, invalidChangePosition"
    ((TransactionBuilder.build #[outp] #[] matches .error .noOutputs) &&
     (TransactionBuilder.build #[outp] #[{ amount := 0, scriptPubKey := p2tr }] matches .error (.invalidAmount 0)) &&
     (TransactionBuilder.build #[outp] #[{ amount := 1000, scriptPubKey := .empty }] matches .error .emptyScript) &&
     (TransactionBuilder.build #[outp] #[{ amount := bitcoinAmountMaximum, scriptPubKey := p2tr }, pay1] matches .error .amountOverflow) &&
     (TransactionBuilder.build #[outp] #[pay1] (some pay1) (some (-1)) matches .error (.invalidChangePosition (-1))) &&
     (TransactionBuilder.build #[outp] #[pay1] (some pay1) (some 2) matches .error (.invalidChangePosition 2)))

def walletValidationEdgeCases : TM Unit := do
  -- forgetCardSearchKey never throws even if missing
  let ks ← newKeyStore
  let w ← fundedWallet ks
  w.forgetCardSearchKey
  -- commitFeeBump refusal when original is already replaced / not pending
  let prep ← need "prep" (w.buildSend #[{ amount := 100_000, scriptPubKey := p2trDestination }] 2 testChainTip)
  let tx := prep.built.transaction
  let fakePrep : PreparedFeeBump :=
    { originalTxid := ByteArray.mk (Array.replicate 32 0xEE), built := prep.built,
      selected := #[], originalChangeOutputIndex := 0, change := none, changeIndex := 0, changeOutputIndex := none }
  check "wallet.commitFeeBump: unknown original refused"
    (match ← (w.commitFeeBump fakePrep).run with | .error (.feeBump .transactionNotPending) => true | _ => false)
  need "commit orig" (w.commit prep)
  let rate ← need "rate" (w.pendingFeeRate tx.txid)
  let bump ← need "bump" (w.buildFeeBump tx.txid (rate + 1))
  let badChangeBump := { bump with changeOutputIndex := some 99 }
  check "wallet.commitFeeBump: bad changeOutputIndex refused"
    (match ← (w.commitFeeBump badChangeBump).run with | .error (.wallet .changeOutputMissing) => true | _ => false)
  -- validatedHistory & validatedPendingSends rejection branches via ImportBundle
  let bundle ← need "export" w.exportBundle
  let expectImportErr (label : String) (b : ImportBundle) : TM Unit := do
    check s!"importing: {label}" (match ← (Wallet.importing b (← newKeyStore) none pinned).run with | .error _ => true | _ => false)
  expectImportErr "unsupported version" { bundle with version := 999 }
  expectImportErr "unknown network" { bundle with network := "mars" }
  expectImportErr "neither descriptor nor mnemonic" { bundle with descriptor := none, mnemonic := none }
  expectImportErr "height out of range" { bundle with lastKnownHeight := 0xFFFF_FFFF }
  expectImportErr "cursor overflow" { bundle with nextReceiveIndex := some HDKey.hardenedOffset }
  -- invalid history txid / replacedBy / negative amount / unconfirmed blockHash
  let badHistEntry : ImportBundle.KnownTransaction :=
    { txid := "not-hex", height := 10, received := 0, spent := 0, fee := none, replacedBy := none, rawTransaction := none, blockHash := none }
  expectImportErr "bad history txid" { bundle with transactions := #[badHistEntry] }
  let goodHex := hex (ByteArray.mk (Array.replicate 32 0x42))
  let badReplEntry : ImportBundle.KnownTransaction :=
    { txid := goodHex, height := 10, received := 0, spent := 0, fee := none, replacedBy := some "abcd", rawTransaction := none, blockHash := none }
  expectImportErr "bad replacement txid" { bundle with transactions := #[badReplEntry] }
  let negAmtEntry : ImportBundle.KnownTransaction :=
    { txid := goodHex, height := 10, received := -5, spent := 0, fee := none, replacedBy := none, rawTransaction := none, blockHash := none }
  expectImportErr "negative history amount" { bundle with transactions := #[negAmtEntry] }
  let unconfHashEntry : ImportBundle.KnownTransaction :=
    { txid := goodHex, height := 0, received := 0, spent := 0, fee := none, replacedBy := none, rawTransaction := none, blockHash := some goodHex }
  expectImportErr "unconfirmed history entry with blockHash" { bundle with transactions := #[unconfHashEntry] }
  -- pending send with corrupt tx, bad fee, missing change out, duplicate coin
  let pBadTx : PendingSend := { rawTransaction := ByteArray.mk #[0x01, 0x02], selected := #[], changeIndex := none, changeOutputIndex := none, fee := 0 }
  expectImportErr "corrupt pending tx" { bundle with pendingSends := #[pBadTx] }
  let some validP := bundle.pendingSends[0]? | throw "expected pending send"
  expectImportErr "pending bad changeOutputIndex"
    { bundle with pendingSends := #[{ validP with changeOutputIndex := some 42 }] }
  expectImportErr "pending duplicate coin across sends"
    { bundle with pendingSends := #[validP, validP] }
  -- signingKeysFrom accountKey branch (mismatch vs match)
  let xprv ← needE "seed key" (·.name) (HDKey.ofSeed (BIP39.seed "abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon abandon about"))
  let xprv86 ← needE "acct" (·.name) (xprv.derivedPath #[86 ||| HDKey.hardenedOffset, 1 ||| HDKey.hardenedOffset, 0 ||| HDKey.hardenedOffset])
  check "signingKeysFrom: mismatched account key refused"
    (match ← (w.signingKeysFrom (.accountKey (xprv86.serialized .testnet) 0xDEAD_BEEF)).run with
     | .error (.wallet .accountKeyMismatch) => true | _ => false)

def main : IO UInt32 := runMain "multisig-test" do
  runTest "feeResolution" feeResolution
  runTest "sendAuthorization" sendAuthorization
  runTest "coinSelection" coinSelection
  runTest "spendReviewBoundaries" spendReviewBoundaries
  runTest "multisigPolicyEdgeCases" multisigPolicyEdgeCases
  runTest "psbtRolesEdgeCases" psbtRolesEdgeCases
  runTest "coinSelectionAndBuilderBoundaries" coinSelectionAndBuilderBoundaries
  runTest "walletValidationEdgeCases" walletValidationEdgeCases
  runTest "twoOfThree" twoOfThree
  runTest "everyPairCanSpend" everyPairCanSpend
  runTest "threeOfThree" threeOfThree
  runTest "accountKeySigning" accountKeySigning
  runTest "forgedApprovalNotCounted" forgedApprovalNotCounted
  runTest "signerOrderDoesNotMatter" signerOrderDoesNotMatter
  runTest "changeByScriptOnly" changeByScriptOnly
  runTest "reviewRefusals" reviewRefusals
  runTest "realInternalKeyRefused" realInternalKeyRefused
  runTest "unspendableXpubInternalKey" unspendableXpubInternalKey
  runTest "unspendableXpubLookAlikesRefused" unspendableXpubLookAlikesRefused
  runTest "repeatedSignerRefused" repeatedSignerRefused
  runTest "suffixPinned" suffixPinned
  runTest "signerKeyShape" signerKeyShape
  runTest "shapeRefusals" shapeRefusals
  runTest "recordCoding" recordCoding
  runTest "bundleAccounts" bundleAccounts
  runTest "coreVectors" coreVectors
  runTest "leafPolicies" leafPolicies
  runTest "recoveryKeyOrderDoesNotMatter" recoveryKeyOrderDoesNotMatter
  runTest "fewerSigners" fewerSigners
  runTest "separateKey" separateKey
  runTest "surplusRecoverySignatureLeftOut" surplusRecoverySignatureLeftOut
  runTest "bip326OldCoins" bip326OldCoins
  runTest "timelockedReviewRefusals" timelockedReviewRefusals
  runTest "topOfHeightRange" topOfHeightRange
  runTest "admissionRefusals" admissionRefusals
  runTest "scriptPathVectors" scriptPathVectors
  runTest "sendRecordsItsOutputs" sendRecordsItsOutputs
  runTest "silentPaymentSend" silentPaymentSend
  runTest "silentPaymentSameCodeTwice" silentPaymentSameCodeTwice
  runTest "silentPaymentMixed" silentPaymentMixed
  runTest "silentPaymentValidation" silentPaymentValidation
  runTest "sendToOwnAddressIsNotExternal" sendToOwnAddressIsNotExternal
  runTest "feeBumpRecordsItsOutputs" feeBumpRecordsItsOutputs
  runTest "aBumpedSendThatLoses" aBumpedSendThatLoses
  runTest "aPendingSendInABackupIsHeldToItsTransaction" aPendingSendInABackupIsHeldToItsTransaction
  runTest "recordedOutputsRoundTrip" recordedOutputsRoundTrip
  runTest "backupCompatibility" backupCompatibility
  runTest "aLosingPendingSend" aLosingPendingSend
  runTest "cardsAreIssued" cardsAreIssued
  runTest "aCardIsPaidAndSpent" aCardIsPaidAndSpent
  runTest "aCardPaymentSurvivesAReorg" aCardPaymentSurvivesAReorg
  runTest "aSilentPaymentFromACardCoin" aSilentPaymentFromACardCoin
  runTest "cardsInABackup" cardsInABackup
  runTest "aPhraseAloneFindsItsCards" aPhraseAloneFindsItsCards
  runTest "cardsInTheWalletFile" cardsInTheWalletFile
  runTest "aCardFrom0912" aCardFrom0912
  runTest "aCardsOrdinaryAddress" aCardsOrdinaryAddress
  runTest "invalidMetadata" invalidMetadata
  runTest "contradictedImportedMetadataIsDropped" contradictedImportedMetadataIsDropped
  runTest "accountSecrets" accountSecrets
  runTest "accountKeyWallet" accountKeyWallet
  runTest "nestedBuilder" nestedBuilder
  runTest "nestedOrderDoesNotMatter" nestedOrderDoesNotMatter
  runTest "thresholdMember" thresholdMember
  runTest "thresholdOrderDoesNotMatter" thresholdOrderDoesNotMatter
  runTest "nestedBuilderRefusals" nestedBuilderRefusals
  runTest "nestedAdmissionRefusals" nestedAdmissionRefusals
  runTest "nestedSpends" nestedSpends
  runTest "thresholdMemberSpends" thresholdMemberSpends
  runTest "fewerMembersRecovery" fewerMembersRecovery
  runTest "nestedSeparateRecovery" nestedSeparateRecovery
  runTest "historyExactFee" historyExactFee
  runTest "historyRecord" historyRecord
  runTest "historyClassifyOutputs" historyClassifyOutputs
  runTest "historyRewind" historyRewind
  runTest "aReorgKeepsASendsChange" aReorgKeepsASendsChange
  runTest "aReorgedSendThatLoses" aReorgedSendThatLoses
  runTest "aReorgedSendOfAFallenCoin" aReorgedSendOfAFallenCoin
  runTest "aPendingSendOfAFallenCoin" (aPendingSendOfAFallenCoin false)
  runTest "aPendingSendOfAFallenCoinRePendedEarlier" (aPendingSendOfAFallenCoin true)
  runTest "anOverpayingSpendLeavesAReadableState" anOverpayingSpendLeavesAReadableState
  runTest "recordWithoutSpendsEncodesAsBefore" recordWithoutSpendsEncodesAsBefore
  runTest "spendRecordsRoundTrip" spendRecordsRoundTrip
  runTest "bundleSigners" bundleSigners
  runTest "durableReservations" durableReservations
  runTest "monotonicNoOp" monotonicNoOp
  runTest "atomicFailure" atomicFailure
  runTest "invalidCursor" invalidCursor
  runTest "concurrentReservations" concurrentReservations
  runTest "cursorPastTheWindowIsDamage" cursorPastTheWindowIsDamage
