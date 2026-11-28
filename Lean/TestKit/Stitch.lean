import Winnow
import TestKit.Fixtures
import Secp.Curve.Spec

/-! # Calls a fuzzer can chain: multisig accounts, their coins, and a spend on its way to a transaction

`Fuzz.lean`'s targets each take bytes and answer for those bytes alone. Nothing made by one input reaches the
next, so no input is ever a PSBT that two members have signed, and the code that counts signatures, combines
PSBTs and finalizes them only ever sees what a parser lets through from bytes mutated at random.

Here the calls are the wallet's own, and what one makes the next takes: an account, coins paid to it, a spend
of those coins, that spend signed by one member and then another, combined, written and read back, changed by
a hostile co-signer, and finalized. `winnowwallet/winnow-stitch` (STITCH++) chooses the calls, their order and their numbers, and
keeps the sequences that reach new code.

Each call ends one of three ways (`Outcome`): the wallet refused, which is not a finding; something that must
hold did not, which is; or it made the next object. What must hold:

* a transaction `finalizeSpend` returns is one a node would take: every input spends a coin of the account,
  under a script that coin commits to, with exactly the signatures that script asks for, each verifying against
  the digest computed here from the coins themselves (`verified`). This is checked whatever was done to the
  PSBT on the way;
* a spend nobody outside the account's own functions has touched finalizes as soon as enough members have
  signed;
* signing never loses a signature, and adds this key's wherever the key has a place;
* combining gives the signatures of both, whichever is combined into which;
* a PSBT written and read back is the same PSBT, with the same signatures counted;
* a review's outputs and totals are the transaction's.

The keys are `TestKit.Fixtures`' test masters. -/

namespace TestKit.Stitch
open Winnow Winnow.Keys
open Tx (BitcoinNetwork)
open MultisigAccount (OutputCoordinate SpendPath RecoveryPlan SpendReview)

/-- What a call came to. `harness/winnow.cpp` there reads these as Lean lays them out: constructors 0, 1 and
2, one field each. -/
inductive Outcome (α : Type) where
  /-- The wallet refused, by the name of its refusal. Not a finding. -/
  | refused (why : String)
  /-- Something that must hold did not. A finding. -/
  | broken (what : String)
  | made (value : α)

inductive Stop where
  | refused (why : String)
  | broken (what : String)

abbrev CM := ExceptT Stop IO

def refuse {α} (why : String) : CM α := throw (.refused why)
def broken {α} (what : String) : CM α := throw (.broken what)
def must (holds : Bool) (what : String) : CM Unit := unless holds do broken what

/-- A finding with what would tell one case of it from another (which coin, which field). The first line names
the finding and is what the fuzzer groups by; the rest is printed with a trace. -/
def brokenWith {α} (what detail : String) : CM α := broken (what ++ "\n" ++ detail)

/-- The wallet's own answer: where it refuses, the call is refused. -/
def ask {α} (answer : MAM α) : CM α :=
  match answer with | .ok a => pure a | .error e => refuse e.name

def askE {ε α} (name : ε → String) (answer : Except ε α) : CM α :=
  match answer with | .ok a => pure a | .error e => refuse (name e)

/-- An answer every state reached through the wallet's own functions has: a refusal here is a finding. -/
def owed {α} (what : String) (answer : MAM α) : CM α :=
  match answer with | .ok a => pure a | .error e => broken s!"{what}: {e.name}"

def owedE {ε α} (what : String) (name : ε → String) (answer : Except ε α) : CM α :=
  match answer with | .ok a => pure a | .error e => broken s!"{what}: {name e}"

def run {α} (call : CM α) : IO (Outcome α) := do
  try
    match ← ExceptT.run call with
    | .ok value => return .made value
    | .error (.refused why) => return .refused why
    | .error (.broken what) => return .broken what
  catch e => return .broken s!"an exception: {e}"

/-! ## Accounts -/

/-- An account and the private halves of its keys. -/
structure Vault where
  account : AnyMultisigAccount
  /-- The masters of its extended keys, and after them one that holds none of its keys. -/
  masters : Array HDKey
  /-- The private and public halves of the key it names by itself, when it has one. -/
  fixed : Option (ByteArray × ByteArray) := none

def signerBytes : Array UInt8 := #[0xA1, 0xB2, 0xC3, 0xA4]
def recoveryBytes : Array UInt8 := #[0xD4, 0xD5, 0xD6]
def strangerByte : UInt8 := 0x0D

def fixedSecret : ByteArray := sha256 "winnow stitch fixed key".toUTF8

/-- Every master a call can ask for: made once, before the fuzzer's first program (`warm`). -/
def everyMaster : IO Unit := do
  for byte in signerBytes ++ recoveryBytes ++ #[strangerByte] do discard (master (n := IO) byte)

def mastersOf (bytes : Array UInt8) : CM (Array HDKey) := bytes.mapM fun b => master (n := IO) b

/-- A threshold among `count` keys: every one from 1 to `count` has a `pick`. -/
def thresholdOf (pick count : UInt32) : Int := (1 + pick % (max count 1)).toNat

def taprootVault (pick count : UInt32) (plan : Option RecoveryPlan) (others : Array HDKey) : CM Vault := do
  let signers ← mastersOf (signerBytes.extract 0 count.toNat)
  let expressions ← signers.mapM fun m => keyExpression (n := IO) m
  let descriptor ← ask (MultisigAccount.makeDescriptor (thresholdOf pick count) expressions plan .signet)
  let account ← ask (MultisigAccount.make descriptor .signet)
  return { account := .taproot account, masters := signers ++ others ++ #[← master (n := IO) strangerByte] }

/-- `tr(NUMS, sortedmulti_a(threshold, count keys))`. -/
def taprootAccount (pick count : UInt32) : CM Vault := taprootVault pick count none #[]

/-- The same, with a leaf that fewer of the same signers can spend on once a coin is `blocks` old. -/
def timelockedAccount (pick count recoveryPick blocks : UInt32) : CM Vault :=
  taprootVault pick count (some (.fewerSigners (thresholdOf recoveryPick count) blocks)) #[]

/-- The same, with a leaf that some of `recoveryCount` other keys can spend on after `blocks`. -/
def recoveryKeysAccount (pick count recoveryPick recoveryCount blocks : UInt32) : CM Vault := do
  let others ← mastersOf (recoveryBytes.extract 0 recoveryCount.toNat)
  let expressions ← others.mapM fun m => keyExpression (n := IO) m
  taprootVault pick count (some (.separateKeys (thresholdOf recoveryPick recoveryCount) expressions blocks)) others

/-- `wsh(sortedmulti(threshold, KEY, …))`: a key given by itself, whose private half a key service would hold,
and `extended` extended keys. -/
def segwitAccount (pick extended : UInt32) : CM Vault := do
  let signers ← mastersOf (signerBytes.extract 0 extended.toNat)
  let expressions ← signers.mapM fun m => keyExpression (n := IO) m
  let fixedPublic ← owedE "the fixed key" (·.name) (publicKeyOf fixedSecret)
  let keys := #[hex fixedPublic] ++ expressions
  let text := s!"wsh(sortedmulti({thresholdOf pick (extended + 1)},{",".intercalate keys.toList}))"
  let account ← ask (SegwitMultisigAccount.parse text .regtest)
  return { account := .segwit account, masters := signers ++ #[← master (n := IO) strangerByte],
           fixed := some (fixedSecret, fixedPublic) }

/-- What an account is written as is read back as the same account, with the same addresses. -/
def reread (v : Vault) (index : UInt32) : CM Unit := do
  let again ← owed "an account's own descriptor read back" (AnyMultisigAccount.parse v.account.serialized v.account.network)
  must (again.serialized == v.account.serialized) "an account's descriptor read back is another descriptor"
  for choice in [0, 1] do
    let here := (v.account.scriptPubKey index choice).toOption
    let there := (again.scriptPubKey index choice).toOption
    must (here == there) "an account read back from its descriptor has another address"

/-! ## Coins -/

/-- Coins of one account, each with the transaction that paid it. -/
structure Coins where
  vault : Vault
  coins : Array WalletUTXO
  fundings : Array Transaction

def maxCoins : Nat := 6

def coinbaseInput : Transaction.Input :=
  { previousOutput := ⟨ByteArray.mk (Array.replicate 32 0), 0xFFFF_FFFF⟩, scriptSig := ByteArray.mk #[0x01],
    sequence := 0xFFFF_FFFF }

/-- One more coin: `amount` paid to the account's address at (`chain`, `index`) in a block at `height`, by a
transaction `salt` tells apart from the others. -/
def fundMore (held : Coins) (amount : UInt64) (chain : UInt8) (index height : UInt32) (coinbase : Bool) (salt : UInt8) :
    CM Coins := do
  if held.coins.size ≥ maxCoins then refuse "enough coins"
  let script ← ask (held.vault.account.scriptPubKey index chain.toNat)
  let input : Transaction.Input := if coinbase then { coinbaseInput with scriptSig := ByteArray.mk #[0x01, salt] } else
    { previousOutput := ⟨ByteArray.mk (Array.replicate 32 salt), 0⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }
  let outputs : Array Transaction.Output :=
    #[{ value := 7_000, scriptPubKey := destination }, { value := amount.toInt64, scriptPubKey := script }]
  let funding : Transaction := { version := 2, locktime := 0, inputs := #[input], outputs }
  if held.coins.any (·.txid == funding.txid) then refuse "the same coin"
  let coin : WalletUTXO :=
    { txid := funding.txid, vout := 1, amount := amount.toInt64, scriptPubKey := script,
      chain := if chain == 0 then .receive else .change, index, height, isCoinbase := coinbase }
  return { held with coins := held.coins.push coin, fundings := held.fundings.push funding }

def fund (vault : Vault) (amount : UInt64) (chain : UInt8) (index height : UInt32) (coinbase : Bool) (salt : UInt8) :
    CM Coins := fundMore { vault, coins := #[], fundings := #[] } amount chain index height coinbase salt

/-! ## A spend -/

/-- A PSBT spending an account's coins, and what the account's functions are told beside it. -/
structure Spend where
  vault : Vault
  coins : Array WalletUTXO
  fundings : Array Transaction
  psbt : PSBT
  tip : UInt32
  owned : Array OutputCoordinate
  /-- Whether anything but the account's own functions has changed the PSBT. -/
  tampered : Bool := false

def Spend.account (s : Spend) : AnyMultisigAccount := s.vault.account

def Vault.paths (v : Vault) : Array SpendPath := v.account.signersPaths ++ v.account.recoveryPaths

/-- Who has signed, on each path: `none` where the account cannot say (a PSBT it does not read). -/
def Spend.approvals (s : Spend) (psbt : PSBT := s.psbt) : Array (Option (Array Nat)) :=
  s.vault.paths.map fun path => (s.account.approvals psbt s.coins path).toOption

def sameSet (a b : Array Nat) : Bool := a.all b.contains && b.all a.contains

def pairs (fields : List (UInt8 × ByteArray)) : Array PSBT.KeyValue :=
  PSBT.sortPairs (fields.map fun (type, value) => PSBT.KeyValue.make type .empty value).toArray

/-- A version 2 PSBT spending every coin, each described as BIP174 describes a SegWit v0 coin. A SegWit v0
account's spends are made by someone else; this is what they send. -/
def segwitPSBT (held : Coins) (outputs : Array Transaction.Output) : PSBT :=
  let globals := pairs [(PSBT.GlobalType.version, u32LE 2), (PSBT.GlobalType.txVersion, i32LE 2),
    (PSBT.GlobalType.fallbackLocktime, u32LE 0),
    (PSBT.GlobalType.inputCount, compactSize held.coins.size.toUInt64),
    (PSBT.GlobalType.outputCount, compactSize outputs.size.toUInt64)]
  { globals,
    inputs := (held.coins.zip held.fundings).map fun (coin, funding) => ⟨pairs [
      (PSBT.InType.previousTxid, coin.txid), (PSBT.InType.outputIndex, u32LE coin.vout),
      (PSBT.InType.sequence, u32LE 0xFFFF_FFFD),
      (PSBT.InType.witnessUTXO, Wire.appendVarData (i64LE coin.amount) coin.scriptPubKey),
      (PSBT.InType.nonWitnessUTXO, funding.serialized false)]⟩,
    outputs := outputs.map fun o =>
      ⟨pairs [(PSBT.OutType.amount, i64LE o.value), (PSBT.OutType.script, o.scriptPubKey)]⟩ }

/-- A spend of `percent` hundredths of what these coins hold, `ahead` blocks after the newest of them: outside
the account, or to its own receive address 1 when `toSelf`. A Taproot account selects the coins and builds it
(`createSpend`), on the path `pathChoice` picks; a SegWit v0 account is handed one that spends them all. -/
def createSpend (held : Coins) (percent feeRate ahead pathChoice changeIndex : UInt32) (toSelf : Bool) :
    CM Spend := do
  let account := held.vault.account
  let total : Int64 := held.coins.foldl (fun t c => t + c.amount) 0
  let amount : UInt64 := total.toUInt64 / 100 * percent.toUInt64
  let tip : UInt32 := held.coins.foldl (fun t c => max t c.height) 0 + ahead
  let paid ← if toSelf then ask (account.scriptPubKey 1 0) else pure destination
  let owned : Array OutputCoordinate := #[{ choice := 1, index := changeIndex }]
  let psbt ← match account with
    | .taproot a =>
      let paths := held.vault.paths
      let path := paths[pathChoice.toNat % paths.size]!
      ask (a.createSpend held.coins #[{ amount := amount.toInt64, scriptPubKey := paid }] changeIndex feeRate.toFloat tip path)
    | .segwit a =>
      let change ← ask (a.scriptPubKey changeIndex 1)
      let total := held.coins.foldl (fun t c => t + c.amount) 0
      -- the witness of each input: an empty item, the signatures, the script
      let weight := 4 * (10 + 41 * held.coins.size + 43 * 2) + held.coins.size * (2 + 73 * a.threshold + 4 + 34 * a.keys.size)
      let fee : Int64 := (feeRate.toNat * ((weight + 3) / 4)).toInt64
      let left := total - amount.toInt64 - fee
      if left < 0 then refuse "more than the coins hold"
      let outputs : Array Transaction.Output := #[{ value := amount.toInt64, scriptPubKey := paid }] ++
        (if left ≥ 546 then #[{ value := left, scriptPubKey := change }] else #[])
      pure (segwitPSBT held outputs)
  return { vault := held.vault, coins := held.coins, fundings := held.fundings, psbt, tip, owned }

/-- The positions among `path`'s keys of the keys `master` holds. -/
def placesOf (account : AnyMultisigAccount) (path : SpendPath) (master : HDKey) : Array Nat :=
  let keys := account.keysOn path
  (Array.range keys.size).filter fun position =>
    match MultisigAccount.accountSecretKey keys[position]! master with | .ok (some _) => true | _ => false

/-- One holder of a master signs. -/
def signWith (s : Spend) (master : HDKey) (aux : UInt8) : CM Spend := do
  let before := s.approvals
  let signed ← ask (s.account.sign s.psbt master s.coins s.owned s.tip (ByteArray.mk (Array.replicate 32 aux)))
  -- signing reviewed the spend, so the account reads it
  let review ← owed "a spend that was signed, reviewed" (s.account.reviewSpend signed s.coins s.owned s.tip)
  let was ← owedE "a signed spend's transaction" (·.name) s.psbt.unsignedTransaction
  let now ← owedE "a signed spend's transaction" (·.name) signed.unsignedTransaction
  must (was.txid == now.txid) "signing changed the transaction"
  let after := s.approvals signed
  let paths := s.vault.paths
  for h : k in [0:paths.size] do
    let path := paths[k]
    let some counted := after[k]! | broken s!"after signing, who has signed on {path} cannot be said"
    if let some earlier := before[k]! then
      must (earlier.all counted.contains) s!"signing lost a signature on {path}"
    -- a leaf with a lock is signed only by a spend that meets the lock
    if !path.isRecovery || review.path == path then
      must ((placesOf s.account path master).all counted.contains) s!"a member signed and is not counted on {path}"
  return { s with psbt := signed }

/-- The members `who` names sign, one after another: bit `i` is the vault's master `i`, the last of which is
nobody's. A member the wallet refuses leaves the spend as it was; when it refuses them all, so is the call. -/
def sign (s : Spend) (who : UInt32) (aux : UInt8) : CM Spend := do
  let mut spend := s
  let mut refusal : Option String := none
  let mut signed := false
  for h : i in [0:s.vault.masters.size] do
    if who &&& ((1 : UInt32) <<< i.toUInt32) == 0 then continue
    let attempt : Except Stop Spend ← liftM (m := IO) (ExceptT.run (signWith spend s.vault.masters[i] aux))
    match attempt with
    | .ok next => spend := next; signed := true
    | .error (.refused why) => refusal := refusal <|> some why
    | .error stop => throw stop
  unless signed do refuse (refusal.getD "nobody signs")
  return spend

/-- An ECDSA signature on input `k`, made elsewhere and written into the PSBT, as a key service signs for the key
the account names by itself. `alter` 0 leaves it as made; the others are signatures that must not be counted. -/
def signFixedAt (s : Spend) (k : Nat) (alter : UInt8) : CM Spend := do
  let .segwit account := s.account | refuse "not a SegWit v0 account"
  let some (secret, fixedPublic) := s.vault.fixed | refuse "no fixed key"
  let tx ← askE (·.name) s.psbt.unsignedTransaction
  let coin ← ask (MultisigAccount.coin s.psbt k s.coins)
  let (_, digest) ← ask (account.signingContext tx k coin)
  let secret := if alter == 4 then sha256 secret else secret
  let signingPublic ← owedE "a public key" (·.name) (publicKeyOf secret)
  let made ← owed "a signature" (SegwitMultisigAccount.partialSignature secret signingPublic digest aux0)
  let signature := match alter with
    | 1 => match SegwitMultisigAccount.countedSignature? made with
      | some rs => (Secp.Ecdsa.der (rs.extract 0 32 ++ Secp.toBE32 (Secp.Spec.N - Secp.fromBE (rs.extract 32 64)))).push 0x01
      | none => made
    | 2 => made.set! (made.size - 1) 0x02
    | 3 => made.extract 0 (made.size - 1)
    | 5 => made.set! 10 (made[10]! ^^^ 1)
    | _ => made
  let before := (account.approvals s.psbt s.coins).toOption
  let psbt := s.psbt.modifyInput k (·.setPartialSignature fixedPublic signature)
  if alter != 0 && !s.tampered then
    -- a signature that must not be counted adds nobody
    if let (some earlier, some counted) := (before, (account.approvals psbt s.coins).toOption) then
      must (counted.all earlier.contains) "a signature that must not be counted was counted"
  return { s with psbt, tampered := s.tampered || alter != 0 }

/-- The key service signs: every input when `every`, or the one `input` picks. -/
def signFixed (s : Spend) (input : UInt32) (alter : UInt8) (every : Bool) : CM Spend := do
  if s.psbt.inputs.isEmpty then refuse "no inputs"
  if !every then return ← signFixedAt s (input.toNat % s.psbt.inputs.size) alter
  let mut spend := s
  for k in [0:s.psbt.inputs.size] do spend ← signFixedAt spend k alter
  return spend

/-- The signatures of both, as a PSBT combiner merges them. -/
def combine (a b : Spend) : CM Spend := do
  let combined ← askE (·.name) (a.psbt.combined #[b.psbt])
  let result := { a with psbt := combined, tampered := a.tampered || b.tampered }
  unless result.tampered do
    let other ← owedE "two spends combine one way and not the other" (·.name) (b.psbt.combined #[a.psbt])
    let paths := a.vault.paths
    for h : k in [0:paths.size] do
      let path := paths[k]
      let (some left, some right, some both, some swapped) :=
          (a.approvals[k]!, a.approvals b.psbt |>.getD k none, result.approvals[k]!, a.approvals other |>.getD k none)
        | broken s!"who has signed on {path} cannot be said of a combined spend"
      must (sameSet both (left ++ right)) s!"combining did not give the signatures of both on {path}"
      must (sameSet both swapped) s!"combining one way and the other count different signers on {path}"
  return result

/-- Written and read back: as bytes (0), as Base64 (1), or as a version 0 PSBT in Base64 (2). -/
def travel (s : Spend) (form : UInt8) : CM Spend := do
  let name : PSBTError → String := (·.name)
  let read : Except PSBTError PSBT := match form with
    | 0 => PSBT.parse s.psbt.serialized
    | 1 => PSBT.ofBase64 s.psbt.base64
    | _ => s.psbt.base64V0 >>= PSBT.ofBase64
  let psbt ← if s.tampered then askE name read else owedE "a PSBT the wallet wrote is not read back" name read
  unless s.tampered do
    if form != 2 then must (psbt.serialized == s.psbt.serialized) "a PSBT written and read back is another PSBT"
    let (before, after) := (s.approvals, s.approvals psbt)
    for h : k in [0:before.size] do
      let (some earlier, some counted) := (before[k], after[k]!) | broken "who has signed cannot be said of a PSBT read back"
      must (sameSet earlier counted) s!"a PSBT read back counts different signers on {s.vault.paths[k]!}"
  return { s with psbt }

/-! ## What a hostile co-signer can do

A PSBT's maps are changed pair by pair, and the result is kept only if the wallet reads it back from bytes: a
spend that comes out of these is one somebody could have sent. -/

def Spend.maps (s : Spend) : Array (Array PSBT.KeyValue) :=
  #[s.psbt.globals] ++ s.psbt.inputs.map (·.pairs) ++ s.psbt.outputs.map (·.pairs)

def Spend.withMaps (s : Spend) (maps : Array (Array PSBT.KeyValue)) : CM Spend := do
  let inputs := s.psbt.inputs.size
  let changed : PSBT := { globals := maps[0]!, inputs := (maps.extract 1 (1 + inputs)).map (⟨·⟩),
                          outputs := (maps.extract (1 + inputs) maps.size).map (⟨·⟩) }
  let psbt ← askE (·.name) (PSBT.parse changed.serialized)
  return { s with psbt, tampered := true }

/-- One pair of one map taken out. -/
def tamperDrop (s : Spend) (map entry : UInt32) : CM Spend := do
  let maps := s.maps
  let m := map.toNat % maps.size
  if maps[m]!.isEmpty then refuse "an empty map"
  let e := entry.toNat % maps[m]!.size
  s.withMaps (maps.set! m (maps[m]!.eraseIdx! e))

/-- One bit of one pair's value changed, or of its key when `inKey`. -/
def tamperFlip (s : Spend) (map entry byte : UInt32) (bit : UInt8) (inKey : Bool) : CM Spend := do
  let maps := s.maps
  let m := map.toNat % maps.size
  if maps[m]!.isEmpty then refuse "an empty map"
  let e := entry.toNat % maps[m]!.size
  let pair := maps[m]![e]!
  let flipped (b : ByteArray) : ByteArray :=
    if b.isEmpty then b else
      let at_ := byte.toNat % b.size
      b.set! at_ (b[at_]! ^^^ ((1 : UInt8) <<< (bit % 8)))
  let pair : PSBT.KeyValue := if inKey then { pair with key := flipped pair.key } else { pair with value := flipped pair.value }
  s.withMaps (maps.set! m (PSBT.sortPairs (maps[m]!.set! e pair)))

/-- One pair of one map written into another map as well. -/
def tamperCopy (s : Spend) (fromMap entry toMap : UInt32) : CM Spend := do
  let maps := s.maps
  let source := fromMap.toNat % maps.size
  if maps[source]!.isEmpty then refuse "an empty map"
  let pair := maps[source]![entry.toNat % maps[source]!.size]!
  let m := toMap.toNat % maps.size
  s.withMaps (maps.set! m (PSBT.sortPairs (PSBT.setPair maps[m]! pair)))

/-- A pair of the co-signer's own making. -/
def tamperSet (s : Spend) (map : UInt32) (key value : ByteArray) : CM Spend := do
  if key.isEmpty then refuse "an empty key"
  let maps := s.maps
  let m := map.toNat % maps.size
  s.withMaps (maps.set! m (PSBT.sortPairs (PSBT.setPair maps[m]! { key, value })))

/-! ## What a node would say -/

/-- The coin each input of `tx` spends, in the inputs' order. -/
def spentCoins (tx : Transaction) (coins : Array WalletUTXO) : CM (Array WalletUTXO) := do
  let mut spent : Array WalletUTXO := #[]
  for input in tx.inputs do
    let some coin := coins.find? (·.outpoint == input.previousOutput)
      | broken "a finalized transaction spends a coin the account was not told of"
    if spent.any (·.outpoint == coin.outpoint) then broken "a finalized transaction spends a coin twice"
    spent := spent.push coin
  return spent

/-- Input `k`, a Taproot script-path spend, as BIP341 and BIP342 judge it. -/
def verifiedTaproot (tx : Transaction) (k : Nat) (spent : Array WalletUTXO) (tip : UInt32) : CM Unit := do
  let input := tx.inputs[k]!
  let coin := spent[k]!
  let witness := input.witness
  must input.scriptSig.isEmpty s!"input {k}: a Taproot spend with a scriptSig"
  must (witness.size ≥ 3) s!"input {k}: not a script-path witness"
  let script := witness[witness.size - 2]!
  let some control := Tx.Taproot.ControlBlock.parse? witness[witness.size - 1]! | broken s!"input {k}: no control block"
  let root := control.path.foldl Tx.Taproot.branchHash (Tx.Taproot.leafHash control.leafVersion ⟨script⟩)
  let some (outputKey, parity) := Tx.Taproot.tweakedOutputKey control.internalKey (some root)
    | broken s!"input {k}: no output key"
  must (coin.scriptPubKey == ByteArray.mk #[0x51, 0x20] ++ outputKey && control.outputKeyParity == parity)
    s!"input {k}: the coin does not commit to the script that spends it"
  let some policy := Multisig.parsePolicy ⟨script⟩ | broken s!"input {k}: a leaf that is not one of the account's shapes"
  if let some blocks := policy.relativeLock then
    must (RelativeLock.isSatisfied blocks input.sequence tx.version) s!"input {k}: the sequence does not meet the leaf's lock"
    must (coin.height > 0 && tip ≥ coin.height && tip.toNat - coin.height.toNat + 1 ≥ blocks.toNat)
      s!"input {k}: the coin is younger than the leaf's lock"
  must (witness.size == policy.keys.size + 2) s!"input {k}: not one witness item for each key of the leaf"
  let mut valid : Int := 0
  for h : position in [0:policy.keys.size] do
    let item := witness[policy.keys.size - 1 - position]!
    if item.isEmpty then continue
    must (item.size == 64 || item.size == 65) s!"input {k}: a signature of {item.size} bytes"
    let hashType : SighashBIP341.HashType := if item.size == 64 then .default else ⟨item[64]!⟩
    must (hashType.commitsToAllOutputs && (item.size == 64 || hashType.rawValue != 0))
      s!"input {k}: a signature that does not commit to every output"
    let digest ← owedE s!"input {k}: the digest" (·.name)
      (SighashBIP341.sighash tx k (spent.map (·.spentOutput)) hashType (some (SighashBIP341.ScriptPath.ofLeaf ⟨script⟩ control.leafVersion)))
    -- a signature that is there and does not verify fails the script: BIP342 has no wrong signatures
    must ((schnorrVerify policy.keys[position] digest (item.extract 0 64)).toOption == some true)
      s!"input {k}: a signature in the witness does not verify"
    valid := valid + 1
  must (valid == policy.threshold) s!"input {k}: the witness does not carry the leaf's threshold of signatures"

/-- The keys of `OP_k <key>… OP_n OP_CHECKMULTISIG`, and `k`. -/
def multisigScript? (script : ByteArray) : Option (Nat × Array ByteArray) := do
  guard (script.size ≥ 3 && script[script.size - 1]! == 0xae)
  let threshold := script[0]!.toNat - 0x50
  let count := script[script.size - 2]!.toNat - 0x50
  guard (script[0]! > 0x50 && script[script.size - 2]! > 0x50 && threshold ≤ count && script.size == 3 + 34 * count)
  let keys := (Array.range count).map fun i => script.extract (2 + 34 * i) (35 + 34 * i)
  guard ((Array.range count).all fun i => script[1 + 34 * i]! == 0x21)
  return (threshold, keys)

/-- Input `k`, a P2WSH multisig spend, as BIP143 and `OP_CHECKMULTISIG` judge it. -/
def verifiedSegwit (tx : Transaction) (k : Nat) (spent : Array WalletUTXO) : CM Unit := do
  let input := tx.inputs[k]!
  let coin := spent[k]!
  let witness := input.witness
  must input.scriptSig.isEmpty s!"input {k}: a SegWit spend with a scriptSig"
  must (witness.size ≥ 2 && witness[0]!.isEmpty) s!"input {k}: the witness does not open with the empty item"
  let script := witness[witness.size - 1]!
  must (coin.scriptPubKey == SegwitMultisigAccount.scriptPubKeyOf script) s!"input {k}: the coin does not commit to the script that spends it"
  let some (threshold, keys) := multisigScript? script | broken s!"input {k}: not a multisig script"
  must (witness.size == threshold + 2) s!"input {k}: the witness does not carry the script's threshold of signatures"
  let some digest := SighashBIP143.sighashAll tx k script coin.amount | broken s!"input {k}: no digest"
  -- each signature must verify under a key after the one the signature before it used
  let mut next := 0
  for position in [1:witness.size - 1] do
    let some rs := SegwitMultisigAccount.countedSignature? witness[position]!
      | broken s!"input {k}: a signature that is not strict DER, low and SIGHASH_ALL"
    let some found := (List.range keys.size).find? fun i => i ≥ next && SecpCt.Ecdsa.verify rs digest keys[i]!
      | broken s!"input {k}: a signature in the witness does not verify, or is out of the keys' order"
    next := found + 1

/-- A transaction the account finalized, as a node would judge it against the coins themselves. -/
def verified (s : Spend) (tx : Transaction) : CM Unit := do
  must (!tx.inputs.isEmpty && !tx.outputs.isEmpty) "a finalized transaction without inputs or outputs"
  let spent ← spentCoins tx s.coins
  let paid := tx.outputs.foldl (fun t o => t + o.value) 0
  must (tx.outputs.all (·.value ≥ 0) && paid ≤ spent.foldl (fun t c => t + c.amount) 0)
    "a finalized transaction pays out more than it spends"
  for k in [0:tx.inputs.size] do
    match s.account with
    | .taproot _ => verifiedTaproot tx k spent s.tip
    | .segwit _ => verifiedSegwit tx k spent

/-- `tx` with one bit of the first signature in its first input's witness changed. -/
def withAChangedSignature (tx : Transaction) : Transaction :=
  match tx.inputs[0]? with
  | none => tx
  | some input =>
    match input.witness.findIdx? (·.size ≥ 64) with
    | none => tx
    | some at_ =>
      let item := input.witness[at_]!
      let witness := input.witness.set! at_ (item.set! 40 (item[40]! ^^^ 1))
      { tx with inputs := tx.inputs.set! 0 { input with witness } }

/-! ## The end of a spend -/

/-- A transaction and the spend it finishes. -/
structure Finished where
  spend : Spend
  transaction : Transaction

/-- Whether enough members have signed for the account to finalize. -/
def enoughSigned (s : Spend) (review : SpendReview) : Bool :=
  let paths := s.vault.paths
  let counted := s.approvals
  (Array.range paths.size).any fun k =>
    let path := paths[k]!
    (!path.isRecovery || review.path == path) &&
      match counted[k]! with
      | some signers => (signers.size : Int) ≥ s.account.thresholdOn path
      | none => false

def finalize (s : Spend) : CM Finished := do
  let review := s.account.reviewSpend s.psbt s.coins s.owned s.tip
  match s.account.finalizeSpend s.psbt s.coins s.owned s.tip with
  | .ok (finalized, tx) =>
    -- whatever was done to the PSBT, a transaction that comes out is one a node takes
    verified s tx
    -- and the judge is one that can say no: the same transaction with a signature changed is refused
    if let .ok _ ← liftM (m := IO) (ExceptT.run (verified s (withAChangedSignature tx))) then
      broken "the harness judges a transaction with a changed signature as good"
    must review.isOk "a spend the review refuses was finalized"
    let unsigned ← owedE "a finalized spend's transaction" (·.name) s.psbt.unsignedTransaction
    must (tx.txid == unsigned.txid) "the finalized transaction is not the one that was reviewed"
    let again ← owedE "a transaction the wallet wrote is not read back" (·.name) (Transaction.decode (tx.serialized true))
    must (again.serialized true == tx.serialized true && again.txid == tx.txid) "a transaction written and read back is another"
    -- finalizing what is finalized changes nothing a node sees
    if let .ok (_, twice) := s.account.finalizeSpend finalized s.coins s.owned s.tip then
      must (twice.serialized true == tx.serialized true) "finalizing a finalized spend gave another transaction"
    return { spend := { s with psbt := finalized }, transaction := tx }
  | .error e =>
    if !s.tampered then
      if let .ok reviewed := review then
        must (!enoughSigned s reviewed) s!"enough members signed and the spend does not finalize: {e.name}"
    refuse e.name

/-- The review of a spend against the transaction it is a review of. -/
def review (s : Spend) : CM Unit := do
  let reviewed ← ask (s.account.reviewSpend s.psbt s.coins s.owned s.tip)
  let tx ← owedE "a reviewed spend's transaction" (·.name) s.psbt.unsignedTransaction
  let spent ← spentCoins tx s.coins
  must (reviewed.outputs.size == tx.outputs.size &&
      (reviewed.outputs.zip tx.outputs).all fun (shown, real) => shown.amount == real.value && shown.scriptPubKey == real.scriptPubKey)
    "the review shows other outputs than the transaction has"
  let paid := tx.outputs.foldl (fun t o => t + o.value) 0
  let held := spent.foldl (fun t c => t + c.amount) 0
  must (reviewed.outputTotal == paid) "the review's output total is not the transaction's"
  must (reviewed.inputTotal == held) "the review's input total is not the coins'"
  must (reviewed.fee == held - paid && reviewed.fee ≥ 0) "the review's fee is not what the transaction leaves"
  let ownScripts := s.owned.filterMap fun c => (s.account.scriptPubKey c.index c.choice.toNat).toOption
  must (reviewed.outputs.all fun o => !o.isAccountOwned || ownScripts.contains o.scriptPubKey)
    "the review calls an output the account's own that pays elsewhere"

/-! ## The calls, as C sees them -/

@[export winnow_stitch_warm] def warmCall : IO (Outcome Unit) := run (liftM everyMaster)

@[export winnow_stitch_taproot_account]
def taprootAccountCall (pick count : UInt32) : IO (Outcome Vault) := run (taprootAccount pick count)

@[export winnow_stitch_timelocked_account]
def timelockedAccountCall (pick count recoveryPick blocks : UInt32) : IO (Outcome Vault) :=
  run (timelockedAccount pick count recoveryPick blocks)

@[export winnow_stitch_recovery_keys_account]
def recoveryKeysAccountCall (pick count recoveryPick recoveryCount blocks : UInt32) : IO (Outcome Vault) :=
  run (recoveryKeysAccount pick count recoveryPick recoveryCount blocks)

@[export winnow_stitch_segwit_account]
def segwitAccountCall (pick extended : UInt32) : IO (Outcome Vault) := run (segwitAccount pick extended)

@[export winnow_stitch_reread]
def rereadCall (vault : Vault) (index : UInt32) : IO (Outcome Unit) := run (reread vault index)

@[export winnow_stitch_fund]
def fundCall (vault : Vault) (amount : UInt64) (chain : UInt8) (index height : UInt32) (coinbase : Bool) (salt : UInt8) :
    IO (Outcome Coins) := run (fund vault amount chain index height coinbase salt)

@[export winnow_stitch_fund_more]
def fundMoreCall (held : Coins) (amount : UInt64) (chain : UInt8) (index height : UInt32) (coinbase : Bool) (salt : UInt8) :
    IO (Outcome Coins) := run (fundMore held amount chain index height coinbase salt)

@[export winnow_stitch_create_spend]
def createSpendCall (held : Coins) (percent feeRate ahead pathChoice changeIndex : UInt32) (toSelf : Bool) :
    IO (Outcome Spend) := run (createSpend held percent feeRate ahead pathChoice changeIndex toSelf)

@[export winnow_stitch_sign]
def signCall (s : Spend) (who : UInt32) (aux : UInt8) : IO (Outcome Spend) := run (sign s who aux)

@[export winnow_stitch_sign_fixed]
def signFixedCall (s : Spend) (input : UInt32) (alter : UInt8) (every : Bool) : IO (Outcome Spend) :=
  run (signFixed s input alter every)

@[export winnow_stitch_combine]
def combineCall (a b : Spend) : IO (Outcome Spend) := run (combine a b)

@[export winnow_stitch_travel]
def travelCall (s : Spend) (form : UInt8) : IO (Outcome Spend) := run (travel s form)

@[export winnow_stitch_tamper_drop]
def tamperDropCall (s : Spend) (map entry : UInt32) : IO (Outcome Spend) := run (tamperDrop s map entry)

@[export winnow_stitch_tamper_flip]
def tamperFlipCall (s : Spend) (map entry byte : UInt32) (bit : UInt8) (inKey : Bool) : IO (Outcome Spend) :=
  run (tamperFlip s map entry byte bit inKey)

@[export winnow_stitch_tamper_copy]
def tamperCopyCall (s : Spend) (fromMap entry toMap : UInt32) : IO (Outcome Spend) := run (tamperCopy s fromMap entry toMap)

@[export winnow_stitch_tamper_set]
def tamperSetCall (s : Spend) (map : UInt32) (key value : ByteArray) : IO (Outcome Spend) := run (tamperSet s map key value)

@[export winnow_stitch_finalize]
def finalizeCall (s : Spend) : IO (Outcome Finished) := run (finalize s)

@[export winnow_stitch_review]
def reviewCall (s : Spend) : IO (Outcome Unit) := run (review s)

end TestKit.Stitch
