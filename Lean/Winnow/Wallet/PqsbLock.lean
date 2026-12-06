import Winnow.Pqsb.Spend
import Winnow.Wallet.CoinSelection
import Winnow.Wallet.SwiftJSON

/-! # A quantum-safe lock as the wallet keeps it

What the wallet writes down of a PQSB lock (`Winnow/Pqsb`), and every way the record may change. Nothing
here is secret: the record holds the lock's script, what the chain showed of it, and, once there is one, the
signed spend. The 79 secret numbers are made again from the wallet's key when they are needed
(`Keys/PqsbKeys.lean`) and are never written.

A lock's secrets are good for one spend. A second, different spend of the same lock would show other
openings, and the level a lock was made at is stated for someone who has seen one spend. So the record is
built around one rule: **once a spend is signed, its bytes are the lock's spend for good.** `signedWith` is
the only function that sets them and it sets them once; nothing else touches them; and `merge`, by which a
backup's record meets the phone's own, keeps the phone's.

The phases:

    checking          not yet looked for through the chain's last block: its address is not shown
    fresh             looked for and never paid: the address may be shown, once
    funded            paid, and this device may spend it: it made the payment itself, or the person took it over
    inherited         paid, by a payment this device did not make (another device, a restored backup, another
                      wallet): spending it needs the person's word that no other device will
    signed            the spend is signed and kept; all that is left to do with it is to announce it
    spent             a block has the signed spend
    spentElsewhere    a block spent the coin with another transaction

A phase only moves forward, but for what a reorganisation takes back (`rolledBack`): a deposit or a spend
whose block is no longer in the chain. Even then a signed spend stays signed. `Phase.rank` is the order, and
`Winnow/Proofs/Pqsb.lean` proves the two things the rule needs: no function here changes a signed spend's
bytes, and `merge` never lowers a phase's rank. -/

namespace Winnow
open SwiftJSON

namespace PqsbLock

inductive Phase where
  | checking | fresh | funded | inherited | signed | spent | spentElsewhere
  deriving BEq, Repr, Inhabited, DecidableEq

def Phase.rank : Phase → Nat
  | .checking => 0 | .fresh => 1 | .funded => 2 | .inherited => 2 | .signed => 3 | .spent => 4 | .spentElsewhere => 4

def Phase.rawValue : Phase → String
  | .checking => "checking" | .fresh => "fresh" | .funded => "funded" | .inherited => "inherited"
  | .signed => "signed" | .spent => "spent" | .spentElsewhere => "spentElsewhere"

def Phase.all : List Phase := [.checking, .fresh, .funded, .inherited, .signed, .spent, .spentElsewhere]

/-- The first block a lock of a wallet's could be in. A lock's script is made of numbers this code derives
from the wallet's key under names of its own (`Winnow/Pqsb/…`), so no lock was paid before the code was
written: these are blocks of 29 November 2026, days before PQSB was published (2026-12-04) and before any of
this was. Looking for a lock from its wallet's first block needs nothing below them, however old the wallet. -/
def firstBlock : Tx.BitcoinNetwork → UInt32
  | .mainnet => 978_000
  | .signet => 333_000
  | .regtest => 0

/-- A payment to the lock that a block has. -/
structure Deposit where
  /-- Internal byte order. -/
  txid : ByteArray
  vout : UInt32
  amount : Int64
  height : UInt32
  deriving BEq, Inhabited

/-- A spend being searched for: where it pays and how much, and how far the search is. The same output on
the same coin gives the same spend (`Pqsb/Spend.lean`), so a search taken up again finds what it would have. -/
structure Search where
  outputScript : ByteArray
  outputValue : Int64
  /-- The first chunk of tries not finished (`Pqsb.Search.Progress`). -/
  cursor : Nat := 0
  tried : Nat := 0
  deriving BEq, Inhabited

end PqsbLock

structure PqsbLockRecord where
  /-- Which lock of the wallet: the index its seed is derived at. -/
  index : UInt32
  level : Pqsb.Level
  /-- The lock's script, 1,985 bytes: the address is its hash. -/
  script : ByteArray
  phase : PqsbLock.Phase := .checking
  /-- Whether the person made this lock here; one only looked for is not shown until it is found paid. -/
  offered : Bool := false
  /-- Whether this device may spend it: it paid the lock itself, or the person took it over. -/
  mine : Bool := false
  /-- Every block up to this one has been looked through for the lock's script. -/
  scannedThrough : Option UInt32 := none
  /-- The payment this device made to the lock (internal byte order). -/
  expectedDeposit : Option ByteArray := none
  /-- The payments blocks have, the first found first: the first is the lock's coin. -/
  deposits : Array PqsbLock.Deposit := #[]
  search : Option PqsbLock.Search := none
  /-- The spend, signed: a whole transaction with its witness. -/
  signedTx : Option ByteArray := none
  /-- The transaction a block spent the coin with, and the block's height. -/
  spendTxid : Option ByteArray := none
  spentAt : Option UInt32 := none
  deriving BEq, Inhabited

namespace PqsbLockRecord
open PqsbLock

/-- How a lock is named: the hash its address is made from, in hex. -/
def id (r : PqsbLockRecord) : String := hex (sha256 r.script)

def scriptPubKey (r : PqsbLockRecord) : ByteArray := ByteArray.mk #[0x00, 0x20] ++ sha256 r.script

/-- The lock's coin: its first payment. -/
def coin? (r : PqsbLockRecord) : Option Deposit := r.deposits[0]?

/-- The identifier of the signed spend. -/
def signedTxid? (r : PqsbLockRecord) : Option ByteArray :=
  r.signedTx.bind fun raw => ((Transaction.decode raw).toOption).map (·.txid)

/-- The phase of a paid lock that is neither signed nor spent. -/
def paidPhase (r : PqsbLockRecord) : Phase := if r.mine then .funded else .inherited

/-! ## What changes a record -/

/-- The lock was looked for through block `through`; `complete` when that is from the first block it could
be in (`firstBlock`, or the wallet's own if that is later) to the chain's last. A lock being checked then
becomes fresh, or paid if a payment was found on the way. -/
def scanned (r : PqsbLockRecord) (through : UInt32) (complete : Bool) : PqsbLockRecord :=
  let r := { r with scannedThrough := some (max through (r.scannedThrough.getD 0)) }
  if complete && r.phase == .checking then
    { r with phase := if r.deposits.isEmpty then .fresh else r.paidPhase }
  else r

/-- This device has sent a payment to the lock: the deposit it will know as its own. -/
def expecting (r : PqsbLockRecord) (txid : ByteArray) : PqsbLockRecord :=
  if r.phase == .fresh && r.offered && r.expectedDeposit.isNone then { r with expectedDeposit := some txid } else r

/-- The payment this device made to the lock was replaced by another of its own (a fee bump): the
replacement is the deposit it will know as its own. -/
def replaced (r : PqsbLockRecord) (old replacement : ByteArray) : PqsbLockRecord :=
  if r.expectedDeposit == some old then { r with expectedDeposit := some replacement } else r

/-- A block has a payment to the lock. The first is its coin; a later one is only written down. -/
def paid (r : PqsbLockRecord) (d : Deposit) : PqsbLockRecord :=
  let deposits := if r.deposits.any (fun known => known.txid == d.txid && known.vout == d.vout)
    then r.deposits.map fun known => if known.txid == d.txid && known.vout == d.vout then d else known
    else r.deposits.push d
  let r := { r with deposits, mine := r.mine || r.expectedDeposit == some d.txid }
  if r.phase == .fresh then { r with phase := r.paidPhase } else r

/-- The person says no other device will spend this lock. -/
def takenOver (r : PqsbLockRecord) : PqsbLockRecord :=
  if r.phase == .inherited then { r with phase := .funded, mine := true } else r

/-- A search for the spend begins, or goes on: only for a lock this device may spend, and for one output.
A search that is already under way for another output is not replaced. -/
def searching (r : PqsbLockRecord) (s : Search) : Option PqsbLockRecord :=
  if r.phase != .funded then none
  else match r.search with
    | none => some { r with search := some s }
    | some known => if known.outputScript == s.outputScript && known.outputValue == s.outputValue then some r else none

/-- The search got this far. -/
def progressed (r : PqsbLockRecord) (cursor tried : Nat) : PqsbLockRecord :=
  { r with search := r.search.map fun s => { s with cursor := max s.cursor cursor, tried := max s.tried tried } }

/-- The search was given up before anything was signed: another output may be chosen. -/
def searchDropped (r : PqsbLockRecord) : PqsbLockRecord :=
  if r.phase == .funded then { r with search := none } else r

/-- The spend is signed. Set once: a lock that has a signed spend takes no other, and says so by `none`. -/
def signedWith (r : PqsbLockRecord) (raw : ByteArray) : Option PqsbLockRecord :=
  match r.signedTx with
  | some known => if known == raw then some r else none
  | none => if r.phase == .funded then some { r with signedTx := some raw, phase := .signed } else none

/-- A block spent the lock's coin with the transaction `txid`. -/
def spentBy (r : PqsbLockRecord) (txid : ByteArray) (height : UInt32) : PqsbLockRecord :=
  { r with spendTxid := some txid, spentAt := some height
           phase := if r.signedTxid? == some txid then .spent else .spentElsewhere }

/-- The chain was reorganised from block `fork`: what blocks from there on showed is taken back. A signed
spend stays signed. -/
def rolledBack (r : PqsbLockRecord) (fork : UInt32) : PqsbLockRecord :=
  let r := { r with deposits := r.deposits.filter (·.height < fork)
                    scannedThrough := r.scannedThrough.map fun through => min through (fork - 1) }
  let r := match r.spentAt with
    | some height =>
      if height ≥ fork then
        { r with spentAt := none, spendTxid := none, phase := if r.signedTx.isSome then .signed else r.paidPhase }
      else r
    | none => r
  if (r.phase == .funded || r.phase == .inherited) && r.deposits.isEmpty then { r with phase := .fresh, search := none } else r

/-- The phone's record of a lock and a backup's, as one: the phone's, with what the backup knows beyond it.
A spend signed elsewhere is taken, and then no other can be signed here; a spend signed here stays. A lock
the backup knows as paid is, to this phone, one it did not pay. -/
def merge (ours theirs : PqsbLockRecord) : PqsbLockRecord :=
  let known (d : Deposit) : Bool := ours.deposits.any fun k => k.txid == d.txid && k.vout == d.vout
  let signedTx := match ours.signedTx with | some raw => some raw | none => theirs.signedTx
  let merged := { ours with
    signedTx
    offered := ours.offered || theirs.offered
    deposits := ours.deposits ++ theirs.deposits.filter (!known ·)
    scannedThrough := match ours.scannedThrough with | some through => some through | none => theirs.scannedThrough
    spendTxid := match ours.spendTxid with | some txid => some txid | none => theirs.spendTxid
    spentAt := match ours.spentAt with | some height => some height | none => theirs.spentAt }
  if theirs.phase.rank ≤ ours.phase.rank then merged
  else match theirs.phase with
    | .funded | .inherited => { merged with phase := merged.paidPhase }
    | .spent | .spentElsewhere =>
      { merged with phase := if merged.spendTxid.isSome && merged.signedTxid? == merged.spendTxid then .spent else .spentElsewhere }
    | phase => { merged with phase }

/-- A backup's record of a lock this phone has no record of. -/
def admitted (theirs : PqsbLockRecord) : PqsbLockRecord :=
  merge { index := theirs.index, level := theirs.level, script := theirs.script } theirs

/-- The phone's locks with a backup's: each of the phone's merged with the backup's of the same script, and
the backup's others admitted. -/
def mergeAll (ours theirs : Array PqsbLockRecord) : Array PqsbLockRecord :=
  let merged := ours.map fun r => match theirs.find? (·.script == r.script) with
    | some other => merge r other
    | none => r
  merged ++ (theirs.filter fun other => !ours.any (·.script == other.script)).map admitted

/-! ## Money -/

/-- The fee of a spend at `feeRate` sat/kvB that pays `outputScript`: the rate on the most the spend can
weigh. It is fixed before the search, the amount paid being part of what is searched over. -/
def feeFor (level : Pqsb.Level) (outputScript : ByteArray) (feeRate : Nat) : Int64 :=
  ((Pqsb.maxVsize level outputScript.size * feeRate + 999) / 1000).toInt64

/-- The least a lock must hold to be moved out to `outputScript` at `feeRate`: the fee, and an output nodes
relay. -/
def minimumDeposit (level : Pqsb.Level) (outputScript : ByteArray) (feeRate : Nat) : Int64 :=
  feeFor level outputScript feeRate + Int64.ofInt (CoinSelection.dustThreshold outputScript)

/-- The spend of the lock's coin to `outputScript` at `feeRate` sat/kvB, but for the two numbers the search
finds. Refused for a lock with no coin, a rate under the relay floor of 1 sat/vB, or a coin too small to
leave an output nodes relay. -/
def template (r : PqsbLockRecord) (outputScript : ByteArray) (feeRate : Nat) : Except String Pqsb.Template := do
  let some coin := r.coin? | throw "The lock has not been paid."
  unless feeRate ≥ 1000 do throw "The fee rate is below what nodes relay."
  let fee := feeFor r.level outputScript feeRate
  let value := coin.amount - fee
  unless value.toInt ≥ CoinSelection.dustThreshold outputScript do
    let tenths := feeRate / 100
    let rateText := if tenths % 10 == 0 then s!"{tenths / 10}" else s!"{tenths / 10}.{tenths % 10}"
    throw s!"The lock holds {coin.amount.toInt} sats, too little to move out at {rateText} sat/vB ({fee.toInt} sats fee). Enter a lower custom fee rate."
  return { outpoint := { txid := coin.txid, vout := coin.vout }, amount := coin.amount
           output := { value, scriptPubKey := outputScript } }

/-- The template of a search under way. -/
def searchTemplate? (r : PqsbLockRecord) : Option Pqsb.Template := do
  let coin ← r.coin?
  let s ← r.search
  return { outpoint := { txid := coin.txid, vout := coin.vout }, amount := coin.amount
           output := { value := s.outputValue, scriptPubKey := s.outputScript } }

/-! ## Written down -/

def Deposit.toJV (d : Deposit) : JV :=
  obj [("txid", some (.str (displayHex d.txid))), ("vout", some (ofInt d.vout.toNat)),
    ("amount", some (ofInt d.amount.toInt)), ("height", some (ofInt d.height.toNat))]

/-- A transaction identifier in display hex, as 32 bytes in internal order. -/
def asTxid (v : JV) : D ByteArray := do
  let some bytes := Wire.dataOfHex? (← asString v) | dataCorrupted
  unless bytes.size == 32 do dataCorrupted
  return ByteArray.reverse bytes

def Deposit.ofJV (v : JV) : D Deposit := do
  let kvs ← asObject v
  return { txid := ← key kvs "txid" asTxid, vout := ← key kvs "vout" asUInt32,
           amount := ← key kvs "amount" asInt64, height := ← key kvs "height" asUInt32 }

def Search.toJV (s : Search) : JV :=
  obj [("outputScript", some (.str (hex s.outputScript))), ("outputValue", some (ofInt s.outputValue.toInt)),
    ("cursor", some (ofInt s.cursor)), ("tried", some (ofInt s.tried))]

def asHex (v : JV) : D ByteArray := do
  let some bytes := Wire.dataOfHex? (← asString v) | dataCorrupted
  return bytes

def Search.ofJV (v : JV) : D Search := do
  let kvs ← asObject v
  return { outputScript := ← key kvs "outputScript" asHex, outputValue := ← key kvs "outputValue" asInt64,
           cursor := (← key kvs "cursor" asInt).toNat, tried := (← key kvs "tried" asInt).toNat }

def toJV (r : PqsbLockRecord) : JV :=
  obj [("index", some (ofInt r.index.toNat)), ("level", some (ofInt r.level.bits)), ("script", some (ofData r.script)),
    ("phase", some (.str r.phase.rawValue)), ("offered", some (.bool r.offered)), ("mine", some (.bool r.mine)),
    ("scannedThrough", r.scannedThrough.map (ofInt ·.toNat)),
    ("expectedDeposit", r.expectedDeposit.map fun txid => .str (displayHex txid)),
    ("deposits", some (.arr (r.deposits.map Deposit.toJV))),
    ("search", r.search.map Search.toJV), ("signedTx", r.signedTx.map ofData),
    ("spendTxid", r.spendTxid.map fun txid => .str (displayHex txid)), ("spentAt", r.spentAt.map (ofInt ·.toNat))]

/-- A lock holds at most this many payments in its record: the first is its coin, and the rest are there to
be shown. -/
def maximumDeposits : Nat := 100
/-- A wallet keeps at most this many locks. -/
def maximumLocks : Nat := 200

/-- A record read back. Refused unless the script is a lock's of the level it names, the phase is one that
goes with what else the record holds, and a signed spend is a transaction: a record a phone acts on is one it
could have written. -/
def ofJV (v : JV) : D PqsbLockRecord := do
  let kvs ← asObject v
  let index ← key kvs "index" asUInt32
  let some level := Pqsb.Level.ofBits? (← key kvs "level" asInt).toNat | dataCorrupted
  let script ← key kvs "script" asData
  let some phase := Phase.all.find? (·.rawValue == (← key kvs "phase" asString)) | dataCorrupted
  let deposits ← key kvs "deposits" (asArray Deposit.ofJV)
  let r : PqsbLockRecord := {
    index, level, script, phase, deposits
    offered := ← key kvs "offered" asBool, mine := ← key kvs "mine" asBool
    scannedThrough := ← keyIfPresent kvs "scannedThrough" asUInt32
    expectedDeposit := ← keyIfPresent kvs "expectedDeposit" asTxid
    search := ← keyIfPresent kvs "search" Search.ofJV
    signedTx := ← keyIfPresent kvs "signedTx" asData
    spendTxid := ← keyIfPresent kvs "spendTxid" asTxid
    spentAt := ← keyIfPresent kvs "spentAt" asUInt32 }
  unless ((Pqsb.recognise script).map (·.level)) == some level do dataCorrupted
  unless deposits.size ≤ maximumDeposits do dataCorrupted
  -- signed and spent say there is a spend, and no phase before them has one
  if (phase == .signed || phase == .spent) && r.signedTx.isNone then dataCorrupted
  if phase.rank < Phase.signed.rank && r.signedTx.isSome then dataCorrupted
  if r.signedTx.isSome && r.signedTxid?.isNone then dataCorrupted
  unless (phase == .spent || phase == .spentElsewhere) == r.spentAt.isSome do dataCorrupted
  return r

/-- A backup's locks, bounded before anything of them is kept, and no script twice. -/
def checkShape (records : Array PqsbLockRecord) : Except String Unit := do
  unless records.size ≤ maximumLocks do throw s!"bundle declares {records.size} locks, above the {maximumLocks} limit"
  unless (records.toList.map (·.script)).eraseDups.length == records.size do throw "a lock is in the bundle twice"

end PqsbLockRecord
end Winnow
