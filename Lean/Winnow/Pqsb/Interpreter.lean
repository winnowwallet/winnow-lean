import Secp.Der
import SecpCt.Ecdsa
import Winnow.Crypto
import Winnow.Tx.Script
import Winnow.Tx.SighashBIP143

/-! # A Script interpreter for one kind of spend: a P2WSH coin whose script is a PQSB lock's

The rest of the wallet builds scripts and never runs one: a multisig account's spend is checked by counting
signatures. A PQSB lock's spend cannot be checked that way. Its script moves commitments about the stack, hashes,
compares lengths and checks 37 signatures against ten digests, one for each OP_CODESEPARATOR, and a spend that
is wrong anywhere shows nine secret numbers for nothing. So before a spend is kept, this runs it.

It is not Bitcoin's interpreter. It knows the opcodes the two layouts of a lock's script have (the lock with
pins, and the lock with tags over groups, which adds OP_2DUP, OP_3DUP, OP_SUB and OP_ABS) and no others, has no branches, no
second stack and no hash type but SIGHASH_ALL, and refuses everything else: a script it accepts is one Bitcoin
Core accepts and relays, and a script it refuses may still be valid. What it holds a spend to:

* consensus: a script of at most 10,000 bytes and 201 operations, items of at most 520 bytes, a stack of at
  most 1,000, the witness script hashing to the coin's program, and one true item left at the end;
* what Core relays and does not require (its standard script flags): pushes and numbers written the shortest
  way, signatures in strict DER with the second number in the lower half, compressed keys, and no signature
  that fails except the empty one;
* `standard`, apart: the limits Core's relay puts on a P2WSH witness (a script of 3,600 bytes, 100 items of 80).

A signature commits to the script from just after the last OP_CODESEPARATOR that ran (BIP143), which is how
one script gets ten digests out of one transaction.

Nothing here is secret: a transaction and the coin it spends. -/

namespace Winnow
namespace Pqsb
namespace Interpreter
open Script

/-- Why a spend was refused; `at_` is the offset of the opcode in the script. -/
inductive Failure where
  | noInput
  | notWitnessScriptHash
  | scriptSigNotEmpty
  | emptyWitness
  | wrongScript
  | scriptTooLong
  | itemTooLong
  | tooManyOperations
  | tooManyItems
  | truncated (at_ : Nat)
  | notMinimal (at_ : Nat)
  | unsupported (opcode : UInt8) (at_ : Nat)
  | shortStack (at_ : Nat)
  | badNumber (at_ : Nat)
  | notEqual (at_ : Nat)
  | hashType (at_ : Nat)
  | signatureEncoding (at_ : Nat)
  | keyEncoding (at_ : Nat)
  | signature (at_ : Nat)
  | notClean
  | falseResult
  deriving BEq, Repr, Inhabited

def Failure.describe : Failure → String
  | .noInput => "the transaction has no such input"
  | .notWitnessScriptHash => "the coin is not locked to a witness script's hash"
  | .scriptSigNotEmpty => "the input has a signature script"
  | .emptyWitness => "the input has no witness"
  | .wrongScript => "the witness script does not hash to the coin's program"
  | .scriptTooLong => "the script is over 10,000 bytes"
  | .itemTooLong => "an item is over 520 bytes"
  | .tooManyOperations => "the script has more than 201 operations"
  | .tooManyItems => "the stack is over 1,000 items"
  | .truncated at_ => s!"the script ends inside a push at {at_}"
  | .notMinimal at_ => s!"the push at {at_} is not written the shortest way"
  | .unsupported opcode at_ => s!"opcode {opcode} at {at_} is not one a lock's script has"
  | .shortStack at_ => s!"the operation at {at_} asks for more than the stack holds"
  | .badNumber at_ => s!"the operation at {at_} was given something that is no number"
  | .notEqual at_ => s!"OP_EQUALVERIFY at {at_}: the two items differ"
  | .hashType at_ => s!"the signature checked at {at_} is not of type ALL"
  | .signatureEncoding at_ => s!"the signature checked at {at_} is not strict DER"
  | .keyEncoding at_ => s!"the key at {at_} is not a compressed key"
  | .signature at_ => s!"the signature checked at {at_} does not verify"
  | .notClean => "the script does not end with one item"
  | .falseResult => "the script ends with false"

abbrev M := Except Failure

def maxScriptSize : Nat := 10000
def maxItemSize : Nat := 520
def maxOperations : Nat := 201
def maxStackItems : Nat := 1000

/-- A script number: at most four bytes, least significant first, the sign in the last byte's first bit,
and written the shortest way (Core's `CScriptNum` with the minimal rule). -/
def number? (b : ByteArray) : Option Int :=
  if h : b.size = 0 then some 0
  else if b.size > 4 then none
  else
    let last := b[b.size - 1]'(by omega)
    let needed := last &&& 0x7f != 0 ||
      (if h2 : 2 ≤ b.size then (b[b.size - 2]'(by omega)) &&& 0x80 != 0 else false)
    if !needed then none
    else
      let low := (b.extract 0 (b.size - 1)).toList.foldr (fun x acc => acc * 256 + x.toNat) 0
      let magnitude : Nat := (last &&& 0x7f).toNat * 256 ^ (b.size - 1) + low
      some (if last &&& 0x80 != 0 then -(magnitude : Int) else (magnitude : Int))

/-- A number as a script puts one on the stack. -/
def ofNumber (n : Int) : ByteArray :=
  let rec digits : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | fuel + 1, m, acc => if m == 0 then acc else digits fuel (m / 256) (acc.push (m % 256).toUInt8)
  let body := digits 9 n.natAbs .empty
  match body.data.back? with
  | none => body
  | some top =>
    if top &&& 0x80 != 0 then body.push (if n < 0 then 0x80 else 0)
    else if n < 0 then (body.extract 0 (body.size - 1)).push (top ||| 0x80)
    else body

/-- Whether an item is true: any byte but zero, where the last may also be the sign of a zero. -/
def truthy (b : ByteArray) : Bool :=
  b.toList.zipIdx.any fun (x, i) => x != 0 && !(i + 1 == b.size && x == 0x80)

/-- What a signature check needs of the spend: the transaction, which input, and the coin's amount. -/
structure Context where
  tx : Transaction
  index : Nat
  amount : Int64

structure State where
  stack : Array ByteArray
  /-- Where the script code a signature commits to begins: just after the last OP_CODESEPARATOR that ran. -/
  code : Nat := 0
  operations : Nat := 0

def State.push (s : State) (item : ByteArray) : State := { s with stack := s.stack.push item }

def pop (at_ : Nat) (stack : Array ByteArray) : M (ByteArray × Array ByteArray) :=
  match stack.back? with
  | some top => pure (top, stack.pop)
  | none => throw (.shortStack at_)

/-- OP_CHECKSIG's answer for a signature and a key: false for the empty signature, true for one that
verifies, and a failure of the whole script for anything else. -/
def checkSignature (ctx : Context) (script : ByteArray) (code at_ : Nat) (signature key : ByteArray) : M Bool :=
  match signature.data.back? with
  | none => pure false
  | some type => do
    unless type == SighashBIP143.hashTypeAll do throw (.hashType at_)
    let some rs := Secp.Ecdsa.parseDer (signature.extract 0 (signature.size - 1)) | throw (.signatureEncoding at_)
    unless key.size == 33 && (key.data[0]? == some 2 || key.data[0]? == some 3) do throw (.keyEncoding at_)
    let some digest := SighashBIP143.sighashAll ctx.tx ctx.index (script.extract code script.size) ctx.amount
      | throw .noInput
    unless SecpCt.Ecdsa.verify rs digest key do throw (.signature at_)
    pure true

/-- One operation that is not a push, at `at_`. -/
def operation (ctx : Context) (script : ByteArray) (at_ : Nat) (op : UInt8) (s : State) : M State := do
  if s.operations + 1 > maxOperations then throw .tooManyOperations
  let s := { s with operations := s.operations + 1 }
  if op == Op.pick || op == Op.roll then
    let (top, stack) ← pop at_ s.stack
    let some n := number? top | throw (.badNumber at_)
    if n < 0 then throw (.shortStack at_)
    let depth := n.toNat
    if h : depth < stack.size then
      let i := stack.size - 1 - depth
      let item := stack[i]'(by omega)
      pure { s with stack := if op == Op.roll then (stack.eraseIdx i (by omega)).push item else stack.push item }
    else throw (.shortStack at_)
  else if op == Op.over then
    if h : 2 ≤ s.stack.size then pure (s.push (s.stack[s.stack.size - 2]'(by omega)))
    else throw (.shortStack at_)
  else if op == Op.twoDrop then
    if s.stack.size < 2 then throw (.shortStack at_) else pure { s with stack := s.stack.pop.pop }
  else if op == Op.size then
    match s.stack.back? with
    | some top => pure (s.push (ofNumber top.size))
    | none => throw (.shortStack at_)
  else if op == Op.equalVerify then
    let (a, stack) ← pop at_ s.stack
    let (b, stack) ← pop at_ stack
    if a == b then pure { s with stack } else throw (.notEqual at_)
  else if op == Op.add then
    let (a, stack) ← pop at_ s.stack
    let (b, stack) ← pop at_ stack
    match number? a, number? b with
    | some x, some y => pure { s with stack := stack.push (ofNumber (x + y)) }
    | _, _ => throw (.badNumber at_)
  else if op == Op.sub then
    let (a, stack) ← pop at_ s.stack
    let (b, stack) ← pop at_ stack
    match number? a, number? b with
    | some x, some y => pure { s with stack := stack.push (ofNumber (y - x)) }
    | _, _ => throw (.badNumber at_)
  else if op == Op.abs then
    let (a, stack) ← pop at_ s.stack
    match number? a with
    | some x => pure { s with stack := stack.push (ofNumber (Int.ofNat x.natAbs)) }
    | none => throw (.badNumber at_)
  else if op == Op.twoDup then
    if h : 2 ≤ s.stack.size then
      pure ((s.push (s.stack[s.stack.size - 2]'(by omega))).push (s.stack[s.stack.size - 1]'(by omega)))
    else throw (.shortStack at_)
  else if op == Op.threeDup then
    if h : 3 ≤ s.stack.size then
      pure (((s.push (s.stack[s.stack.size - 3]'(by omega))).push (s.stack[s.stack.size - 2]'(by omega))).push
        (s.stack[s.stack.size - 1]'(by omega)))
    else throw (.shortStack at_)
  else if op == Op.ripemd160 then
    let (a, stack) ← pop at_ s.stack
    pure { s with stack := stack.push (ripemd160 a) }
  else if op == Op.hash160 then
    let (a, stack) ← pop at_ s.stack
    pure { s with stack := stack.push (hash160 a) }
  else if op == Op.codeSeparator then pure { s with code := at_ + 1 }
  else if op == Op.checkSig || op == Op.checkSigVerify then
    let (key, stack) ← pop at_ s.stack
    let (signature, stack) ← pop at_ stack
    let ok ← checkSignature ctx script s.code at_ signature key
    if op == Op.checkSigVerify then
      if ok then pure { s with stack } else throw (.signature at_)
    else pure { s with stack := stack.push (if ok then ⟨#[1]⟩ else .empty) }
  else throw (.unsupported op at_)

/-- The `length` bytes a push at `at_` carries after its `head` bytes of opcode and length. -/
def pushed (script : ByteArray) (at_ head length : Nat) (s : State) : M (Nat × State) :=
  if length > maxItemSize then throw .itemTooLong
  else if at_ + head + length > script.size then throw (.truncated at_)
  else
    let item := script.extract (at_ + head) (at_ + head + length)
    -- one byte from 1 to 16, or −1, has an opcode of its own
    let hasOpcode := head == 1 && length == 1 &&
      (match item.data[0]? with | some x => (1 ≤ x && x ≤ 16) || x == 0x81 | none => false)
    if hasOpcode then throw (.notMinimal at_) else pure (at_ + head + length, s.push item)

/-- The opcode at `at_`, run: where the next one is, and the state after. -/
def step (ctx : Context) (script : ByteArray) (at_ : Nat) (s : State) : M (Nat × State) :=
  if h : at_ < script.size then
    let op := script[at_]
    let n := op.toNat
    if op == Op.zero then pure (at_ + 1, s.push .empty)
    else if n ≤ 75 then pushed script at_ 1 n s
    else if op == Op.pushData1 then
      match script.data[at_ + 1]? with
      | some length => if length.toNat < 76 then throw (.notMinimal at_) else pushed script at_ 2 length.toNat s
      | none => throw (.truncated at_)
    else if op == Op.pushData2 then
      match script.data[at_ + 1]?, script.data[at_ + 2]? with
      | some low, some high =>
        let length := low.toNat + 256 * high.toNat
        if length < 256 then throw (.notMinimal at_) else pushed script at_ 3 length s
      | _, _ => throw (.truncated at_)
    else if op == Op.pushData4 then throw (.notMinimal at_)
    else if 0x51 ≤ n && n ≤ 0x60 then pure (at_ + 1, s.push ⟨#[(n - 0x50).toUInt8]⟩)
    else do
      let s ← operation ctx script at_ op s
      pure (at_ + 1, s)
  else pure (at_, s)

/-- Runs `script` on the stack `items`, the witness without its script, for input `ctx.index` of `ctx.tx`:
succeeds if it ends with one true item. Every step moves on by a byte at least, so the script's length is
steps enough. -/
def run (ctx : Context) (script : ByteArray) (items : Array ByteArray) : M Unit := do
  if script.size > maxScriptSize then throw .scriptTooLong
  if items.any (·.size > maxItemSize) then throw .itemTooLong
  if items.size > maxStackItems then throw .tooManyItems
  let rec loop : Nat → Nat → State → M State
    | 0, _, s => pure s
    | fuel + 1, at_, s =>
      if at_ ≥ script.size then pure s
      else do
        let (next, s) ← step ctx script at_ s
        if s.stack.size > maxStackItems then throw .tooManyItems
        loop fuel next s
  let final ← loop script.size 0 { stack := items }
  match final.stack with
  | #[last] => if truthy last then pure () else throw .falseResult
  | _ => throw .notClean

/-- The program of a version 0 output that pays a script's hash: `OP_0` and 32 bytes. -/
def program? (scriptPubKey : ByteArray) : Option ByteArray :=
  if scriptPubKey.size == 34 && scriptPubKey.extract 0 2 == ⟨#[0x00, 0x20]⟩ then some (scriptPubKey.extract 2 34)
  else none

/-- Whether input `index` of `tx` spends `coin`, a P2WSH output, as Bitcoin Core would accept and relay it:
the last witness item is the script the coin's program is the hash of, and it runs to true on the items
before it. -/
def verifyInput (tx : Transaction) (index : Nat) (coin : Transaction.Output) : M Unit := do
  let some input := tx.inputs[index]? | throw .noInput
  let some program := program? coin.scriptPubKey | throw .notWitnessScriptHash
  unless input.scriptSig.size == 0 do throw .scriptSigNotEmpty
  let some script := input.witness.back? | throw .emptyWitness
  unless sha256 script == program do throw .wrongScript
  run { tx, index, amount := coin.value } script input.witness.pop

def maxStandardScript : Nat := 3600
def maxStandardItems : Nat := 100
def maxStandardItemSize : Nat := 80

/-- Whether a P2WSH witness is within what Bitcoin Core relays: `items` is the witness without its script. -/
def standard (script : ByteArray) (items : Array ByteArray) : Bool :=
  script.size ≤ maxStandardScript && items.size ≤ maxStandardItems && items.all (·.size ≤ maxStandardItemSize)

end Interpreter
end Pqsb
end Winnow
