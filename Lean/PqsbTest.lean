import Winnow
import Lean.Data.Json
import TestKit.Check

/-! # PQSB locks: the script against mainnet, and the search against the hashing everything else uses

The lock's script, its interpreter and its verifier (`Winnow/Pqsb/{Params,LockScript,Interpreter,Verify}.lean`)
are written from the paper; what they are held to here is the chain:

* `params`: the lock's first number is the x coordinate of G/2, the order is the curve's, and the bounds on a
  signature's second number are exactly the ones DER gives each length;
* `numbers`: script numbers read and written, and the ones Bitcoin Core calls not minimal refused;
* `scripts`: small scripts of the interpreter's opcodes, each with the answer worked out by hand, and its
  refusals: an opcode it does not know, a push written the long way, 202 operations, a stack that is not clean;
* `mainnet`: `Vectors/pqsb-mainnet-spends.json` (`scripts/pqsb-mainnet-vectors`), the spends of a level 80 and a
  level 88 lock mined in December 2026. Each script is rebuilt byte for byte from its commitments and key,
  each spend runs to true, is within the relay limits, shows T of exactly its level's lengths and leaves 120
  arrangements; and each is refused with one satoshi less, another locktime, any witness item changed or two
  tags exchanged;
* `orders`: the count of arrangements against every one of the 362,880 orders tried on a model of the script's
  picks, and the share of a signer's solutions within the cutoff against the paper's 95%.

A lock of this wallet's own (`Winnow/Pqsb/{KeyGen,Predicate,Spend}.lean`, `Winnow/Keys/PqsbKeys.lean`,
`Winnow/Wallet/PqsbLock.lean`):

* `keygen`: secrets from a seed at every level pass the paper's check, each number in a cell of its own and
  the cells in no order of the pool; what the check refuses; a lock's seed from an account key;
* `predicate`: the distance test, the witness items made from it and the script's four signature checks agree,
  on and either side of each bound of each length;
* `spend`: the plain search stops at the first solution, the spend signed there verifies as a stranger would
  verify it, signed again it is the same bytes, and no other locktime or job is signed;
* `vectors`: `Vectors/pqsb-vectors.json` (`scripts/pqsb-vectors`, Python, none of the wallet's code): three
  seeds from an account key, five locks, and six spends whose transactions are the same byte for byte;
* `record`: the wallet's record of a lock through every change it can make, a signed spend set once and never
  changed, what a reorganisation takes back, a backup's record merged without ever going back, the record
  written and read, the fee and the least deposit, and locks in a backup file (version 5).

`Winnow/Pqsb/Sha256Words.lean` writes SHA-256's compression function out a second time for the signer's
search, and `Winnow/Pqsb/Search.lean` hashes only the end of a preimage with it. Neither is proved; here each
is held to `Secp/Sha256.lean`, the transcription the proofs are about:

* `kernel`: the compression function on 2,000 states and blocks, and the second hash of a double SHA-256;
* `preimage`: `SighashBIP143.preimageAll` hashes to `sighashAll` and ends with the locktime and the hash type;
* `tails`: a preimage of every length from 8 to 330 bytes and of the two lengths a lock's search hashes, each
  with five locktimes: the tail's digest is the double SHA-256 of the whole preimage, and the only preimages
  with no tail are those whose locktime lies across two blocks;
* `scan`: on a real lock's job, the tails give the digests of the whole transactions, the locktimes `scanChunk`
  reports among 8,000 are the ones those give, no try that passes the first position is refused by the table,
  and a range scanned in two parts gives the same as in one;
* `lookup`: the first position's test by a lookup against the plain one, at every length, on and either side
  of each bound of each of a lock's 158 numbers, and where both signs pass;
* `fast`: the search on one, two and six threads finds the transaction the plain search and
  `scripts/pqsb-vectors` find, nothing before it, and the same when stopped and taken up again;
* `calibrate`: the measurement runs and counts something.

Run from `Lean/`. Exits 1 on any failure. -/

open Winnow Winnow.Pqsb Lean TestKit
open Secp.Sha256 (State)

def field (j : Json) (k : String) : String := (j.getObjValAs? String k).toOption.getD ""
def bytesOf (j : Json) (k : String) : ByteArray := ofHex! (field j k)
def natOf (j : Json) (k : String) : Nat := (j.getObjValAs? Nat k).toOption.getD 0
def listOf (j : Json) (k : String) : Array Json := (j.getObjValAs? (Array Json) k).toOption.getD #[]
def readJson (path : String) : IO Json := do IO.ofExcept (Json.parse (← IO.FS.readFile path))

/-- A txid as explorers print it. -/
def txidHex (tx : Transaction) : String := hex (Winnow.ByteArray.reverse tx.txid)

/-! ## The lock's numbers -/

def params : TM Unit := do
  check "the order is the curve's" (Secp.fromBE (SecpCt.Sc.neg SecpCt.Sc.one).bytes + 1 == order)
  let half := SecpCt.Sc.inv ⟨2, 0, 0, 0⟩
  check "a half is (N + 1)/2" (Secp.fromBE half.bytes == (order + 1) / 2)
  let some point := SecpCt.generatorMul half | throw "G/2 is no point"
  check "the first number is the x coordinate of G/2" (point.xBytes == r32 && r.size == 21) (hex point.xBytes)
  check "and G/2 doubled is the generator"
    ((SecpCt.pointMul ⟨2, 0, 0, 0⟩ point).map (·.compressed) == (SecpCt.generatorMul SecpCt.Sc.one).map (·.compressed))
  for length in [55, 56, 57, 58, 59] do
    let (least, greatest) := bounds length
    let size (u : Nat) : Nat := (Secp.Ecdsa.der (r32 ++ Secp.toBE32 u)).size + 1
    check s!"a signature is {length} bytes from the least second number to the greatest, and not beyond"
      (size least == length && size greatest == length && size (least - 1) == length - 1 && size (greatest + 1) == length + 1)
      s!"{size least} {size greatest} {size (least - 1)} {size (greatest + 1)}"
  check "the reach is the greatest second number of 59 bytes" (reach == 2 ^ 247 - 1)
  check "the lengths: the level's first, then eight of 59"
    (Level.all.map (fun l => (lengths l).toList) ==
      [58, 57, 56, 55].map fun first => first :: List.replicate 8 59)
  check "the levels by their bits" (Level.all.map (fun l => Level.ofBits? l.bits) == Level.all.map some &&
    (Level.ofBits? 87).isNone)
  check "numbers as a witness carries them"
    ([0, 1, 16, 78, 127, 128, 255, 256, 520].map (fun n => hex (numberBytes n)) ==
      ["", "01", "10", "4e", "7f", "8000", "ff00", "0001", "0802"])

open Interpreter in
def numbers : TM Unit := do
  let values : List Int := [0, 1, -1, 16, 17, 127, 128, -127, -128, 255, 256, 520, 32767, 32768, -32768, 0x7fffffff, -0x7fffffff]
  check "a number written is the number read" (values.all fun n => number? (ofNumber n) == some n)
  check "numbers as Bitcoin writes them"
    ([0, 1, -1, 127, 128, -128, 255, 256, -255].map (fun n => hex (ofNumber n)) ==
      ["", "01", "81", "7f", "8000", "8080", "ff00", "0001", "ff80"])
  for bad in ["00", "80", "0100", "0180", "7f00", "0000", "0102030405", "ffffff7f00"] do
    check s!"{bad} is no number" (number? (ofHex! bad)).isNone
  check "ff00 and ff80 are numbers" (number? (ofHex! "ff00") == some 255 && number? (ofHex! "ff80") == some (-255))
  check "what is true" (["01", "0001", "80", "0080", "8000", "ff"].map (fun h => truthy (ofHex! h)) ==
    [true, true, false, false, true, true] && !truthy .empty)

/-! ## The interpreter on scripts small enough to work out by hand -/

/-- A transaction with one input and one output, for scripts that check no signature. -/
def plainTx : Transaction := {
  version := 2
  inputs := #[{ previousOutput := { txid := Search.filler "txid" 32, vout := 0 }, scriptSig := .empty, sequence := 0x80000000 }]
  outputs := #[{ value := 1000, scriptPubKey := ofHex! "001479922646e668f40141636bc96608fbe2b5b51d68" }]
  locktime := 500000000 }

def runScript (script : ByteArray) (items : Array ByteArray := #[]) : Except Interpreter.Failure Unit :=
  Interpreter.run { tx := plainTx, index := 0, amount := 1000 } script items

open Interpreter in
def scripts : TM Unit := do
  let ok (name : String) (code : String) (items : Array String := #[]) : IO Unit :=
    match runScript (ofHex! code) (items.map ofHex!) with
    | .ok () => check name true
    | .error got => check name false got.describe
  let no (name : String) (code : String) (failure : Failure) (items : Array String := #[]) : IO Unit :=
    match runScript (ofHex! code) (items.map ofHex!) with
    | .ok () => check name false "accepted"
    | .error got => check name (got == failure) got.describe
  ok "OP_1 is true" "51"
  no "OP_0 is false" "00" .falseResult
  no "nothing is not clean" "" .notClean
  no "two items are not clean" "5151" .notClean
  ok "1 2 OP_ADD 3 OP_EQUALVERIFY" "5152935388" (items := #["01"])
  no "1 2 OP_ADD 4 OP_EQUALVERIFY" "515293548851" (.notEqual 4)
  -- 11 22 33, 2 OP_PICK copies 11; OP_EQUALVERIFY against 11; OP_2DROP leaves 11
  ok "OP_PICK copies" "52790111886d" (items := #["11", "22", "33"])
  -- 11 22 33, 2 OP_ROLL moves 11 to the top; then 33 is on top, then 22 is left
  ok "OP_ROLL moves" "527a011188013388" (items := #["11", "22", "33"])
  no "OP_PICK deeper than the stack" "5379" (.shortStack 1) (items := #["11", "22", "33"])
  no "OP_PICK of a depth below zero" "79" (.shortStack 0) (items := #["11", "81"])
  no "OP_ROLL of what is no number" "7a" (.badNumber 0) (items := #["11", "0100"])
  ok "OP_OVER copies the second item" "780111886d51" (items := #["11", "22"])
  ok "OP_SIZE counts bytes and leaves the item" "825388" (items := #["aabbcc"])
  ok "OP_SIZE of nothing is nothing" "8200886d51" (items := #["01", ""])
  ok "OP_HASH160 is RIPEMD-160 of SHA-256" ("a914" ++ hex (hash160 (ofHex! "aabb")) ++ "8851") (items := #["aabb"])
  ok "OP_RIPEMD160 of a tag is the commitment" ("a614" ++ hex (hash160 (ofHex! "aabb")) ++ "8851")
    (items := #[hex (sha256 (ofHex! "aabb"))])
  no "OP_DUP is not known" "7651" (.unsupported 0x76 0) (items := #["01"])
  no "OP_IF is not known" "5163" (.unsupported 0x63 1)
  no "OP_1NEGATE is not known" "4f" (.unsupported 0x4f 0)
  no "a byte pushed the long way" "0105" (.notMinimal 0)
  no "75 bytes under OP_PUSHDATA1" ("4c4b" ++ hex (Search.filler "p" 75)) (.notMinimal 0)
  ok "76 bytes under OP_PUSHDATA1" ("4c4c" ++ hex (Search.filler "p" 76))
  no "255 bytes under OP_PUSHDATA2" ("4dff00" ++ hex (Search.filler "p" 255)) (.notMinimal 0)
  no "OP_PUSHDATA4" ("4e01000000aa") (.notMinimal 0)
  no "a push the script ends in" "05aabb" (.truncated 0)
  no "521 bytes pushed" ("4d0902" ++ hex (Search.filler "p" 521)) .itemTooLong
  no "an item of 521 bytes" "51" .itemTooLong (items := #[hex (Search.filler "p" 521)])
  let drops (n : Nat) : String := String.join (List.replicate n "6d")
  let ones (n : Nat) : Array String := Array.replicate n "01"
  ok "201 operations" (drops 201) (items := ones 403)
  no "202 operations" (drops 202) .tooManyOperations (items := ones 405)
  no "a stack of 1,001" "51" .tooManyItems (items := ones 1000)
  no "a script of 10,001 bytes" (hex (ByteArray.mk (Array.replicate 10001 0x51))) .scriptTooLong
  let key := "02" ++ hex (Search.filler "k" 32)
  let generator := "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798"
  no "the empty signature under OP_CHECKSIGVERIFY" "ad51" (.signature 0) (items := #["", key])
  no "the empty signature under OP_CHECKSIG is false" "ac" .falseResult (items := #["", key])
  no "a signature of another type" "ac" (.hashType 0) (items := #["300602010102010102", key])
  no "a signature that is not DER" "ac" (.signatureEncoding 0) (items := #["30070201010202000101", key])
  no "a key that is not compressed" "ac" (.keyEncoding 0) (items := #["300602010102010101", "04" ++ hex (Search.filler "k" 64)])
  no "a signature that does not verify" "ac" (.signature 0) (items := #["300602010102010101", generator])
  let zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)
  check "what nodes relay for a script hash" (standard (zeros 3600) (Array.replicate 100 (zeros 80)) &&
    !standard (zeros 3601) #[] && !standard .empty (Array.replicate 101 .empty) && !standard .empty #[zeros 81])

/-! ## The two mainnet spends -/

/-- Every order of a list. -/
def ordersOf : List Nat → List (List Nat)
  | [] => [[]]
  | xs => xs.flatMap fun x => (ordersOf (xs.erase x)).map (x :: ·)
termination_by xs => xs.length
decreasing_by
  simp_wf
  rename_i h
  exact (List.length_erase_of_mem h) ▸ Nat.sub_lt (List.length_pos_of_mem h) (by decide)

/-- The script's picks as a model of their own: whether it takes the openings of `order`, a pool place for
each position, from someone who can show the tag of every place in `known`. -/
def takes (pool : Nat) (order : List Nat) (known : List Nat) : Bool := Id.run do
  let mut left := List.range pool
  let mut i := 0
  for entry in order do
    match left.findIdx? (· == entry) with
    | none => return false
    | some depth =>
      left := left.eraseIdx depth
      if i < pins then
        match left[depth + i]? with
        | none => return false
        | some place =>
          unless known.contains place do return false
          left := left.eraseIdx (depth + i)
    i := i + 1
  return true

/-- The orders the model takes, counted one by one. The forger knows the tags the spend showed and the tag of
every opening it showed: an opening's own tag never helps, the opening being needed at a position. -/
def countedOrders (gates pinned : Array Nat) : Nat :=
  ((ordersOf gates.toList).filter fun order => takes poolSize order (pinned.toList ++ gates.toList)).length

def mainnet : TM Unit := do
  let file ← readJson "Vectors/pqsb-mainnet-spends.json"
  let spends := listOf file "spends"
  check "two mainnet spends" (spends.size == 2) s!"{spends.size}"
  for v in spends do
    let bits := natOf v "level"
    let name := s!"level {bits}"
    let some level := Level.ofBits? bits | throw s!"{name}: no such level"
    let funding ← needE s!"{name}: funding" unnamed (Transaction.decode (bytesOf v "funding"))
    let spend ← needE s!"{name}: spend" unnamed (Transaction.decode (bytesOf v "spend"))
    check s!"{name}: the transactions hash to their txids"
      (txidHex funding == field v "fundingTxid" && txidHex spend == field v "spendTxid")
    let vout := natOf v "vout"
    let some coin := funding.outputs[vout]? | throw s!"{name}: no output {vout}"
    let some input := spend.inputs[0]? | throw s!"{name}: no input"
    check s!"{name}: the spend's one input is the lock's coin"
      (spend.inputs.size == 1 && input.previousOutput.txid == funding.txid && input.previousOutput.vout.toNat == vout)
    let some script := input.witness.back? | throw s!"{name}: no witness"
    match verifySpend spend 0 coin with
    | .error failure => check s!"{name}: the spend verifies" false failure.describe
    | .ok report =>
      check s!"{name}: the spend verifies" true
      check s!"{name}: the lock is of its level" (report.lock.level == level)
      check s!"{name}: the script is rebuilt byte for byte" (report.lock.script == script && script.size == scriptSize)
      check s!"{name}: the lock pays the script's hash" (report.lock.scriptPubKey == coin.scriptPubKey)
      check s!"{name}: T has exactly the level's lengths" (report.lengths == lengths level) s!"{report.lengths}"
      check s!"{name}: every signature has the lock's first number" report.sameFirstNumber
      check s!"{name}: the spend leaves 120 arrangements" (report.arrangements == cutoff) s!"{report.arrangements}"
      check s!"{name}: counted one by one, the orders are as many" (countedOrders report.gates report.pinned == report.arrangements)
      check s!"{name}: nine places opened and four pinned, all different"
        (report.gates.size == positions && report.pinned.size == pins &&
          (report.gates ++ report.pinned).toList.eraseDups.length == positions + pins)
      let some (ordinary, opened, _) := readWitness input.witness | throw s!"{name}: witness shape"
      check s!"{name}: the witness written again is the witness" (witness ordinary opened script == input.witness)
      check s!"{name}: the signer's picks for these places are the spend's"
        (picks poolSize report.gates == some { indexes := opened.map (·.index), pinned := report.pinned })
      check s!"{name}: each opening hashes to its place's commitment, each tag to its pin's"
        ((opened.zip report.gates).all (fun (o, place) => report.lock.commitments[place]? == some (hash160 o.opening)) &&
          ((opened.filterMap (·.tag)).zip report.pinned).all fun (tag, place) =>
            report.lock.commitments[place]? == some (ripemd160 tag))
      let starts := report.lock.codeStarts
      check s!"{name}: ten script codes, the second of 157 bytes and the last of 37"
        (starts.size == positions + 1 && starts[1]?.map (script.size - ·) == some 157 &&
          starts.back?.map (script.size - ·) == some 37 &&
          (starts.toList.drop 1).all fun at_ => script.data[at_ - 1]? == some Script.Op.codeSeparator)
      check s!"{name}: within what nodes relay" (Interpreter.standard script input.witness.pop)
    -- refusals
    let refusedWith (what : String) (tx : Transaction) (coin : Transaction.Output) (expected : Interpreter.Failure → Bool) : IO Unit :=
      match Interpreter.verifyInput tx 0 coin with
      | .ok () => check s!"{name}: refused {what}" false "accepted"
      | .error failure => check s!"{name}: refused {what}" (expected failure) failure.describe
    let isSignature : Interpreter.Failure → Bool | .signature _ => true | _ => false
    refusedWith "for a coin of one satoshi less" spend { coin with value := coin.value - 1 } isSignature
    refusedWith "with another locktime" { spend with locktime := spend.locktime + 1 } coin isSignature
    refusedWith "with another sequence number"
      { spend with inputs := spend.inputs.map fun i => { i with sequence := i.sequence + 1 } } coin isSignature
    refusedWith "paying one satoshi less"
      { spend with outputs := spend.outputs.map fun o => { o with value := o.value - 1 } } coin isSignature
    refusedWith "for another coin's script" spend { coin with scriptPubKey := ⟨#[0x00, 0x20]⟩ ++ sha256 .empty } (· == .wrongScript)
    let withWitness (items : Array ByteArray) : Transaction :=
      { spend with inputs := spend.inputs.map fun i => { i with witness := items } }
    let mut accepted := 0
    for i in [0:input.witness.size - 1] do
      let item := input.witness[i]!
      -- an index of zero is no bytes: make it one; every other item gets its last bit turned
      let changed := if item.size == 0 then ByteArray.mk #[1] else item.set! (item.size - 1) (item.get! (item.size - 1) ^^^ 1)
      if (Interpreter.verifyInput (withWitness (input.witness.set! i changed)) 0 coin).isOk then accepted := accepted + 1
    check s!"{name}: refused with any one witness item changed" (accepted == 0) s!"{accepted} accepted"
    let some (ordinary, opened, _) := readWitness input.witness | throw s!"{name}: witness shape"
    let exchanged := opened.modify 0 (fun o => { o with tag := opened[1]!.tag }) |>.modify 1 (fun o => { o with tag := opened[0]!.tag })
    refusedWith "with two tags exchanged" (withWitness (witness ordinary exchanged script)) coin
      fun | .notEqual _ => true | _ => false
    let ownTag := opened.modify 0 fun o => { o with tag := some (sha256 o.opening) }
    refusedWith "with the tag of a position's own opening" (withWitness (witness ordinary ownTag script)) coin
      fun | .notEqual _ => true | _ => false
    let moved := opened.modify 0 fun o => { o with index := o.index + 1 }
    refusedWith "with a pinned index moved" (withWitness (witness ordinary moved script)) coin
      fun | .notEqual _ => true | _ => false
    refusedWith "without its ordinary signature" (withWitness (witness .empty opened script)) coin (· == .falseResult)

/-! ## The arrangements a spend leaves -/

def orders : TM Unit := do
  -- solutions as a signer finds them: nine places of the pool at random whose pins can be met
  let mut seed := 0
  let mut solutions : Array (Array Nat × Picks) := #[]
  while solutions.size < 2000 do
    let bytes := Search.filler s!"orders {seed}" 64
    seed := seed + 1
    let mut places : Array Nat := #[]
    for b in bytes.toList do
      let place := b.toNat % 128
      if place < poolSize && !places.contains place && places.size < positions then places := places.push place
    if places.size < positions then continue
    if let some got := picks poolSize places then solutions := solutions.push (places, got)
  let counts := solutions.map fun (places, got) => arrangements poolSize places got.pinned
  check "no solution leaves fewer than 120 arrangements" (counts.all (· ≥ cutoff))
  check "every count is a multiple of 120" (counts.all (· % cutoff == 0))
  let kept := (counts.filter (· ≤ cutoff)).size
  check "about 95 in 100 of a signer's solutions leave 120, the paper's share" (kept > 1860 && kept < 1940) s!"{kept} of 2000"
  check "the places a spend's indexes take are the places picked"
    (solutions.all fun (places, got) => placesOf poolSize got.indexes == some (places, got.pinned))
  -- the count against the orders tried one by one, for three that leave 120 and three that leave more
  let few := (solutions.filter fun (places, got) => arrangements poolSize places got.pinned == cutoff).extract 0 3
  let more := (solutions.filter fun (places, got) => arrangements poolSize places got.pinned > cutoff).extract 0 3
  for (places, got) in few ++ more do
    let counted := countedOrders places got.pinned
    check s!"the orders of {places} counted one by one" (counted == arrangements poolSize places got.pinned)
      s!"{counted} against {arrangements poolSize places got.pinned}"
  check "picks: a place taken twice, a pin with nothing below, a pin on a later position's place"
    ((picks poolSize #[5, 5, 6, 7, 8, 9, 10, 11, 12]).isNone && (picks poolSize #[78, 1, 2, 3, 4, 5, 6, 7, 8]).isNone &&
      (picks poolSize #[5, 6, 20, 30, 40, 50, 60, 70, 10]).isNone && (picks poolSize #[5, 20, 30, 40, 50, 60, 70, 10, 15]).isSome)

/-! ## A lock of this wallet's own -/

/-- A seed for tests: 32 bytes from a label. -/
def seedOf (label : String) : ByteArray := sha256 label.toUTF8

def keygen : TM Unit := do
  let (lowest, width, room) := cells
  check "the cells: 79 from above the reach to half the order, each with room for more than 2^200 numbers"
    (lowest == reach + 1 && lowest + poolSize * width - 1 ≤ halfOrder && room > 2 ^ 200 && room + 2 * reach + 1 == width)
  for level in Level.all do
    let some secrets := generate (seedOf "keygen") level | throw s!"level {level.bits}: no secrets"
    check s!"level {level.bits}: the secrets are fit to lock a coin" (checkSetup secrets)
    check s!"level {level.bits}: the same seed gives the same lock"
      ((generate (seedOf "keygen") level).map (·.scalars) == some secrets.scalars)
    check s!"level {level.bits}: another seed gives other numbers and another key"
      ((generate (seedOf "keygen 2") level).any fun other =>
        other.key != secrets.key && (other.scalars.toList.filter secrets.scalars.contains).isEmpty)
    let cellsUsed := secrets.scalars.map fun s => (s - lowest) / width
    check s!"level {level.bits}: every number has a cell of its own" (cellsUsed.toList.mergeSort == List.range poolSize)
    check s!"level {level.bits}: the cells are not in the order of the pool" (cellsUsed.toList != List.range poolSize)
  let levels := Level.all.filterMap fun level => (generate (seedOf "keygen") level).map (·.scalars)
  check "each level of one seed has numbers of its own" (levels.length == 4 && levels.eraseDups.length == 4)
  check "a seed must be 32 bytes" (generate (Search.filler "seed" 31) .l64).isNone
  -- what the paper's check refuses
  let some secrets := generate (seedOf "keygen") .l64 | throw "no secrets"
  let changed (f : Array Nat → Array Nat) : Secrets := { secrets with scalars := f secrets.scalars }
  check "refused: two numbers within twice the reach" (!checkSetup (changed fun s => s.set! 1 (s[0]! + 2 * reach)))
  check "refused: a number within the reach of zero" (!checkSetup (changed fun s => s.set! 0 reach))
  check "refused: a number above half the order" (!checkSetup (changed fun s => s.set! 0 (halfOrder + 1)))
  check "refused: a number twice" (!checkSetup (changed fun s => s.set! 1 s[0]!))
  check "refused: 78 numbers" (!checkSetup (changed fun s => s.pop))
  check "refused: no key" (!checkSetup { secrets with key := ByteArray.mk (Array.replicate 32 0) })
  -- the seed of a lock from an account key (BIP32's first test vector's master)
  let master ← needE "master" unnamed (Keys.HDKey.ofSeed (ofHex! "000102030405060708090a0b0c0d0e0f"))
  let account ← needE "account" unnamed (Keys.BIP86.accountKey master 1 0)
  let seed0 ← needE "lock 0" unnamed (Keys.PqsbKeys.lockSeed account 0)
  let seed1 ← needE "lock 1" unnamed (Keys.PqsbKeys.lockSeed account 1)
  check "a lock's seed is 32 bytes, and each lock has its own" (seed0.size == 32 && seed0 != seed1)
  check "an account's public key gives no lock" (Keys.PqsbKeys.lockSeed account.neutered 0).toOption.isNone
  check "no lock at an index with the hardened bit" (Keys.PqsbKeys.lockSeed account 0x80000000).toOption.isNone

/-- Half of a number modulo the order. -/
def halved (x : Nat) : Nat := x * ((order + 1) / 2) % order

def predicate : TM Unit := do
  let some secrets := generate (seedOf "predicate") .l80 | throw "no secrets"
  let some lock := secrets.lock | throw "no lock"
  let mut wrong := 0
  let mut tried := 0
  for length in [55, 56, 57, 58, 59] do
    let (least, greatest) := bounds length
    for i in [0:12] do
      let place := (7 * i + length) % poolSize
      let s := secrets.scalars[place]!
      let plus := i % 2 == 0
      -- a distance that passes: the least, the greatest, and some between
      let between := least + Secp.fromBE (sha256 (u32LE (1000 * length + i).toUInt32)) % (greatest - least)
      for (distance, passes) in [(least, true), (greatest, true), (between, true), (least - 1, false), (greatest + 1, false)] do
        for negative in [false, true] do
          tried := tried + 1
          -- d = −e·s ± distance, and z0 = z1 + d/2
          let signed := if plus then order - s else s
          let d := (if negative then signed + order - distance else signed + distance) % order
          let z1 := Secp.fromBE (sha256 (u32LE (tried + 77).toUInt32)) % order
          let z0 := (z1 + halved d) % order
          unless difference z1 z0 == d do wrong := wrong + 1
          let found := short? length d s plus
          unless found.isSome == passes do wrong := wrong + 1
          if passes then
            unless found == some distance do wrong := wrong + 1
            unless matchAt secrets.scalars length z1 z0 == some { place, plus } do wrong := wrong + 1
          let some (t, a, b) := items (Secp.toBE32 z1) (Secp.toBE32 z0) s plus | wrong := wrong + 1
          unless (t.size == length) == passes do wrong := wrong + 1
          -- the four checks of the script, whatever the length
          let sigma := opening s
          let verifies (signature key : ByteArray) (z : Nat) : Bool :=
            (Secp.Ecdsa.parseDer (signature.extract 0 (signature.size - 1))).any fun rs => SecpCt.Ecdsa.verify rs (Secp.toBE32 z) key
          unless verifies sigma a z1 && verifies t b z1 && verifies sigma b z0 && verifies t a z0 do wrong := wrong + 1
          unless hasFirstNumber t && hasFirstNumber sigma && hash160 sigma == lock.commitments[place]! do wrong := wrong + 1
  check s!"the distance test, the items and the script's four checks agree on {tried} cases" (wrong == 0) s!"{wrong} wrong"
  check "no opening passes for a digest pair far from every number"
    ((matchAt secrets.scalars 59 5 (5 + halved (secrets.scalars.toList.mergeSort[0]! - 3 * reach))).isNone)

/-- A coin of a lock and where its spend pays, for tests. -/
def templateOf (label : String) (amount : Int64) (fee : Int64) : Template :=
  { outpoint := { txid := sha256 (label ++ " coin").toUTF8, vout := 1 }
    amount
    output := { value := amount - fee, scriptPubKey := ofHex! "5120" ++ sha256 (label ++ " output").toUTF8 } }

def spend : TM Unit := do
  let some secrets := generate (seedOf "spend") .l64 | throw "no secrets"
  let some lock := secrets.lock | throw "no lock"
  let template := templateOf "spend" 100000 2000
  check "a spend's size, at most: 1,073 vB to a Taproot output at level 64, and 1,061 and 1,060 to a key hash's at 80 and 88"
    (maxVsize .l64 34 == 1073 && maxVsize .l80 22 == 1061 && maxVsize .l88 22 == 1060)
    s!"{maxVsize .l64 34} {maxVsize .l80 22} {maxVsize .l88 22}"
  -- the first solution of this coin is its 90,736th locktime (the vectors below hold whole searches to an
  -- implementation of their own; here the search is only seen to stop at it)
  let locktime := firstLocktime + 90735
  check "the search stops at the first solution, from wherever before it it starts"
    (searchReference secrets lock template 0 (locktime - 3000) 4000 == some locktime &&
      searchReference secrets lock template 0 locktime 1 == some locktime &&
      (searchReference secrets lock template 0 (locktime - 3000) 3000).isNone)
  match sign secrets template 0 locktime with
  | .error failure => check "the spend is signed and verifies" false failure.describe
  | .ok signed =>
    check "the spend is signed and verifies" true
    check "it is the template's transaction with a witness of 51 items"
      (signed.txid == (template.tx 0 locktime).txid && (signed.inputs[0]?.map (·.witness.size)) == some witnessItems &&
        signed.locktime == locktime && (signed.inputs[0]?.map (·.sequence)) == some 0x80000000)
    check "signed again, it is the same bytes"
      ((sign secrets template 0 locktime).toOption.map (·.serialized true) == some (signed.serialized true))
    let size := TransactionBuilder.vsize signed
    check "its size is within three bytes under the most it can be" (size ≤ maxVsize .l64 34 && size + 3 ≥ maxVsize .l64 34) s!"{size}"
    match checkSpend lock signed template.amount with
    | .ok report => check "checked as a stranger would: 120 arrangements" (report.arrangements == cutoff)
    | .error failure => check "checked as a stranger would" false failure.describe
    check "refused for a coin of one satoshi less" (checkSpend lock signed (template.amount - 1)).toOption.isNone
    let some other := (generate (seedOf "spend 2") .l64).bind (·.lock) | throw "no other lock"
    check "refused as another lock's spend" (checkSpend other signed template.amount).toOption.isNone
  check "another locktime is not signed" ((sign secrets template 0 (locktime + 1)).toOption.isNone)
  check "another job is not signed" ((sign secrets template 1 locktime).toOption.isNone)
  check "the sequence numbers: bit 31 and the job" (sequenceOf 0 == 0x80000000 && sequenceOf 6 == 0x80000006)

/-! ## Against an implementation of its own (`scripts/pqsb-vectors`) -/

def intsOf (j : Json) (k : String) : Array Int := (j.getObjValAs? (Array Int) k).toOption.getD #[]

def vectors : TM Unit := do
  let file ← readJson "Vectors/pqsb-vectors.json"
  let account := (file.getObjVal? "account").toOption.getD Json.null
  let master ← needE "master" unnamed (Keys.HDKey.ofSeed (bytesOf account "seed"))
  let key ← needE "account" unnamed (master.derived (field account "path"))
  for v in listOf account "locks" do
    let index := natOf v "index"
    check s!"the seed of lock {index}" ((Keys.PqsbKeys.lockSeed key index.toUInt32).toOption == some (bytesOf v "seed"))
  check "three seeds" ((listOf account "locks").size == 3)
  for v in listOf file "locks" do
    let bits := natOf v "level"
    let name := s!"a lock of level {bits}"
    let some level := Level.ofBits? bits | throw s!"{name}: no such level"
    let some secrets := generate (bytesOf v "seed") level | throw s!"{name}: no secrets"
    let some lock := secrets.lock | throw s!"{name}: no lock"
    check s!"{name}: the secret numbers" (sha256 (secrets.scalars.foldl (fun b s => b ++ Secp.toBE32 s) .empty) == bytesOf v "scalars")
    check s!"{name}: the order of the cells"
      ((cellOrder (taggedHash "Winnow/Pqsb/Lock" (bytesOf v "seed" ++ ⟨#[bits.toUInt8]⟩))).map Int.ofNat == intsOf v "cellOrder")
    check s!"{name}: the ordinary key" (lock.key == bytesOf v "key")
    check s!"{name}: the commitments" (sha256 (lock.commitments.foldl (· ++ ·) .empty) == bytesOf v "commitments")
    check s!"{name}: the script" (sha256 lock.script == bytesOf v "script")
    check s!"{name}: fit to lock a coin" (checkSetup secrets)
  check "five locks" ((listOf file "locks").size == 5)
  let spends := listOf file "spends"
  check "six spends" (spends.size == 6)
  let fewest := spends.foldl (fun least v => min least (natOf v "tries")) 1000000
  for v in spends do
    let (bits, job, locktime, tries) := (natOf v "level", natOf v "job", natOf v "locktime", natOf v "tries")
    let name := s!"a spend of level {bits} after {tries} tries"
    let some level := Level.ofBits? bits | throw s!"{name}: no such level"
    let some secrets := generate (bytesOf v "seed") level | throw s!"{name}: no secrets"
    let some lock := secrets.lock | throw s!"{name}: no lock"
    let outpoint := bytesOf v "outpoint"
    let template : Template := {
      outpoint := { txid := outpoint.extract 0 32, vout := (readLE outpoint 32 4).toUInt32 }
      amount := (natOf v "amount").toInt64
      output := { value := (natOf v "outputValue").toInt64, scriptPubKey := bytesOf v "outputScript" } }
    check s!"{name}: the locktime is the try's" (locktime == firstLocktime.toNat + tries - 1)
    match sign secrets template job.toUInt32 locktime.toUInt32 with
    | .error failure => check s!"{name}: signed" false failure.describe
    | .ok signed => check s!"{name}: the transaction, byte for byte" (signed.serialized true == bytesOf v "tx")
    let found := solveTx secrets lock.script lock.codeStarts (template.tx job.toUInt32 locktime.toUInt32) template.amount
    check s!"{name}: the places opened and their signs"
      (found.map (fun (_, solution) => solution.map fun m => (Int.ofNat m.place, if m.plus then (1 : Int) else -1)) ==
        some ((intsOf v "places").zip (intsOf v "signs")))
    check s!"{name}: the places pinned"
      ((found.bind fun (_, solution) => picks poolSize (solution.map (·.place))).map (·.pinned.map Int.ofNat) == some (intsOf v "pinned"))
    -- the plain search, whole for the shortest and over the last 1,500 tries for the others
    let from_ := if tries == fewest then 0 else tries - min tries 1500
    check s!"{name}: the plain search finds it, and nothing in the {tries - from_ - 1} tries before"
      (searchReference secrets lock template job.toUInt32 (firstLocktime + from_.toUInt32) (tries - from_) == some locktime.toUInt32 &&
        (searchReference secrets lock template job.toUInt32 (firstLocktime + from_.toUInt32) (tries - from_ - 1)).isNone)

/-! ## The wallet's record of a lock (`Winnow/Wallet/PqsbLock.lean`) -/

open PqsbLock in
def record : TM Unit := do
  let some secrets := generate (seedOf "record") .l64 | throw "no secrets"
  let some lock := secrets.lock | throw "no lock"
  let blank : PqsbLockRecord := { index := 3, level := .l64, script := lock.script, offered := true }
  check "a lock is named by its script's hash, and pays it" (blank.id == hex lock.program && blank.scriptPubKey == lock.scriptPubKey)
  let deposit (n : Nat) (height : UInt32) : Deposit := { txid := sha256 (u32LE n.toUInt32), vout := 1, amount := 100000, height }
  -- a lock made here: checked, shown, paid by this device, searched, signed, spent
  let fresh := blank.scanned 500 true
  check "checked through to the scan's last block, a lock never paid is fresh" (fresh.phase == .fresh && fresh.scannedThrough == some 500)
  check "checked part of the way, it is still being checked" ((blank.scanned 400 false).phase == .checking)
  check "checked to the wallet's scan while the wallet is behind the chain, it is still being checked, and fresh once the scan is at the tip"
    ((blank.scanned 500 false).phase == .checking && ((blank.scanned 500 false).scanned 520 true).phase == .fresh)
  -- no lock could be in a block from before this code: a real chain is looked through from late November 2026
  check "a lock is looked for from no block below the first it could be in"
    (PqsbLock.firstBlock .signet == 333_000 && PqsbLock.firstBlock .mainnet == 978_000 && PqsbLock.firstBlock .regtest == 0)
  let funded := (fresh.expecting (deposit 1 0).txid).paid (deposit 1 510)
  check "paid by the payment this device made, it is funded and this device's" (funded.phase == .funded && funded.mine)
  let bumped := (fresh.expecting (deposit 1 0).txid).replaced (deposit 1 0).txid (deposit 3 0).txid
  check "its fee bumped, the replacement is the payment this device made"
    ((bumped.paid (deposit 3 510)).phase == .funded && (bumped.paid (deposit 1 510)).phase == .inherited &&
      (fresh.replaced (deposit 1 0).txid (deposit 3 0).txid).expectedDeposit.isNone)
  let inherited := fresh.paid (deposit 2 510)
  check "paid by another payment, it is inherited" (inherited.phase == .inherited && !inherited.mine)
  check "and funded once the person takes it over" (inherited.takenOver.phase == .funded && inherited.takenOver.mine)
  check "a lock paid while it was being checked is inherited when the check ends"
    (((blank.paid (deposit 2 300)).scanned 500 true).phase == .inherited && (blank.paid (deposit 2 300)).phase == .checking)
  check "a second payment is written down and changes nothing else"
    ((funded.paid (deposit 9 520)).deposits.size == 2 && (funded.paid (deposit 9 520)).phase == .funded &&
      (funded.paid (deposit 9 520)).coin? == some (deposit 1 510))
  check "a payment seen again is not a second payment" ((funded.paid (deposit 1 511)).deposits == #[deposit 1 511])
  let output := ofHex! "5120" ++ sha256 "record output".toUTF8
  let search : Search := { outputScript := output, outputValue := 97000 }
  let some searching := funded.searching search | throw "no search"
  check "a search begins on a funded lock, and on no other"
    (searching.search == some search && (fresh.searching search).isNone && (inherited.searching search).isNone)
  check "the same search again is the search, and another output is refused while it runs"
    (searching.searching search == some searching && (searching.searching { search with outputValue := 96000 }).isNone)
  check "a search only moves forward" (((searching.progressed 9 600000).progressed 4 100).search.map (fun s => (s.cursor, s.tried)) == some (9, 600000))
  check "a search dropped leaves room for another output" (searching.searchDropped.search.isNone && searching.searchDropped.phase == .funded)
  -- a real spend, so that its identifier is a transaction's
  let template : Template := { outpoint := { txid := (deposit 1 0).txid, vout := 1 }, amount := 100000, output := { value := 97000, scriptPubKey := output } }
  let .found job locktime ← Search.search secrets lock template 4 (← IO.CancelToken.new) | throw "no spend"
  let raw ← match sign secrets template job locktime with
    | .ok signed => pure (signed.serialized true)
    | .error failure => throw failure.describe
  let some signed := searching.signedWith raw | throw "not signed"
  check "signed, the lock holds the spend" (signed.phase == .signed && signed.signedTx == some raw && signed.signedTxid?.isSome)
  check "the same spend again changes nothing, and no other spend is taken" (signed.signedWith raw == some signed && (signed.signedWith (raw.push 0)).isNone)
  check "a lock that is not funded is not signed" ((fresh.signedWith raw).isNone && (inherited.signedWith raw).isNone)
  let some txid := signed.signedTxid? | throw "no txid"
  let spent := signed.spentBy txid 530
  check "a block with the signed spend: spent" (spent.phase == .spent && spent.spentAt == some 530)
  let elsewhere := signed.spentBy (sha256 "another spend".toUTF8) 530
  check "a block with another spend of the coin: spent elsewhere, the signed spend kept" (elsewhere.phase == .spentElsewhere && elsewhere.signedTx == some raw)
  check "an inherited lock another device spent" ((inherited.spentBy txid 530).phase == .spentElsewhere)
  -- what a reorganisation takes back
  check "the spend's block gone: signed again" ((spent.rolledBack 530).phase == .signed && (spent.rolledBack 530).signedTx == some raw && (spent.rolledBack 530).spentAt.isNone)
  check "another's spend gone from a signed lock: signed again" ((elsewhere.rolledBack 530).phase == .signed)
  check "a block after the spend's gone: still spent" ((spent.rolledBack 531).phase == .spent)
  check "the deposit's block gone: fresh again, the search with it" ((searching.rolledBack 510).phase == .fresh && (searching.rolledBack 510).search.isNone && (searching.rolledBack 510).deposits.isEmpty)
  check "the deposit's block gone under a signed spend: signed still" ((signed.rolledBack 505).phase == .signed && (signed.rolledBack 505).signedTx == some raw)
  check "what was looked through is taken back to the block before the fork" ((funded.rolledBack 400).scannedThrough == some 399)
  check "an inherited lock whose spend is taken back is inherited" (((inherited.spentBy txid 530).rolledBack 530).phase == .inherited)
  -- a backup's record meets the phone's
  let samples := #[blank, fresh, funded, inherited, searching, signed, spent, elsewhere, inherited.spentBy txid 530]
  check "merged with any record, a phase never goes back and a signed spend stays the phone's"
    (samples.all fun ours => samples.all fun theirs =>
      (ours.merge theirs).phase.rank ≥ ours.phase.rank && (ours.signedTx.isNone || (ours.merge theirs).signedTx == ours.signedTx))
  check "a record merged with itself is itself" (samples.all fun r => r.merge r == r)
  check "the phone's fresh lock and a backup's funded one: inherited" ((fresh.merge funded).phase == .inherited && !(fresh.merge funded).mine)
  check "the phone's funded lock and a backup's signed one: signed, with the backup's spend" ((funded.merge signed).phase == .signed && (funded.merge signed).signedTx == some raw)
  check "the phone's signed lock and an older backup's funded one: signed still" ((signed.merge funded).phase == .signed && (signed.merge funded).signedTx == some raw)
  check "the phone's signed lock and a backup that saw it spent: spent" ((signed.merge spent).phase == .spent)
  check "a lock only the backup has: its funded lock is inherited here, its signed one signed"
    (funded.admitted.phase == .inherited && !funded.admitted.mine && signed.admitted.phase == .signed && signed.admitted.signedTx == some raw &&
      fresh.admitted.phase == .fresh && fresh.admitted.offered)
  let other : PqsbLockRecord := { blank with script := ((generate (seedOf "record 2") .l64).bind (·.lock)).get!.script, index := 4 }
  check "the phone's locks with a backup's: merged by script, the backup's others added"
    ((PqsbLockRecord.mergeAll #[funded] #[signed, other]).map (fun r => (r.index, r.phase)) == #[(3, .signed), (4, .checking)])
  -- written and read back
  check "every record reads back as it was written"
    (samples.all fun r => (SwiftJSON.decodeText (SwiftJSON.write r.toJV) PqsbLockRecord.ofJV).toOption == some r)
  let refusedAs (r : PqsbLockRecord) : Bool := (SwiftJSON.decodeText (SwiftJSON.write r.toJV) PqsbLockRecord.ofJV).toOption.isNone
  check "refused: a script that is no lock, a lock of another level, a signed lock with no spend, a fresh lock with one, a spend that is no transaction, a spent lock with no block"
    (refusedAs { blank with script := blank.script.push 0 } && refusedAs { blank with level := .l72 } &&
      refusedAs { signed with signedTx := none } && refusedAs { fresh with signedTx := some raw } &&
      refusedAs { signed with signedTx := some (raw.extract 0 50) } && refusedAs { spent with spentAt := none })
  -- money
  check "the fee is the rate on the most a spend can weigh, rounded up" (PqsbLockRecord.feeFor .l64 output 2000 == 2146 && PqsbLockRecord.feeFor .l64 output 1001 == 1075)
  check "the least a lock must hold: the fee and an output nodes relay" (PqsbLockRecord.minimumDeposit .l64 output 2000 == 2146 + 330)
  check "the template: the coin, and the coin less the fee to the output"
    ((funded.template output 3000).toOption.map (fun t => (t.outpoint.txid, t.amount, t.output.value)) == some ((deposit 1 0).txid, 100000, 100000 - 3219))
  check "no template for a lock not paid, a rate below the floor, or a coin that leaves dust"
    ((fresh.template output 2000).toOption.isNone && (funded.template output 999).toOption.isNone &&
      match ({ funded with deposits := #[{ deposit 1 510 with amount := 2400 }] } : PqsbLockRecord).template output 2000 with
      | .error msg => msg.contains "too little to move out" && msg.contains "sat/vB"
      | .ok _ => false)
  -- in a backup
  let bundle : ImportBundle := { network := "regtest", lastKnownHeight := 600 }
  let carrying := bundle.withLocks #[signed, other]
  check "a backup with locks is version 5, and one without is what it was" (carrying.version == 5 && (bundle.withLocks #[]) == bundle)
  check "a backup's locks read back" ((ImportBundle.decode carrying.serialized).toOption.map (·.locks) == some #[signed, other])
  check "refused: locks in a version 4 backup, and a lock twice"
    ((ImportBundle.decode { carrying with version := 4 }.serialized).toOption.isNone &&
      (ImportBundle.decode (bundle.withLocks #[signed, signed]).serialized).toOption.isNone)

/-- The eight words of 32 bytes, as a state. -/
def stateOf (b : ByteArray) : State :=
  let w (i : Nat) := Sha256Words.wordAt b (4 * i)
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7⟩

/-- `preimage` with its locktime, the four bytes before the last four, replaced. -/
def withLocktime (preimage : ByteArray) (locktime : UInt32) : ByteArray :=
  preimage.extract 0 (preimage.size - 8) ++ u32LE locktime ++ preimage.extract (preimage.size - 4) preimage.size

def kernel : TM Unit := do
  let mut wrong := 0
  for i in [0:2000] do
    let bytes := Search.filler s!"kernel {i}" 96
    let state := stateOf bytes
    let block := bytes.extract 32 96
    let ours := Sha256Words.compressBlock state (Sha256Words.Block.ofBytes block 0)
    unless ours.toBytes == (Secp.Sha256.compress state block 0).toBytes do wrong := wrong + 1
    unless (Sha256Words.hashState state).toBytes == Secp.Sha256.hash state.toBytes do wrong := wrong + 1
  check "the search's compression function and second hash are SHA-256's, 2,000 times" (wrong == 0) s!"{wrong} differ"
  let abc := Secp.Sha256.pad "abc".toUTF8
  check "\"abc\" hashes to FIPS 180-4's digest"
    (hex (Sha256Words.compressBlock Secp.Sha256.H0 (Sha256Words.Block.ofBytes abc 0)).toBytes ==
      "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
  let long := Search.filler "state before" 300
  check "the state before a block is the state after the blocks before it"
    ((Sha256Words.stateBefore long 256).toBytes ==
      ((List.range 4).foldl (fun s i => Secp.Sha256.compress s long (64 * i)) Secp.Sha256.H0).toBytes)

def preimage : TM Unit := do
  let tx : Transaction := {
    version := 2
    inputs := #[{ previousOutput := { txid := Search.filler "txid" 32, vout := 2 }, scriptSig := .empty, sequence := 0x80000006 }]
    outputs := #[{ value := 82592, scriptPubKey := ofHex! "001479922646e668f40141636bc96608fbe2b5b51d68" }]
    locktime := 821644034 }
  let code := Search.filler "script code" 157
  let some p := SighashBIP143.preimageAll tx 0 code 83653 | throw "no preimage"
  check "the preimage hashes to the digest" (some (sha256d p) == SighashBIP143.sighashAll tx 0 code 83653)
  check "the preimage is 156 bytes, the script code and its length" (p.size == 156 + 1 + 157) s!"{p.size}"
  check "the preimage ends with the locktime and SIGHASH_ALL"
    (p.extract (p.size - 8) p.size == u32LE 821644034 ++ ofHex! "01000000")
  check "no preimage for an input the transaction does not have" (SighashBIP143.preimageAll tx 1 code 83653).isNone

def tails : TM Unit := do
  let locktimes : Array UInt32 := #[0, 1, 500000000, 0x01020304, 0xffffffff]
  let mut wrong := 0
  let mut without := 0
  let mut strayNone := 0
  for size in (List.range 331).drop 8 ++ [2144, 314] do
    let p := Search.filler s!"tail {size}" size
    match Search.Tail.ofPreimage p with
    | none =>
      without := without + 1
      unless (size - 8) % 64 > 60 do strayNone := strayNone + 1
    | some tail =>
      for locktime in locktimes do
        unless (tail.digest locktime).toBytes == sha256d (withLocktime p locktime) do wrong := wrong + 1
  check "a tail's digest is the double SHA-256 of the whole preimage, at every length" (wrong == 0) s!"{wrong} differ"
  check "only a locktime across two blocks has no tail" (strayNone == 0 && without == 15) s!"{without} without, {strayNone} of them not across"
  check "fewer than eight bytes are no preimage" (Search.Tail.ofPreimage (Search.filler "short" 7)).isNone

def scan : TM Unit := do
  let some secrets := generate (seedOf "scan") .l64 | throw "no secrets"
  let some lock := secrets.lock | throw "no lock"
  let template := templateOf "scan" 100000 2000
  let (script, starts) := (lock.script, lock.codeStarts)
  let near := Search.nearTable secrets.scalars secrets.level.firstLength
  let some job := Search.Job.make script starts template near 5 | throw "no job"
  check "a lock's first preimage ends with one block and its second with two" (!job.one.two && job.zero.two)
  let lookup := Lookup.ofScalars secrets.scalars
  let start : UInt32 := firstLocktime + 1000
  let count := 8000
  let mut expected : Array UInt32 := #[]
  let mut passing : Array UInt32 := #[]
  let mut differ := 0
  for i in [0:count] do
    let locktime := start + i.toUInt32
    let tx := template.tx 5 locktime
    let some z1 := SighashBIP143.sighashAll tx 0 script template.amount | throw "no digest"
    let some z0 := SighashBIP143.sighashAll tx 0 (script.extract starts[1]! script.size) template.amount | throw "no digest"
    unless (job.one.digest locktime).toBytes == z1 && (job.zero.digest locktime).toBytes == z0 do differ := differ + 1
    let x := ((Sha256Words.wordAt z1 0 - Sha256Words.wordAt z0 0) >>> 12).toNat
    if job.near.get! (x / 8) &&& ((1 : UInt8) <<< (x % 8).toUInt8) != 0 then expected := expected.push locktime
    let first := matchAt secrets.scalars secrets.level.firstLength (Secp.fromBE z1) (Secp.fromBE z0)
    if first.isSome then passing := passing.push locktime
    unless lookup.matchAt secrets.level.firstLength (Secp.fromBE z1) (Secp.fromBE z0) == first do differ := differ + 1
  check "a job's tails give the digests of the whole transactions, and the lookup the plain test's answer" (differ == 0) s!"{differ} differ"
  let found := Search.scanChunk job start count
  check "the search reports the locktimes the whole transactions give" (found == expected) s!"{found.size} against {expected.size}"
  check "no try that passes the first position is refused by the table" (passing.all expected.contains && passing.size > 5)
    s!"{passing.size} pass, {expected.size} let through"
  check "the table lets through a few tries in a thousand" (expected.size > 8 && expected.size < 80) s!"{expected.size} of {count}"
  check "a range scanned in two parts gives what it gives in one"
    (Search.scanChunk job start 3333 ++ Search.scanChunk job (start + 3333) (count - 3333) == found)
  let bits := job.near.foldl (fun n b => n + (List.range 8).countP fun i => b &&& ((1 : UInt8) <<< i.toUInt8) != 0) 0
  check "the table has 131,072 bytes and a few bits for each of 316 ranges" (job.near.size == 131072 && bits > 1200 && bits < 4000) s!"{bits}"

def lookup : TM Unit := do
  -- a lock's own numbers, and three made up so that the highest and its negation are seven apart
  let some secrets := generate (seedOf "lookup") .l80 | throw "no secrets"
  for (name, scalars) in [("a lock's numbers", secrets.scalars), ("numbers either side of half the order", #[10 * reach, halfOrder - 3, 20 * reach])] do
    let table := Lookup.ofScalars scalars
    let mut wrong := 0
    let mut tried := 0
    let mut both := 0
    for length in [55, 56, 57, 58, 59] do
      let (least, greatest) := bounds length
      for (centre, _) in table.centres do
        for offset in [0, 1, least - 1, least, least + 1, greatest - 1, greatest, greatest + 1, 2 * reach] do
          for below in [false, true] do
            tried := tried + 1
            let d := (if below then centre + order - offset else centre + offset) % order
            let z1 := Secp.fromBE (sha256 (u32LE tried.toUInt32)) % order
            let z0 := (z1 + halved d) % order
            let plain := matchAt scalars length z1 z0
            unless table.matchAt length z1 z0 == plain do wrong := wrong + 1
            if plain.any (·.plus) && (short? length d (scalars[plain.get!.place]!) false).isSome then both := both + 1
    check s!"{name}: the lookup answers as the plain test does, {tried} times" (wrong == 0) s!"{wrong} wrong"
    if scalars.size == 3 then check "where both signs pass, +1 is taken" (both > 0) s!"{both}"
  check "nothing passes for a lock of no numbers" ((Lookup.ofScalars #[]).matchAt 59 1 2).isNone

/-- A vector's lock, coin and answer. -/
def vectorOf (v : Json) : Option (Secrets × Lock × Template × UInt32 × UInt32 × Nat) := do
  let secrets ← generate (bytesOf v "seed") (← Level.ofBits? (natOf v "level"))
  let outpoint := bytesOf v "outpoint"
  let template : Template := {
    outpoint := { txid := outpoint.extract 0 32, vout := (readLE outpoint 32 4).toUInt32 }
    amount := (natOf v "amount").toInt64
    output := { value := (natOf v "outputValue").toInt64, scriptPubKey := bytesOf v "outputScript" } }
  return (secrets, ← secrets.lock, template, (natOf v "job").toUInt32, (natOf v "locktime").toUInt32, natOf v "tries")

def fast : TM Unit := do
  let file ← readJson "Vectors/pqsb-vectors.json"
  for v in listOf file "spends" do
    let some (secrets, lock, template, job, locktime, tries) := vectorOf v | throw "a vector that is no lock"
    let name := s!"level {secrets.level.bits}, {tries} tries"
    let from_ := job.toNat * Search.chunksPerJob
    -- level 64 on one thread, two and six; level 72, a hundred times the work, on six
    for threads in (if tries < 1000000 then [1, 2, 6] else [6]) do
      let started ← IO.monoMsNow
      let outcome ← Search.search secrets lock template threads (← IO.CancelToken.new) (cursor := from_)
      check s!"{name}: {threads} thread{if threads == 1 then "" else "s"} find the plain search's transaction"
        (outcome == .found job locktime) (reprStr outcome)
      if tries ≥ 1000000 then say s!"    {name}: {(← IO.monoMsNow) - started} ms on {threads} threads"
    let solution := from_ + (locktime - firstLocktime).toNat / Search.chunk
    check s!"{name}: nothing before the chunk of the solution"
      ((← Search.search secrets lock template 4 (← IO.CancelToken.new) (cursor := from_) (limit := solution)) == .nothing)
    if tries ≥ 1000000 then
      -- stopped on the way and taken up again from where it says it was
      let stop ← IO.CancelToken.new
      let shared ← IO.mkRef ({ next := from_ } : Search.Shared)
      let running ← IO.asTask (prio := .dedicated) (Search.searchWith (Search.Task.make secrets lock template) shared 3 stop)
      IO.sleep 150
      let seen := (← shared.get).progress
      stop.set
      let ended ← (liftM (m := IO) do IO.ofExcept (← IO.wait running) : TM Search.Outcome)
      match ended with
      | Search.Outcome.stopped cursor =>
        check s!"{name}: a search stopped on the way says where it was" (cursor > from_ && cursor ≤ solution && seen.cursor ≤ cursor)
          s!"cursor {cursor}, seen {seen.cursor}, solution in {solution}"
        check s!"{name}: taken up again from there, and from where it was seen to be, it finds the same"
          ((← Search.search secrets lock template 6 (← IO.CancelToken.new) (cursor := cursor)) == .found job locktime &&
            (← Search.search secrets lock template 6 (← IO.CancelToken.new) (cursor := seen.cursor)) == .found job locktime)
      | other => check s!"{name}: a search stopped on the way says where it was" false (reprStr other)
  -- a search told to stop before it starts tries nothing
  let some v := (listOf file "spends")[0]? | throw "no vectors"
  let some (secrets, lock, template, _, _, _) := vectorOf v | throw "a vector that is no lock"
  let stop ← IO.CancelToken.new
  stop.set
  check "a search stopped before it starts is where it was" ((← Search.search secrets lock template 2 stop (cursor := 7)) == .stopped 7)

def calibrate : TM Unit := do
  let rate ← Search.calibrate 2 150
  check "two threads for a moment try something" (rate > 0) s!"{rate}"

def main : IO UInt32 := runMain "pqsb-test" do
  runTest "params" params
  runTest "numbers" numbers
  runTest "scripts" scripts
  runTest "mainnet" mainnet
  runTest "orders" orders
  runTest "keygen" keygen
  runTest "predicate" predicate
  runTest "spend" spend
  runTest "vectors" vectors
  runTest "record" record
  runTest "kernel" kernel
  runTest "preimage" preimage
  runTest "tails" tails
  runTest "scan" scan
  runTest "lookup" lookup
  runTest "fast" fast
  runTest "calibrate" calibrate
