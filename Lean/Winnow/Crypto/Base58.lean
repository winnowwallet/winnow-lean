import Winnow.Crypto.Sha2

/-! # Base58 and Base58Check (BIP32 extended keys, legacy addresses) -/

namespace Winnow

inductive Base58Error where
  | invalidCharacter (c : Char)
  | invalidChecksum
  | invalidLength
  deriving Repr, BEq

/-- Swift's case name, which the errors and texts that carry this one read (crypto-test `errorNames`). -/
def Base58Error.name : Base58Error → String
  | .invalidCharacter _ => "invalidCharacter"
  | .invalidChecksum => "invalidChecksum"
  | .invalidLength => "invalidLength"

namespace Base58

def alphabet : String := "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"

private def alphabetBytes : ByteArray := alphabet.toUTF8

/-- Constant-time lookup of Base58 character for digit `0 ≤ d < 58` (full 58-byte scan, no secret indexing). -/
private def charOfDigitCT (d : Nat) : UInt8 := Id.run do
  let target := d.toUInt64
  let mut acc : UInt64 := 0
  for i in [0:alphabetBytes.size] do
    let m := CT.mask64 (CT.isZero64 (i.toUInt64 ^^^ target))
    acc := acc ||| (alphabetBytes[i]!.toUInt64 &&& m)
  return acc.toUInt8

/-- Constant-time lookup of Base58 digit value for ASCII byte `b` (full 58-byte scan, no secret indexing). -/
private def digitOfByteCT (b : UInt8) : Option Nat := Id.run do
  let target := b.toUInt64
  let mut found : UInt64 := 0
  let mut val : UInt64 := 0
  for i in [0:alphabetBytes.size] do
    let m := CT.mask64 (CT.isZero64 (alphabetBytes[i]!.toUInt64 ^^^ target))
    found := found ||| (m &&& 1)
    val := val ||| (i.toUInt64 &&& m)
  if found == 1 then return some val.toNat else return none

/-- Base58-encode raw bytes directly to ASCII bytes without building intermediate `String` copies. -/
def encodeBytes (data : ByteArray) : ByteArray := Id.run do
  let mut zeros := 0
  while zeros < data.size && data[zeros]! == 0 do
    zeros := zeros + 1
  let mut digits : Array Nat := #[]
  for idx in [zeros:data.size] do
    let mut carry := data[idx]!.toNat
    for i in [0:digits.size] do
      carry := carry + digits[i]! * 256
      digits := digits.set! i (carry % 58)
      carry := carry / 58
    while carry > 0 do
      digits := digits.push (carry % 58)
      carry := carry / 58
  let mut out := ByteArray.emptyWithCapacity (zeros + digits.size)
  for _ in [0:zeros] do out := out.push 0x31 -- '1'
  for i in [0:digits.size] do
    out := out.push (charOfDigitCT digits[digits.size - 1 - i]!)
  return out

def encode (data : ByteArray) : String := String.fromUTF8! (encodeBytes data)

/-- Base58-decode ASCII bytes directly without allocating a `List Char` copy of the input string. -/
def decodeBytes (input : ByteArray) : Except Base58Error ByteArray := do
  let mut ones := 0
  while ones < input.size && input[ones]! == 0x31 do
    ones := ones + 1
  let mut bytes : Array Nat := #[]
  for idx in [ones:input.size] do
    let b := input[idx]!
    let some v := digitOfByteCT b | throw (.invalidCharacter (Char.ofNat b.toNat))
    let mut carry := v
    for i in [0:bytes.size] do
      carry := carry + bytes[i]! * 58
      bytes := bytes.set! i (carry % 256)
      carry := carry / 256
    while carry > 0 do
      bytes := bytes.push (carry % 256)
      carry := carry / 256
  return ⟨(Array.replicate ones (0 : UInt8)) ++ bytes.reverse.map (·.toUInt8)⟩

def decode (s : String) : Except Base58Error ByteArray := decodeBytes s.toUTF8

end Base58

namespace Base58Check

/-- Base58Check-encode raw bytes directly to ASCII bytes (no intermediate `String` copies). -/
def encodeBytes (payload : ByteArray) : ByteArray :=
  Base58.encodeBytes (payload ++ (sha256d payload).extract 0 4)

def encode (payload : ByteArray) : String := String.fromUTF8! (encodeBytes payload)

/-- Base58Check-decode ASCII bytes directly (no `List Char` copy of the input). -/
def decodeBytes (input : ByteArray) : Except Base58Error ByteArray := do
  let d ← Base58.decodeBytes input
  if d.size < 4 then throw .invalidLength
  let payload := d.extract 0 (d.size - 4)
  unless (sha256d payload).extract 0 4 == d.extract (d.size - 4) d.size do throw .invalidChecksum
  return payload

def decode (s : String) : Except Base58Error ByteArray := decodeBytes s.toUTF8

end Base58Check
end Winnow
