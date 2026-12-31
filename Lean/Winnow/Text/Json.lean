import Lean.Data.Json.Parser

/-! # JSON text from outside the wallet

`Lean.Json.parse` multiplies a positive exponent out while it reads, so `1e99999999` takes minutes of CPU, and it
keeps a negative one, so `1e-99999999` reaches whoever computes `10 ^ exponent`, where the runtime ends the process
(`Nat.pow exponent is too big`). No value the wallet reads needs either, and a Double's exponent ends in the
hundreds, so a larger one is refused before the parser sees the text. `SwiftJSON` is the wallet's other reader and
has its own bounds.

The `fuzz` executable's JSON targets carry these numbers as tokens, and `Vectors/fuzz` keeps both forms (SEC-040). -/

namespace Winnow.Text

/-- A Double's decimal exponent ends at 308 and its smallest value at about 324 digits down. -/
def maximumJsonExponent : Nat := 400

/-- Scans an exponent's digits starting after `'e'`/`'E'`, returning `true` iff `<= 400` (0 heap allocations). -/
private def exponentAtBounded (b : @& ByteArray) (n : USize) (start : USize) : Bool := Id.run do
  let maxExp : UInt32 := 400
  let mut j : USize := start
  if h : j.toNat < b.size then
    let sign := b.uget j h
    if sign == 0x2B || sign == 0x2D then j := j + 1
  let mut exponent : UInt32 := 0
  let mut scanning : Bool := true
  let mut ok : Bool := true
  while j < n && scanning && ok do
    let d := if h : j.toNat < b.size then b.uget j h else 0
    if 0x30 ≤ d && d ≤ 0x39 then
      exponent := exponent * 10 + (d - 0x30).toUInt32
      if exponent > maxExp then ok := false
      j := j + 1
    else
      scanning := false
  return ok

/-- Whether every number outside a string has an exponent within `maximumJsonExponent`. -/
def jsonExponentsBounded (text : String) : Bool := Id.run do
  let b := text.toUTF8
  let n : USize := b.usize
  let mut i : USize := 0
  let mut inString : Bool := false
  let mut ok : Bool := true
  while i < n && ok do
    let c := if h : i.toNat < b.size then b.uget i h else 0
    let mut step : USize := 1
    if inString then
      if c == 0x5C then
        if 1 < n - i then step := 2
      else if c == 0x22 then inString := false
    else if c == 0x22 then inString := true
    else if (c == 0x65 || c == 0x45) && i > 0 then
      let prev := if h : (i - 1).toNat < b.size then b.uget (i - 1) h else 0
      if 0x30 ≤ prev && prev ≤ 0x39 then
        if !exponentAtBounded b n (i + 1) then ok := false
    i := i + step
  return ok

/-- `Json.parse`, for text the wallet did not write. -/
def parseJson (text : String) : Except String Lean.Json :=
  if jsonExponentsBounded text then Lean.Json.parse text
  else .error "a number's exponent is out of range"

end Winnow.Text
