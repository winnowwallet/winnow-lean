import Winnow.Bytes

/-! # Minimal proto3 wire encoder and decoder

Pure-Lean proto3 wire codec with explicit bounds:
* varints reject truncated inputs, >10-byte encodings, and 64-bit overflows (10th byte > 1);
* tags reject field number 0, >29-bit field numbers, and deprecated/invalid wire types (3, 4, 6, 7);
* length-delimited slices are bounded by remaining bytes and `maxMessageBytes`;
* recursive message decoding is capped by `maxDepth`;
* UTF-8 strings are strictly validated (overlongs, surrogates, and out-of-range code points rejected);
* unknown fields are skipped according to their wire type without allocation or panicking `!`-indexing. -/

namespace Winnow.Zcash.Net.Protobuf

inductive ProtoError where
  | truncated
  | malformedVarint
  | invalidTag (tag : UInt64)
  | unsupportedWireType (wireType : Nat)
  | invalidLength (length : Nat)
  | maxDepthExceeded (depth : Nat)
  | messageTooLarge (size limit : Nat)
  | invalidUtf8
  | invalidEnum (name : String) (value : UInt64)
  | unexpectedWireType (expected actual : Nat)
  deriving BEq, Repr, Inhabited

namespace ProtoError

def description : ProtoError → String
  | .truncated => "unexpected end of protobuf input"
  | .malformedVarint => "malformed or overlong protobuf varint"
  | .invalidTag t => s!"invalid protobuf tag {t}"
  | .unsupportedWireType wt => s!"unsupported protobuf wire type {wt}"
  | .invalidLength len => s!"invalid protobuf length {len}"
  | .maxDepthExceeded d => s!"protobuf nesting depth exceeded {d}"
  | .messageTooLarge s l => s!"protobuf message of {s} bytes exceeds {l}-byte limit"
  | .invalidUtf8 => "invalid UTF-8 in protobuf string field"
  | .invalidEnum n v => s!"invalid {n} enum value {v}"
  | .unexpectedWireType exp act => s!"expected wire type {exp}, got {act}"

end ProtoError

def defaultMaxMessageBytes : Nat := 16 * 1024 * 1024
def defaultMaxDepth : Nat := 32
def defaultMaxRepeated : Nat := 1_000_000

inductive WireType where
  | varint
  | fixed64
  | bytes
  | fixed32
  deriving BEq, Repr, Inhabited

namespace WireType

def toNat : WireType → Nat
  | .varint => 0
  | .fixed64 => 1
  | .bytes => 2
  | .fixed32 => 5

def ofNat? : Nat → Except ProtoError WireType
  | 0 => .ok .varint
  | 1 => .ok .fixed64
  | 2 => .ok .bytes
  | 5 => .ok .fixed32
  | wt => .error (.unsupportedWireType wt)

end WireType

/-! ## Strict UTF-8 validation -/

/-- Decodes UTF-8 strictly, rejecting overlongs, UTF-16 surrogates, invalid leads/continuations,
and truncated sequences. -/
def decodeUTF8Strict (b : ByteArray) : Except ProtoError String := Id.run do
  let n := b.size
  let mut out := ""
  let mut i := 0
  let byteAt (idx : Nat) : Option UInt8 :=
    if h : idx < b.size then some b[idx] else none
  let isCont (idx lo hi : Nat) : Option UInt8 := do
    let v ← byteAt idx
    if lo ≤ v.toNat && v.toNat ≤ hi then some v else none
  while i < n do
    let some b0 := byteAt i | return .error .truncated
    let b0n := b0.toNat
    if b0n < 0x80 then
      out := out.push (Char.ofNat b0n)
      i := i + 1
    else
      let spec : Option (Nat × Nat × Nat) :=
        if 0xC2 ≤ b0n && b0n ≤ 0xDF then some (2, 0x80, 0xBF)
        else if b0n == 0xE0 then some (3, 0xA0, 0xBF)
        else if b0n == 0xED then some (3, 0x80, 0x9F)
        else if 0xE1 ≤ b0n && b0n ≤ 0xEF then some (3, 0x80, 0xBF)
        else if b0n == 0xF0 then some (4, 0x90, 0xBF)
        else if b0n == 0xF4 then some (4, 0x80, 0x8F)
        else if 0xF1 ≤ b0n && b0n ≤ 0xF3 then some (4, 0x80, 0xBF)
        else none
      let some (len, lo, hi) := spec | return .error .invalidUtf8
      let some b1 := isCont (i + 1) lo hi | return .error .invalidUtf8
      if len == 2 then
        let cp := ((b0n &&& 0x1F) <<< 6) ||| (b1.toNat &&& 0x3F)
        out := out.push (Char.ofNat cp)
        i := i + 2
      else if len == 3 then
        let some b2 := isCont (i + 2) 0x80 0xBF | return .error .invalidUtf8
        let cp := ((b0n &&& 0x0F) <<< 12) ||| ((b1.toNat &&& 0x3F) <<< 6) ||| (b2.toNat &&& 0x3F)
        out := out.push (Char.ofNat cp)
        i := i + 3
      else
        let some b2 := isCont (i + 2) 0x80 0xBF | return .error .invalidUtf8
        let some b3 := isCont (i + 3) 0x80 0xBF | return .error .invalidUtf8
        let cp := ((b0n &&& 0x07) <<< 18) ||| ((b1.toNat &&& 0x3F) <<< 12) |||
                  ((b2.toNat &&& 0x3F) <<< 6) ||| (b3.toNat &&& 0x3F)
        out := out.push (Char.ofNat cp)
        i := i + 4
  return .ok out

/-! ## Bounds-safe cursor -/

structure Cursor where
  data : ByteArray
  pos : Nat
  stop : Nat
  stop_le : stop ≤ data.size

instance : Inhabited Cursor :=
  ⟨{ data := .empty, pos := 0, stop := 0, stop_le := Nat.le_refl _ }⟩

namespace Cursor

def ofBytes (b : ByteArray) (maxBytes : Nat := defaultMaxMessageBytes) : Except ProtoError Cursor :=
  if b.size > maxBytes then .error (.messageTooLarge b.size maxBytes)
  else .ok { data := b, pos := 0, stop := b.size, stop_le := Nat.le_refl _ }

def remaining (c : Cursor) : Nat := c.stop - c.pos

def atEnd (c : Cursor) : Bool := c.pos ≥ c.stop

def readByte (c : Cursor) : Except ProtoError (UInt8 × Cursor) :=
  if h1 : c.pos < c.stop then
    have h2 : c.pos < c.data.size := Nat.lt_of_lt_of_le h1 c.stop_le
    .ok (c.data[c.pos], { c with pos := c.pos + 1 })
  else
    .error .truncated

def readSlice (c : Cursor) (len : Nat) : Except ProtoError (Cursor × Cursor) :=
  if h : c.pos + len ≤ c.stop then
    let subStop := c.pos + len
    .ok ({ data := c.data, pos := c.pos, stop := subStop, stop_le := Nat.le_trans h c.stop_le },
         { c with pos := subStop })
  else
    .error .truncated

def readBytes (c : Cursor) (len : Nat) : Except ProtoError (ByteArray × Cursor) :=
  if len > c.remaining then .error .truncated
  else
    let nextPos := c.pos + len
    .ok (c.data.extract c.pos nextPos, { c with pos := nextPos })

def skip (c : Cursor) (len : Nat) : Except ProtoError Cursor :=
  if len > c.remaining then .error .truncated
  else .ok { c with pos := c.pos + len }

/-- Reads an unsigned 64-bit base-128 varint; rejects truncated, >10-byte, and overflowing varints. -/
def readVarint (c : Cursor) : Except ProtoError (UInt64 × Cursor) := do
  let mut cur := c
  let mut acc : UInt64 := 0
  for idx in [0:10] do
    let (b, nextCur) ← cur.readByte
    cur := nextCur
    if idx == 9 then
      if b > 1 then return ← .error .malformedVarint
      acc := acc ||| (b.toUInt64 <<< 63)
      return (acc, cur)
    let low := (b &&& 0x7f).toUInt64
    acc := acc ||| (low <<< (idx * 7).toUInt64)
    if (b &&& 0x80) == 0 then
      return (acc, cur)
  .error .malformedVarint

def readUInt32 (c : Cursor) : Except ProtoError (UInt32 × Cursor) := do
  let (v, next) ← c.readVarint
  if v > 0xFFFFFFFF then .error .malformedVarint
  else .ok (v.toUInt32, next)

def readInt32 (c : Cursor) : Except ProtoError (Int32 × Cursor) := do
  let (v, next) ← c.readVarint
  let signed : Int64 := Int64.ofUInt64 v
  let i := signed.toInt
  if i < -0x80000000 || i > 0x7FFFFFFF then .error .malformedVarint
  else .ok (Int32.ofInt i, next)

def readInt64 (c : Cursor) : Except ProtoError (Int64 × Cursor) := do
  let (v, next) ← c.readVarint
  .ok (Int64.ofUInt64 v, next)

def readBool (c : Cursor) : Except ProtoError (Bool × Cursor) := do
  let (v, next) ← c.readVarint
  .ok (v != 0, next)

def readLength (c : Cursor) : Except ProtoError (Nat × Cursor) := do
  let (v, next) ← c.readVarint
  if v > defaultMaxMessageBytes.toUInt64 then .error (.invalidLength v.toNat)
  else
    let len := v.toNat
    if len > next.remaining then .error .truncated
    else .ok (len, next)

def readLengthDelimited (c : Cursor) : Except ProtoError (ByteArray × Cursor) := do
  let (len, c1) ← c.readLength
  c1.readBytes len

def readString (c : Cursor) : Except ProtoError (String × Cursor) := do
  let (bytes, next) ← c.readLengthDelimited
  let s ← decodeUTF8Strict bytes
  .ok (s, next)

def readSubCursor (c : Cursor) : Except ProtoError (Cursor × Cursor) := do
  let (len, c1) ← c.readLength
  c1.readSlice len

def readTag (c : Cursor) : Except ProtoError (Nat × WireType × Cursor) := do
  let (raw, next) ← c.readVarint
  if raw == 0 || raw > 0xFFFFFFFF then .error (.invalidTag raw)
  else
    let fieldNum := (raw >>> 3).toNat
    if fieldNum == 0 then .error (.invalidTag raw)
    else
      let wt ← WireType.ofNat? (raw.toNat &&& 7)
      .ok (fieldNum, wt, next)

def skipField (c : Cursor) (wt : WireType) : Except ProtoError Cursor :=
  match wt with
  | .varint => do let (_, next) ← c.readVarint; .ok next
  | .fixed64 => c.skip 8
  | .fixed32 => c.skip 4
  | .bytes => do let (len, c1) ← c.readLength; c1.skip len

end Cursor

/-! ## Generic bounded message decoder loop -/

/-- Runs `step` over every field in `c` up to `c.stop`, bounded by `depth` ≤ `defaultMaxDepth`.
`step` receives `(acc, fieldNum, wireType, cursorAfterTag)` and returns `(nextAcc, cursorAfterField)`. -/
def foldFields {α} (c : Cursor) (depth : Nat) (init : α)
    (step : α → Nat → WireType → Cursor → Except ProtoError (α × Cursor)) : Except ProtoError α := do
  if depth > defaultMaxDepth then .error (.maxDepthExceeded depth)
  let rec loop (cur : Cursor) (acc : α) (fuel : Nat) : Except ProtoError α := do
    if cur.atEnd then .ok acc
    else match fuel with
      | 0 => .error (.messageTooLarge cur.stop cur.pos)
      | fuel + 1 =>
        let (fieldNum, wt, afterTag) ← cur.readTag
        let (acc', nextCur) ← step acc fieldNum wt afterTag
        if nextCur.pos ≤ cur.pos then .error (.invalidLength 0)
        else loop nextCur acc' fuel
  loop c init (c.remaining + 1)

def decodeMessage {α} (bytes : ByteArray) (init : α) (maxBytes : Nat := defaultMaxMessageBytes)
    (step : α → Nat → WireType → Cursor → Except ProtoError (α × Cursor)) : Except ProtoError α := do
  let c ← Cursor.ofBytes bytes maxBytes
  foldFields c 0 init step

def expectWireType (expected actual : WireType) : Except ProtoError Unit :=
  if expected == actual then .ok ()
  else .error (.unexpectedWireType expected.toNat actual.toNat)

/-! ## Encoding helpers (proto3 canonical omission of default values) -/

def appendVarint (out : ByteArray) (v : UInt64) : ByteArray := Id.run do
  let mut buf := out
  let mut x := v
  for _ in [0:10] do
    let low := (x &&& 0x7f).toUInt8
    x := x >>> 7
    if x == 0 then
      buf := buf.push low
      return buf
    else
      buf := buf.push (low ||| 0x80)
  buf

def appendTag (out : ByteArray) (fieldNum : Nat) (wt : WireType) : ByteArray :=
  appendVarint out ((fieldNum.toUInt64 <<< 3) ||| wt.toNat.toUInt64)

def appendUInt64Field (out : ByteArray) (fieldNum : Nat) (v : UInt64) : ByteArray :=
  if v == 0 then out
  else appendVarint (appendTag out fieldNum .varint) v

def appendUInt32Field (out : ByteArray) (fieldNum : Nat) (v : UInt32) : ByteArray :=
  appendUInt64Field out fieldNum v.toUInt64

def appendInt32Field (out : ByteArray) (fieldNum : Nat) (v : Int32) : ByteArray :=
  if v == 0 then out
  else
    let ext : Int64 := Int64.ofInt v.toInt
    appendVarint (appendTag out fieldNum .varint) ext.toUInt64

def appendInt64Field (out : ByteArray) (fieldNum : Nat) (v : Int64) : ByteArray :=
  if v == 0 then out
  else appendVarint (appendTag out fieldNum .varint) v.toUInt64

def appendBoolField (out : ByteArray) (fieldNum : Nat) (v : Bool) : ByteArray :=
  if !v then out
  else (appendTag out fieldNum .varint).push 1

def appendBytesField (out : ByteArray) (fieldNum : Nat) (b : ByteArray) : ByteArray :=
  if b.isEmpty then out
  else appendVarint (appendTag out fieldNum .bytes) b.size.toUInt64 ++ b

def appendRepeatedBytesField (out : ByteArray) (fieldNum : Nat) (b : ByteArray) : ByteArray :=
  appendVarint (appendTag out fieldNum .bytes) b.size.toUInt64 ++ b

def appendStringField (out : ByteArray) (fieldNum : Nat) (s : String) : ByteArray :=
  if s.isEmpty then out
  else appendBytesField out fieldNum s.toUTF8

def appendRepeatedStringField (out : ByteArray) (fieldNum : Nat) (s : String) : ByteArray :=
  appendRepeatedBytesField out fieldNum s.toUTF8

/-- Appends a length-delimited submessage unconditionally when present (`Option.some`), even if empty. -/
def appendMessageField (out : ByteArray) (fieldNum : Nat) (encoded : ByteArray) : ByteArray :=
  appendVarint (appendTag out fieldNum .bytes) encoded.size.toUInt64 ++ encoded

end Winnow.Zcash.Net.Protobuf
