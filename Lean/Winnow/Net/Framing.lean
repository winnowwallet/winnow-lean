import Winnow.Crypto
import Winnow.Net.Wire

/-! # P2P message framing (`Network/Protocol/Framing.swift`)

Header (24 bytes): magic(4) ‖ command(12, ASCII, zero-padded) ‖ length(4 LE) ‖ checksum(first 4 bytes
of SHA256d(payload)). The deframer is a value: `append` bytes, take complete messages with `nextMessage`.

A message taken moves `offset` past it and copies nothing but its payload; the bytes before `offset` are
dropped when more arrive. Copying the rest of the buffer for every message made a chunk of S bytes of empty
messages cost about S²/48 bytes of copying, which a peer could spend a core with. -/

namespace Winnow.Net

inductive FramingError where
  | badMagic
  | badCommand
  | payloadTooLarge (length : UInt32)
  | checksumMismatch (command : String)
  deriving Repr, BEq, Inhabited

def FramingError.name : FramingError → String
  | .badMagic => "badMagic"
  | .badCommand => "badCommand"
  | .payloadTooLarge _ => "payloadTooLarge"
  | .checksumMismatch _ => "checksumMismatch"

structure MessageFramer where
  magic : ByteArray
  buffer : ByteArray := .empty
  /-- where the next message starts in `buffer`; everything before it has been taken -/
  offset : Nat := 0
  deriving Inhabited

namespace MessageFramer

def headerSize : Nat := 24
/-- MAX_PROTOCOL_MESSAGE_LENGTH in Bitcoin Core. -/
def maxPayloadSize : Nat := 4_000_000

/-- The bytes not yet taken. -/
def unread (f : MessageFramer) : Nat := f.buffer.size - f.offset

/-- More bytes from the peer. What has been taken is dropped here, once per chunk and not once per message. -/
def append (f : MessageFramer) (data : ByteArray) : MessageFramer :=
  if f.offset == 0 then { f with buffer := f.buffer ++ data }
  else { f with buffer := f.buffer.extract f.offset f.buffer.size ++ data, offset := 0 }

/-- Zero-copy validation of command bytes up to the first zero, returning the non-empty valid ASCII
sub-span (`Option ByteSpan` unboxes with 0 heap allocations). -/
def commandSpanOf (b : @& ByteArray) (s : @& ByteSpan) : Option ByteSpan := Id.run do
  let n := s.len
  let mut i : USize := 0
  let mut hitZero : Bool := false
  let mut ok : Bool := true
  while i < n && !hitZero && ok do
    let c := s.getU8 b i
    if c == 0 then
      hitZero := true
    else if c ≥ 0x80 || (0x09 ≤ c && c ≤ 0x0D) || c == 0x20 then
      ok := false
    else
      i := i + 1
  if !ok || i == 0 then return none
  return some (s.take i)

/-- The command bytes up to the first zero, accepted when non-empty and made only of non-whitespace
ASCII characters (Swift decodes them lossily, so any byte ≥ 0x80 fails; whitespace is U+0009–U+000D
and the space). -/
def commandOf (b : @& ByteArray) : Option String :=
  match commandSpanOf b (ByteSpan.whole b) with
  | some cmdSpan => cmdSpan.fromUTF8? b
  | none => none

/-- The next complete message, `none` when more bytes are needed.
Validates magic, command, length, and SHA256d checksum over zero-copy `ByteSpan`s before allocating the payload. -/
def nextMessage (f : MessageFramer) : Except FramingError (Option (String × ByteArray) × MessageFramer) := do
  let buf := f.buffer
  let at_ := f.offset
  if f.unread < headerSize then return (none, f)
  let hdr := ByteSpan.ofOffLen buf at_.toUSize 24
  if !ByteSpan.eqBytes buf (hdr.take 4) f.magic (ByteSpan.whole f.magic) then throw .badMagic
  let some cmdSpan := commandSpanOf buf (hdr.slice 4 12) | throw .badCommand
  let length := hdr.getU32LE buf 16
  if length.toNat > maxPayloadSize then throw (.payloadTooLarge length)
  let total := headerSize + length.toNat
  if f.unread < total then return (none, f)
  let some command := cmdSpan.fromUTF8? buf | throw .badCommand
  let payloadSpan := ByteSpan.ofOffLen buf (at_ + headerSize).toUSize length.toUSize
  if sha256dChecksumLE buf payloadSpan != hdr.getU32LE buf 20 then throw (.checksumMismatch command)
  return (some (command, payloadSpan.toByteArray buf), { f with offset := at_ + total })

/-- One framed message (the command is at most 12 bytes; Swift traps otherwise). -/
def frame (command : String) (payload magic : ByteArray) : ByteArray :=
  let c := command.toUTF8
  magic ++ c ++ ByteArray.mk (Array.replicate (12 - c.size) 0) ++ u32LE payload.size.toUInt32 ++
    u32LE (sha256dChecksumLE payload (ByteSpan.whole payload)) ++ payload

end MessageFramer
end Winnow.Net
