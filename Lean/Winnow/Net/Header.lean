import Winnow.Crypto
import Winnow.Net.Wire

/-! # Block headers (the `BlockHeader` half of `Network/Protocol/Block.swift`) -/

namespace Winnow.Net

/-- 80-byte block header; `hash` (SHA256d of the header, internal order) is computed once. -/
structure BlockHeader where
  version : Int32
  previousHash : ByteArray
  merkleRoot : ByteArray
  time : UInt32
  bits : UInt32
  nonce : UInt32
  hash : ByteArray
  deriving Inhabited

namespace BlockHeader

def serializedSize : Nat := 80

def serializeFields (version : Int32) (previousHash merkleRoot : ByteArray) (time bits nonce : UInt32) : ByteArray :=
  i32LE version ++ previousHash ++ merkleRoot ++ u32LE time ++ u32LE bits ++ u32LE nonce

/-- `BlockHeader(version:previousHash:merkleRoot:time:bits:nonce:)` (hashes must be 32 bytes). -/
def mk' (version : Int32) (previousHash merkleRoot : ByteArray) (time bits nonce : UInt32) : BlockHeader :=
  { version, previousHash, merkleRoot, time, bits, nonce,
    hash := sha256d (serializeFields version previousHash merkleRoot time bits nonce) }

/-- Decodes an 80-byte `ByteSpan` directly, hashing `s` in place without re-serializing fields and reusing
`prevHash` when the parent hash matches (`0` `previousHash` allocation on linked batches). -/
def ofSpan (data : @& ByteArray) (rawSpan : @& ByteSpan) (prevHash? : Option ByteArray := none) : BlockHeader :=
  let s := (ByteSpan.ofOffLen data rawSpan.off rawSpan.len).take 80
  let prevSpan := s.slice 4 32
  let previousHash := match prevHash? with
    | some prev =>
      if ByteSpan.eqBytes data prevSpan prev (ByteSpan.whole prev) then prev
      else prevSpan.toByteArray data
    | none => prevSpan.toByteArray data
  { version := (s.getU32LE data 0).toInt32
    previousHash
    merkleRoot := (s.slice 36 32).toByteArray data
    time := s.getU32LE data 68
    bits := s.getU32LE data 72
    nonce := s.getU32LE data 76
    hash := sha256dSpan data s }

def serialized (h : BlockHeader) : ByteArray :=
  serializeFields h.version h.previousHash h.merkleRoot h.time h.bits h.nonce

instance : BEq BlockHeader := ⟨fun a b => a.version == b.version && a.previousHash == b.previousHash &&
  a.merkleRoot == b.merkleRoot && a.time == b.time && a.bits == b.bits && a.nonce == b.nonce && a.hash == b.hash⟩

def readWithPrev (prevHash? : Option ByteArray := none) : Wire BlockHeader := do
  let s ← Wire.span serializedSize
  let r ← get
  return ofSpan r.data s prevHash?

def read : Wire BlockHeader := readWithPrev none

def decode (data : ByteArray) : Except WireError BlockHeader :=
  Wire.eval (do let h ← read; Wire.requireEnd; return h) data

end BlockHeader
end Winnow.Net
