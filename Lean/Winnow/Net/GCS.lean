import Winnow.Crypto
import Std.Data.HashSet

/-! # BIP158 Golomb-coded sets (`Crypto/GCSFilter.swift`)

Basic filters use P = 19, M = 784931, keyed with SipHash by the first 16 bytes of the block hash.
Every hot loop runs on `UInt64` values and `USize` bit offsets over the encoded `ByteArray`. -/

namespace Winnow.Net

inductive GCSError where
  | emptyKey
  | invalidParameters
  | tooManyElements (n : UInt32)
  | encodedFilterTooLarge (n : Nat)
  | truncatedEncoding
  | nonCanonicalEncoding
  | decodedValueOverflow
  deriving Repr, BEq, Inhabited

/-- Swift's case name, which the errors and texts that carry this one read (crypto-test `errorNames`). -/
def GCSError.name : GCSError → String
  | .emptyKey => "emptyKey"
  | .invalidParameters => "invalidParameters"
  | .tooManyElements _ => "tooManyElements"
  | .encodedFilterTooLarge _ => "encodedFilterTooLarge"
  | .truncatedEncoding => "truncatedEncoding"
  | .nonCanonicalEncoding => "nonCanonicalEncoding"
  | .decodedValueOverflow => "decodedValueOverflow"

structure GCSFilter where
  p : UInt8
  m : UInt32
  /-- 16-byte SipHash key (k0 ‖ k1, little-endian). -/
  key : ByteArray
  /-- Number of items in the hashed set. -/
  n : UInt32
  /-- Golomb-Rice bitstream, without the N prefix. -/
  encoded : ByteArray
  deriving Inhabited

namespace GCSFilter

def defaultP : UInt8 := 19
def defaultM : UInt32 := 784_931
def maxElementCount : UInt32 := 1_000_000
def maxEncodedSize : Nat := 4_000_000

/-- High 64 bits of the 128-bit product (`multipliedFullWidth(by:).high`). -/
@[inline] def mulHi (a b : UInt64) : UInt64 :=
  let a0 := a &&& 0xffffffff
  let a1 := a >>> 32
  let b0 := b &&& 0xffffffff
  let b1 := b >>> 32
  let p00 := a0 * b0
  let p01 := a0 * b1
  let p10 := a1 * b0
  let p11 := a1 * b1
  let mid := (p00 >>> 32) + (p01 &&& 0xffffffff) + (p10 &&& 0xffffffff)
  p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)

@[inline] def keyWords (key : @& ByteArray) : UInt64 × UInt64 :=
  let s := ByteSpan.whole key
  (s.getU64LE key 0, s.getU64LE key 8)

/-- Leading one bits of each byte value (a table, so unary runs are counted a byte at a time). -/
def leadingOnes : ByteArray := Id.run do
  let mut t := ByteArray.emptyWithCapacity 256
  let mut v : UInt32 := 0
  while v < 256 do
    let mut c : UInt8 := 0
    let mut b : UInt32 := v
    while b &&& 0x80 != 0 do
      c := c + 1
      b := (b <<< 1) &&& 0xff
    t := t.push c
    v := v + 1
  return t

/-- `k ≤ 63` bits at bit offset `pos`, most significant first; bytes past the end read as zero. -/
def readBits (enc : @& ByteArray) (pos k : USize) : UInt64 := Id.run do
  let s := ByteSpan.whole enc
  let sz := s.len
  let mut acc : UInt64 := 0
  let mut i : USize := pos
  let mut rem : USize := k
  while rem > 0 do
    let off : USize := i &&& 7
    let avail : USize := 8 - off
    let take : USize := if avail < rem then avail else rem
    let idx : USize := i >>> 3
    let byte : UInt8 := if idx < sz then s.getU8 enc idx else 0
    let chunk := ((byte >>> (avail - take).toUInt8).toUInt64) &&& (((1 : UInt64) <<< take.toUInt64) - 1)
    acc := (acc <<< take.toUInt64) ||| chunk
    i := i + take
    rem := rem - take
  return acc

/-- Length of the run of one bits starting at `pos`, stopping at the end of the stream. -/
def onesRun (enc : @& ByteArray) (pos : USize) : USize := Id.run do
  let s := ByteSpan.whole enc
  let size := s.len
  let loB := leadingOnes
  let loS := ByteSpan.whole loB
  let mut i : USize := pos
  let mut count : USize := 0
  let mut done : Bool := false
  while !done do
    let idx : USize := i >>> 3
    if idx ≥ size then
      done := true
    else
      let off : USize := i &&& 7
      let shifted : UInt8 := (s.getU8 enc idx) <<< off.toUInt8
      let c : USize := (loS.getU8 loB shifted.toUSize).toUSize
      let avail : USize := 8 - off
      if c ≥ avail then
        count := count + avail
        i := i + avail
      else
        count := count + c
        done := true
  return count

/-- The whole stream, validated once at the hostile-input boundary: every codeword (unary quotient,
then P remainder bits, refusing truncation exactly where the stream ran out and any overflow), then
canonical padding (fewer than 8 bits left, all zero). -/
def validateEncoding (p : UInt8) (n : UInt32) (encoded : @& ByteArray) : Except GCSError Unit := Id.run do
  if n == 0 then
    return if encoded.size != 0 then .error .nonCanonicalEncoding else .ok ()
  let minimumBits := n.toNat * (p.toNat + 1)
  if encoded.size * 8 < minimumBits then return .error .truncatedEncoding
  let total : USize := encoded.usize <<< 3
  let ps : USize := p.toUSize
  let pu : UInt64 := p.toUInt64
  let qmax : UInt64 := (0xFFFFFFFFFFFFFFFF : UInt64) >>> pu
  let mut pos : USize := 0
  let mut value : UInt64 := 0
  let mut iter : UInt32 := 0
  let mut errCode : UInt8 := 0 -- 0 = ok, 1 = truncatedEncoding, 2 = decodedValueOverflow
  while iter < n && errCode == 0 do
    let ones := onesRun encoded pos
    if ones ≥ total - pos then
      errCode := 1
    else
      pos := pos + ones + 1
      if ps > total - pos then
        errCode := 1
      else
        let quotient := ones.toUInt64
        if quotient > qmax then
          errCode := 2
        else
          let delta := (quotient <<< pu) ||| readBits encoded pos ps
          pos := pos + ps
          let next := value + delta
          if next < value then
            errCode := 2
          else
            value := next
    iter := iter + 1
  if errCode == 1 then return .error .truncatedEncoding
  if errCode == 2 then return .error .decodedValueOverflow
  let tail := total - pos
  if tail ≥ 8 then return .error .nonCanonicalEncoding
  if tail > 0 && readBits encoded pos tail != 0 then return .error .nonCanonicalEncoding
  return .ok ()

/-- A filter received from a peer (`init(p:m:key:n:encoded:)`). -/
def decode (p : UInt8 := defaultP) (m : UInt32 := defaultM) (key : ByteArray) (n : UInt32) (encoded : ByteArray) :
    Except GCSError GCSFilter := do
  if key.size != 16 then throw .emptyKey
  if !(p < 64 && m > 0) then throw .invalidParameters
  if n > maxElementCount then throw (.tooManyElements n)
  if encoded.size > maxEncodedSize then throw (.encodedFilterTooLarge encoded.size)
  validateEncoding p n encoded
  return { p, m, key, n, encoded }

/-- Serialized form: compactSize(N) ‖ bitstream (BIP158 `NBytes`). -/
def serialized (f : GCSFilter) : ByteArray := compactSize f.n.toUInt64 ++ f.encoded

@[inline] def hashedValue (f : GCSFilter) (item : @& ByteArray) : UInt64 :=
  let (k0, k1) := keyWords f.key
  mulHi (sipHash k0 k1 item) (f.n.toUInt64 * f.m.toUInt64)

/-- Next codeword on the non-throwing path (reads past the end are zero bits; unboxed `UInt64 × USize`). -/
@[inline] def nextDelta (enc : @& ByteArray) (p : UInt8) (pos : USize) : UInt64 × USize :=
  let ones := onesRun enc pos
  let pos := pos + ones + 1
  let ps := p.toUSize
  ((ones.toUInt64 <<< p.toUInt64) + readBits enc pos ps, pos + ps)

private def advanceTargetIndex (targets : @& Array UInt64) (tLen : USize) (start : USize) (value : UInt64) : USize := Id.run do
  let mut index : USize := start
  let mut adv : Bool := true
  while index < tLen && adv do
    let tv := if h : index.toNat < targets.size then targets.uget index h else 0
    if tv < value then index := index + 1 else adv := false
  return index

/-- BIP158 `MatchAny`: hash and sort the queries once, then one register-scalarized merge pass over the set. -/
def matchAny (f : GCSFilter) (items : Array ByteArray) : Bool := Id.run do
  if f.n == 0 || items.isEmpty then return false
  let targets := (items.map f.hashedValue).qsort (· < ·)
  let tLen : USize := targets.size.toUSize
  let mut pos : USize := 0
  let mut value : UInt64 := 0
  let mut index : USize := 0
  let mut iter : UInt32 := 0
  let mut matched : Bool := false
  let mut exhausted : Bool := false
  while iter < f.n && !matched && !exhausted do
    let (d, pos') := nextDelta f.encoded f.p pos
    pos := pos'
    value := value + d
    index := advanceTargetIndex targets tLen index value
    if index ≥ tLen then
      exhausted := true
    else
      let tv := if h : index.toNat < targets.size then targets.uget index h else 0
      if tv == value then matched := true
    iter := iter + 1
  return matched

def containsAny (f : GCSFilter) (items : Array ByteArray) : Bool := f.matchAny items

/-- BIP158 filter hash and header chain: SHA256d(SHA256d(filter) ‖ previousHeader). -/
def filterHash (serializedFilter : ByteArray) : ByteArray := sha256d serializedFilter

end GCSFilter
end Winnow.Net
