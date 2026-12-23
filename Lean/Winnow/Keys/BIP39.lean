import Winnow.Crypto
import Winnow.Keys.BIP39Wordlist
import Winnow.Keys.Unicode

/-! # BIP39 mnemonics (port of `Keys/BIP39.swift`) -/

namespace Winnow.Keys

inductive BIP39Error where
  | invalidEntropyLength | invalidWordCount
  | wordNotInWordlist (word : String)
  | invalidChecksum
  deriving Repr, DecidableEq

def BIP39Error.name : BIP39Error → String
  | .invalidEntropyLength => "invalidEntropyLength" | .invalidWordCount => "invalidWordCount"
  | .wordNotInWordlist _ => "wordNotInWordlist" | .invalidChecksum => "invalidChecksum"

namespace BIP39

def wordlist : Array String := BIP39Wordlist.english

/-- Pack up to 8 ASCII bytes of a word into one `UInt64` plus its byte length. Every BIP 39 English word is
3–8 ASCII bytes, so fixed-width word comparisons and full-table scans never index the wordlist by a secret. -/
private def packWord (w : String) : UInt64 × UInt64 := Id.run do
  let bs := w.toUTF8
  let mut packed : UInt64 := 0
  for k in [0:8] do
    let b : UInt64 := if h : k < bs.size then (bs[k]'h).toUInt64 else 0
    packed := packed ||| (b <<< (k * 8).toUInt64)
  return (packed, bs.size.toUInt64)

private def packedWordlist : Array (UInt64 × UInt64) := wordlist.map packWord

/-- Constant-time linear scan over all 2048 BIP 39 entries: no secret-indexed lookup and no early exit. -/
def indexOf? (w : String) : Option Nat := Id.run do
  let (wPacked, wLen) := packWord w
  let mut found : UInt64 := 0
  let mut foundIdx : UInt64 := 0
  for i in [0:packedWordlist.size] do
    let (p, l) := packedWordlist[i]!
    let m := CT.mask64 (CT.isZero64 ((p ^^^ wPacked) ||| (l ^^^ wLen)))
    found := found ||| (m &&& 1)
    foundIdx := foundIdx ||| (m &&& i.toUInt64)
  if found == 1 && wLen ≤ 8 then return some foundIdx.toNat else return none

/-- Constant-time word selection by 11-bit index: scans all 2048 packed entries without secret indexing. -/
private def wordAtCT (idx : Nat) : String := Id.run do
  let target := idx.toUInt64
  let mut packed : UInt64 := 0
  let mut len : UInt64 := 0
  for i in [0:packedWordlist.size] do
    let (p, l) := packedWordlist[i]!
    let m := CT.mask64 (CT.isZero64 (i.toUInt64 ^^^ target))
    packed := packed ||| (p &&& m)
    len := len ||| (l &&& m)
  let mut out := ByteArray.emptyWithCapacity 8
  for k in [0:len.toNat] do
    out := out.push ((packed >>> (k * 8).toUInt64) &&& 0xff).toUInt8
  return String.fromUTF8! out

def bitsOf (b : ByteArray) : Array Bool := Id.run do
  let mut out := #[]
  for x in b.toList do
    for i in [0:8] do out := out.push ((x >>> (7 - i).toUInt8) &&& 1 == 1)
  return out

private def bitAtByte (b : ByteArray) (bitIdx : Nat) : UInt64 :=
  let byteIdx := bitIdx / 8
  let shift := (7 - (bitIdx % 8)).toUInt8
  let byte := if h : byteIdx < b.size then b[byteIdx]'h else 0
  ((byte >>> shift) &&& 1).toUInt64

/-- Entropy (16-32 bytes, multiple of 4) → mnemonic sentence. -/
def mnemonic (entropy : ByteArray) : Except BIP39Error String := do
  if entropy.size < 16 || entropy.size > 32 || entropy.size % 4 != 0 then throw .invalidEntropyLength
  let csLen := entropy.size * 8 / 32
  let totalBits := entropy.size * 8 + csLen
  let withCheck := entropy ++ (sha256 entropy).extract 0 1
  let words := (List.range (totalBits / 11)).map fun w =>
    let idx := (List.range 11).foldl (fun (acc : UInt64) j => (acc <<< 1) ||| bitAtByte withCheck (w * 11 + j)) 0
    wordAtCT idx.toNat
  return " ".intercalate words

/-- Validates a mnemonic sentence against the wordlist and its checksum. Separators after NFKD are
exactly one space (each empty piece is a word that is not in the list). -/
def validate (mnemonic : String) : Except BIP39Error Unit := do
  let words := Unicode.splitCharacters (Unicode.nfkd mnemonic) ' '
  if ![12, 15, 18, 21, 24].contains words.length then throw .invalidWordCount
  let mut bits : Array UInt8 := #[]
  for w in words do
    match indexOf? w with
    | none => throw (.wordNotInWordlist w)
    | some idx =>
      for j in [0:11] do
        bits := bits.push (((idx.toUInt64 >>> (10 - j).toUInt64) &&& 1).toUInt8)
  let csLen := words.length / 3
  let entLen := (bits.size - csLen) / 8
  let mut entropy := ByteArray.mk (Array.replicate entLen 0)
  for i in [0:entLen * 8] do
    let bit := bits[i]!
    entropy := entropy.set! (i / 8) (entropy[i / 8]! ||| (bit <<< (7 - (i % 8)).toUInt8))
  let checksum := (bits.extract (bits.size - csLen) bits.size).foldl (fun acc b => acc * 2 + b.toNat) 0
  let expected := (sha256 entropy)[0]!.toNat >>> (8 - csLen)
  if checksum != expected then throw .invalidChecksum

/-- Mnemonic → 64-byte seed via PBKDF2-HMAC-SHA512, salt "mnemonic"+passphrase, 2048 rounds; both
normalized NFKD. -/
def seed (mnemonic : String) (passphrase : String := "") : ByteArray :=
  pbkdf2HmacSha512 (Unicode.nfkd mnemonic).toUTF8 (Unicode.nfkd ("mnemonic" ++ passphrase)).toUTF8 2048 64

end BIP39
end Winnow.Keys
