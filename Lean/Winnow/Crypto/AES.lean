import Winnow.Bytes

/-! # The AES block cipher (FIPS 197): AES-128, AES-192 and AES-256 encryption

Only the forward cipher: GCM (`Winnow.Crypto.AESGCM`) runs AES in counter mode, so decryption never
inverts the block cipher.

**No secret-indexed table lookups and no secret-dependent branches.** Both `SubBytes` (the multiplicative
inverse `x²⁵⁴` in GF(2⁸) followed by the affine map) and `MixColumns` (`xtime` arithmetic) are computed
algebraically and branchlessly on every byte, without indexing `sbox` or T-tables by key or state bytes.
Correct by the FIPS 197 vectors and, through AES-GCM, Wycheproof's and CryptoKit's (`crypto-test`).
`sbox` is retained only as a public reference array for unit tests; key expansion and `encryptBlock` never
index it. -/

namespace Winnow.AES

/-- Branchless multiplication by x in GF(2⁸) modulo x⁸ + x⁴ + x³ + x + 1. -/
@[inline] def xtime (b : UInt8) : UInt8 :=
  let m : UInt8 := (0 : UInt8) - (b >>> 7)
  (b <<< 1) ^^^ (0x1b &&& m)

/-- Branchless multiplication in GF(2⁸) (8 unrolled shift-and-mask steps). -/
def gmul (a b : UInt8) : UInt8 :=
  let m0 : UInt8 := (0 : UInt8) - (b &&& 1)
  let acc := a &&& m0
  let x := xtime a
  let m1 : UInt8 := (0 : UInt8) - ((b >>> 1) &&& 1)
  let acc := acc ^^^ (x &&& m1)
  let x := xtime x
  let m2 : UInt8 := (0 : UInt8) - ((b >>> 2) &&& 1)
  let acc := acc ^^^ (x &&& m2)
  let x := xtime x
  let m3 : UInt8 := (0 : UInt8) - ((b >>> 3) &&& 1)
  let acc := acc ^^^ (x &&& m3)
  let x := xtime x
  let m4 : UInt8 := (0 : UInt8) - ((b >>> 4) &&& 1)
  let acc := acc ^^^ (x &&& m4)
  let x := xtime x
  let m5 : UInt8 := (0 : UInt8) - ((b >>> 5) &&& 1)
  let acc := acc ^^^ (x &&& m5)
  let x := xtime x
  let m6 : UInt8 := (0 : UInt8) - ((b >>> 6) &&& 1)
  let acc := acc ^^^ (x &&& m6)
  let x := xtime x
  let m7 : UInt8 := (0 : UInt8) - ((b >>> 7) &&& 1)
  acc ^^^ (x &&& m7)

/-- Branchless multiplicative inverse in GF(2⁸) (`x²⁵⁴`; 0 maps to 0), via an 11-multiply addition chain. -/
def ginv (x : UInt8) : UInt8 :=
  let x2 := gmul x x
  let x3 := gmul x2 x
  let x6 := gmul x3 x3
  let x12 := gmul x6 x6
  let x15 := gmul x12 x3
  let x30 := gmul x15 x15
  let x60 := gmul x30 x30
  let x120 := gmul x60 x60
  let x126 := gmul x120 x6
  let x127 := gmul x126 x
  gmul x127 x127

@[inline] private def rotl8 (b : UInt8) (n : UInt8) : UInt8 := (b <<< n) ||| (b >>> (8 - n))

/-- The affine map of the S-box. -/
def affine (b : UInt8) : UInt8 :=
  b ^^^ rotl8 b 1 ^^^ rotl8 b 2 ^^^ rotl8 b 3 ^^^ rotl8 b 4 ^^^ 0x63

/-- Algebraic, table-free AES S-box evaluation on one byte. -/
def subByte (b : UInt8) : UInt8 := affine (ginv b)

/-- The S-box as a reference array (tested by `crypto-test`; never indexed during encryption or key expansion). -/
def sbox : Array UInt8 := (Array.range 256).map fun i => subByte i.toUInt8

@[inline] private def word (a b c d : UInt8) : UInt32 :=
  (a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32

@[inline] private def sb (w : UInt32) (shift : UInt32) : UInt32 :=
  (subByte ((w >>> shift) &&& 0xff).toUInt8).toUInt32

private def subWord (w : UInt32) : UInt32 :=
  (sb w 24 <<< 24) ||| (sb w 16 <<< 16) ||| (sb w 8 <<< 8) ||| sb w 0

private def rotWord (w : UInt32) : UInt32 := (w <<< 8) ||| (w >>> 24)

/-- Branchless `MixColumns` on one 4-byte column word. -/
@[inline] private def mixCol (c : UInt32) : UInt32 :=
  let b0 := (c >>> 24).toUInt8
  let b1 := (c >>> 16).toUInt8
  let b2 := (c >>> 8).toUInt8
  let b3 := c.toUInt8
  let x0 := xtime b0
  let x1 := xtime b1
  let x2 := xtime b2
  let x3 := xtime b3
  let r0 := x0 ^^^ x1 ^^^ b1 ^^^ b2 ^^^ b3
  let r1 := b0 ^^^ x1 ^^^ x2 ^^^ b2 ^^^ b3
  let r2 := b0 ^^^ b1 ^^^ x2 ^^^ x3 ^^^ b3
  let r3 := x0 ^^^ b0 ^^^ b1 ^^^ b2 ^^^ x3
  word r0 r1 r2 r3

/-- An expanded key: `4 (rounds + 1)` round-key words. -/
structure Key where
  rounds : Nat
  words : Array UInt32

/-- The key schedule for a 16-, 24- or 32-byte key; none for any other size. -/
def expand (key : @& ByteArray) : Option Key := do
  let nk := key.size / 4
  unless key.size == 16 || key.size == 24 || key.size == 32 do none
  let rounds := nk + 6
  let s := ByteSpan.whole key
  let mut w : Array UInt32 := Array.mkEmpty (4 * (rounds + 1))
  for i in [0:nk] do
    w := w.push (s.getU32BE key (4 * i).toUSize)
  let mut rcon : UInt32 := 0x01
  for i in [nk:4 * (rounds + 1)] do
    let mut temp := w[i - 1]!
    if i % nk == 0 then
      temp := subWord (rotWord temp) ^^^ (rcon <<< 24)
      rcon := (xtime rcon.toUInt8).toUInt32
    else if nk > 6 && i % nk == 4 then
      temp := subWord temp
    w := w.push (w[i - nk]! ^^^ temp)
  return { rounds, words := w }

/-- One block as four big-endian column words (`4 <= maxUnboxFields`, 0-alloc register return). -/
structure Block where
  s0 : UInt32
  s1 : UInt32
  s2 : UInt32
  s3 : UInt32
  deriving BEq, Inhabited

@[inline] def Block.ofBytes (b : @& ByteArray) (off : Nat := 0) : Block :=
  let s := ByteSpan.whole b
  let o := off.toUSize
  { s0 := s.getU32BE b o, s1 := s.getU32BE b (o + 4), s2 := s.getU32BE b (o + 8), s3 := s.getU32BE b (o + 12) }

@[inline] private def pushU32BE (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push (x >>> 24).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 8).toUInt8 |>.push x.toUInt8

def Block.toBytes (x : Block) : ByteArray :=
  pushU32BE (pushU32BE (pushU32BE (pushU32BE (ByteArray.emptyWithCapacity 16) x.s0) x.s1) x.s2) x.s3

@[inline] def Block.byteAt (x : Block) (j : USize) : UInt8 :=
  let w : UInt32 :=
    if j < 4 then x.s0
    else if j < 8 then x.s1
    else if j < 12 then x.s2
    else x.s3
  let sh : UInt32 := ((3 - (j &&& 3)).toUInt32) <<< 3
  (w >>> sh).toUInt8

@[inline] private def subShift (a b c d : UInt32) : UInt32 :=
  (sb a 24 <<< 24) ||| (sb b 16 <<< 16) ||| (sb c 8 <<< 8) ||| sb d 0

/-- The forward cipher on one block (table-free `SubBytes` + `ShiftRows` + `MixColumns`). -/
def encryptBlock (k : @& Key) (x : Block) : Block := Id.run do
  let rk := k.words
  let mut s0 := x.s0 ^^^ rk[0]!
  let mut s1 := x.s1 ^^^ rk[1]!
  let mut s2 := x.s2 ^^^ rk[2]!
  let mut s3 := x.s3 ^^^ rk[3]!
  let roundsU := k.rounds.toUSize
  let mut r : USize := 1
  while r < roundsU do
    let o := (r <<< 2).toNat
    let n0 := mixCol (subShift s0 s1 s2 s3) ^^^ rk[o]!
    let n1 := mixCol (subShift s1 s2 s3 s0) ^^^ rk[o + 1]!
    let n2 := mixCol (subShift s2 s3 s0 s1) ^^^ rk[o + 2]!
    let n3 := mixCol (subShift s3 s0 s1 s2) ^^^ rk[o + 3]!
    s0 := n0; s1 := n1; s2 := n2; s3 := n3
    r := r + 1
  let o := 4 * k.rounds
  return {
    s0 := subShift s0 s1 s2 s3 ^^^ rk[o]!
    s1 := subShift s1 s2 s3 s0 ^^^ rk[o + 1]!
    s2 := subShift s2 s3 s0 s1 ^^^ rk[o + 2]!
    s3 := subShift s3 s0 s1 s2 ^^^ rk[o + 3]!
  }

/-- The forward cipher on a 16-byte block (none for a bad key or block size). -/
def encrypt (key block : ByteArray) : Option ByteArray := do
  let k ← expand key
  unless block.size == 16 do none
  return (encryptBlock k (Block.ofBytes block)).toBytes

end Winnow.AES
