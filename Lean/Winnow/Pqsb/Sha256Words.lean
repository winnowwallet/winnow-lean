import Secp.Sha256

/-! # SHA-256 for a search: one block from words, every word a local

`Secp/Sha256.lean` is the transcription the proofs and every other caller use: it reads a block from bytes and
keeps the 64 words of the message schedule in a vector. A PQSB signer hashes the end of two preimages for each
transaction it tries, some thousands of millions of times for one spend (`Search.lean`), so this file has the
same function again in the form a search needs. The state and the sixteen words of a block arrive as numbers;
the schedule is the same sixteen names, each bound again when its turn comes round; and the 64 rounds are written
out, with the eight working names taking each other's places from one round to the next instead of being
moved. Nothing is allocated on the way and nothing is indexed.

`pqsb-test` holds `compress` to `Secp.Sha256.compress` on random states and blocks, and `hashState` to
`Secp.Sha256.hash`. It is tested, not proved. -/

namespace Winnow
namespace Pqsb
namespace Sha256Words
open Secp.Sha256 (State)

@[inline] def rotr (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
@[inline] def ch (e f g : UInt32) : UInt32 := (e &&& f) ^^^ ((~~~ e) &&& g)
@[inline] def maj (a b c : UInt32) : UInt32 := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
@[inline] def bigS0 (a : UInt32) : UInt32 := rotr a 2 ^^^ rotr a 13 ^^^ rotr a 22
@[inline] def bigS1 (e : UInt32) : UInt32 := rotr e 6 ^^^ rotr e 11 ^^^ rotr e 25
@[inline] def smallS0 (w : UInt32) : UInt32 := rotr w 7 ^^^ rotr w 18 ^^^ (w >>> 3)
@[inline] def smallS1 (w : UInt32) : UInt32 := rotr w 17 ^^^ rotr w 19 ^^^ (w >>> 10)

/-- The compression function (FIPS 180-4, 6.2.2): the state `h0 .. h7` after the block whose sixteen big-endian
words are `w0 .. w15`. Round `i` reads the names that stand for a .. h at that round: after it, the name that
was `h` holds the new `a` and the name that was `d` the new `e`, so the next line is the same line with every
name moved one place. From round 16 on, the word a round uses is first made from the sixteen before it. -/
@[inline] def compress (h0 h1 h2 h3 h4 h5 h6 h7 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32) : State :=
  let a := h0; let b := h1; let c := h2; let d := h3; let e := h4; let f := h5; let g := h6; let h := h7
  let t := h + bigS1 e + ch e f g + 0x428a2f98 + w0; let d := d + t; let h := t + bigS0 a + maj a b c
  let t := g + bigS1 d + ch d e f + 0x71374491 + w1; let c := c + t; let g := t + bigS0 h + maj h a b
  let t := f + bigS1 c + ch c d e + 0xb5c0fbcf + w2; let b := b + t; let f := t + bigS0 g + maj g h a
  let t := e + bigS1 b + ch b c d + 0xe9b5dba5 + w3; let a := a + t; let e := t + bigS0 f + maj f g h
  let t := d + bigS1 a + ch a b c + 0x3956c25b + w4; let h := h + t; let d := t + bigS0 e + maj e f g
  let t := c + bigS1 h + ch h a b + 0x59f111f1 + w5; let g := g + t; let c := t + bigS0 d + maj d e f
  let t := b + bigS1 g + ch g h a + 0x923f82a4 + w6; let f := f + t; let b := t + bigS0 c + maj c d e
  let t := a + bigS1 f + ch f g h + 0xab1c5ed5 + w7; let e := e + t; let a := t + bigS0 b + maj b c d
  let t := h + bigS1 e + ch e f g + 0xd807aa98 + w8; let d := d + t; let h := t + bigS0 a + maj a b c
  let t := g + bigS1 d + ch d e f + 0x12835b01 + w9; let c := c + t; let g := t + bigS0 h + maj h a b
  let t := f + bigS1 c + ch c d e + 0x243185be + w10; let b := b + t; let f := t + bigS0 g + maj g h a
  let t := e + bigS1 b + ch b c d + 0x550c7dc3 + w11; let a := a + t; let e := t + bigS0 f + maj f g h
  let t := d + bigS1 a + ch a b c + 0x72be5d74 + w12; let h := h + t; let d := t + bigS0 e + maj e f g
  let t := c + bigS1 h + ch h a b + 0x80deb1fe + w13; let g := g + t; let c := t + bigS0 d + maj d e f
  let t := b + bigS1 g + ch g h a + 0x9bdc06a7 + w14; let f := f + t; let b := t + bigS0 c + maj c d e
  let t := a + bigS1 f + ch f g h + 0xc19bf174 + w15; let e := e + t; let a := t + bigS0 b + maj b c d
  let w0 := w0 + smallS0 w1 + w9 + smallS1 w14
  let t := h + bigS1 e + ch e f g + 0xe49b69c1 + w0; let d := d + t; let h := t + bigS0 a + maj a b c
  let w1 := w1 + smallS0 w2 + w10 + smallS1 w15
  let t := g + bigS1 d + ch d e f + 0xefbe4786 + w1; let c := c + t; let g := t + bigS0 h + maj h a b
  let w2 := w2 + smallS0 w3 + w11 + smallS1 w0
  let t := f + bigS1 c + ch c d e + 0x0fc19dc6 + w2; let b := b + t; let f := t + bigS0 g + maj g h a
  let w3 := w3 + smallS0 w4 + w12 + smallS1 w1
  let t := e + bigS1 b + ch b c d + 0x240ca1cc + w3; let a := a + t; let e := t + bigS0 f + maj f g h
  let w4 := w4 + smallS0 w5 + w13 + smallS1 w2
  let t := d + bigS1 a + ch a b c + 0x2de92c6f + w4; let h := h + t; let d := t + bigS0 e + maj e f g
  let w5 := w5 + smallS0 w6 + w14 + smallS1 w3
  let t := c + bigS1 h + ch h a b + 0x4a7484aa + w5; let g := g + t; let c := t + bigS0 d + maj d e f
  let w6 := w6 + smallS0 w7 + w15 + smallS1 w4
  let t := b + bigS1 g + ch g h a + 0x5cb0a9dc + w6; let f := f + t; let b := t + bigS0 c + maj c d e
  let w7 := w7 + smallS0 w8 + w0 + smallS1 w5
  let t := a + bigS1 f + ch f g h + 0x76f988da + w7; let e := e + t; let a := t + bigS0 b + maj b c d
  let w8 := w8 + smallS0 w9 + w1 + smallS1 w6
  let t := h + bigS1 e + ch e f g + 0x983e5152 + w8; let d := d + t; let h := t + bigS0 a + maj a b c
  let w9 := w9 + smallS0 w10 + w2 + smallS1 w7
  let t := g + bigS1 d + ch d e f + 0xa831c66d + w9; let c := c + t; let g := t + bigS0 h + maj h a b
  let w10 := w10 + smallS0 w11 + w3 + smallS1 w8
  let t := f + bigS1 c + ch c d e + 0xb00327c8 + w10; let b := b + t; let f := t + bigS0 g + maj g h a
  let w11 := w11 + smallS0 w12 + w4 + smallS1 w9
  let t := e + bigS1 b + ch b c d + 0xbf597fc7 + w11; let a := a + t; let e := t + bigS0 f + maj f g h
  let w12 := w12 + smallS0 w13 + w5 + smallS1 w10
  let t := d + bigS1 a + ch a b c + 0xc6e00bf3 + w12; let h := h + t; let d := t + bigS0 e + maj e f g
  let w13 := w13 + smallS0 w14 + w6 + smallS1 w11
  let t := c + bigS1 h + ch h a b + 0xd5a79147 + w13; let g := g + t; let c := t + bigS0 d + maj d e f
  let w14 := w14 + smallS0 w15 + w7 + smallS1 w12
  let t := b + bigS1 g + ch g h a + 0x06ca6351 + w14; let f := f + t; let b := t + bigS0 c + maj c d e
  let w15 := w15 + smallS0 w0 + w8 + smallS1 w13
  let t := a + bigS1 f + ch f g h + 0x14292967 + w15; let e := e + t; let a := t + bigS0 b + maj b c d
  let w0 := w0 + smallS0 w1 + w9 + smallS1 w14
  let t := h + bigS1 e + ch e f g + 0x27b70a85 + w0; let d := d + t; let h := t + bigS0 a + maj a b c
  let w1 := w1 + smallS0 w2 + w10 + smallS1 w15
  let t := g + bigS1 d + ch d e f + 0x2e1b2138 + w1; let c := c + t; let g := t + bigS0 h + maj h a b
  let w2 := w2 + smallS0 w3 + w11 + smallS1 w0
  let t := f + bigS1 c + ch c d e + 0x4d2c6dfc + w2; let b := b + t; let f := t + bigS0 g + maj g h a
  let w3 := w3 + smallS0 w4 + w12 + smallS1 w1
  let t := e + bigS1 b + ch b c d + 0x53380d13 + w3; let a := a + t; let e := t + bigS0 f + maj f g h
  let w4 := w4 + smallS0 w5 + w13 + smallS1 w2
  let t := d + bigS1 a + ch a b c + 0x650a7354 + w4; let h := h + t; let d := t + bigS0 e + maj e f g
  let w5 := w5 + smallS0 w6 + w14 + smallS1 w3
  let t := c + bigS1 h + ch h a b + 0x766a0abb + w5; let g := g + t; let c := t + bigS0 d + maj d e f
  let w6 := w6 + smallS0 w7 + w15 + smallS1 w4
  let t := b + bigS1 g + ch g h a + 0x81c2c92e + w6; let f := f + t; let b := t + bigS0 c + maj c d e
  let w7 := w7 + smallS0 w8 + w0 + smallS1 w5
  let t := a + bigS1 f + ch f g h + 0x92722c85 + w7; let e := e + t; let a := t + bigS0 b + maj b c d
  let w8 := w8 + smallS0 w9 + w1 + smallS1 w6
  let t := h + bigS1 e + ch e f g + 0xa2bfe8a1 + w8; let d := d + t; let h := t + bigS0 a + maj a b c
  let w9 := w9 + smallS0 w10 + w2 + smallS1 w7
  let t := g + bigS1 d + ch d e f + 0xa81a664b + w9; let c := c + t; let g := t + bigS0 h + maj h a b
  let w10 := w10 + smallS0 w11 + w3 + smallS1 w8
  let t := f + bigS1 c + ch c d e + 0xc24b8b70 + w10; let b := b + t; let f := t + bigS0 g + maj g h a
  let w11 := w11 + smallS0 w12 + w4 + smallS1 w9
  let t := e + bigS1 b + ch b c d + 0xc76c51a3 + w11; let a := a + t; let e := t + bigS0 f + maj f g h
  let w12 := w12 + smallS0 w13 + w5 + smallS1 w10
  let t := d + bigS1 a + ch a b c + 0xd192e819 + w12; let h := h + t; let d := t + bigS0 e + maj e f g
  let w13 := w13 + smallS0 w14 + w6 + smallS1 w11
  let t := c + bigS1 h + ch h a b + 0xd6990624 + w13; let g := g + t; let c := t + bigS0 d + maj d e f
  let w14 := w14 + smallS0 w15 + w7 + smallS1 w12
  let t := b + bigS1 g + ch g h a + 0xf40e3585 + w14; let f := f + t; let b := t + bigS0 c + maj c d e
  let w15 := w15 + smallS0 w0 + w8 + smallS1 w13
  let t := a + bigS1 f + ch f g h + 0x106aa070 + w15; let e := e + t; let a := t + bigS0 b + maj b c d
  let w0 := w0 + smallS0 w1 + w9 + smallS1 w14
  let t := h + bigS1 e + ch e f g + 0x19a4c116 + w0; let d := d + t; let h := t + bigS0 a + maj a b c
  let w1 := w1 + smallS0 w2 + w10 + smallS1 w15
  let t := g + bigS1 d + ch d e f + 0x1e376c08 + w1; let c := c + t; let g := t + bigS0 h + maj h a b
  let w2 := w2 + smallS0 w3 + w11 + smallS1 w0
  let t := f + bigS1 c + ch c d e + 0x2748774c + w2; let b := b + t; let f := t + bigS0 g + maj g h a
  let w3 := w3 + smallS0 w4 + w12 + smallS1 w1
  let t := e + bigS1 b + ch b c d + 0x34b0bcb5 + w3; let a := a + t; let e := t + bigS0 f + maj f g h
  let w4 := w4 + smallS0 w5 + w13 + smallS1 w2
  let t := d + bigS1 a + ch a b c + 0x391c0cb3 + w4; let h := h + t; let d := t + bigS0 e + maj e f g
  let w5 := w5 + smallS0 w6 + w14 + smallS1 w3
  let t := c + bigS1 h + ch h a b + 0x4ed8aa4a + w5; let g := g + t; let c := t + bigS0 d + maj d e f
  let w6 := w6 + smallS0 w7 + w15 + smallS1 w4
  let t := b + bigS1 g + ch g h a + 0x5b9cca4f + w6; let f := f + t; let b := t + bigS0 c + maj c d e
  let w7 := w7 + smallS0 w8 + w0 + smallS1 w5
  let t := a + bigS1 f + ch f g h + 0x682e6ff3 + w7; let e := e + t; let a := t + bigS0 b + maj b c d
  let w8 := w8 + smallS0 w9 + w1 + smallS1 w6
  let t := h + bigS1 e + ch e f g + 0x748f82ee + w8; let d := d + t; let h := t + bigS0 a + maj a b c
  let w9 := w9 + smallS0 w10 + w2 + smallS1 w7
  let t := g + bigS1 d + ch d e f + 0x78a5636f + w9; let c := c + t; let g := t + bigS0 h + maj h a b
  let w10 := w10 + smallS0 w11 + w3 + smallS1 w8
  let t := f + bigS1 c + ch c d e + 0x84c87814 + w10; let b := b + t; let f := t + bigS0 g + maj g h a
  let w11 := w11 + smallS0 w12 + w4 + smallS1 w9
  let t := e + bigS1 b + ch b c d + 0x8cc70208 + w11; let a := a + t; let e := t + bigS0 f + maj f g h
  let w12 := w12 + smallS0 w13 + w5 + smallS1 w10
  let t := d + bigS1 a + ch a b c + 0x90befffa + w12; let h := h + t; let d := t + bigS0 e + maj e f g
  let w13 := w13 + smallS0 w14 + w6 + smallS1 w11
  let t := c + bigS1 h + ch h a b + 0xa4506ceb + w13; let g := g + t; let c := t + bigS0 d + maj d e f
  let w14 := w14 + smallS0 w15 + w7 + smallS1 w12
  let t := b + bigS1 g + ch g h a + 0xbef9a3f7 + w14; let f := f + t; let b := t + bigS0 c + maj c d e
  let w15 := w15 + smallS0 w0 + w8 + smallS1 w13
  let t := a + bigS1 f + ch f g h + 0xc67178f2 + w15; let e := e + t; let a := t + bigS0 b + maj b c d
  ⟨h0 + a, h1 + b, h2 + c, h3 + d, h4 + e, h5 + f, h6 + g, h7 + h⟩

/-- The sixteen big-endian words of one 64-byte block. -/
structure Block where
  w0 : UInt32
  w1 : UInt32
  w2 : UInt32
  w3 : UInt32
  w4 : UInt32
  w5 : UInt32
  w6 : UInt32
  w7 : UInt32
  w8 : UInt32
  w9 : UInt32
  w10 : UInt32
  w11 : UInt32
  w12 : UInt32
  w13 : UInt32
  w14 : UInt32
  w15 : UInt32
  deriving BEq, Repr, Inhabited

/-- The byte at `i`, zero past the end. -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt32 := if h : i < b.size then b[i].toUInt32 else 0

/-- The big-endian word at `off`. -/
def wordAt (b : ByteArray) (off : Nat) : UInt32 :=
  byteAt b off <<< 24 ||| byteAt b (off + 1) <<< 16 ||| byteAt b (off + 2) <<< 8 ||| byteAt b (off + 3)

/-- The block of `b` that begins at `off`; bytes past the end of `b` are zero. -/
def Block.ofBytes (b : ByteArray) (off : Nat) : Block :=
  let w (i : Nat) := wordAt b (off + 4 * i)
  ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15⟩

/-! `compress` is written into whatever calls it. The two uses of it below come both ways: under `Inline`
for a search's loop, which wants all of a try in one function, and as functions of their own for everyone
else. -/

namespace Inline

/-- The state after one more block. -/
@[inline] def compressBlock (s : State) (b : Block) : State :=
  compress s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7
    b.w0 b.w1 b.w2 b.w3 b.w4 b.w5 b.w6 b.w7 b.w8 b.w9 b.w10 b.w11 b.w12 b.w13 b.w14 b.w15

/-- SHA-256 of the 32 bytes a state is written as: the second hash of a double SHA-256. The block is the
eight words, the padding's one bit, and the length, 256 bits. -/
@[inline] def hashState (s : State) : State :=
  compress 0x6a09e667 0xbb67ae85 0x3c6ef372 0xa54ff53a 0x510e527f 0x9b05688c 0x1f83d9ab 0x5be0cd19
    s.h0 s.h1 s.h2 s.h3 s.h4 s.h5 s.h6 s.h7 0x80000000 0 0 0 0 0 0 256

end Inline

/-- The state after one more block. -/
def compressBlock (s : State) (b : Block) : State := Inline.compressBlock s b

/-- SHA-256 of the 32 bytes a state is written as: the second hash of a double SHA-256. -/
def hashState (s : State) : State := Inline.hashState s

/-- The state after every whole block of `b` before byte `stop` (a multiple of 64 at most `b.size`), from the
initial state: where a search that varies only later bytes begins. -/
def stateBefore (b : ByteArray) (stop : Nat) : State := Id.run do
  let mut s := Secp.Sha256.H0
  for i in [0:stop / 64] do s := compressBlock s (Block.ofBytes b (64 * i))
  return s

end Sha256Words
end Pqsb
end Winnow
