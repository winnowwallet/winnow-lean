import Winnow.Bytes

/-! # SipHash-2-4 (BIP158 uses it to hash filter elements) -/

namespace Winnow

@[inline] private def rotl64 (x : UInt64) (b : UInt64) : UInt64 := (x <<< b) ||| (x >>> (64 - b))

@[inline] private def sipRound (v0 v1 v2 v3 : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 :=
  let v0 := v0 + v1; let v1 := rotl64 v1 13 ^^^ v0; let v0 := rotl64 v0 32
  let v2 := v2 + v3; let v3 := rotl64 v3 16 ^^^ v2
  let v0 := v0 + v3; let v3 := rotl64 v3 21 ^^^ v0
  let v2 := v2 + v1; let v1 := rotl64 v1 17 ^^^ v2; let v2 := rotl64 v2 32
  (v0, v1, v2, v3)

def sipHash (k0 k1 : UInt64) (data : @& ByteArray) : UInt64 := Id.run do
  let s := ByteSpan.whole data
  let n : USize := s.len
  let fullEnd : USize := n - (n &&& 7)
  let mut v0 : UInt64 := 0x736f6d6570736575 ^^^ k0
  let mut v1 : UInt64 := 0x646f72616e646f6d ^^^ k1
  let mut v2 : UInt64 := 0x6c7967656e657261 ^^^ k0
  let mut v3 : UInt64 := 0x7465646279746573 ^^^ k1
  let mut off : USize := 0
  while off < fullEnd do
    let m := s.getU64LE data off
    v3 := v3 ^^^ m
    let (a0, a1, a2, a3) := sipRound v0 v1 v2 v3
    let (b0, b1, b2, b3) := sipRound a0 a1 a2 a3
    v0 := b0 ^^^ m; v1 := b1; v2 := b2; v3 := b3
    off := off + 8
  let mut tail : UInt64 := (n.toUInt64 &&& 0xff) <<< 56
  let mut i : USize := fullEnd
  while i < n do
    tail := tail ||| ((s.getU8 data i).toUInt64 <<< ((i - fullEnd).toUInt64 <<< 3))
    i := i + 1
  v3 := v3 ^^^ tail
  let (a0, a1, a2, a3) := sipRound v0 v1 v2 v3
  let (b0, b1, b2, b3) := sipRound a0 a1 a2 a3
  v0 := b0 ^^^ tail; v1 := b1; v2 := b2 ^^^ 0xff; v3 := b3
  let (c0, c1, c2, c3) := sipRound v0 v1 v2 v3
  let (d0, d1, d2, d3) := sipRound c0 c1 c2 c3
  let (e0, e1, e2, e3) := sipRound d0 d1 d2 d3
  let (f0, f1, f2, f3) := sipRound e0 e1 e2 e3
  return f0 ^^^ f1 ^^^ f2 ^^^ f3

end Winnow
