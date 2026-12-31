import Winnow.Crypto.Sha2

/-! # RIPEMD-160 and Hash160 (`RIPEMD160(SHA256(x))`) -/

namespace Winnow.Ripemd160

/-- Unboxed 5-word RIPEMD-160 state (`5 <= maxUnboxFields`, 0 heap allocation across call/loop boundaries). -/
structure State where
  h0 : UInt32
  h1 : UInt32
  h2 : UInt32
  h3 : UInt32
  h4 : UInt32
  deriving BEq, Inhabited

def H0 : State := ⟨0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0⟩

def rl : ByteArray := ⟨#[
  0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15, 7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8,
  3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12, 1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2,
  4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13]⟩

def rr : ByteArray := ⟨#[
  5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12, 6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2,
  15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13, 8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14,
  12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11]⟩

def sl : ByteArray := ⟨#[
  11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8, 7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12,
  11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5, 11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12,
  9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6]⟩

def sr : ByteArray := ⟨#[
  8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6, 9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11,
  9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5, 15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8,
  8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11]⟩

@[inline] private def klAt (grp : USize) : UInt32 :=
  if grp == 0 then 0x00000000
  else if grp == 1 then 0x5a827999
  else if grp == 2 then 0x6ed9eba1
  else if grp == 3 then 0x8f1bbcdc
  else 0xa953fd4e

@[inline] private def krAt (grp : USize) : UInt32 :=
  if grp == 0 then 0x50a28be6
  else if grp == 1 then 0x5c4dd124
  else if grp == 2 then 0x6d703ef3
  else if grp == 3 then 0x7a6d76e9
  else 0x00000000

@[inline] def rotl (x n : UInt32) : UInt32 := (x <<< n) ||| (x >>> (32 - n))

@[inline] def f (j : USize) (x y z : UInt32) : UInt32 :=
  if j < 16 then x ^^^ y ^^^ z
  else if j < 32 then (x &&& y) ||| ((~~~ x) &&& z)
  else if j < 48 then (x ||| (~~~ y)) ^^^ z
  else if j < 64 then (x &&& z) ||| (y &&& (~~~ z))
  else x ^^^ (y ||| (~~~ z))

@[inline] private def pushU32LE (out : ByteArray) (x : UInt32) : ByteArray :=
  out.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8

def State.toBytes (s : State) : ByteArray :=
  pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE (ByteArray.emptyWithCapacity 20) s.h0) s.h1) s.h2) s.h3) s.h4

/-- Compresses one 64-byte RIPEMD-160 block at `off` in registers (0 heap allocations). -/
def compress (h : State) (p : @& ByteArray) (off : USize) : State := Id.run do
  let s := ByteSpan.whole p
  let rlB := rl; let rrB := rr; let slB := sl; let srB := sr
  let rlS := ByteSpan.whole rlB
  let rrS := ByteSpan.whole rrB
  let slS := ByteSpan.whole slB
  let srS := ByteSpan.whole srB
  let mut al := h.h0; let mut bl := h.h1; let mut cl := h.h2; let mut dl := h.h3; let mut el := h.h4
  let mut ar := h.h0; let mut br := h.h1; let mut cr := h.h2; let mut dr := h.h3; let mut er := h.h4
  let mut j : USize := 0
  while j < 80 do
    let grp := j >>> 4
    let xl := s.getU32LE p (off + ((rlS.getU8 rlB j).toUSize <<< 2))
    let xr := s.getU32LE p (off + ((rrS.getU8 rrB j).toUSize <<< 2))
    let shl := (slS.getU8 slB j).toUInt32
    let shr := (srS.getU8 srB j).toUInt32
    let t := rotl (al + f j bl cl dl + xl + klAt grp) shl + el
    al := el; el := dl; dl := rotl cl 10; cl := bl; bl := t
    let t' := rotl (ar + f (79 - j) br cr dr + xr + krAt grp) shr + er
    ar := er; er := dr; dr := rotl cr 10; cr := br; br := t'
    j := j + 1
  return ⟨h.h1 + cl + dr, h.h2 + dl + er, h.h3 + el + ar, h.h4 + al + br, h.h0 + bl + cr⟩

def hash (msg : @& ByteArray) : ByteArray := Id.run do
  let len := msg.size
  let padZeros := (119 - (len % 64)) % 64
  let total := len + 1 + padZeros + 8
  let mut p := ByteArray.emptyWithCapacity total
  p := ByteArray.copySlice msg 0 p 0 len false
  p := p.push 0x80
  let mut z : USize := 0
  let zEnd := padZeros.toUSize
  while z < zEnd do
    p := p.push 0
    z := z + 1
  let bits : UInt64 := (len * 8).toUInt64
  p := p.push bits.toUInt8 |>.push (bits >>> 8).toUInt8 |>.push (bits >>> 16).toUInt8 |>.push (bits >>> 24).toUInt8
        |>.push (bits >>> 32).toUInt8 |>.push (bits >>> 40).toUInt8 |>.push (bits >>> 48).toUInt8 |>.push (bits >>> 56).toUInt8
  let mut h := H0
  let blocks := p.usize >>> 6
  let mut i : USize := 0
  while i < blocks do
    h := compress h p (i <<< 6)
    i := i + 1
  return h.toBytes

end Winnow.Ripemd160

namespace Winnow
def ripemd160 (b : ByteArray) : ByteArray := Ripemd160.hash b
def hash160 (b : ByteArray) : ByteArray := ripemd160 (sha256 b)
end Winnow
