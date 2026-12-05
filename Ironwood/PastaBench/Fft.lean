import PastaBench.Field

/-! # The FFT over Fp for the benchmark

Halo 2's polynomials have coefficients in Vesta's scalar field, Fp, whose multiplicative group has a subgroup
of order 2³². The circuit has 2¹¹ rows and its quotient is worked out on a domain of 2¹⁴. -/

namespace PastaBench
open Fp (mul add sub)

def bitrev (i bits : Nat) : Nat := Id.run do
  let mut r := 0
  for b in [0:bits] do
    if i.testBit b then r := r ||| (1 <<< (bits - 1 - b))
  r

/-- A root of order exactly `2^logN`. -/
def omega (logN : Nat) : Fe := Id.run do
  let mut w := Fp.root
  for _ in [0:32 - logN] do
    w := mul w w
  w

/-- In place, radix 2: the values of the polynomial with coefficients `a` at the powers of `w`. -/
def fft (a : Array Fe) (w : Fe) (logN : Nat) : Array Fe := Id.run do
  let n := 1 <<< logN
  let mut out := Array.replicate n Fp.zero
  for i in [0:n] do
    out := out.set! (bitrev i logN) a[i]!
  let mut tw : Array Fe := Array.mkEmpty (n / 2)
  let mut t := Fp.one
  for _ in [0:n / 2] do
    tw := tw.push t
    t := mul t w
  for s in [0:logN] do
    let m := 1 <<< s
    let stride := n >>> (s + 1)
    let mut k := 0
    while k < n do
      for j in [0:m] do
        let u := out[k + j]!
        let v := mul out[k + j + m]! tw[j * stride]!
        out := out.set! (k + j) (add u v)
        out := out.set! (k + j + m) (sub u v)
      k := k + 2 * m
  out

def ifft (a : Array Fe) (w : Fe) (logN : Nat) : Array Fe :=
  let ninv := Fp.inv (Fp.ofNatM (1 <<< logN))
  (fft a (Fp.inv w) logN).map (mul ninv)

/-- The polynomial at one point, by Horner's rule: what the FFT is checked against. -/
def evalAt (a : Array Fe) (x : Fe) : Fe := Id.run do
  let mut r := Fp.zero
  for i in [0:a.size] do
    r := add (mul r x) a[a.size - 1 - i]!
  r

end PastaBench
