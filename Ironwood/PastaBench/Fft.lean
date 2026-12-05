import PastaBench.Field

/-! # The FFT over Fp for the benchmark

Halo 2's polynomials have coefficients in Vesta's scalar field, Fp, whose multiplicative group has a subgroup
of order 2³². The circuit has 2¹¹ rows and its quotient is worked out on a domain of 2¹⁴. -/

namespace PastaBench
open Fp (mul add sub)

@[inline] private def revBits32 (x : UInt32) : UInt32 :=
  let x := ((x &&& 0x55555555) <<< 1) ||| ((x >>> 1) &&& 0x55555555)
  let x := ((x &&& 0x33333333) <<< 2) ||| ((x >>> 2) &&& 0x33333333)
  let x := ((x &&& 0x0F0F0F0F) <<< 4) ||| ((x >>> 4) &&& 0x0F0F0F0F)
  let x := ((x &&& 0x00FF00FF) <<< 8) ||| ((x >>> 8) &&& 0x00FF00FF)
  (x <<< 16) ||| (x >>> 16)

def bitrev (i bits : Nat) : Nat :=
  if bits == 0 then 0
  else ((revBits32 i.toUInt32) >>> (32 - bits).toUInt32).toNat

@[inline] private def bitrevU (i : USize) (bits : UInt32) : USize :=
  if bits == 0 then 0
  else ((revBits32 i.toUInt32) >>> (32 - bits)).toUSize

/-- A root of order exactly `2^logN`. -/
def omega (logN : Nat) : Fe :=
  let rec loop (k : UInt32) (w : Fe) : Fe :=
    if h : k = 0 then w
    else loop (k - 1) (mul w w)
  termination_by k.toNat
  decreasing_by exact ui32_pred_lt h
  loop (32 - logN).toUInt32 Fp.root

@[inline] private def uswapAt (xs : Array Fe) (i : USize) (v : Fe) (hi : i.toNat < xs.size) : Fe × Array Fe :=
  let e := xs.uget i hi
  let xs' := xs.uset i v hi
  (e, xs')

/-- Compute `(u + v, u - v)` while extracting all limbs first so both `u` and `v` can be reused in place. -/
@[inline] private def butterfly (u v : Fe) : Fe × Fe :=
  let u0 := u.a0; let u1 := u.a1; let u2 := u.a2; let u3 := u.a3
  let v0 := v.a0; let v1 := v.a1; let v2 := v.a2; let v3 := v.a3
  (add ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩, sub ⟨u0, u1, u2, u3⟩ ⟨v0, v1, v2, v3⟩)

private theorem usize_add_lt {a b bound : USize} (h : a.toNat + b.toNat < bound.toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.le_of_lt bound.toNat_lt_size))

private theorem usize_add_le {a b bound : USize} (h : a.toNat + b.toNat ≤ bound.toNat) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [USize.toNat_add]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h bound.toNat_lt_size)

private def buildBitrev (a : @& Array Fe) (bits : UInt32) (i n : USize) (out : Array Fe) : Array Fe :=
  if h : i < n then
    let rev := bitrevU i bits
    let elem :=
      if hr : rev.toNat < a.size then
        let x := a.uget rev hr
        ⟨x.a0, x.a1, x.a2, x.a3⟩
      else Fp.zero
    buildBitrev a bits (i + 1) n (out.push elem)
  else out
termination_by n.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < n.toNat := h
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  have hi : (i + 1).toNat = i.toNat + (1 : USize).toNat := usize_add_le (a := i) (b := 1) (bound := n) (by omega)
  omega

private def buildTwiddles (w : @& Fe) (i half : USize) (t : Fe) (tw : Array Fe) : Array Fe :=
  if h : i < half then
    let tNext := mul w ⟨t.a0, t.a1, t.a2, t.a3⟩
    buildTwiddles w (i + 1) half tNext (tw.push t)
  else tw
termination_by half.toNat - i.toNat
decreasing_by
  have hlt : i.toNat < half.toNat := h
  have h1 : (1 : USize).toNat = 1 := USize.toNat_one
  have hi : (i + 1).toNat = i.toNat + (1 : USize).toNat := usize_add_le (a := i) (b := 1) (bound := half) (by omega)
  omega

private theorem uswapAt_size (xs : Array Fe) (i : USize) (v : Fe) (hi : i.toNat < xs.size) :
    (uswapAt xs i v hi).2.size = xs.size := by
  simp [uswapAt]

private def stage0Loop (k nMinus1 n : USize) (hn1 : nMinus1.toNat + 1 = n.toNat)
    (out : Array Fe) (hout : out.size = n.toNat) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hk : k < nMinus1 then
    have hkn : k.toNat + 1 < n.toNat := by
      have : k.toNat < nMinus1.toNat := hk
      omega
    let k1 := k + 1
    have h1 : (1 : USize).toNat = 1 := USize.toNat_one
    have hk0 : k.toNat < out.size := by omega
    have hk1_eq : k1.toNat = k.toNat + 1 := by
      have := usize_add_lt (a := k) (b := 1) (bound := n) (by omega)
      change (k + 1).toNat = k.toNat + 1
      omega
    have hk1 : k1.toNat < out.size := by omega
    let p1 := uswapAt out k Fp.zero hk0
    let u := p1.1; let out1 := p1.2
    have hsz1 : out1.size = n.toNat := by simpa [out1, p1, uswapAt_size] using hout
    have hk1' : k1.toNat < out1.size := by omega
    let p2 := uswapAt out1 k1 Fp.zero hk1'
    let v := p2.1; let out2 := p2.2
    have hsz2 : out2.size = n.toNat := by simpa [out2, p2, uswapAt_size] using hsz1
    let (s, d) := butterfly u v
    have hk0'' : k.toNat < out2.size := by omega
    let out3 := out2.uset k s hk0''
    have hsz3 : out3.size = n.toNat := by simp [out3, hsz2]
    have hk1'' : k1.toNat < out3.size := by omega
    let out4 := out3.uset k1 d hk1''
    have hsz4 : out4.size = n.toNat := by simp [out4, hsz3]
    stage0Loop (k + 2) nMinus1 n hn1 out4 hsz4
  else ⟨out, hout⟩
termination_by n.toNat - k.toNat
decreasing_by
  have : k.toNat < nMinus1.toNat := hk
  have h2 : (2 : USize).toNat = 2 :=
    USize.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (by omega : 2 ≤ n.toNat) n.toNat_lt_size)
  have hk2 : (k + 2).toNat = k.toNat + (2 : USize).toNat := usize_add_le (a := k) (b := 2) (bound := n) (by omega)
  omega

private def stage01Loop (qtr : @& Fe) (k nMinus3 n : USize) (hn3 : nMinus3.toNat + 3 = n.toNat)
    (out : Array Fe) (hout : out.size = n.toNat) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hk : k < nMinus3 then
    have hkn : k.toNat + 3 < n.toNat := by
      have : k.toNat < nMinus3.toNat := hk
      omega
    have h1 : (1 : USize).toNat = 1 := USize.toNat_one
    have h2 : (2 : USize).toNat = 2 :=
      USize.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (by omega : 2 ≤ n.toNat) n.toNat_lt_size)
    have h3 : (3 : USize).toNat = 3 :=
      USize.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (by omega : 3 ≤ n.toNat) n.toNat_lt_size)
    let k1 := k + 1
    let k2 := k + 2
    let k3 := k + 3
    have hk1_eq : k1.toNat = k.toNat + 1 := by
      have := usize_add_lt (a := k) (b := 1) (bound := n) (by omega)
      change (k + 1).toNat = k.toNat + 1; omega
    have hk2_eq : k2.toNat = k.toNat + 2 := by
      have := usize_add_lt (a := k) (b := 2) (bound := n) (by omega)
      change (k + 2).toNat = k.toNat + 2; omega
    have hk3_eq : k3.toNat = k.toNat + 3 := by
      have := usize_add_lt (a := k) (b := 3) (bound := n) (by omega)
      change (k + 3).toNat = k.toNat + 3; omega
    have hk0 : k.toNat < out.size := by omega
    let p0 := uswapAt out k Fp.zero hk0
    let x0 := p0.1; let out1 := p0.2
    have hsz1 : out1.size = n.toNat := by simpa [out1, p0, uswapAt_size] using hout
    have hk1 : k1.toNat < out1.size := by omega
    let p1 := uswapAt out1 k1 Fp.zero hk1
    let x1 := p1.1; let out2 := p1.2
    have hsz2 : out2.size = n.toNat := by simpa [out2, p1, uswapAt_size] using hsz1
    have hk2 : k2.toNat < out2.size := by omega
    let p2 := uswapAt out2 k2 Fp.zero hk2
    let x2 := p2.1; let out3 := p2.2
    have hsz3 : out3.size = n.toNat := by simpa [out3, p2, uswapAt_size] using hsz2
    have hk3 : k3.toNat < out3.size := by omega
    let p3 := uswapAt out3 k3 Fp.zero hk3
    let x3 := p3.1; let out4 := p3.2
    have hsz4 : out4.size = n.toNat := by simpa [out4, p3, uswapAt_size] using hsz3
    let (a0, a1) := butterfly x0 x1
    let (a2, a3) := butterfly x2 x3
    let b3 := mul qtr a3
    let (y0, y2) := butterfly a0 a2
    let (y1, y3) := butterfly a1 b3
    have hk0' : k.toNat < out4.size := by omega
    let out5 := out4.uset k y0 hk0'
    have hsz5 : out5.size = n.toNat := by simp [out5, hsz4]
    have hk1' : k1.toNat < out5.size := by omega
    let out6 := out5.uset k1 y1 hk1'
    have hsz6 : out6.size = n.toNat := by simp [out6, hsz5]
    have hk2' : k2.toNat < out6.size := by omega
    let out7 := out6.uset k2 y2 hk2'
    have hsz7 : out7.size = n.toNat := by simp [out7, hsz6]
    have hk3' : k3.toNat < out7.size := by omega
    let out8 := out7.uset k3 y3 hk3'
    have hsz8 : out8.size = n.toNat := by simp [out8, hsz7]
    stage01Loop qtr (k + 4) nMinus3 n hn3 out8 hsz8
  else ⟨out, hout⟩
termination_by n.toNat - k.toNat
decreasing_by
  have : k.toNat < nMinus3.toNat := hk
  have h4 : (4 : USize).toNat = 4 :=
    USize.toNat_ofNat_of_lt (Nat.lt_of_le_of_lt (by omega : 4 ≤ n.toNat) n.toNat_lt_size)
  have hk4 : (k + 4).toNat = k.toNat + (4 : USize).toNat := usize_add_le (a := k) (b := 4) (bound := n) (by omega)
  omega

private def innerLoop2 (tw : @& Array Fe) (n half k m m2 m3 stride stride2 quarter j twIdx twIdx2 : USize)
    (out : Array Fe) (hout : out.size = n.toNat) (htwSz : tw.size = half.toNat)
    (hm2 : m2.toNat = 2 * m.toNat) (hm3 : m3.toNat = 3 * m.toNat)
    (hstride : 0 < stride.toNat) (hstride2 : 0 < stride2.toNat)
    (hk : k.toNat + 4 * m.toNat ≤ n.toNat)
    (htw : j.toNat ≤ m.toNat → (m.toNat - j.toNat) * stride.toNat + twIdx.toNat ≤ tw.size)
    (htw2 : j.toNat ≤ m.toNat → (m.toNat - j.toNat) * stride2.toNat + twIdx2.toNat + quarter.toNat ≤ tw.size) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hj : j < m then
    have hjm : j.toNat < m.toNat := hj
    let i0 := k + j
    have hi0_eq : i0.toNat = k.toNat + j.toNat := usize_add_lt (a := k) (b := j) (bound := n) (by omega)
    let i1 := i0 + m
    have hi1_eq : i1.toNat = i0.toNat + m.toNat := usize_add_lt (a := i0) (b := m) (bound := n) (by omega)
    let i2 := i0 + m2
    have hi2_eq : i2.toNat = i0.toNat + m2.toNat := usize_add_lt (a := i0) (b := m2) (bound := n) (by omega)
    let i3 := i0 + m3
    have hi3_eq : i3.toNat = i0.toNat + m3.toNat := usize_add_lt (a := i0) (b := m3) (bound := n) (by omega)
    have hrem1 := htw (by omega)
    have hrem2 := htw2 (by omega)
    have hpos : m.toNat - j.toNat ≥ 1 := by omega
    have hm1 : 1 * stride.toNat ≤ (m.toNat - j.toNat) * stride.toNat := Nat.mul_le_mul_right _ hpos
    have hm2' : 1 * stride2.toNat ≤ (m.toNat - j.toNat) * stride2.toNat := Nat.mul_le_mul_right _ hpos
    have htw1_lt : twIdx.toNat < tw.size := by omega
    have htw2_lt : twIdx2.toNat < tw.size := by omega
    let twIdx3 := twIdx2 + quarter
    have htw3_eq : twIdx3.toNat = twIdx2.toNat + quarter.toNat := by
      have : twIdx2.toNat + quarter.toNat < half.toNat := by omega
      exact usize_add_lt (a := twIdx2) (b := quarter) (bound := half) this
    have htw3_lt : twIdx3.toNat < tw.size := by omega
    have hi0_lt : i0.toNat < out.size := by omega
    let p0 := uswapAt out i0 Fp.zero hi0_lt
    let x0 := p0.1; let out1 := p0.2
    have hsz1 : out1.size = n.toNat := by simpa [out1, p0, uswapAt_size] using hout
    have hi1_lt : i1.toNat < out1.size := by omega
    let p1 := uswapAt out1 i1 Fp.zero hi1_lt
    let x1 := p1.1; let out2 := p1.2
    have hsz2 : out2.size = n.toNat := by simpa [out2, p1, uswapAt_size] using hsz1
    have hi2_lt : i2.toNat < out2.size := by omega
    let p2 := uswapAt out2 i2 Fp.zero hi2_lt
    let x2 := p2.1; let out3 := p2.2
    have hsz3 : out3.size = n.toNat := by simpa [out3, p2, uswapAt_size] using hsz2
    have hi3_lt : i3.toNat < out3.size := by omega
    let p3 := uswapAt out3 i3 Fp.zero hi3_lt
    let x3 := p3.1; let out4 := p3.2
    have hsz4 : out4.size = n.toNat := by simpa [out4, p3, uswapAt_size] using hsz3
    let w1 := tw.uget twIdx htw1_lt
    let t1 := mul w1 x1
    let t3 := mul w1 x3
    let (a0, a1) := butterfly x0 t1
    let (a2, a3) := butterfly x2 t3
    let u2 := mul (tw.uget twIdx2 htw2_lt) a2
    let u3 := mul (tw.uget twIdx3 htw3_lt) a3
    let (y0, y2) := butterfly a0 u2
    let (y1, y3) := butterfly a1 u3
    have hi0_lt' : i0.toNat < out4.size := by omega
    let out5 := out4.uset i0 y0 hi0_lt'
    have hsz5 : out5.size = n.toNat := by simp [out5, hsz4]
    have hi1_lt' : i1.toNat < out5.size := by omega
    let out6 := out5.uset i1 y1 hi1_lt'
    have hsz6 : out6.size = n.toNat := by simp [out6, hsz5]
    have hi2_lt' : i2.toNat < out6.size := by omega
    let out7 := out6.uset i2 y2 hi2_lt'
    have hsz7 : out7.size = n.toNat := by simp [out7, hsz6]
    have hi3_lt' : i3.toNat < out7.size := by omega
    let out8 := out7.uset i3 y3 hi3_lt'
    have hsz8 : out8.size = n.toNat := by simp [out8, hsz7]
    have h1u : (1 : USize).toNat = 1 := USize.toNat_one
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      have := usize_add_le (a := j) (b := 1) (bound := m) (by omega)
      omega
    have htw_next : (j + 1).toNat ≤ m.toNat → (m.toNat - (j + 1).toNat) * stride.toNat + (twIdx + stride).toNat ≤ tw.size := by
      intro _
      have hsub : m.toNat - j.toNat = (m.toNat - (j + 1).toNat) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul] at hrem1
      have hts : (twIdx + stride).toNat ≤ twIdx.toNat + stride.toNat := by
        rw [USize.toNat_add]; exact Nat.mod_le _ _
      omega
    have htw2_next : (j + 1).toNat ≤ m.toNat → (m.toNat - (j + 1).toNat) * stride2.toNat + (twIdx2 + stride2).toNat + quarter.toNat ≤ tw.size := by
      intro _
      have hsub : m.toNat - j.toNat = (m.toNat - (j + 1).toNat) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul] at hrem2
      have hts : (twIdx2 + stride2).toNat ≤ twIdx2.toNat + stride2.toNat := by
        rw [USize.toNat_add]; exact Nat.mod_le _ _
      omega
    innerLoop2 tw n half k m m2 m3 stride stride2 quarter (j + 1) (twIdx + stride) (twIdx2 + stride2)
      out8 hsz8 htwSz hm2 hm3 hstride hstride2 hk htw_next htw2_next
  else ⟨out, hout⟩
termination_by m.toNat - j.toNat
decreasing_by
  have _ : j.toNat < m.toNat := hj
  have h1u : (1 : USize).toNat = 1 := USize.toNat_one
  have _ : (j + 1).toNat = j.toNat + (1 : USize).toNat := usize_add_le (a := j) (b := 1) (bound := m) (by omega)
  omega

private def innerLoop (tw : @& Array Fe) (n k m stride j twIdx : USize)
    (out : Array Fe) (hout : out.size = n.toNat)
    (hstride : 0 < stride.toNat)
    (hk : k.toNat + 2 * m.toNat ≤ n.toNat)
    (htw : j.toNat ≤ m.toNat → (m.toNat - j.toNat) * stride.toNat + twIdx.toNat ≤ tw.size) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hj : j < m then
    have _ : j.toNat < m.toNat := hj
    let idx1 := k + j
    have hidx1_eq : idx1.toNat = k.toNat + j.toNat := usize_add_lt (a := k) (b := j) (bound := n) (by omega)
    let idx2 := idx1 + m
    have hidx2_eq : idx2.toNat = idx1.toNat + m.toNat := usize_add_lt (a := idx1) (b := m) (bound := n) (by omega)
    have h1 : idx1.toNat < out.size := by omega
    have h2 : idx2.toNat < out.size := by omega
    have htwj : twIdx.toNat < tw.size := by
      have hrem := htw (by omega)
      have hpos : m.toNat - j.toNat ≥ 1 := by omega
      have hmul : 1 * stride.toNat ≤ (m.toNat - j.toNat) * stride.toNat := Nat.mul_le_mul_right _ hpos
      omega
    let p1 := uswapAt out idx1 Fp.zero h1
    let u := p1.1; let out1 := p1.2
    have hsz1 : out1.size = n.toNat := by simpa [out1, p1, uswapAt_size] using hout
    have h2' : idx2.toNat < out1.size := by omega
    let p2 := uswapAt out1 idx2 Fp.zero h2'
    let vIn := p2.1; let out2 := p2.2
    have hsz2 : out2.size = n.toNat := by simpa [out2, p2, uswapAt_size] using hsz1
    let twj := tw.uget twIdx htwj
    let v := mul twj vIn
    let (s, d) := butterfly u v
    have h1'' : idx1.toNat < out2.size := by omega
    let out3 := out2.uset idx1 s h1''
    have hsz3 : out3.size = n.toNat := by simp [out3, hsz2]
    have h2'' : idx2.toNat < out3.size := by omega
    let out4 := out3.uset idx2 d h2''
    have hsz4 : out4.size = n.toNat := by simp [out4, hsz3]
    have h1u : (1 : USize).toNat = 1 := USize.toNat_one
    have hj1 : (j + 1).toNat = j.toNat + 1 := by
      have := usize_add_le (a := j) (b := 1) (bound := m) (by omega)
      omega
    have htw_next : (j + 1).toNat ≤ m.toNat → (m.toNat - (j + 1).toNat) * stride.toNat + (twIdx + stride).toNat ≤ tw.size := by
      intro _
      have hrem := htw (by omega)
      have hsub : m.toNat - j.toNat = (m.toNat - (j + 1).toNat) + 1 := by omega
      rw [hsub, Nat.add_mul, Nat.one_mul] at hrem
      have hts : (twIdx + stride).toNat ≤ twIdx.toNat + stride.toNat := by
        rw [USize.toNat_add]; exact Nat.mod_le _ _
      omega
    innerLoop tw n k m stride (j + 1) (twIdx + stride) out4 hsz4 hstride hk htw_next
  else ⟨out, hout⟩
termination_by m.toNat - j.toNat
decreasing_by
  have _ : j.toNat < m.toNat := hj
  have h1u : (1 : USize).toNat = 1 := USize.toNat_one
  have _ : (j + 1).toNat = j.toNat + (1 : USize).toNat := usize_add_le (a := j) (b := 1) (bound := m) (by omega)
  omega

private def outerLoop (tw : @& Array Fe) (k n m stride : USize)
    (out : Array Fe) (hout : out.size = n.toNat)
    (hm : 0 < m.toNat ∧ 0 < stride.toNat ∧ m.toNat * stride.toNat ≤ tw.size) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hk : k.toNat + 2 * m.toNat ≤ n.toNat then
    let res := innerLoop tw n k m stride 0 0 out hout hm.2.1 hk (by
      intro _
      simp [hm.2.2])
    let step := m + m
    have hstep : step.toNat = 2 * m.toNat := by
      have hm2 : (m + m).toNat = m.toNat + m.toNat := usize_add_le (a := m) (b := m) (bound := n) (by omega)
      change (m + m).toNat = 2 * m.toNat
      omega
    outerLoop tw (k + step) n m stride res.1 res.2 hm
  else ⟨out, hout⟩
termination_by n.toNat - k.toNat
decreasing_by
  have hstep : (m + m).toNat = 2 * m.toNat := by
    have := usize_add_le (a := m) (b := m) (bound := n) (by omega)
    omega
  have hk' : (k + (m + m)).toNat = k.toNat + (m + m).toNat :=
    usize_add_le (a := k) (b := m + m) (bound := n) (by omega)
  omega

private def outerLoop2 (tw : @& Array Fe) (k n half m m2 m3 stride stride2 quarter : USize)
    (out : Array Fe) (hout : out.size = n.toNat) (htwSz : tw.size = half.toNat)
    (hm2 : m2.toNat = 2 * m.toNat) (hm3 : m3.toNat = 3 * m.toNat)
    (hm : 0 < m.toNat ∧ 0 < stride.toNat ∧ 0 < stride2.toNat ∧
      m.toNat * stride.toNat ≤ tw.size ∧ m.toNat * stride2.toNat + quarter.toNat ≤ tw.size) :
    { out' : Array Fe // out'.size = n.toNat } :=
  if hk : k.toNat + 4 * m.toNat ≤ n.toNat then
    let res := innerLoop2 tw n half k m m2 m3 stride stride2 quarter 0 0 0
      out hout htwSz hm2 hm3 hm.2.1 hm.2.2.1 hk
      (by intro _; simp [hm.2.2.2.1])
      (by intro _; simp [hm.2.2.2.2])
    let step := m2 + m2
    have hstep : step.toNat = 4 * m.toNat := by
      have hm4 : (m2 + m2).toNat = m2.toNat + m2.toNat := usize_add_le (a := m2) (b := m2) (bound := n) (by omega)
      change (m2 + m2).toNat = 4 * m.toNat
      omega
    outerLoop2 tw (k + step) n half m m2 m3 stride stride2 quarter res.1 res.2 htwSz hm2 hm3 hm
  else ⟨out, hout⟩
termination_by n.toNat - k.toNat
decreasing_by
  have hstep : (m2 + m2).toNat = 4 * m.toNat := by
    have := usize_add_le (a := m2) (b := m2) (bound := n) (by omega)
    omega
  have hk' : (k + (m2 + m2)).toNat = k.toNat + (m2 + m2).toNat :=
    usize_add_le (a := k) (b := m2 + m2) (bound := n) (by omega)
  omega

private def stageLoop (tw : @& Array Fe) (s logN : UInt32) (n half quarter : USize)
    (out : Array Fe) (hout : out.size = n.toNat) (htwSz : tw.size = half.toNat)
    (hn : n.toNat = 1 <<< logN.toNat ∧ n.toNat ≤ 1 <<< 24)
    (htw : tw.size = n.toNat / 2) : Array Fe :=
  if hs : s < logN then
    if hs2 : s + 1 < logN then
      let m : USize := (1 : USize) <<< s.toUSize
      let m2 : USize := m + m
      let m3 : USize := m2 + m
      let stride : USize := n >>> (s + 1).toUSize
      let stride2 : USize := n >>> (s + 2).toUSize
      if hm : 0 < m.toNat ∧ 0 < stride.toNat ∧ 0 < stride2.toNat ∧
          m2.toNat = 2 * m.toNat ∧ m3.toNat = 3 * m.toNat ∧
          m.toNat * stride.toNat ≤ tw.size ∧ m.toNat * stride2.toNat + quarter.toNat ≤ tw.size then
        let res := outerLoop2 tw 0 n half m m2 m3 stride stride2 quarter out hout htwSz hm.2.2.2.1 hm.2.2.2.2.1
          ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2⟩
        stageLoop tw (s + 2) logN n half quarter res.1 res.2 htwSz hn htw
      else out
    else
      let m : USize := (1 : USize) <<< s.toUSize
      let stride : USize := n >>> (s + 1).toUSize
      if hm : 0 < m.toNat ∧ 0 < stride.toNat ∧ m.toNat * stride.toNat ≤ tw.size then
        let res := outerLoop tw 0 n m stride out hout hm
        res.1
      else out
  else out
termination_by logN.toNat - s.toNat
decreasing_by
  have h1 : (1 : UInt32).toNat = 1 := rfl
  have h2 : (2 : UInt32).toNat = 2 := rfl
  have hs_lt : s.toNat < logN.toNat := hs
  have hlog : logN.toNat < 2^32 := UInt32.toNat_lt_size logN
  have hs1 : (s + 1).toNat = s.toNat + 1 := by
    rw [UInt32.toNat_add, h1, Nat.mod_eq_of_lt (by omega)]
  have hlt : s.toNat + 1 < logN.toNat := by
    have : (s + 1).toNat < logN.toNat := hs2
    omega
  have hs2' : (s + 2).toNat = s.toNat + 2 := by
    rw [UInt32.toNat_add, h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-- In place, radix 2/4: the values of the polynomial with coefficients `a` at the powers of `w`. -/
def fft (a : Array Fe) (w : Fe) (logN : Nat) : Array Fe :=
  if hlog : logN = 0 then a
  else if hmax : logN ≤ 24 then
    let bits := logN.toUInt32
    let n : USize := (1 : USize) <<< logN.toUSize
    let half : USize := n >>> 1
    let quarter : USize := n >>> 2
    let out := buildBitrev a bits 0 n (Array.mkEmpty n.toNat)
    let tw := buildTwiddles w 0 half Fp.one (Array.mkEmpty half.toNat)
    if hsz : out.size = n.toNat ∧ tw.size = half.toNat ∧ n.toNat = 1 <<< logN ∧ n.toNat ≤ 1 <<< 24 ∧ half.toNat = n.toNat / 2 then
      have hn : n.toNat = 1 <<< bits.toNat ∧ n.toNat ≤ 1 <<< 24 := by
        have hlt : logN < 2^32 := by omega
        have hbits : bits.toNat = logN := UInt32.toNat_ofNat_of_lt hlt
        exact ⟨by rw [hbits]; exact hsz.2.2.1, hsz.2.2.2.1⟩
      have htw' : tw.size = n.toNat / 2 := by rw [hsz.2.1, hsz.2.2.2.2]
      if hq : quarter.toNat < tw.size ∧ (n - 3).toNat + 3 = n.toNat ∧ 2 ≤ bits then
        let qtr := tw.uget quarter hq.1
        let res01 := stage01Loop qtr 0 (n - 3) n hq.2.1 out hsz.1
        stageLoop tw 2 bits n half quarter res01.1 res01.2 hsz.2.1 hn htw'
      else if hn1 : (n - 1).toNat + 1 = n.toNat then
        let res0 := stage0Loop 0 (n - 1) n hn1 out hsz.1
        stageLoop tw 1 bits n half quarter res0.1 res0.2 hsz.2.1 hn htw'
      else out
    else out
  else a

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
