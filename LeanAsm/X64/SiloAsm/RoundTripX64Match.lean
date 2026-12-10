import SiloAsm.RoundTripX64Gen
import Std.Tactic.BVDecide

namespace SiloAsm.RoundTripX64

set_option linter.unusedSimpArgs false
set_option maxRecDepth 16384
set_option maxHeartbeats 6400000

private theorem fe_ext {x y : SecpCt.Fe}
    (h0 : x.a0 = y.a0) (h1 : x.a1 = y.a1) (h2 : x.a2 = y.a2) (h3 : x.a3 = y.a3) : x = y := by
  cases x; cases y; simp_all

private theorem ite_fe (c : Bool) (x y : SecpCt.Fe) :
    @ite SecpCt.Fe (c = true) (instDecidableEqBool c true) x y =
      SecpCt.Fe.mk (if c = true then x.a0 else y.a0) (if c = true then x.a1 else y.a1)
                   (if c = true then x.a2 else y.a2) (if c = true then x.a3 else y.a3) := by
  cases c <;> simp

private theorem ite_bool (c x y : Bool) :
    @ite Bool (c = true) (instDecidableEqBool c true) x y = ((c && x) || (!c && y)) := by
  cases c <;> simp

theorem feAddMaskO3P1_eq (a b : SecpCt.Fe) :
    feAddMaskO3P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO3P1_eq (a b : SecpCt.Fe) :
    feSubMaskO3P1 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO3P1_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO3P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO3P1_eq (a b : SecpCt.Fe) :
    feSameMaskO3P1 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

private theorem u64_mul_comm (x y : UInt64) : x * y = y * x := UInt64.eq_of_toBitVec_eq (BitVec.mul_comm _ _)

private theorem mul32_bound (x y : UInt64) (hx : x ≤ 0xffffffff) (hy : y ≤ 0xffffffff) : x * y ≤ 0xfffffffe00000001 := by

  rw [UInt64.le_iff_toNat_le] at *

  change x.toNat ≤ 4294967295 at hx; change y.toNat ≤ 4294967295 at hy; change (x * y).toNat ≤ 18446744065119617025

  have hle : x.toNat * y.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul hx hy

  rw [UInt64.toNat_mul]; omega

private theorem mask32_le (x : UInt64) : (x &&& 0xffffffff) ≤ 0xffffffff := by bv_decide

private theorem shr32_le (x : UInt64) : (x >>> 32) ≤ 0xffffffff := by bv_decide

private theorem hi32_extract (u w : UInt64) : (((u &&& (0xffffffff : UInt64)) ||| (w <<< (0x20 : UInt64))) &&& (0xffffffff00000000 : UInt64)) = (w <<< (0x20 : UInt64)) := by bv_decide

private def feMulStep00 (x y : UInt64) :=
  let v0 : UInt64 := x
  let v4 : UInt64 := y
  let v8 : UInt64 := (v4 &&& (0xffffffff : UInt64))
  let v9 : UInt64 := (v0 >>> (0x20 : UInt64))
  let v10 : UInt64 := (v4 >>> (0x20 : UInt64))
  let v11 : UInt64 := (v0 &&& (0xffffffff : UInt64))
  let v12 : UInt64 := (v10 * v11)
  let v13 : UInt64 := (v12 &&& (0xffffffff : UInt64))
  let v14 : UInt64 := (v8 * v11)
  let v15 : UInt64 := (v14 >>> (0x20 : UInt64))
  let v16 : UInt64 := (v15 + v13)
  let v17 : UInt64 := (v8 * v9)
  let v18 : UInt64 := (v17 &&& (0xffffffff : UInt64))
  let v19 : UInt64 := (v16 + v18)
  let v20 : UInt64 := (v12 >>> (0x20 : UInt64))
  let v21 : UInt64 := (v10 * v9)
  let v22 : UInt64 := (v21 + v20)
  let v23 : UInt64 := (v17 >>> (0x20 : UInt64))
  let v24 : UInt64 := (v22 + v23)
  let v25 : UInt64 := (v19 >>> (0x20 : UInt64))
  let v26 : UInt64 := (v24 + v25)
  let v344 : UInt64 := (v14 &&& (0xffffffff : UInt64))
  let v346 : UInt64 := (v19 <<< (0x20 : UInt64))
  let v348 : UInt64 := (v344 ||| v346)
  (v26, v348)

private theorem feMulStep00_eq (x y : UInt64) : feMulStep00 x y = SecpCt.mulAdd x y 0 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep00, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep01 (x y c : UInt64) :=
  let v0 : UInt64 := x
  let v5 : UInt64 := y
  let v26 : UInt64 := c
  let v9 : UInt64 := (v0 >>> (0x20 : UInt64))
  let v11 : UInt64 := (v0 &&& (0xffffffff : UInt64))
  let v27 : UInt64 := (v5 &&& (0xffffffff : UInt64))
  let v28 : UInt64 := (v5 >>> (0x20 : UInt64))
  let v29 : UInt64 := (v28 * v11)
  let v30 : UInt64 := (v27 * v11)
  let v31 : UInt64 := (v30 >>> (0x20 : UInt64))
  let v32 : UInt64 := (v29 &&& (0xffffffff : UInt64))
  let v33 : UInt64 := (v31 + v32)
  let v34 : UInt64 := (v27 * v9)
  let v35 : UInt64 := (v34 &&& (0xffffffff : UInt64))
  let v36 : UInt64 := (v33 + v35)
  let v47 : UInt64 := (v30 &&& (0xffffffff : UInt64))
  let v49 : UInt64 := (v36 <<< (0x20 : UInt64))
  let v50 : UInt64 := (v47 ||| v49)
  let v51 : UInt64 := (v50 + v26)
  let v69 : UInt64 := (v26 ||| v49)
  let v70 : UInt64 := (~~~v51)
  let v71 : UInt64 := (v70 &&& v69)
  let v72 : UInt64 := (v49 &&& v26)
  let v73 : UInt64 := (v72 ||| v71)
  let v74 : UInt64 := (v29 >>> (0x20 : UInt64))
  let v75 : UInt64 := (v28 * v9)
  let v76 : UInt64 := (v75 + v74)
  let v77 : UInt64 := (v34 >>> (0x20 : UInt64))
  let v78 : UInt64 := (v76 + v77)
  let v79 : UInt64 := (v36 >>> (0x20 : UInt64))
  let v80 : UInt64 := (v78 + v79)
  let v81 : UInt64 := (v73 >>> (0x3f : UInt64))
  let v82 : UInt64 := (v80 + v81)
  (v82, v51)

private theorem feMulStep01_eq (x y c : UInt64) : feMulStep01 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep01, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep02 (x y c : UInt64) :=
  let v0 : UInt64 := x
  let v6 : UInt64 := y
  let v82 : UInt64 := c
  let v9 : UInt64 := (v0 >>> (0x20 : UInt64))
  let v11 : UInt64 := (v0 &&& (0xffffffff : UInt64))
  let v83 : UInt64 := (v6 &&& (0xffffffff : UInt64))
  let v84 : UInt64 := (v6 >>> (0x20 : UInt64))
  let v85 : UInt64 := (v84 * v11)
  let v86 : UInt64 := (v83 * v11)
  let v87 : UInt64 := (v86 >>> (0x20 : UInt64))
  let v88 : UInt64 := (v85 &&& (0xffffffff : UInt64))
  let v89 : UInt64 := (v87 + v88)
  let v90 : UInt64 := (v83 * v9)
  let v91 : UInt64 := (v90 &&& (0xffffffff : UInt64))
  let v92 : UInt64 := (v89 + v91)
  let v111 : UInt64 := (v86 &&& (0xffffffff : UInt64))
  let v114 : UInt64 := (v92 <<< (0x20 : UInt64))
  let v115 : UInt64 := (v111 ||| v114)
  let v116 : UInt64 := (v115 + v82)
  let v159 : UInt64 := (v82 ||| v114)
  let v160 : UInt64 := (~~~v116)
  let v161 : UInt64 := (v160 &&& v159)
  let v162 : UInt64 := (v114 &&& v82)
  let v163 : UInt64 := (v162 ||| v161)
  let v164 : UInt64 := (v85 >>> (0x20 : UInt64))
  let v165 : UInt64 := (v84 * v9)
  let v166 : UInt64 := (v165 + v164)
  let v167 : UInt64 := (v90 >>> (0x20 : UInt64))
  let v168 : UInt64 := (v166 + v167)
  let v169 : UInt64 := (v92 >>> (0x20 : UInt64))
  let v170 : UInt64 := (v168 + v169)
  let v171 : UInt64 := (v163 >>> (0x3f : UInt64))
  let v172 : UInt64 := (v170 + v171)
  (v172, v116)

private theorem feMulStep02_eq (x y c : UInt64) : feMulStep02 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep02, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep03 (x y c : UInt64) :=
  let v0 : UInt64 := x
  let v7 : UInt64 := y
  let v172 : UInt64 := c
  let v9 : UInt64 := (v0 >>> (0x20 : UInt64))
  let v11 : UInt64 := (v0 &&& (0xffffffff : UInt64))
  let v173 : UInt64 := (v7 &&& (0xffffffff : UInt64))
  let v174 : UInt64 := (v7 >>> (0x20 : UInt64))
  let v175 : UInt64 := (v174 * v11)
  let v176 : UInt64 := (v11 * v173)
  let v177 : UInt64 := (v176 >>> (0x20 : UInt64))
  let v178 : UInt64 := (v175 &&& (0xffffffff : UInt64))
  let v179 : UInt64 := (v177 + v178)
  let v180 : UInt64 := (v173 * v9)
  let v181 : UInt64 := (v180 &&& (0xffffffff : UInt64))
  let v182 : UInt64 := (v179 + v181)
  let v209 : UInt64 := (v176 &&& (0xffffffff : UInt64))
  let v213 : UInt64 := (v182 <<< (0x20 : UInt64))
  let v214 : UInt64 := (v209 ||| v213)
  let v215 : UInt64 := (v214 + v172)
  let v283 : UInt64 := (v172 ||| v213)
  let v284 : UInt64 := (~~~v215)
  let v285 : UInt64 := (v284 &&& v283)
  let v286 : UInt64 := (v213 &&& v172)
  let v287 : UInt64 := (v286 ||| v285)
  let v288 : UInt64 := (v175 >>> (0x20 : UInt64))
  let v289 : UInt64 := (v9 * v174)
  let v290 : UInt64 := (v289 + v288)
  let v291 : UInt64 := (v180 >>> (0x20 : UInt64))
  let v292 : UInt64 := (v290 + v291)
  let v293 : UInt64 := (v182 >>> (0x20 : UInt64))
  let v294 : UInt64 := (v292 + v293)
  let v295 : UInt64 := (v287 >>> (0x3f : UInt64))
  let v296 : UInt64 := (v294 + v295)
  (v296, v215)

private theorem feMulStep03_eq (x y c : UInt64) : feMulStep03 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep03, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep10 (x y c : UInt64) :=
  let v1 : UInt64 := x
  let v4 : UInt64 := y
  let v51 : UInt64 := c
  let v8 : UInt64 := (v4 &&& (0xffffffff : UInt64))
  let v10 : UInt64 := (v4 >>> (0x20 : UInt64))
  let v37 : UInt64 := (v1 &&& (0xffffffff : UInt64))
  let v38 : UInt64 := (v10 * v37)
  let v39 : UInt64 := (v8 * v37)
  let v40 : UInt64 := (v39 >>> (0x20 : UInt64))
  let v41 : UInt64 := (v38 &&& (0xffffffff : UInt64))
  let v42 : UInt64 := (v40 + v41)
  let v43 : UInt64 := (v1 >>> (0x20 : UInt64))
  let v44 : UInt64 := (v8 * v43)
  let v45 : UInt64 := (v44 &&& (0xffffffff : UInt64))
  let v46 : UInt64 := (v42 + v45)
  let v48 : UInt64 := (v39 &&& (0xffffffff : UInt64))
  let v52 : UInt64 := (v46 <<< (0x20 : UInt64))
  let v53 : UInt64 := (v51 ||| v52)
  let v54 : UInt64 := (v48 ||| v52)
  let v55 : UInt64 := (v54 + v51)
  let v56 : UInt64 := (~~~v55)
  let v57 : UInt64 := (v56 &&& v53)
  let v58 : UInt64 := (v52 &&& v51)
  let v59 : UInt64 := (v58 ||| v57)
  let v60 : UInt64 := (v38 >>> (0x20 : UInt64))
  let v61 : UInt64 := (v10 * v43)
  let v62 : UInt64 := (v61 + v60)
  let v63 : UInt64 := (v44 >>> (0x20 : UInt64))
  let v64 : UInt64 := (v62 + v63)
  let v65 : UInt64 := (v46 >>> (0x20 : UInt64))
  let v66 : UInt64 := (v64 + v65)
  let v67 : UInt64 := (v59 >>> (0x3f : UInt64))
  let v68 : UInt64 := (v66 + v67)
  (v68, v55)

private theorem feMulStep10_eq (x y c : UInt64) : feMulStep10 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep10, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep11 (x y c d : UInt64) :=
  let v1 : UInt64 := x
  let v5 : UInt64 := y
  let v116 : UInt64 := c
  let v68 : UInt64 := d
  let v27 : UInt64 := (v5 &&& (0xffffffff : UInt64))
  let v28 : UInt64 := (v5 >>> (0x20 : UInt64))
  let v37 : UInt64 := (v1 &&& (0xffffffff : UInt64))
  let v43 : UInt64 := (v1 >>> (0x20 : UInt64))
  let v93 : UInt64 := (v28 * v37)
  let v94 : UInt64 := (v27 * v37)
  let v95 : UInt64 := (v94 >>> (0x20 : UInt64))
  let v96 : UInt64 := (v93 &&& (0xffffffff : UInt64))
  let v97 : UInt64 := (v95 + v96)
  let v98 : UInt64 := (v27 * v43)
  let v99 : UInt64 := (v98 &&& (0xffffffff : UInt64))
  let v100 : UInt64 := (v97 + v99)
  let v112 : UInt64 := (v94 &&& (0xffffffff : UInt64))
  let v117 : UInt64 := (v100 <<< (0x20 : UInt64))
  let v118 : UInt64 := (v112 ||| v117)
  let v119 : UInt64 := (v118 + v116)
  let v121 : UInt64 := (v68 + v119)
  let v138 : UInt64 := (v119 ||| v68)
  let v139 : UInt64 := (~~~v121)
  let v140 : UInt64 := (v139 &&& v138)
  let v141 : UInt64 := (v68 &&& v119)
  let v142 : UInt64 := (v141 ||| v140)
  let v143 : UInt64 := (v116 ||| v117)
  let v144 : UInt64 := (~~~v119)
  let v145 : UInt64 := (v144 &&& v143)
  let v146 : UInt64 := (v117 &&& v116)
  let v147 : UInt64 := (v146 ||| v145)
  let v148 : UInt64 := (v93 >>> (0x20 : UInt64))
  let v149 : UInt64 := (v28 * v43)
  let v150 : UInt64 := (v149 + v148)
  let v151 : UInt64 := (v98 >>> (0x20 : UInt64))
  let v152 : UInt64 := (v150 + v151)
  let v153 : UInt64 := (v100 >>> (0x20 : UInt64))
  let v154 : UInt64 := (v152 + v153)
  let v155 : UInt64 := (v147 >>> (0x3f : UInt64))
  let v156 : UInt64 := (v154 + v155)
  let v157 : UInt64 := (v142 >>> (0x3f : UInt64))
  let v158 : UInt64 := (v156 + v157)
  (v158, v121)

private theorem feMulStep11_eq (x y c d : UInt64) : feMulStep11 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep11, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep12 (x y c d : UInt64) :=
  let v1 : UInt64 := x
  let v6 : UInt64 := y
  let v215 : UInt64 := c
  let v158 : UInt64 := d
  let v37 : UInt64 := (v1 &&& (0xffffffff : UInt64))
  let v43 : UInt64 := (v1 >>> (0x20 : UInt64))
  let v83 : UInt64 := (v6 &&& (0xffffffff : UInt64))
  let v84 : UInt64 := (v6 >>> (0x20 : UInt64))
  let v183 : UInt64 := (v84 * v37)
  let v184 : UInt64 := (v83 * v37)
  let v185 : UInt64 := (v184 >>> (0x20 : UInt64))
  let v186 : UInt64 := (v183 &&& (0xffffffff : UInt64))
  let v187 : UInt64 := (v185 + v186)
  let v188 : UInt64 := (v83 * v43)
  let v189 : UInt64 := (v188 &&& (0xffffffff : UInt64))
  let v190 : UInt64 := (v187 + v189)
  let v210 : UInt64 := (v184 &&& (0xffffffff : UInt64))
  let v216 : UInt64 := (v190 <<< (0x20 : UInt64))
  let v217 : UInt64 := (v210 ||| v216)
  let v218 : UInt64 := (v217 + v215)
  let v221 : UInt64 := (v158 + v218)
  let v262 : UInt64 := (v158 ||| v218)
  let v263 : UInt64 := (~~~v221)
  let v264 : UInt64 := (v263 &&& v262)
  let v265 : UInt64 := (v158 &&& v218)
  let v266 : UInt64 := (v265 ||| v264)
  let v267 : UInt64 := (v215 ||| v216)
  let v268 : UInt64 := (~~~v218)
  let v269 : UInt64 := (v268 &&& v267)
  let v270 : UInt64 := (v216 &&& v215)
  let v271 : UInt64 := (v270 ||| v269)
  let v272 : UInt64 := (v183 >>> (0x20 : UInt64))
  let v273 : UInt64 := (v84 * v43)
  let v274 : UInt64 := (v273 + v272)
  let v275 : UInt64 := (v188 >>> (0x20 : UInt64))
  let v276 : UInt64 := (v274 + v275)
  let v277 : UInt64 := (v190 >>> (0x20 : UInt64))
  let v278 : UInt64 := (v276 + v277)
  let v279 : UInt64 := (v271 >>> (0x3f : UInt64))
  let v280 : UInt64 := (v278 + v279)
  let v281 : UInt64 := (v266 >>> (0x3f : UInt64))
  let v282 : UInt64 := (v280 + v281)
  (v282, v221)

private theorem feMulStep12_eq (x y c d : UInt64) : feMulStep12 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep12, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep13 (x y c d : UInt64) :=
  let v1 : UInt64 := x
  let v7 : UInt64 := y
  let v296 : UInt64 := c
  let v282 : UInt64 := d
  let v37 : UInt64 := (v1 &&& (0xffffffff : UInt64))
  let v43 : UInt64 := (v1 >>> (0x20 : UInt64))
  let v173 : UInt64 := (v7 &&& (0xffffffff : UInt64))
  let v174 : UInt64 := (v7 >>> (0x20 : UInt64))
  let v297 : UInt64 := (v174 * v37)
  let v298 : UInt64 := (v37 * v173)
  let v299 : UInt64 := (v298 >>> (0x20 : UInt64))
  let v300 : UInt64 := (v297 &&& (0xffffffff : UInt64))
  let v301 : UInt64 := (v299 + v300)
  let v302 : UInt64 := (v173 * v43)
  let v303 : UInt64 := (v302 &&& (0xffffffff : UInt64))
  let v304 : UInt64 := (v301 + v303)
  let v321 : UInt64 := (v298 &&& (0xffffffff : UInt64))
  let v324 : UInt64 := (v304 <<< (0x20 : UInt64))
  let v325 : UInt64 := (v321 ||| v324)
  let v326 : UInt64 := (v325 + v296)
  let v329 : UInt64 := (v326 + v282)
  let v404 : UInt64 := (v282 ||| v326)
  let v405 : UInt64 := (~~~v329)
  let v406 : UInt64 := (v405 &&& v404)
  let v407 : UInt64 := (v282 &&& v326)
  let v408 : UInt64 := (v407 ||| v406)
  let v409 : UInt64 := (v296 ||| v324)
  let v410 : UInt64 := (~~~v326)
  let v411 : UInt64 := (v410 &&& v409)
  let v412 : UInt64 := (v324 &&& v296)
  let v413 : UInt64 := (v412 ||| v411)
  let v414 : UInt64 := (v297 >>> (0x20 : UInt64))
  let v415 : UInt64 := (v43 * v174)
  let v416 : UInt64 := (v415 + v414)
  let v417 : UInt64 := (v302 >>> (0x20 : UInt64))
  let v418 : UInt64 := (v416 + v417)
  let v419 : UInt64 := (v304 >>> (0x20 : UInt64))
  let v420 : UInt64 := (v418 + v419)
  let v421 : UInt64 := (v413 >>> (0x3f : UInt64))
  let v422 : UInt64 := (v420 + v421)
  let v423 : UInt64 := (v408 >>> (0x3f : UInt64))
  let v424 : UInt64 := (v422 + v423)
  (v424, v329)

private theorem feMulStep13_eq (x y c d : UInt64) : feMulStep13 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep13, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep20 (x y c : UInt64) :=
  let v2 : UInt64 := x
  let v4 : UInt64 := y
  let v121 : UInt64 := c
  let v8 : UInt64 := (v4 &&& (0xffffffff : UInt64))
  let v10 : UInt64 := (v4 >>> (0x20 : UInt64))
  let v101 : UInt64 := (v2 &&& (0xffffffff : UInt64))
  let v102 : UInt64 := (v10 * v101)
  let v103 : UInt64 := (v8 * v101)
  let v104 : UInt64 := (v103 >>> (0x20 : UInt64))
  let v105 : UInt64 := (v102 &&& (0xffffffff : UInt64))
  let v106 : UInt64 := (v104 + v105)
  let v107 : UInt64 := (v2 >>> (0x20 : UInt64))
  let v108 : UInt64 := (v8 * v107)
  let v109 : UInt64 := (v108 &&& (0xffffffff : UInt64))
  let v110 : UInt64 := (v106 + v109)
  let v113 : UInt64 := (v103 &&& (0xffffffff : UInt64))
  let v120 : UInt64 := (v110 <<< (0x20 : UInt64))
  let v122 : UInt64 := (v121 ||| v120)
  let v123 : UInt64 := (v113 ||| v120)
  let v124 : UInt64 := (v123 + v121)
  let v125 : UInt64 := (~~~v124)
  let v126 : UInt64 := (v125 &&& v122)
  let v127 : UInt64 := (v120 &&& v121)
  let v128 : UInt64 := (v127 ||| v126)
  let v129 : UInt64 := (v102 >>> (0x20 : UInt64))
  let v130 : UInt64 := (v10 * v107)
  let v131 : UInt64 := (v130 + v129)
  let v132 : UInt64 := (v108 >>> (0x20 : UInt64))
  let v133 : UInt64 := (v131 + v132)
  let v134 : UInt64 := (v110 >>> (0x20 : UInt64))
  let v135 : UInt64 := (v133 + v134)
  let v136 : UInt64 := (v128 >>> (0x3f : UInt64))
  let v137 : UInt64 := (v135 + v136)
  (v137, v124)

private theorem feMulStep20_eq (x y c : UInt64) : feMulStep20 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep20, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep21 (x y c d : UInt64) :=
  let v2 : UInt64 := x
  let v5 : UInt64 := y
  let v221 : UInt64 := c
  let v137 : UInt64 := d
  let v27 : UInt64 := (v5 &&& (0xffffffff : UInt64))
  let v28 : UInt64 := (v5 >>> (0x20 : UInt64))
  let v101 : UInt64 := (v2 &&& (0xffffffff : UInt64))
  let v107 : UInt64 := (v2 >>> (0x20 : UInt64))
  let v191 : UInt64 := (v28 * v101)
  let v192 : UInt64 := (v27 * v101)
  let v193 : UInt64 := (v192 >>> (0x20 : UInt64))
  let v194 : UInt64 := (v191 &&& (0xffffffff : UInt64))
  let v195 : UInt64 := (v193 + v194)
  let v196 : UInt64 := (v27 * v107)
  let v197 : UInt64 := (v196 &&& (0xffffffff : UInt64))
  let v198 : UInt64 := (v195 + v197)
  let v211 : UInt64 := (v192 &&& (0xffffffff : UInt64))
  let v219 : UInt64 := (v198 <<< (0x20 : UInt64))
  let v220 : UInt64 := (v211 ||| v219)
  let v222 : UInt64 := (v220 + v221)
  let v224 : UInt64 := (v222 + v137)
  let v241 : UInt64 := (v222 ||| v137)
  let v242 : UInt64 := (~~~v224)
  let v243 : UInt64 := (v242 &&& v241)
  let v244 : UInt64 := (v137 &&& v222)
  let v245 : UInt64 := (v244 ||| v243)
  let v246 : UInt64 := (v221 ||| v219)
  let v247 : UInt64 := (~~~v222)
  let v248 : UInt64 := (v247 &&& v246)
  let v249 : UInt64 := (v219 &&& v221)
  let v250 : UInt64 := (v249 ||| v248)
  let v251 : UInt64 := (v191 >>> (0x20 : UInt64))
  let v252 : UInt64 := (v28 * v107)
  let v253 : UInt64 := (v252 + v251)
  let v254 : UInt64 := (v196 >>> (0x20 : UInt64))
  let v255 : UInt64 := (v253 + v254)
  let v256 : UInt64 := (v198 >>> (0x20 : UInt64))
  let v257 : UInt64 := (v255 + v256)
  let v258 : UInt64 := (v250 >>> (0x3f : UInt64))
  let v259 : UInt64 := (v257 + v258)
  let v260 : UInt64 := (v245 >>> (0x3f : UInt64))
  let v261 : UInt64 := (v259 + v260)
  (v261, v224)

private theorem feMulStep21_eq (x y c d : UInt64) : feMulStep21 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep21, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep22 (x y c d : UInt64) :=
  let v2 : UInt64 := x
  let v6 : UInt64 := y
  let v329 : UInt64 := c
  let v261 : UInt64 := d
  let v83 : UInt64 := (v6 &&& (0xffffffff : UInt64))
  let v84 : UInt64 := (v6 >>> (0x20 : UInt64))
  let v101 : UInt64 := (v2 &&& (0xffffffff : UInt64))
  let v107 : UInt64 := (v2 >>> (0x20 : UInt64))
  let v305 : UInt64 := (v84 * v101)
  let v306 : UInt64 := (v83 * v101)
  let v307 : UInt64 := (v306 >>> (0x20 : UInt64))
  let v308 : UInt64 := (v305 &&& (0xffffffff : UInt64))
  let v309 : UInt64 := (v307 + v308)
  let v310 : UInt64 := (v83 * v107)
  let v311 : UInt64 := (v310 &&& (0xffffffff : UInt64))
  let v312 : UInt64 := (v309 + v311)
  let v322 : UInt64 := (v306 &&& (0xffffffff : UInt64))
  let v327 : UInt64 := (v312 <<< (0x20 : UInt64))
  let v328 : UInt64 := (v322 ||| v327)
  let v330 : UInt64 := (v328 + v329)
  let v333 : UInt64 := (v261 + v330)
  let v383 : UInt64 := (v261 ||| v330)
  let v384 : UInt64 := (~~~v333)
  let v385 : UInt64 := (v384 &&& v383)
  let v386 : UInt64 := (v261 &&& v330)
  let v387 : UInt64 := (v386 ||| v385)
  let v388 : UInt64 := (v329 ||| v327)
  let v389 : UInt64 := (~~~v330)
  let v390 : UInt64 := (v389 &&& v388)
  let v391 : UInt64 := (v327 &&& v329)
  let v392 : UInt64 := (v391 ||| v390)
  let v393 : UInt64 := (v305 >>> (0x20 : UInt64))
  let v394 : UInt64 := (v84 * v107)
  let v395 : UInt64 := (v394 + v393)
  let v396 : UInt64 := (v310 >>> (0x20 : UInt64))
  let v397 : UInt64 := (v395 + v396)
  let v398 : UInt64 := (v312 >>> (0x20 : UInt64))
  let v399 : UInt64 := (v397 + v398)
  let v400 : UInt64 := (v392 >>> (0x3f : UInt64))
  let v401 : UInt64 := (v399 + v400)
  let v402 : UInt64 := (v387 >>> (0x3f : UInt64))
  let v403 : UInt64 := (v401 + v402)
  (v403, v333)

private theorem feMulStep22_eq (x y c d : UInt64) : feMulStep22 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep22, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep23 (x y c d : UInt64) :=
  let v2 : UInt64 := x
  let v7 : UInt64 := y
  let v424 : UInt64 := c
  let v403 : UInt64 := d
  let v101 : UInt64 := (v2 &&& (0xffffffff : UInt64))
  let v107 : UInt64 := (v2 >>> (0x20 : UInt64))
  let v173 : UInt64 := (v7 &&& (0xffffffff : UInt64))
  let v174 : UInt64 := (v7 >>> (0x20 : UInt64))
  let v425 : UInt64 := (v174 * v101)
  let v426 : UInt64 := (v101 * v173)
  let v427 : UInt64 := (v426 >>> (0x20 : UInt64))
  let v428 : UInt64 := (v425 &&& (0xffffffff : UInt64))
  let v429 : UInt64 := (v427 + v428)
  let v430 : UInt64 := (v173 * v107)
  let v431 : UInt64 := (v430 &&& (0xffffffff : UInt64))
  let v432 : UInt64 := (v429 + v431)
  let v441 : UInt64 := (v426 &&& (0xffffffff : UInt64))
  let v443 : UInt64 := (v432 <<< (0x20 : UInt64))
  let v444 : UInt64 := (v441 ||| v443)
  let v445 : UInt64 := (v444 + v424)
  let v448 : UInt64 := (v403 + v445)
  let v501 : UInt64 := (v403 ||| v445)
  let v502 : UInt64 := (~~~v448)
  let v503 : UInt64 := (v502 &&& v501)
  let v504 : UInt64 := (v403 &&& v445)
  let v505 : UInt64 := (v504 ||| v503)
  let v506 : UInt64 := (v424 ||| v443)
  let v507 : UInt64 := (~~~v445)
  let v508 : UInt64 := (v507 &&& v506)
  let v509 : UInt64 := (v443 &&& v424)
  let v510 : UInt64 := (v509 ||| v508)
  let v511 : UInt64 := (v425 >>> (0x20 : UInt64))
  let v512 : UInt64 := (v107 * v174)
  let v513 : UInt64 := (v512 + v511)
  let v514 : UInt64 := (v430 >>> (0x20 : UInt64))
  let v515 : UInt64 := (v513 + v514)
  let v516 : UInt64 := (v505 >>> (0x3f : UInt64))
  let v517 : UInt64 := (v510 >>> (0x3f : UInt64))
  let v518 : UInt64 := (v432 >>> (0x20 : UInt64))
  let v519 : UInt64 := (v515 + v518)
  let v520 : UInt64 := (v519 + v517)
  let v521 : UInt64 := (v520 + v516)
  (v521, v448)

private theorem feMulStep23_eq (x y c d : UInt64) : feMulStep23 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep23, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep30 (x y c : UInt64) :=
  let v3 : UInt64 := x
  let v4 : UInt64 := y
  let v224 : UInt64 := c
  let v8 : UInt64 := (v4 &&& (0xffffffff : UInt64))
  let v10 : UInt64 := (v4 >>> (0x20 : UInt64))
  let v199 : UInt64 := (v3 &&& (0xffffffff : UInt64))
  let v200 : UInt64 := (v10 * v199)
  let v201 : UInt64 := (v8 * v199)
  let v202 : UInt64 := (v201 >>> (0x20 : UInt64))
  let v203 : UInt64 := (v200 &&& (0xffffffff : UInt64))
  let v204 : UInt64 := (v202 + v203)
  let v205 : UInt64 := (v3 >>> (0x20 : UInt64))
  let v206 : UInt64 := (v8 * v205)
  let v207 : UInt64 := (v206 &&& (0xffffffff : UInt64))
  let v208 : UInt64 := (v204 + v207)
  let v212 : UInt64 := (v201 &&& (0xffffffff : UInt64))
  let v223 : UInt64 := (v208 <<< (0x20 : UInt64))
  let v225 : UInt64 := (v224 ||| v223)
  let v226 : UInt64 := (v212 ||| v223)
  let v227 : UInt64 := (v226 + v224)
  let v228 : UInt64 := (~~~v227)
  let v229 : UInt64 := (v228 &&& v225)
  let v230 : UInt64 := (v223 &&& v224)
  let v231 : UInt64 := (v230 ||| v229)
  let v232 : UInt64 := (v200 >>> (0x20 : UInt64))
  let v233 : UInt64 := (v10 * v205)
  let v234 : UInt64 := (v233 + v232)
  let v235 : UInt64 := (v206 >>> (0x20 : UInt64))
  let v236 : UInt64 := (v234 + v235)
  let v237 : UInt64 := (v208 >>> (0x20 : UInt64))
  let v238 : UInt64 := (v236 + v237)
  let v239 : UInt64 := (v231 >>> (0x3f : UInt64))
  let v240 : UInt64 := (v238 + v239)
  (v240, v227)

private theorem feMulStep30_eq (x y c : UInt64) : feMulStep30 x y c = SecpCt.mulAdd x y c 0 := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep30, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep31 (x y c d : UInt64) :=
  let v3 : UInt64 := x
  let v5 : UInt64 := y
  let v333 : UInt64 := c
  let v240 : UInt64 := d
  let v27 : UInt64 := (v5 &&& (0xffffffff : UInt64))
  let v28 : UInt64 := (v5 >>> (0x20 : UInt64))
  let v199 : UInt64 := (v3 &&& (0xffffffff : UInt64))
  let v205 : UInt64 := (v3 >>> (0x20 : UInt64))
  let v313 : UInt64 := (v28 * v199)
  let v314 : UInt64 := (v27 * v199)
  let v315 : UInt64 := (v314 >>> (0x20 : UInt64))
  let v316 : UInt64 := (v313 &&& (0xffffffff : UInt64))
  let v317 : UInt64 := (v315 + v316)
  let v318 : UInt64 := (v27 * v205)
  let v319 : UInt64 := (v318 &&& (0xffffffff : UInt64))
  let v320 : UInt64 := (v317 + v319)
  let v323 : UInt64 := (v314 &&& (0xffffffff : UInt64))
  let v331 : UInt64 := (v320 <<< (0x20 : UInt64))
  let v332 : UInt64 := (v323 ||| v331)
  let v334 : UInt64 := (v332 + v333)
  let v335 : UInt64 := (v334 + v240)
  let v362 : UInt64 := (v334 ||| v240)
  let v363 : UInt64 := (~~~v335)
  let v364 : UInt64 := (v363 &&& v362)
  let v365 : UInt64 := (v240 &&& v334)
  let v366 : UInt64 := (v365 ||| v364)
  let v367 : UInt64 := (v333 ||| v331)
  let v368 : UInt64 := (~~~v334)
  let v369 : UInt64 := (v368 &&& v367)
  let v370 : UInt64 := (v331 &&& v333)
  let v371 : UInt64 := (v370 ||| v369)
  let v372 : UInt64 := (v313 >>> (0x20 : UInt64))
  let v373 : UInt64 := (v28 * v205)
  let v374 : UInt64 := (v373 + v372)
  let v375 : UInt64 := (v318 >>> (0x20 : UInt64))
  let v376 : UInt64 := (v374 + v375)
  let v377 : UInt64 := (v320 >>> (0x20 : UInt64))
  let v378 : UInt64 := (v376 + v377)
  let v379 : UInt64 := (v371 >>> (0x3f : UInt64))
  let v380 : UInt64 := (v378 + v379)
  let v381 : UInt64 := (v366 >>> (0x3f : UInt64))
  let v382 : UInt64 := (v380 + v381)
  (v382, v335)

private theorem feMulStep31_eq (x y c d : UInt64) : feMulStep31 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep31, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep32 (x y c d : UInt64) :=
  let v3 : UInt64 := x
  let v6 : UInt64 := y
  let v448 : UInt64 := c
  let v382 : UInt64 := d
  let v83 : UInt64 := (v6 &&& (0xffffffff : UInt64))
  let v84 : UInt64 := (v6 >>> (0x20 : UInt64))
  let v199 : UInt64 := (v3 &&& (0xffffffff : UInt64))
  let v205 : UInt64 := (v3 >>> (0x20 : UInt64))
  let v433 : UInt64 := (v84 * v199)
  let v434 : UInt64 := (v83 * v199)
  let v435 : UInt64 := (v434 >>> (0x20 : UInt64))
  let v436 : UInt64 := (v433 &&& (0xffffffff : UInt64))
  let v437 : UInt64 := (v435 + v436)
  let v438 : UInt64 := (v83 * v205)
  let v439 : UInt64 := (v438 &&& (0xffffffff : UInt64))
  let v440 : UInt64 := (v437 + v439)
  let v442 : UInt64 := (v434 &&& (0xffffffff : UInt64))
  let v446 : UInt64 := (v440 <<< (0x20 : UInt64))
  let v447 : UInt64 := (v442 ||| v446)
  let v449 : UInt64 := (v447 + v448)
  let v450 : UInt64 := (v382 + v449)
  let v480 : UInt64 := (v382 ||| v449)
  let v481 : UInt64 := (~~~v450)
  let v482 : UInt64 := (v481 &&& v480)
  let v483 : UInt64 := (v382 &&& v449)
  let v484 : UInt64 := (v483 ||| v482)
  let v485 : UInt64 := (v448 ||| v446)
  let v486 : UInt64 := (~~~v449)
  let v487 : UInt64 := (v486 &&& v485)
  let v488 : UInt64 := (v446 &&& v448)
  let v489 : UInt64 := (v488 ||| v487)
  let v490 : UInt64 := (v433 >>> (0x20 : UInt64))
  let v491 : UInt64 := (v84 * v205)
  let v492 : UInt64 := (v491 + v490)
  let v493 : UInt64 := (v438 >>> (0x20 : UInt64))
  let v494 : UInt64 := (v492 + v493)
  let v495 : UInt64 := (v440 >>> (0x20 : UInt64))
  let v496 : UInt64 := (v494 + v495)
  let v497 : UInt64 := (v489 >>> (0x3f : UInt64))
  let v498 : UInt64 := (v496 + v497)
  let v499 : UInt64 := (v484 >>> (0x3f : UInt64))
  let v500 : UInt64 := (v498 + v499)
  (v500, v450)

private theorem feMulStep32_eq (x y c d : UInt64) : feMulStep32 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep32, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulStep33 (x y c d : UInt64) :=
  let v3 : UInt64 := x
  let v7 : UInt64 := y
  let v521 : UInt64 := c
  let v500 : UInt64 := d
  let v173 : UInt64 := (v7 &&& (0xffffffff : UInt64))
  let v174 : UInt64 := (v7 >>> (0x20 : UInt64))
  let v199 : UInt64 := (v3 &&& (0xffffffff : UInt64))
  let v205 : UInt64 := (v3 >>> (0x20 : UInt64))
  let v522 : UInt64 := (v173 * v205)
  let v523 : UInt64 := (v174 * v199)
  let v524 : UInt64 := (v523 &&& (0xffffffff : UInt64))
  let v525 : UInt64 := (v173 * v199)
  let v526 : UInt64 := (v525 &&& (0xffffffff : UInt64))
  let v527 : UInt64 := (v525 >>> (0x20 : UInt64))
  let v528 : UInt64 := (v527 + v524)
  let v529 : UInt64 := (v522 &&& (0xffffffff : UInt64))
  let v530 : UInt64 := (v528 + v529)
  let v531 : UInt64 := (v530 <<< (0x20 : UInt64))
  let v532 : UInt64 := (v526 ||| v531)
  let v533 : UInt64 := (v532 + v521)
  let v534 : UInt64 := (v500 + v533)
  let v564 : UInt64 := (v500 ||| v533)
  let v565 : UInt64 := (~~~v534)
  let v566 : UInt64 := (v565 &&& v564)
  let v567 : UInt64 := (v500 &&& v533)
  let v568 : UInt64 := (v567 ||| v566)
  let v569 : UInt64 := (v521 ||| v531)
  let v570 : UInt64 := (~~~v533)
  let v571 : UInt64 := (v570 &&& v569)
  let v572 : UInt64 := (v531 &&& v521)
  let v573 : UInt64 := (v572 ||| v571)
  let v574 : UInt64 := (v568 >>> (0x3f : UInt64))
  let v575 : UInt64 := (v573 >>> (0x3f : UInt64))
  let v576 : UInt64 := (v530 >>> (0x20 : UInt64))
  let v577 : UInt64 := (v522 >>> (0x20 : UInt64))
  let v578 : UInt64 := (v523 >>> (0x20 : UInt64))
  let v579 : UInt64 := (v205 * v174)
  let v580 : UInt64 := (v579 + v578)
  let v581 : UInt64 := (v580 + v577)
  let v582 : UInt64 := (v581 + v576)
  let v583 : UInt64 := (v582 + v575)
  let v584 : UInt64 := (v583 + v574)
  (v584, v534)

private theorem feMulStep33_eq (x y c d : UInt64) : feMulStep33 x y c d = SecpCt.mulAdd x y c d := by
  have hxl := mask32_le x; have hxh := shr32_le x
  have hyl := mask32_le y; have hyh := shr32_le y
  ext <;>
  · simp only [feMulStep33, SecpCt.mulAdd, SecpCt.mulWide, SecpCt.adc, SecpCt.carryOf, SecpCt.low32,
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x &&& (0xffffffff : UInt64)),
      u64_mul_comm (y &&& (0xffffffff : UInt64)) (x >>> (32 : UInt64)),
      u64_mul_comm (y >>> (32 : UInt64)) (x >>> (32 : UInt64))]
    have hp0 := mul32_bound _ _ hxl hyl; generalize (x &&& (0xffffffff : UInt64)) * (y &&& (0xffffffff : UInt64)) = p0
    have hp1 := mul32_bound _ _ hxl hyh; generalize (x &&& (0xffffffff : UInt64)) * (y >>> (32 : UInt64)) = p1
    have hp2 := mul32_bound _ _ hxh hyl; generalize (x >>> (32 : UInt64)) * (y &&& (0xffffffff : UInt64)) = p2
    have hp3 := mul32_bound _ _ hxh hyh; generalize (x >>> (32 : UInt64)) * (y >>> (32 : UInt64)) = p3
    clear hxl hxh hyl hyh
    bv_decide

private def feMulRed (t0 t1 t2 t3 t4 t5 t6 t7 : UInt64) :=
  let v348 : UInt64 := t0
  let v346 : UInt64 := (t0 &&& (0xffffffff00000000 : UInt64))
  let v55 : UInt64 := t1
  let v124 : UInt64 := t2
  let v227 : UInt64 := t3
  let v335 : UInt64 := t4
  let v450 : UInt64 := t5
  let v534 : UInt64 := t6
  let v584 : UInt64 := t7
  let v336 : UInt64 := (v335 &&& (0xffffffff : UInt64))
  let v337 : UInt64 := (v336 * (0x3d1 : UInt64))
  let v338 : UInt64 := (v337 >>> (0x20 : UInt64))
  let v339 : UInt64 := (v338 + v336)
  let v340 : UInt64 := (v335 >>> (0x20 : UInt64))
  let v341 : UInt64 := (v340 * (0x3d1 : UInt64))
  let v342 : UInt64 := (v341 &&& (0xffffffff : UInt64))
  let v343 : UInt64 := (v339 + v342)
  let v345 : UInt64 := (v337 &&& (0xffffffff : UInt64))
  let v347 : UInt64 := (v343 <<< (0x20 : UInt64))
  let v349 : UInt64 := (v345 ||| v347)
  let v350 : UInt64 := (v349 + v348)
  let v351 : UInt64 := (v347 ||| v346)
  let v352 : UInt64 := (~~~v350)
  let v353 : UInt64 := (v352 &&& v351)
  let v354 : UInt64 := (v347 &&& v346)
  let v355 : UInt64 := (v354 ||| v353)
  let v356 : UInt64 := (v341 >>> (0x20 : UInt64))
  let v357 : UInt64 := (v356 + v340)
  let v358 : UInt64 := (v343 >>> (0x20 : UInt64))
  let v359 : UInt64 := (v357 + v358)
  let v360 : UInt64 := (v355 >>> (0x3f : UInt64))
  let v361 : UInt64 := (v359 + v360)
  let v451 : UInt64 := (v450 &&& (0xffffffff : UInt64))
  let v452 : UInt64 := (v451 * (0x3d1 : UInt64))
  let v453 : UInt64 := (v452 >>> (0x20 : UInt64))
  let v454 : UInt64 := (v453 + v451)
  let v455 : UInt64 := (v450 >>> (0x20 : UInt64))
  let v456 : UInt64 := (v455 * (0x3d1 : UInt64))
  let v457 : UInt64 := (v456 &&& (0xffffffff : UInt64))
  let v458 : UInt64 := (v454 + v457)
  let v459 : UInt64 := (v452 &&& (0xffffffff : UInt64))
  let v460 : UInt64 := (v458 <<< (0x20 : UInt64))
  let v461 : UInt64 := (v459 ||| v460)
  let v462 : UInt64 := (v461 + v55)
  let v463 : UInt64 := (v462 + v361)
  let v464 : UInt64 := (v361 ||| v462)
  let v465 : UInt64 := (~~~v463)
  let v466 : UInt64 := (v465 &&& v464)
  let v467 : UInt64 := (v460 ||| v55)
  let v468 : UInt64 := (~~~v462)
  let v469 : UInt64 := (v468 &&& v467)
  let v470 : UInt64 := (v460 &&& v55)
  let v471 : UInt64 := (v470 ||| v469)
  let v472 : UInt64 := (v456 >>> (0x20 : UInt64))
  let v473 : UInt64 := (v472 + v455)
  let v474 : UInt64 := (v458 >>> (0x20 : UInt64))
  let v475 : UInt64 := (v473 + v474)
  let v476 : UInt64 := (v471 >>> (0x3f : UInt64))
  let v477 : UInt64 := (v475 + v476)
  let v478 : UInt64 := (v466 >>> (0x3f : UInt64))
  let v479 : UInt64 := (v477 + v478)
  let v535 : UInt64 := (v534 &&& (0xffffffff : UInt64))
  let v536 : UInt64 := (v535 * (0x3d1 : UInt64))
  let v537 : UInt64 := (v536 >>> (0x20 : UInt64))
  let v538 : UInt64 := (v537 + v535)
  let v539 : UInt64 := (v534 >>> (0x20 : UInt64))
  let v540 : UInt64 := (v539 * (0x3d1 : UInt64))
  let v541 : UInt64 := (v540 &&& (0xffffffff : UInt64))
  let v542 : UInt64 := (v538 + v541)
  let v543 : UInt64 := (v536 &&& (0xffffffff : UInt64))
  let v544 : UInt64 := (v542 <<< (0x20 : UInt64))
  let v545 : UInt64 := (v543 ||| v544)
  let v546 : UInt64 := (v545 + v124)
  let v547 : UInt64 := (v479 ||| v546)
  let v548 : UInt64 := (v479 + v546)
  let v549 : UInt64 := (~~~v548)
  let v550 : UInt64 := (v549 &&& v547)
  let v551 : UInt64 := (v544 ||| v124)
  let v552 : UInt64 := (~~~v546)
  let v553 : UInt64 := (v552 &&& v551)
  let v554 : UInt64 := (v544 &&& v124)
  let v555 : UInt64 := (v554 ||| v553)
  let v556 : UInt64 := (v540 >>> (0x20 : UInt64))
  let v557 : UInt64 := (v556 + v539)
  let v558 : UInt64 := (v542 >>> (0x20 : UInt64))
  let v559 : UInt64 := (v557 + v558)
  let v560 : UInt64 := (v555 >>> (0x3f : UInt64))
  let v561 : UInt64 := (v559 + v560)
  let v562 : UInt64 := (v550 >>> (0x3f : UInt64))
  let v563 : UInt64 := (v561 + v562)
  let v585 : UInt64 := (v584 &&& (0xffffffff : UInt64))
  let v586 : UInt64 := (v584 >>> (0x20 : UInt64))
  let v587 : UInt64 := (v586 * (0x3d1 : UInt64))
  let v588 : UInt64 := (v587 &&& (0xffffffff : UInt64))
  let v589 : UInt64 := (v585 * (0x3d1 : UInt64))
  let v590 : UInt64 := (v589 &&& (0xffffffff : UInt64))
  let v591 : UInt64 := (v589 >>> (0x20 : UInt64))
  let v592 : UInt64 := (v591 + v585)
  let v593 : UInt64 := (v592 + v588)
  let v594 : UInt64 := (v593 <<< (0x20 : UInt64))
  let v595 : UInt64 := (v590 ||| v594)
  let v596 : UInt64 := (v595 + v227)
  let v597 : UInt64 := (v563 ||| v596)
  let v598 : UInt64 := (v563 + v596)
  let v599 : UInt64 := (~~~v598)
  let v600 : UInt64 := (v599 &&& v597)
  let v601 : UInt64 := (v594 ||| v227)
  let v602 : UInt64 := (~~~v596)
  let v603 : UInt64 := (v602 &&& v601)
  let v604 : UInt64 := (v594 &&& v227)
  let v605 : UInt64 := (v600 >>> (0x3f : UInt64))
  let v606 : UInt64 := (v604 ||| v603)
  let v607 : UInt64 := (v606 >>> (0x3f : UInt64))
  let v608 : UInt64 := (v593 >>> (0x20 : UInt64))
  let v609 : UInt64 := (v587 >>> (0x20 : UInt64))
  let v610 : UInt64 := (v609 + v586)
  let v611 : UInt64 := (v610 + v608)
  let v612 : UInt64 := (v611 + v607)
  let v613 : UInt64 := (v612 + v605)
  let v614 : UInt64 := (v613 &&& (0xffffffff : UInt64))
  let v615 : UInt64 := (v613 >>> (0x20 : UInt64))
  let v616 : UInt64 := (v615 * (0x3d1 : UInt64))
  let v618 : UInt64 := (v614 * (0x3d1 : UInt64))
  let v619 : UInt64 := (v618 &&& (0xffffffff : UInt64))
  let v620 : UInt64 := (v618 >>> (0x20 : UInt64))
  let v621 : UInt64 := (v616 + v614)
  let v622 : UInt64 := (v621 + v620)
  let v623 : UInt64 := (v622 <<< (0x20 : UInt64))
  let v624 : UInt64 := (v623 ||| v350)
  let v625 : UInt64 := (v619 ||| v623)
  let v626 : UInt64 := (v625 + v350)
  let v627 : UInt64 := (~~~v626)
  let v628 : UInt64 := (v627 &&& v624)
  let v629 : UInt64 := (v623 &&& v350)
  let v630 : UInt64 := (v629 ||| v628)
  let v631 : UInt64 := (v630 >>> (0x3f : UInt64))
  let v632 : UInt64 := (v622 >>> (0x20 : UInt64))
  let v633 : UInt64 := (v615 + v463)
  let v634 : UInt64 := (v633 + v632)
  let v635 : UInt64 := (v634 + v631)
  let v636 : UInt64 := (~~~v635)
  let v637 : UInt64 := (v636 &&& v463)
  let v638 : UInt64 := (v637 >>> (0x3f : UInt64))
  let v639 : UInt64 := (v638 + v548)
  let v640 : UInt64 := (~~~v639)
  let v641 : UInt64 := (v640 &&& v548)
  let v642 : UInt64 := (v641 >>> (0x3f : UInt64))
  let v643 : UInt64 := (v642 + v598)
  let v644 : UInt64 := (~~~v643)
  let v645 : UInt64 := (v644 &&& v598)
  let v646 : UInt64 := ((0 : UInt64) - (v645 >>> (63 : UInt64)))
  let v647 : UInt64 := (v646 &&& (0x1000003d1 : UInt64))
  let v648 : UInt64 := (v647 + v626)
  let v649 : UInt64 := (~~~v648)
  let v650 : UInt64 := (v649 &&& v626)
  let v651 : UInt64 := (v650 >>> (0x3f : UInt64))
  let v652 : UInt64 := (v651 + v635)
  let v653 : UInt64 := (~~~v652)
  let v654 : UInt64 := (v653 &&& v635)
  let v655 : UInt64 := (v654 >>> (0x3f : UInt64))
  let v656 : UInt64 := (v655 + v639)
  let v657 : UInt64 := (~~~v656)
  let v658 : UInt64 := (v657 &&& v639)
  let v659 : UInt64 := (v658 >>> (0x3f : UInt64))
  let v660 : UInt64 := (v659 + v643)
  let v661 : UInt64 := ((0xfffffffefffffc2e : UInt64) - v648)
  let v662 : UInt64 := (v661 &&& v648)
  let v663 : UInt64 := (v662 >>> (0x3f : UInt64))
  let v664 : UInt64 := (v663 + v652)
  let v665 : UInt64 := (~~~v664)
  let v666 : UInt64 := (v665 &&& v652)
  let v667 : UInt64 := (v666 >>> (0x3f : UInt64))
  let v668 : UInt64 := (v667 + v656)
  let v669 : UInt64 := (~~~v668)
  let v670 : UInt64 := (v669 &&& v656)
  let v671 : UInt64 := (v670 >>> (0x3f : UInt64))
  let v672 : UInt64 := (v671 + v660)
  let v673 : UInt64 := (~~~v672)
  let v674 : UInt64 := ((0x1000003d1 : UInt64) + v648)
  let v675 : UInt64 := (v660 &&& v673)
  let v676 : UInt64 := (v675 >>> (0x3f : UInt64))
  let v677 : UInt64 := (v676 &&& (0x1 : UInt64))
  let v678 : UInt64 := (v660 ^^^ v672)
  let v679 : UInt64 := (v677 ^^^ (0x1 : UInt64))
  let v680 : UInt64 := ((0x0 : UInt64) - v679)
  let v681 : UInt64 := (v678 &&& v680)
  let v682 : UInt64 := (v672 ^^^ v681)
  let v683 : UInt64 := (v656 ^^^ v668)
  let v684 : UInt64 := (v683 &&& v680)
  let v685 : UInt64 := (v668 ^^^ v684)
  let v686 : UInt64 := (v652 ^^^ v664)
  let v687 : UInt64 := (v686 &&& v680)
  let v688 : UInt64 := (v664 ^^^ v687)
  let v689 : UInt64 := (v648 ^^^ v674)
  let v690 : UInt64 := (v689 &&& v680)
  let v691 : UInt64 := (v674 ^^^ v690)
  SecpCt.Fe.mk v691 v688 v685 v682

private theorem feMulRed_eq (t0 t1 t2 t3 t4 t5 t6 t7 : UInt64) :
    feMulRed t0 t1 t2 t3 t4 t5 t6 t7 = SecpCt.Fe.reduce t0 t1 t2 t3 t4 t5 t6 t7 := by
  apply fe_ext <;>
  · simp only [feMulRed, SecpCt.Fe.reduce, SecpCt.Fe.canon, SecpCt.Fe.c, SecpCt.mulAdd, SecpCt.mulWide,
      SecpCt.adc, SecpCt.carryOf, SecpCt.mask, SecpCt.select, SecpCt.low32]
    bv_decide

private def feMulComposed (a b : SecpCt.Fe) : SecpCt.Fe :=
  let s00 := feMulStep00 a.a0 b.a0
  let s01 := feMulStep01 a.a0 b.a1 s00.1
  let s02 := feMulStep02 a.a0 b.a2 s01.1
  let s03 := feMulStep03 a.a0 b.a3 s02.1
  let s10 := feMulStep10 a.a1 b.a0 s01.2
  let s11 := feMulStep11 a.a1 b.a1 s02.2 s10.1
  let s12 := feMulStep12 a.a1 b.a2 s03.2 s11.1
  let s13 := feMulStep13 a.a1 b.a3 s03.1 s12.1
  let s20 := feMulStep20 a.a2 b.a0 s11.2
  let s21 := feMulStep21 a.a2 b.a1 s12.2 s20.1
  let s22 := feMulStep22 a.a2 b.a2 s13.2 s21.1
  let s23 := feMulStep23 a.a2 b.a3 s13.1 s22.1
  let s30 := feMulStep30 a.a3 b.a0 s21.2
  let s31 := feMulStep31 a.a3 b.a1 s22.2 s30.1
  let s32 := feMulStep32 a.a3 b.a2 s23.2 s31.1
  let s33 := feMulStep33 a.a3 b.a3 s23.1 s32.1
  feMulRed s00.2 s10.2 s20.2 s30.2 s31.2 s32.2 s33.2 s33.1

private theorem feMulMaskO3P1_eq_composed (a b : SecpCt.Fe) :
    feMulMaskO3P1 a b = feMulComposed a b := by
  simp only [feMulMaskO3P1, feMulComposed,
    feMulStep00, feMulStep01, feMulStep02, feMulStep03,
    feMulStep10, feMulStep11, feMulStep12, feMulStep13,
    feMulStep20, feMulStep21, feMulStep22, feMulStep23,
    feMulStep30, feMulStep31, feMulStep32, feMulStep33,
    feMulRed, hi32_extract]

theorem feMulMaskO3P1_eq (a b : SecpCt.Fe) :
    feMulMaskO3P1 a b = SecpCt.Fe.mul a b := by
  rw [feMulMaskO3P1_eq_composed]
  simp only [feMulComposed, SecpCt.Fe.mul,
    feMulStep00_eq, feMulStep01_eq, feMulStep02_eq, feMulStep03_eq,
    feMulStep10_eq, feMulStep11_eq, feMulStep12_eq, feMulStep13_eq,
    feMulStep20_eq, feMulStep21_eq, feMulStep22_eq, feMulStep23_eq,
    feMulStep30_eq, feMulStep31_eq, feMulStep32_eq, feMulStep33_eq,
    feMulRed_eq]

theorem feAddMaskO3P2_eq (a b : SecpCt.Fe) :
    feAddMaskO3P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO3P2_eq (a b : SecpCt.Fe) :
    feSubMaskO3P2 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO3P2_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO3P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO3P2_eq (a b : SecpCt.Fe) :
    feSameMaskO3P2 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO3P3_eq (a b : SecpCt.Fe) :
    feAddMaskO3P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO3P3_eq (a b : SecpCt.Fe) :
    feSubMaskO3P3 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO3P3_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO3P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO3P3_eq (a b : SecpCt.Fe) :
    feSameMaskO3P3 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO2P1_eq (a b : SecpCt.Fe) :
    feAddMaskO2P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO2P1_eq (a b : SecpCt.Fe) :
    feSubMaskO2P1 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO2P1_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO2P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO2P1_eq (a b : SecpCt.Fe) :
    feSameMaskO2P1 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO2P2_eq (a b : SecpCt.Fe) :
    feAddMaskO2P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO2P2_eq (a b : SecpCt.Fe) :
    feSubMaskO2P2 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO2P2_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO2P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO2P2_eq (a b : SecpCt.Fe) :
    feSameMaskO2P2 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO2P3_eq (a b : SecpCt.Fe) :
    feAddMaskO2P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO2P3_eq (a b : SecpCt.Fe) :
    feSubMaskO2P3 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO2P3_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO2P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO2P3_eq (a b : SecpCt.Fe) :
    feSameMaskO2P3 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO0P1_eq (a b : SecpCt.Fe) :
    feAddMaskO0P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO0P1_eq (a b : SecpCt.Fe) :
    feSubMaskO0P1 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO0P1_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO0P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO0P1_eq (a b : SecpCt.Fe) :
    feSameMaskO0P1 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO0P2_eq (a b : SecpCt.Fe) :
    feAddMaskO0P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO0P2_eq (a b : SecpCt.Fe) :
    feSubMaskO0P2 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO0P2_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO0P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO0P2_eq (a b : SecpCt.Fe) :
    feSameMaskO0P2 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddMaskO0P3_eq (a b : SecpCt.Fe) :
    feAddMaskO0P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddMaskO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSubMaskO0P3_eq (a b : SecpCt.Fe) :
    feSubMaskO0P3 a b = SecpCt.Fe.sub a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feSubMaskO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseMaskO0P3_eq (m : UInt64) (a b : SecpCt.Fe) :
    feChooseMaskO0P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feChooseMaskO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feSameMaskO0P3_eq (a b : SecpCt.Fe) :
    feSameMaskO0P3 a b = SecpCt.Fe.same a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  simp only [feSameMaskO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
  try bv_decide

theorem feAddIteO3P1_eq (a b : SecpCt.Fe) :
    feAddIteO3P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO3P1_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO3P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO3P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO3P2_eq (a b : SecpCt.Fe) :
    feAddIteO3P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO3P2_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO3P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO3P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO3P3_eq (a b : SecpCt.Fe) :
    feAddIteO3P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO3P3_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO3P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO3P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO2P1_eq (a b : SecpCt.Fe) :
    feAddIteO2P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO2P1_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO2P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO2P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO2P2_eq (a b : SecpCt.Fe) :
    feAddIteO2P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO2P2_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO2P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO2P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO2P3_eq (a b : SecpCt.Fe) :
    feAddIteO2P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO2P3_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO2P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO2P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO0P1_eq (a b : SecpCt.Fe) :
    feAddIteO0P1 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO0P1_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO0P1 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO0P1, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO0P2_eq (a b : SecpCt.Fe) :
    feAddIteO0P2 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO0P2_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO0P2 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO0P2, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

theorem feAddIteO0P3_eq (a b : SecpCt.Fe) :
    feAddIteO0P3 a b = SecpCt.Fe.add a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  apply fe_ext <;>
  · simp only [feAddIteO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
    try bv_decide

theorem feChooseIteO0P3_eq (m : UInt64) (hm : m = 0 ∨ m = 0xffffffffffffffff) (a b : SecpCt.Fe) :
    feChooseIteO0P3 m a b = SecpCt.Fe.choose m a b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  rcases hm with rfl | rfl <;>
  · apply fe_ext <;>
    · simp only [feChooseIteO0P3, SecpCt.Fe.add, SecpCt.Fe.sub, SecpCt.Fe.choose, SecpCt.Fe.same, SecpCt.Fe.mul, SecpCt.Fe.canon, SecpCt.Fe.reduce, SecpCt.Fe.c, SecpCt.adc, SecpCt.sbb, SecpCt.carryOf, SecpCt.borrowOf, SecpCt.mask, SecpCt.select, SecpCt.mulWide, SecpCt.mulAdd, SecpCt.low32, rtUlt64, rtSlt64, rtMulh64, rtAshr64, bne, ite_fe, ite_bool]
      try bv_decide

end SiloAsm.RoundTripX64

#print axioms SiloAsm.RoundTripX64.feAddMaskO3P1_eq
#print axioms SiloAsm.RoundTripX64.feSubMaskO3P1_eq
#print axioms SiloAsm.RoundTripX64.feChooseMaskO3P1_eq
#print axioms SiloAsm.RoundTripX64.feSameMaskO3P1_eq
#print axioms SiloAsm.RoundTripX64.feMulMaskO3P1_eq
#print axioms SiloAsm.RoundTripX64.feAddMaskO3P2_eq
#print axioms SiloAsm.RoundTripX64.feSubMaskO3P2_eq
#print axioms SiloAsm.RoundTripX64.feChooseMaskO3P2_eq
