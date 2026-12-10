import SecpCt.Field

set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

@[inline] def rtUlt64 (a b : UInt64) : UInt64 :=
  ((((~~~a) &&& b) ||| (((~~~a) ||| b) &&& (a - b))) >>> (63 : UInt64))

@[inline] def rtSlt64 (a b : UInt64) : UInt64 :=
  rtUlt64 (a ^^^ (0x8000000000000000 : UInt64)) (b ^^^ (0x8000000000000000 : UInt64))

@[inline] def rtMulh64 (a b : UInt64) : UInt64 :=
  (SecpCt.mulWide a b).1 - (((0 : UInt64) - (a >>> (63 : UInt64))) &&& b) -
    (((0 : UInt64) - (b >>> (63 : UInt64))) &&& a)

@[inline] def rtAshr64 (a b : UInt64) : UInt64 :=
  let sh := b &&& (63 : UInt64)
  let sgn := (0 : UInt64) - (a >>> (63 : UInt64))
  (a >>> sh) ||| ((sgn <<< ((63 : UInt64) - sh)) <<< (1 : UInt64))

namespace RoundTripX64.ite_u64_O2_p3

def feAddIteO2P3 (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v8 : UInt64 := (v5 ||| v1)
  let v9 : UInt64 := (v4 ||| v0)
  let v10 : UInt64 := (v4 + v0)
  let v11 : UInt64 := (~~~v10)
  let v12 : UInt64 := (v11 &&& v9)
  let v13 : UInt64 := (v4 &&& v0)
  let v14 : UInt64 := (v13 ||| v12)
  let v15 : UInt64 := (v14 >>> (0x3f : UInt64))
  let v16 : UInt64 := (v15 + v5)
  let v17 : UInt64 := (v16 + v1)
  let v18 : UInt64 := (~~~v17)
  let v19 : UInt64 := (v18 &&& v8)
  let v20 : UInt64 := (v5 &&& v1)
  let v21 : UInt64 := (v20 ||| v19)
  let v22 : UInt64 := (v21 >>> (0x3f : UInt64))
  let v23 : UInt64 := (v22 + v6)
  let v24 : UInt64 := (v23 + v2)
  let v25 : UInt64 := (v7 ||| v3)
  let v26 : UInt64 := (v6 ||| v2)
  let v27 : UInt64 := (~~~v24)
  let v28 : UInt64 := (v27 &&& v26)
  let v29 : UInt64 := (v6 &&& v2)
  let v30 : UInt64 := (v29 ||| v28)
  let v31 : UInt64 := (v30 >>> (0x3f : UInt64))
  let v32 : UInt64 := (v31 + v7)
  let v33 : UInt64 := (v32 + v3)
  let v34 : UInt64 := (~~~v33)
  let v35 : UInt64 := (v34 &&& v25)
  let v36 : UInt64 := (v7 &&& v3)
  let v37 : UInt64 := (v36 ||| v35)
  let v38 : UInt64 := ((0 : UInt64) - (v37 >>> (63 : UInt64)))
  let v39 : UInt64 := (v38 &&& (0x1000003d1 : UInt64))
  let v40 : UInt64 := (v39 + v10)
  let v41 : UInt64 := (~~~v40)
  let v42 : UInt64 := (v41 &&& v10)
  let v43 : UInt64 := (v42 >>> (0x3f : UInt64))
  let v44 : UInt64 := (v43 + v17)
  let v45 : UInt64 := (~~~v44)
  let v46 : UInt64 := (v45 &&& v17)
  let v47 : UInt64 := (v46 >>> (0x3f : UInt64))
  let v48 : UInt64 := (v47 + v24)
  let v49 : UInt64 := (~~~v48)
  let v50 : UInt64 := (v49 &&& v24)
  let v51 : UInt64 := (v50 >>> (0x3f : UInt64))
  let v52 : UInt64 := (v51 + v33)
  let v53 : UInt64 := ((0xfffffffefffffc2e : UInt64) - v40)
  let v54 : UInt64 := (v53 &&& v40)
  let v55 : UInt64 := (v54 >>> (0x3f : UInt64))
  let v56 : UInt64 := (v55 + v44)
  let v57 : UInt64 := (~~~v56)
  let v58 : UInt64 := (v57 &&& v44)
  let v59 : UInt64 := (v58 >>> (0x3f : UInt64))
  let v60 : UInt64 := (v59 + v48)
  let v61 : UInt64 := (~~~v60)
  let v62 : UInt64 := (v61 &&& v48)
  let v63 : UInt64 := (v62 >>> (0x3f : UInt64))
  let v64 : UInt64 := (v63 + v52)
  let v65 : UInt64 := (~~~v52)
  let v66 : UInt64 := (v65 ||| v64)
  let v67 : UInt64 := (v66 >>> (0x3f : UInt64))
  let v68 : UInt64 := (v67 &&& (0x1 : UInt64))
  let v78 : UInt64 := (v40 + (0x1000003d1 : UInt64))
  if v68 != (0x0 : UInt64) then
    SecpCt.Fe.mk v40 v44 v48 v52
  else
    SecpCt.Fe.mk v78 v56 v60 v64

def feChooseIteO2P3 (m : UInt64) (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := m
  let v1 : UInt64 := a.a0
  let v2 : UInt64 := a.a1
  let v3 : UInt64 := a.a2
  let v4 : UInt64 := a.a3
  let v5 : UInt64 := b.a0
  let v6 : UInt64 := b.a1
  let v7 : UInt64 := b.a2
  let v8 : UInt64 := b.a3
  let v9 : UInt64 := (v0 &&& v0)
  let v10 : UInt64 := (rtUlt64 v9 (0x1 : UInt64))
  if v10 != (0x0 : UInt64) then
    SecpCt.Fe.mk v5 v6 v7 v8
  else
    SecpCt.Fe.mk v1 v2 v3 v4

end RoundTripX64.ite_u64_O2_p3
