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

namespace RoundTripX64.naive_bitvec_O3_p1

def feAddBvO3P1 (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : BitVec 64 := a.a0.toBitVec
  let v1 : BitVec 64 := a.a1.toBitVec
  let v2 : BitVec 64 := a.a2.toBitVec
  let v3 : BitVec 64 := a.a3.toBitVec
  let v4 : BitVec 64 := b.a0.toBitVec
  let v5 : BitVec 64 := b.a1.toBitVec
  let v6 : BitVec 64 := b.a2.toBitVec
  let v7 : BitVec 64 := b.a3.toBitVec
  let v8 : BitVec 64 := (v5 ||| v1)
  let v9 : BitVec 64 := (v4 ||| v0)
  let v10 : BitVec 64 := (v4 + v0)
  let v11 : BitVec 64 := (~~~v10)
  let v12 : BitVec 64 := (v11 &&& v9)
  let v13 : BitVec 64 := (v4 &&& v0)
  let v14 : BitVec 64 := (v13 ||| v12)
  let v15 : BitVec 64 := (v14 >>> ((0x3f#64)).toNat)
  let v16 : BitVec 64 := (v15 + v5)
  let v17 : BitVec 64 := (v16 + v1)
  let v18 : BitVec 64 := (~~~v17)
  let v19 : BitVec 64 := (v18 &&& v8)
  let v20 : BitVec 64 := (v5 &&& v1)
  let v21 : BitVec 64 := (v20 ||| v19)
  let v22 : BitVec 64 := (v21 >>> ((0x3f#64)).toNat)
  let v23 : BitVec 64 := (v22 + v6)
  let v24 : BitVec 64 := (v23 + v2)
  let v25 : BitVec 64 := (v7 ||| v3)
  let v26 : BitVec 64 := (v6 ||| v2)
  let v27 : BitVec 64 := (~~~v24)
  let v28 : BitVec 64 := (v27 &&& v26)
  let v29 : BitVec 64 := (v6 &&& v2)
  let v30 : BitVec 64 := (v29 ||| v28)
  let v31 : BitVec 64 := (v30 >>> ((0x3f#64)).toNat)
  let v32 : BitVec 64 := (v31 + v7)
  let v33 : BitVec 64 := (v32 + v3)
  let v34 : BitVec 64 := (~~~v33)
  let v35 : BitVec 64 := (v34 &&& v25)
  let v36 : BitVec 64 := (v7 &&& v3)
  let v37 : BitVec 64 := (v36 ||| v35)
  let v38 : BitVec 64 := (BitVec.sshiftRight v37 ((0x3f#64)).toNat)
  let v39 : BitVec 64 := (v38 &&& (0x1000003d1#64))
  let v40 : BitVec 64 := (v39 + v10)
  let v41 : BitVec 64 := (~~~v40)
  let v42 : BitVec 64 := (v41 &&& v10)
  let v43 : BitVec 64 := (v42 >>> ((0x3f#64)).toNat)
  let v44 : BitVec 64 := (v43 + v17)
  let v45 : BitVec 64 := (~~~v44)
  let v46 : BitVec 64 := (v45 &&& v17)
  let v47 : BitVec 64 := (v46 >>> ((0x3f#64)).toNat)
  let v48 : BitVec 64 := (v47 + v24)
  let v49 : BitVec 64 := (~~~v48)
  let v50 : BitVec 64 := (v49 &&& v24)
  let v51 : BitVec 64 := (v50 >>> ((0x3f#64)).toNat)
  let v52 : BitVec 64 := (v51 + v33)
  let v53 : BitVec 64 := ((0xfffffffefffffc2e#64) - v40)
  let v54 : BitVec 64 := (v53 &&& v40)
  let v55 : BitVec 64 := (v54 >>> ((0x3f#64)).toNat)
  let v56 : BitVec 64 := (v55 + v44)
  let v57 : BitVec 64 := (~~~v56)
  let v58 : BitVec 64 := (v57 &&& v44)
  let v59 : BitVec 64 := (v58 >>> ((0x3f#64)).toNat)
  let v60 : BitVec 64 := (v59 + v48)
  let v61 : BitVec 64 := (~~~v60)
  let v62 : BitVec 64 := (v61 &&& v48)
  let v63 : BitVec 64 := (v62 >>> ((0x3f#64)).toNat)
  let v64 : BitVec 64 := (v63 + v52)
  let v65 : BitVec 64 := (~~~v64)
  let v66 : BitVec 64 := ((0x1000003d1#64) + v40)
  let v67 : BitVec 64 := (v52 &&& v65)
  let v68 : BitVec 64 := (v67 >>> ((0x3f#64)).toNat)
  let v69 : BitVec 64 := (v68 &&& (0x1#64))
  let v70 : BitVec 64 := (v52 ^^^ v64)
  let v71 : BitVec 64 := (v69 ^^^ (0x1#64))
  let v72 : BitVec 64 := ((0x0#64) - v71)
  let v73 : BitVec 64 := (v70 &&& v72)
  let v74 : BitVec 64 := (v64 ^^^ v73)
  let v75 : BitVec 64 := (v48 ^^^ v60)
  let v76 : BitVec 64 := (v75 &&& v72)
  let v77 : BitVec 64 := (v60 ^^^ v76)
  let v78 : BitVec 64 := (v44 ^^^ v56)
  let v79 : BitVec 64 := (v78 &&& v72)
  let v80 : BitVec 64 := (v56 ^^^ v79)
  let v81 : BitVec 64 := (v40 ^^^ v66)
  let v82 : BitVec 64 := (v81 &&& v72)
  let v83 : BitVec 64 := (v66 ^^^ v82)
  SecpCt.Fe.mk (UInt64.ofBitVec v83) (UInt64.ofBitVec v80) (UInt64.ofBitVec v77) (UInt64.ofBitVec v74)

def feChooseBvO3P1 (m : UInt64) (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : BitVec 64 := m.toBitVec
  let v1 : BitVec 64 := a.a0.toBitVec
  let v2 : BitVec 64 := a.a1.toBitVec
  let v3 : BitVec 64 := a.a2.toBitVec
  let v4 : BitVec 64 := a.a3.toBitVec
  let v5 : BitVec 64 := b.a0.toBitVec
  let v6 : BitVec 64 := b.a1.toBitVec
  let v7 : BitVec 64 := b.a2.toBitVec
  let v8 : BitVec 64 := b.a3.toBitVec
  let v9 : BitVec 64 := (~~~v0)
  let v10 : BitVec 64 := (v8 &&& v9)
  let v11 : BitVec 64 := (v4 &&& v0)
  let v12 : BitVec 64 := (v11 ||| v10)
  let v13 : BitVec 64 := (v7 &&& v9)
  let v14 : BitVec 64 := (v3 &&& v0)
  let v15 : BitVec 64 := (v14 ||| v13)
  let v16 : BitVec 64 := (v6 &&& v9)
  let v17 : BitVec 64 := (v2 &&& v0)
  let v18 : BitVec 64 := (v17 ||| v16)
  let v19 : BitVec 64 := (v5 &&& v9)
  let v20 : BitVec 64 := (v1 &&& v0)
  let v21 : BitVec 64 := (v20 ||| v19)
  SecpCt.Fe.mk (UInt64.ofBitVec v21) (UInt64.ofBitVec v18) (UInt64.ofBitVec v15) (UInt64.ofBitVec v12)

end RoundTripX64.naive_bitvec_O3_p1
