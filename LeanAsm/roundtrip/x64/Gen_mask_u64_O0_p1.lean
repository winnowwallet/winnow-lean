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

namespace RoundTripX64.mask_u64_O0_p1

def feAddMaskO0P1 (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v45 : UInt64 := (v0 + v4)
  let v55 : UInt64 := (v0 &&& v4)
  let v59 : UInt64 := (v0 ||| v4)
  let v63 : UInt64 := (~~~v45)
  let v67 : UInt64 := (v59 &&& v63)
  let v71 : UInt64 := (v55 ||| v67)
  let v73 : UInt64 := (v71 >>> (0x3f : UInt64))
  let v82 : UInt64 := (v1 + v5)
  let v92 : UInt64 := (v82 + v73)
  let v102 : UInt64 := (v1 &&& v5)
  let v106 : UInt64 := (v1 ||| v5)
  let v110 : UInt64 := (~~~v92)
  let v114 : UInt64 := (v106 &&& v110)
  let v118 : UInt64 := (v102 ||| v114)
  let v120 : UInt64 := (v118 >>> (0x3f : UInt64))
  let v129 : UInt64 := (v2 + v6)
  let v139 : UInt64 := (v129 + v120)
  let v149 : UInt64 := (v2 &&& v6)
  let v153 : UInt64 := (v2 ||| v6)
  let v157 : UInt64 := (~~~v139)
  let v161 : UInt64 := (v153 &&& v157)
  let v165 : UInt64 := (v149 ||| v161)
  let v167 : UInt64 := (v165 >>> (0x3f : UInt64))
  let v176 : UInt64 := (v3 + v7)
  let v186 : UInt64 := (v176 + v167)
  let v196 : UInt64 := (v3 &&& v7)
  let v200 : UInt64 := (v3 ||| v7)
  let v204 : UInt64 := (~~~v186)
  let v208 : UInt64 := (v200 &&& v204)
  let v212 : UInt64 := (v196 ||| v208)
  let v214 : UInt64 := (v212 >>> (0x3f : UInt64))
  let v223 : UInt64 := ((0x0 : UInt64) - v214)
  let v231 : UInt64 := ((0x1000003d1 : UInt64) &&& v223)
  let v235 : UInt64 := (v45 + v231)
  let v245 : UInt64 := (v45 &&& v231)
  let v249 : UInt64 := (v45 ||| v231)
  let v253 : UInt64 := (~~~v235)
  let v257 : UInt64 := (v249 &&& v253)
  let v261 : UInt64 := (v245 ||| v257)
  let v263 : UInt64 := (v261 >>> (0x3f : UInt64))
  let v272 : UInt64 := (v92 + v263)
  let v282 : UInt64 := (~~~v272)
  let v286 : UInt64 := (v92 &&& v282)
  let v288 : UInt64 := (v286 >>> (0x3f : UInt64))
  let v297 : UInt64 := (v139 + v288)
  let v307 : UInt64 := (~~~v297)
  let v311 : UInt64 := (v139 &&& v307)
  let v313 : UInt64 := (v311 >>> (0x3f : UInt64))
  let v322 : UInt64 := (v186 + v313)
  let v332 : UInt64 := (v235 + (0x1000003d1 : UInt64))
  let v342 : UInt64 := (v235 &&& (0x1000003d1 : UInt64))
  let v346 : UInt64 := (v235 ||| (0x1000003d1 : UInt64))
  let v350 : UInt64 := (~~~v332)
  let v354 : UInt64 := (v346 &&& v350)
  let v358 : UInt64 := (v342 ||| v354)
  let v360 : UInt64 := (v358 >>> (0x3f : UInt64))
  let v369 : UInt64 := (v272 + v360)
  let v379 : UInt64 := (~~~v369)
  let v383 : UInt64 := (v272 &&& v379)
  let v385 : UInt64 := (v383 >>> (0x3f : UInt64))
  let v394 : UInt64 := (v297 + v385)
  let v404 : UInt64 := (~~~v394)
  let v408 : UInt64 := (v297 &&& v404)
  let v410 : UInt64 := (v408 >>> (0x3f : UInt64))
  let v419 : UInt64 := (v322 + v410)
  let v429 : UInt64 := (~~~v419)
  let v433 : UInt64 := (v322 &&& v429)
  let v435 : UInt64 := (v433 >>> (0x3f : UInt64))
  let v444 : UInt64 := ((0x0 : UInt64) - v435)
  let v452 : UInt64 := (v332 &&& v444)
  let v456 : UInt64 := (~~~v444)
  let v460 : UInt64 := (v235 &&& v456)
  let v464 : UInt64 := (v452 ||| v460)
  let v468 : UInt64 := (v369 &&& v444)
  let v472 : UInt64 := (v272 &&& v456)
  let v476 : UInt64 := (v468 ||| v472)
  let v480 : UInt64 := (v394 &&& v444)
  let v484 : UInt64 := (v297 &&& v456)
  let v488 : UInt64 := (v480 ||| v484)
  let v492 : UInt64 := (v419 &&& v444)
  let v496 : UInt64 := (v322 &&& v456)
  let v500 : UInt64 := (v492 ||| v496)
  SecpCt.Fe.mk v464 v476 v488 v500

def feSubMaskO0P1 (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v45 : UInt64 := (v0 - v4)
  let v55 : UInt64 := (~~~v0)
  let v59 : UInt64 := (v55 &&& v4)
  let v63 : UInt64 := (v55 ||| v4)
  let v67 : UInt64 := (v63 &&& v45)
  let v71 : UInt64 := (v59 ||| v67)
  let v73 : UInt64 := (v71 >>> (0x3f : UInt64))
  let v82 : UInt64 := (v1 - v5)
  let v92 : UInt64 := (v82 - v73)
  let v102 : UInt64 := (~~~v1)
  let v106 : UInt64 := (v102 &&& v5)
  let v110 : UInt64 := (v102 ||| v5)
  let v114 : UInt64 := (v110 &&& v92)
  let v118 : UInt64 := (v106 ||| v114)
  let v120 : UInt64 := (v118 >>> (0x3f : UInt64))
  let v129 : UInt64 := (v2 - v6)
  let v139 : UInt64 := (v129 - v120)
  let v149 : UInt64 := (~~~v2)
  let v153 : UInt64 := (v149 &&& v6)
  let v157 : UInt64 := (v149 ||| v6)
  let v161 : UInt64 := (v157 &&& v139)
  let v165 : UInt64 := (v153 ||| v161)
  let v167 : UInt64 := (v165 >>> (0x3f : UInt64))
  let v176 : UInt64 := (v3 - v7)
  let v186 : UInt64 := (v176 - v167)
  let v196 : UInt64 := (~~~v3)
  let v200 : UInt64 := (v196 &&& v7)
  let v204 : UInt64 := (v196 ||| v7)
  let v208 : UInt64 := (v204 &&& v186)
  let v212 : UInt64 := (v200 ||| v208)
  let v214 : UInt64 := (v212 >>> (0x3f : UInt64))
  let v223 : UInt64 := ((0x0 : UInt64) - v214)
  let v231 : UInt64 := ((0x1000003d1 : UInt64) &&& v223)
  let v235 : UInt64 := (v45 - v231)
  let v245 : UInt64 := (~~~v45)
  let v249 : UInt64 := (v245 &&& v231)
  let v253 : UInt64 := (v245 ||| v231)
  let v257 : UInt64 := (v253 &&& v235)
  let v261 : UInt64 := (v249 ||| v257)
  let v263 : UInt64 := (v261 >>> (0x3f : UInt64))
  let v272 : UInt64 := (v92 - v263)
  let v282 : UInt64 := (~~~v92)
  let v286 : UInt64 := (v282 &&& v272)
  let v288 : UInt64 := (v286 >>> (0x3f : UInt64))
  let v297 : UInt64 := (v139 - v288)
  let v307 : UInt64 := (~~~v139)
  let v311 : UInt64 := (v307 &&& v297)
  let v313 : UInt64 := (v311 >>> (0x3f : UInt64))
  let v322 : UInt64 := (v186 - v313)
  SecpCt.Fe.mk v235 v272 v297 v322

def feChooseMaskO0P1 (m : UInt64) (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := m
  let v1 : UInt64 := a.a0
  let v2 : UInt64 := a.a1
  let v3 : UInt64 := a.a2
  let v4 : UInt64 := a.a3
  let v5 : UInt64 := b.a0
  let v6 : UInt64 := b.a1
  let v7 : UInt64 := b.a2
  let v8 : UInt64 := b.a3
  let v46 : UInt64 := (v1 &&& v0)
  let v50 : UInt64 := (~~~v0)
  let v54 : UInt64 := (v5 &&& v50)
  let v58 : UInt64 := (v46 ||| v54)
  let v62 : UInt64 := (v2 &&& v0)
  let v66 : UInt64 := (v6 &&& v50)
  let v70 : UInt64 := (v62 ||| v66)
  let v74 : UInt64 := (v3 &&& v0)
  let v78 : UInt64 := (v7 &&& v50)
  let v82 : UInt64 := (v74 ||| v78)
  let v86 : UInt64 := (v4 &&& v0)
  let v90 : UInt64 := (v8 &&& v50)
  let v94 : UInt64 := (v86 ||| v90)
  SecpCt.Fe.mk v58 v70 v82 v94

def feSameMaskO0P1 (a b : SecpCt.Fe) : Bool :=
  let v0 : UInt64 := a.a0
  let v1 : UInt64 := a.a1
  let v2 : UInt64 := a.a2
  let v3 : UInt64 := a.a3
  let v4 : UInt64 := b.a0
  let v5 : UInt64 := b.a1
  let v6 : UInt64 := b.a2
  let v7 : UInt64 := b.a3
  let v44 : UInt64 := (v0 - v4)
  let v45 : UInt64 := (rtUlt64 v44 (0x1 : UInt64))
  let v48 : UInt64 := (v45 &&& (0xff : UInt64))
  let v49 : UInt64 := (v48 &&& (0x1 : UInt64))
  let v55 : UInt64 := (v49 &&& (0xff : UInt64))
  let v56 : UInt64 := (v55 &&& (0xffffffff : UInt64))
  let v58 : UInt64 := (rtUlt64 v56 (0x1 : UInt64))
  let v61 : UInt64 := (v1 - v5)
  let v62 : UInt64 := (rtUlt64 v61 (0x1 : UInt64))
  let v65 : UInt64 := (v62 &&& (0xff : UInt64))
  let v66 : UInt64 := (v65 &&& (0x1 : UInt64))
  let v72 : UInt64 := (v66 &&& (0xff : UInt64))
  let v73 : UInt64 := (v72 &&& (0xffffffff : UInt64))
  let v75 : UInt64 := (rtUlt64 v73 (0x1 : UInt64))
  let v78 : UInt64 := (v2 - v6)
  let v79 : UInt64 := (rtUlt64 v78 (0x1 : UInt64))
  let v82 : UInt64 := (v79 &&& (0xff : UInt64))
  let v83 : UInt64 := (v82 &&& (0x1 : UInt64))
  let v89 : UInt64 := (v83 &&& (0xff : UInt64))
  let v90 : UInt64 := (v89 &&& (0xffffffff : UInt64))
  let v92 : UInt64 := (rtUlt64 v90 (0x1 : UInt64))
  let v95 : UInt64 := (v3 - v7)
  let v96 : UInt64 := (rtUlt64 v95 (0x1 : UInt64))
  let v99 : UInt64 := (v96 &&& (0xff : UInt64))
  let v100 : UInt64 := (v99 &&& (0x1 : UInt64))
  let v106 : UInt64 := (v100 &&& (0xff : UInt64))
  let v107 : UInt64 := (v106 &&& (0xffffffffffffff00 : UInt64))
  let v108 : UInt64 := (v107 ||| v106)
  let v109 : UInt64 := (v108 &&& (0xffffffffffffff00 : UInt64))
  let v110 : UInt64 := (v109 ||| v106)
  let v120 : UInt64 := (v89 &&& (0xffffffffffffff00 : UInt64))
  let v121 : UInt64 := (v120 ||| v89)
  let v122 : UInt64 := (v121 &&& (0xffffffffffffff00 : UInt64))
  let v123 : UInt64 := (v122 ||| v89)
  let v124 : UInt64 := (v72 &&& (0xffffffffffffff00 : UInt64))
  let v125 : UInt64 := (v124 ||| v72)
  let v126 : UInt64 := (v125 &&& (0xffffffffffffff00 : UInt64))
  let v127 : UInt64 := (v126 ||| v72)
  let v128 : UInt64 := (v55 &&& (0xffffffffffffff00 : UInt64))
  let v129 : UInt64 := (v128 ||| v55)
  let v130 : UInt64 := (v129 &&& (0xffffffffffffff00 : UInt64))
  let v131 : UInt64 := (v130 ||| v55)
  if v58 == (0x0 : UInt64) then
    if v75 == (0x0 : UInt64) then
      if v92 == (0x0 : UInt64) then
        (v110 &&& (0x1 : UInt64)) != (0x0 : UInt64)
      else
        (v123 &&& (0x1 : UInt64)) != (0x0 : UInt64)
    else
      (v127 &&& (0x1 : UInt64)) != (0x0 : UInt64)
  else
    (v131 &&& (0x1 : UInt64)) != (0x0 : UInt64)

end RoundTripX64.mask_u64_O0_p1
