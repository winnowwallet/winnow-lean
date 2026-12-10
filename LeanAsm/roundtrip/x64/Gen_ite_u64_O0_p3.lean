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

namespace RoundTripX64.ite_u64_O0_p3

def feAddIteO0P3 (a b : SecpCt.Fe) : SecpCt.Fe :=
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
  let v452 : UInt64 := (~~~v444)
  let v456 : UInt64 := (v452 &&& (0x1 : UInt64))
  let v460 : UInt64 := (v452 ||| (0x1 : UInt64))
  let v464 : UInt64 := (v444 - (0x1 : UInt64))
  let v473 : UInt64 := (v460 &&& v464)
  let v477 : UInt64 := (v456 ||| v473)
  let v479 : UInt64 := (v477 >>> (0x3f : UInt64))
  let v488 : UInt64 := (v479 &&& (0xff : UInt64))
  let v492 : UInt64 := (v488 &&& (0x1 : UInt64))
  let v496 : UInt64 := (v492 &&& (0xff : UInt64))
  let v500 : UInt64 := (v496 &&& (0xffffffff : UInt64))
  let v504 : UInt64 := (~~~v500)
  let v508 : UInt64 := (v504 &&& (0x1 : UInt64))
  let v512 : UInt64 := (v504 ||| (0x1 : UInt64))
  let v516 : UInt64 := (v500 - (0x1 : UInt64))
  let v525 : UInt64 := (v512 &&& v516)
  let v529 : UInt64 := (v508 ||| v525)
  let v531 : UInt64 := (v529 >>> (0x3f : UInt64))
  let v535 : UInt64 := (rtUlt64 v531 (0x1 : UInt64))
  let v542 : UInt64 := (v535 &&& (0xff : UInt64))
  let v543 : UInt64 := (v542 &&& (0x1 : UInt64))
  let v549 : UInt64 := (v543 &&& (0xff : UInt64))
  let v550 : UInt64 := (v549 &&& (0xffffffff : UInt64))
  let v551 : UInt64 := (rtUlt64 v550 (0x1 : UInt64))
  if v551 == (0x0 : UInt64) then
    SecpCt.Fe.mk v235 v272 v297 v322
  else
    SecpCt.Fe.mk v332 v369 v394 v419

def feChooseIteO0P3 (m : UInt64) (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := m
  let v1 : UInt64 := a.a0
  let v2 : UInt64 := a.a1
  let v3 : UInt64 := a.a2
  let v4 : UInt64 := a.a3
  let v5 : UInt64 := b.a0
  let v6 : UInt64 := b.a1
  let v7 : UInt64 := b.a2
  let v8 : UInt64 := b.a3
  let v18 : UInt64 := (~~~v0)
  let v22 : UInt64 := (v18 &&& (0x1 : UInt64))
  let v26 : UInt64 := (v18 ||| (0x1 : UInt64))
  let v30 : UInt64 := (v0 - (0x1 : UInt64))
  let v40 : UInt64 := (v26 &&& v30)
  let v44 : UInt64 := (v22 ||| v40)
  let v46 : UInt64 := (v44 >>> (0x3f : UInt64))
  let v55 : UInt64 := (v46 &&& (0xff : UInt64))
  let v59 : UInt64 := (v55 &&& (0x1 : UInt64))
  let v63 : UInt64 := (v59 &&& (0xff : UInt64))
  let v67 : UInt64 := (v63 &&& (0xffffffff : UInt64))
  let v71 : UInt64 := (~~~v67)
  let v75 : UInt64 := (v71 &&& (0x1 : UInt64))
  let v79 : UInt64 := (v71 ||| (0x1 : UInt64))
  let v83 : UInt64 := (v67 - (0x1 : UInt64))
  let v92 : UInt64 := (v79 &&& v83)
  let v96 : UInt64 := (v75 ||| v92)
  let v98 : UInt64 := (v96 >>> (0x3f : UInt64))
  let v102 : UInt64 := (rtUlt64 v98 (0x1 : UInt64))
  let v109 : UInt64 := (v102 &&& (0xff : UInt64))
  let v110 : UInt64 := (v109 &&& (0x1 : UInt64))
  let v116 : UInt64 := (v110 &&& (0xff : UInt64))
  let v117 : UInt64 := (v116 &&& (0xffffffff : UInt64))
  let v119 : UInt64 := (rtUlt64 v117 (0x1 : UInt64))
  if v119 == (0x0 : UInt64) then
    SecpCt.Fe.mk v5 v6 v7 v8
  else
    SecpCt.Fe.mk v1 v2 v3 v4

end RoundTripX64.ite_u64_O0_p3
