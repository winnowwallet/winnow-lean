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

namespace RoundTripX64.ite_u64_O0_p1

def feAddIteO0P1 (a b : SecpCt.Fe) : SecpCt.Fe :=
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
  let v464 : UInt64 := (if v444 != (0x0 : UInt64) then v332 else v235)
  let v476 : UInt64 := (if v444 != (0x0 : UInt64) then v369 else v272)
  let v488 : UInt64 := (if v444 != (0x0 : UInt64) then v394 else v297)
  let v500 : UInt64 := (if v444 != (0x0 : UInt64) then v419 else v322)
  SecpCt.Fe.mk v464 v476 v488 v500

def feChooseIteO0P1 (m : UInt64) (a b : SecpCt.Fe) : SecpCt.Fe :=
  let v0 : UInt64 := m
  let v1 : UInt64 := a.a0
  let v2 : UInt64 := a.a1
  let v3 : UInt64 := a.a2
  let v4 : UInt64 := a.a3
  let v5 : UInt64 := b.a0
  let v6 : UInt64 := b.a1
  let v7 : UInt64 := b.a2
  let v8 : UInt64 := b.a3
  let v58 : UInt64 := (if v0 != (0x0 : UInt64) then v1 else v5)
  let v70 : UInt64 := (if v0 != (0x0 : UInt64) then v2 else v6)
  let v82 : UInt64 := (if v0 != (0x0 : UInt64) then v3 else v7)
  let v94 : UInt64 := (if v0 != (0x0 : UInt64) then v4 else v8)
  SecpCt.Fe.mk v58 v70 v82 v94

end RoundTripX64.ite_u64_O0_p1
