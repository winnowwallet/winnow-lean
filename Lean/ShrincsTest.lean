import Lean.Data.Json
import Winnow.Shrincs
import TestKit.Check

/-! `shrincs-test`: comprehensive BIP SHRINCS (`bitcoin/bips#2407`) verification suite.
Tests constants, conversions, `base2b`, all 12 ADRS encodings, SHA-256 midstate equivalence,
`sfLeafSelect`, all official + extra keygen/sign/verify vectors (`Vectors/shrincs-vectors.json`),
negative/tampered/edge rejections, error handling, and the `Winnow.Shrincs.State` store-then-sign
state machine. Run from `Lean/`. -/

open Lean Winnow Winnow.Shrincs Winnow.Shrincs.State TestKit

private def hx (s : String) : ByteArray := (ofHex? s).getD .empty

private def jStr (j : Json) (k : String) : String :=
  (j.getObjValAs? String k).toOption.getD ""

private def jNat (j : Json) (k : String) : Nat :=
  (j.getObjValAs? Nat k).toOption.getD 0

private def jBool (j : Json) (k : String) : Bool :=
  (j.getObjValAs? Bool k).toOption.getD false

private def jOptStr (j : Json) (k : String) : Option String :=
  match j.getObjValD k with
  | .str s => some s
  | _ => none

private def jOptNat (j : Json) (k : String) : Option Nat :=
  match j.getObjValD k with
  | .num n => some n.mantissa.toNat
  | _ => none

private def getArr (j : Json) (k : String) : TM (Array Json) :=
  match (j.getObjValD k).getArr? with
  | .ok a => pure a
  | .error e => throw e

private def failsWith {α} (r : Except ShrincsError α) (e : ShrincsError) : Bool :=
  match r with
  | .error x => x == e
  | .ok _ => false

private def naiveTweaked16 (pkSeed suffix : ByteArray) : ByteArray :=
  (Secp.Sha256.hash (pkSeed ++ zeros 48 ++ suffix)).extract 0 16

private def wotsTwMessageToIndexesAlt (message : ByteArray) : Array Nat :=
  let shift := (8 - (WOTS_TW_CHAIN_BITS * WOTS_TW_CHAIN_COUNT2) % 8) % 8
  let byteLen := ceildiv (WOTS_TW_CHAIN_COUNT2 * WOTS_TW_CHAIN_BITS) 8
  let msgIndexes := base2b message WOTS_TW_CHAIN_BITS WOTS_TW_CHAIN_COUNT1
  let sum := msgIndexes.foldl (· + ·) 0
  let checksum := (WOTS_TW_CHECKSUM_MAX - sum) <<< shift
  let checksumBytes := toBytesBE checksum byteLen
  let checksumIndexes := base2b checksumBytes WOTS_TW_CHAIN_BITS WOTS_TW_CHAIN_COUNT2
  msgIndexes ++ checksumIndexes

private def serializeAdrsCase (name : String) (height : UInt8) (index : UInt64)
    (w1 w2 w3 : UInt32) : Option ByteArray :=
  match name with
  | "WotsTwHash" => some ({ height, index, keypairIndex := w1, chainIndex := w2, hashIndex := w3 } : WotsTwHash).serialize
  | "WotsTwPrf" => some ({ height, index, keypairIndex := w1, chainIndex := w2 } : WotsTwPrf).serialize
  | "WotsTwPk" => some ({ height, index, keypairIndex := w1 } : WotsTwPk).serialize
  | "XmssTree" => some ({ height, index, treeHeight := w2, treeIndex := w3 } : XmssTree).serialize
  | "ForsTree" => some ({ height, index, keypairIndex := w1, treeHeight := w2, treeIndex := w3 } : ForsTree).serialize
  | "ForsRoots" => some ({ height, index, keypairIndex := w1 } : ForsRoots).serialize
  | "ForsPrf" => some ({ height, index, keypairIndex := w1, treeIndex := w3 } : ForsPrf).serialize
  | "WotsCHash" => some ({ height, index, chainIndex := w2, hashIndex := w3 } : WotsCHash).serialize
  | "WotsCPrf_balanced" | "WotsCPrf_unbalanced" | "WotsCPrf_custom" =>
    let shape := (w1 >>> 24).toUInt8
    let depth := ((w1 >>> 16) &&& 0xff).toUInt8
    some ({ height, index, treeShape := shape, treeDepth := depth, chainIndex := w2 } : WotsCPrf).serialize
  | "WotsCPk" => some ({ height, index } : WotsCPk).serialize
  | "WotsCGrind" => some ({ height, index } : WotsCGrind).serialize
  | "FxmssTree" => some ({ height, index } : FxmssTree).serialize
  | _ => none

private def statefulSigSize (sfStructure : ByteArray) (ctr : UInt64) : Option Nat :=
  match sfLeafSelect sfStructure (some ctr) with
  | none => none
  | some (_, leafHeight) =>
    let leafDepth := FXMSS_HEIGHT - leafHeight.toNat
    let idxWidth := ceildiv (min leafDepth FXMSS_INDEX_BITS) 8
    some (1 + 16 + idxWidth + 2 + WOTS_C_CHAINS_SIZE + 16 * leafDepth)

def main : IO UInt32 := runMain "shrincs-test" do
  let vecJson ← IO.ofExcept (Json.parse (← IO.FS.readFile "Vectors/shrincs-vectors.json"))

  runTest "constants and conversions" do
    check "WOTS_TW_CHAIN_COUNT == 35" (WOTS_TW_CHAIN_COUNT == 35)
    check "WOTS_TW_CHAINS_SIZE == 560" (WOTS_TW_CHAINS_SIZE == 560)
    check "WOTS_C_CHAIN_COUNT == 32" (WOTS_C_CHAIN_COUNT == 32)
    check "WOTS_C_CHAINS_SIZE == 512" (WOTS_C_CHAINS_SIZE == 512)
    check "WOTS_C_CONSTANT_SUM == 240" (WOTS_C_CONSTANT_SUM == 240)
    check "SPHX_XMSS_SIGNATURE_SIZE == 704" (SPHX_XMSS_SIGNATURE_SIZE == 704)
    check "HYPERTREE_SIGNATURE_SIZE == 3520" (HYPERTREE_SIGNATURE_SIZE == 3520)
    check "FORS_DIGEST_SIZE == 17" (FORS_DIGEST_SIZE == 17)
    check "FORS_SIGNATURE_SIZE == 2240" (FORS_SIGNATURE_SIZE == 2240)
    check "SPHX_SIGNATURE_SIZE == 5776" (SPHX_SIGNATURE_SIZE == 5776)
    check "SHRINCS_SL_SIGNATURE_SIZE == 5777" (SHRINCS_SL_SIGNATURE_SIZE == 5777)
    check "SHRINCS_SF_SIGNATURE_SIZE_MIN == 548" (SHRINCS_SF_SIGNATURE_SIZE_MIN == 548)
    check "SHRINCS_SF_SIGNATURE_SIZE_MAX == 4619" (SHRINCS_SF_SIGNATURE_SIZE_MAX == 4619)
    check "sf max < sl size" (SHRINCS_SF_SIGNATURE_SIZE_MAX < SHRINCS_SL_SIGNATURE_SIZE)
    let convCases : List (Nat × Nat × String) := [
      (0, 1, "00"), (255, 1, "ff"), (1, 2, "0001"), (0x0102, 2, "0102"),
      (65535, 2, "ffff"), (1, 8, "0000000000000001"),
      (0xFFFFFFFFFFFFFFFF, 8, "ffffffffffffffff"), (0, 0, "")
    ]
    for (x, n, expected) in convCases do
      check s!"toBytesBE({x}, {n})" (hex (toBytesBE x n) == expected)
      check s!"fromBytesBE({expected})" (fromBytesBE (hx expected) == x)
    check "fromBytesBE ignores leading zeros" (fromBytesBE (hx "000102") == 0x0102)
    for m in #[hx "00000000000000000000000000000000", hx "ffffffffffffffffffffffffffffffff",
               hx "0123456789abcdef0123456789abcdef", hx "deadbeefcafebabe1337c0de42424242"] do
      check s!"wotsTwMessageToIndexes == alt ({hex m})"
        (wotsTwMessageToIndexes m == wotsTwMessageToIndexesAlt m)

  runTest "base2b vectors" do
    let arr ← getArr vecJson "base2b"
    check "base2b vector count > 0" (arr.size > 0)
    for item in arr do
      let name := jStr item "name"
      let inp := hx (jStr item "input")
      let b := jNat item "b"
      let outLen := jNat item "outLen"
      let expected := ((item.getObjValAs? (Array Nat) "expected").toOption.getD #[])
      check s!"base2b {name}" (base2b inp b outLen == expected)

  runTest "ADRS serialization vectors" do
    let arr ← getArr vecJson "addresses"
    check "ADRS vector count == 14" (arr.size == 14)
    for item in arr do
      let name := jStr item "name"
      let height := (jNat item "height").toUInt8
      let index := (jNat item "index").toUInt64
      let w1 := (jNat item "word1").toUInt32
      let w2 := (jNat item "word2").toUInt32
      let w3 := (jNat item "word3").toUInt32
      let expected := jStr item "expected"
      match serializeAdrsCase name height index w1 w2 w3 with
      | some actual =>
        check s!"ADRS {name} len == 22" (actual.size == 22)
        check s!"ADRS {name} exact bytes" (hex actual == expected)
      | none =>
        check s!"ADRS unknown case {name}" false
    let pk0 := ({ height := 0, index := 0 } : WotsCPk).serialize
    let gr0 := ({ height := 0, index := 0 } : WotsCGrind).serialize
    let fx0 := ({ height := 0, index := 0 } : FxmssTree).serialize
    check "ADRS types distinguished" (pk0 != gr0 && gr0 != fx0 && pk0 != fx0)
    check "WotsCGrind prefix10 matches serialize[:10]"
      (({ height := 7, index := 0x0102030405060708 } : WotsCGrind).serializePrefix10 ==
       ({ height := 7, index := 0x0102030405060708 } : WotsCGrind).serialize.extract 0 10)

  runTest "SHA-256 midstate equivalence" do
    let pkSeed := hx "759a6b5e090187b5ec68cd47e03b7339"
    let skSeed := hx "9808b8a20a3985fe718939c9346d8965"
    let seedCtx := SeedMidstate.ofPkSeed pkSeed
    -- Verify general midstate hashing across all block-boundary suffix lengths 0..130
    let mut allLensOk := true
    for len in [0:131] do
      let suffix := ByteArray.mk ((Array.range len).map fun i => ((i * 37 + 13) % 256).toUInt8)
      if hashWithSeed16 seedCtx suffix != naiveTweaked16 pkSeed suffix then
        allLensOk := false
    check "hashWithSeed16 matches naive SHA-256 for lengths 0..130" allLensOk
    -- Verify every single tweaked hash function against naive SHA-256
    let m16 := hx "00112233445566778899aabbccddeeff"
    let m32 := hx "00112233445566778899aabbccddeeff102030405060708090a0b0c0d0e0f001"
    let mlTw := replicateByte 0xA5 WOTS_TW_CHAINS_SIZE
    let mlC := replicateByte 0x5A WOTS_C_CHAINS_SIZE
    let mk := replicateByte 0x3C (SPHX_FORS_COUNT * 16)
    let aTwPk : WotsTwPk := { height := 3, index := 42, keypairIndex := 7 }
    let aCPk : WotsCPk := { height := 200, index := 1 }
    let aForsR : ForsRoots := { height := 0, index := 99, keypairIndex := 5 }
    let aF : FAdrs := .wotsTw { height := 2, index := 11, keypairIndex := 4, chainIndex := 9, hashIndex := 12 }
    let aH : HAdrs := .fxmss { height := 254, index := 0 }
    let aGrind : WotsCGrind := { height := 249, index := 0 }
    let aPrf : PrfAdrs := .wotsC { height := 250, index := 1, treeShape := 0, treeDepth := 6, chainIndex := 3 }
    check "T_sl midstate == naive" (T_sl pkSeed aTwPk mlTw == naiveTweaked16 pkSeed (aTwPk.serialize ++ mlTw))
    check "T_sf midstate == naive" (T_sf pkSeed aCPk mlC == naiveTweaked16 pkSeed (aCPk.serialize ++ mlC))
    check "T_k midstate == naive" (T_k pkSeed aForsR mk == naiveTweaked16 pkSeed (aForsR.serialize ++ mk))
    check "F midstate == naive" (F pkSeed aF m16 == naiveTweaked16 pkSeed (aF.serialize ++ m16))
    check "H midstate == naive" (H pkSeed aH m32 == naiveTweaked16 pkSeed (aH.serialize ++ m32))
    check "H_grind midstate == naive"
      (H_grind pkSeed aGrind m32 0x1234 ==
       naiveTweaked16 pkSeed (aGrind.serialize.extract 0 10 ++ m32 ++ zeros 8 ++ toBytesBE 0x1234 2))
    check "PRF midstate == naive" (PRF pkSeed skSeed aPrf == naiveTweaked16 pkSeed (aPrf.serialize ++ skSeed))

  runTest "sfLeafSelect exhaustive UXMSS & BXMSS" do
    -- UXMSS depths 1..255: counters 0..depth are all valid and distinct; depth+1 is none
    let mut uxmssAllOk := true
    for d in [1:256] do
      let sf : ByteArray := ⟨#[FXMSS_SHAPE_UNBALANCED, d.toUInt8]⟩
      let mut seen : Array (UInt64 × UInt8) := #[]
      for c in [0:d + 1] do
        match sfLeafSelect sf (some c.toUInt64) with
        | some pos =>
          if seen.contains pos then uxmssAllOk := false
          seen := seen.push pos
        | none => uxmssAllOk := false
      if seen.size != d + 1 then uxmssAllOk := false
      if (sfLeafSelect sf (some (d + 1).toUInt64)).isSome then uxmssAllOk := false
    check "UXMSS depths 1..255 bijection + exhaustion" uxmssAllOk
    check "missing counter -> none" ((sfLeafSelect ⟨#[FXMSS_SHAPE_UNBALANCED, 255]⟩ none).isNone)
    -- BXMSS depths 1..6: counters 0..2^d-1 valid and distinct; 2^d is none
    let mut bxmssAllOk := true
    for d in [1:7] do
      let sf : ByteArray := ⟨#[FXMSS_SHAPE_BALANCED, d.toUInt8]⟩
      let cap := 1 <<< d
      for c in [0:cap] do
        if sfLeafSelect sf (some c.toUInt64) != some (c.toUInt64, (FXMSS_HEIGHT - d).toUInt8) then
          bxmssAllOk := false
      if (sfLeafSelect sf (some cap.toUInt64)).isSome then bxmssAllOk := false
    check "BXMSS depths 1..6 exact selection + exhaustion" bxmssAllOk
    -- BXMSS depth 64 accepts full UInt64 range including max
    let b64 : ByteArray := ⟨#[FXMSS_SHAPE_BALANCED, 64]⟩
    check "BXMSS-64 ctr=0" (sfLeafSelect b64 (some 0) == some (0, 191))
    check "BXMSS-64 ctr=maxU64" (sfLeafSelect b64 (some 0xFFFFFFFFFFFFFFFF) == some (0xFFFFFFFFFFFFFFFF, 191))
    check "invalid depth 0 rejected" ((sfLeafSelect ⟨#[0, 0]⟩ (some 0)).isNone && (sfLeafSelect ⟨#[1, 0]⟩ (some 0)).isNone)
    check "invalid BXMSS depth 65 rejected" ((sfLeafSelect ⟨#[1, 65]⟩ (some 0)).isNone)
    check "invalid shape 2 rejected" ((sfLeafSelect ⟨#[2, 3]⟩ (some 0)).isNone)

  runTest "official and extra keygen vectors" do
    let arr ← getArr vecJson "keygen"
    check "keygen vector count == 8" (arr.size == 8)
    for item in arr do
      let name := jStr item "name"
      let seed := hx (jStr item "seed")
      let sf := hx (jStr item "structure")
      let expSk := hx (jStr item "seckey")
      let expPk := hx (jStr item "pubkey")
      match keygen seed sf with
      | .ok (sk, pk) =>
        check s!"keygen {name} seckey exact" (sk == expSk)
        check s!"keygen {name} pubkey exact" (pk == expPk)
        check s!"keygen {name} pubkeyFromSeckey" (pubkeyFromSeckey sk == pk)
      | .error e =>
        check s!"keygen {name} succeeded (got {e.name})" false
    -- Keygen error cases
    let seed48 := replicateByte 0x42 48
    check "keygen refuses seed len 47" (failsWith (keygen (replicateByte 0x42 47) ⟨#[0, 3]⟩) (.invalidSeedLength 47))
    check "keygen refuses seed len 49" (failsWith (keygen (replicateByte 0x42 49) ⟨#[0, 3]⟩) (.invalidSeedLength 49))
    check "keygen refuses UXMSS depth 0" (failsWith (keygen seed48 ⟨#[0, 0]⟩) .invalidFxmssStructure)
    check "keygen refuses BXMSS depth 0" (failsWith (keygen seed48 ⟨#[1, 0]⟩) .invalidFxmssStructure)
    check "keygen refuses BXMSS depth 65" (failsWith (keygen seed48 ⟨#[1, 65]⟩) .invalidFxmssStructure)
    check "keygen refuses shape 2" (failsWith (keygen seed48 ⟨#[2, 3]⟩) .invalidFxmssStructure)
    check "keygen refuses 1-byte sfStructure" (failsWith (keygen seed48 ⟨#[0]⟩) .invalidFxmssStructure)

  runTest "valid signature vectors (verify all + sign parity)" do
    let arr ← getArr vecJson "validSignatures"
    check "valid signature vector count == 14" (arr.size == 14)
    for item in arr do
      let name := jStr item "name"
      let sk := hx (jStr item "seckey")
      let pk := hx (jStr item "pubkey")
      let msg := hx (jStr item "message")
      let ctx := hx (jStr item "ctx")
      let optRand := (jOptStr item "optRand").map hx
      let stateCtr := (jOptNat item "stateCtr").map Nat.toUInt64
      let expSig := hx (jStr item "signature")
      check s!"pubkeyFromSeckey {name}" (pubkeyFromSeckey sk == pk)
      check s!"verify {name}" (verify msg expSig ctx pk)
      -- Re-sign all stateful vectors and official/hedged stateless vectors and check byte-for-byte parity
      let isStateless := (expSig[0]?.getD 0) == FXMSS_HEIGHT_U8
      let shouldSign := !isStateless || jBool item "official" || optRand.isSome
      if shouldSign then
        match sign msg ctx sk stateCtr optRand with
        | .ok sig =>
          check s!"sign byte-exact {name}" (sig == expSig)
        | .error e =>
          check s!"sign {name} succeeded (got {e.name})" false

  runTest "invalid and tampered signature vectors" do
    let arr ← getArr vecJson "invalidSignatures"
    check "invalid signature vector count == 29" (arr.size == 29)
    for item in arr do
      let name := jStr item "name"
      let msg := hx (jStr item "message")
      let ctx := hx (jStr item "ctx")
      let pk := hx (jStr item "pubkey")
      let sig := hx (jStr item "signature")
      check s!"reject {name}" (!verify msg sig ctx pk)

  runTest "sign error handling and full UXMSS/BXMSS budget roundtrip" do
    let kgArr ← getArr vecJson "keygen"
    let some u3 := kgArr.find? (fun j => jStr j "name" == "uxmss-3-extra")
      | throw "missing uxmss-3-extra vector"
    let sk := hx (jStr u3 "seckey")
    let pk := hx (jStr u3 "pubkey")
    let sf := hx (jStr u3 "structure")
    let msg := "roundtrip-message".toUTF8
    -- Sign errors
    check "sign rejects ctx > 255 (stateful)" (failsWith (sign msg (replicateByte 0x61 256) sk (some 0)) .contextTooLong)
    check "sign rejects ctx > 255 (stateless)" (failsWith (sign msg (replicateByte 0x61 256) sk none) .contextTooLong)
    check "sign rejects seckey len 81" (failsWith (sign msg ByteArray.empty (sk.extract 0 81) (some 0)) (.invalidSeckeyLength 81))
    check "sign rejects optRand len 15" (failsWith (sign msg ByteArray.empty sk none (some (replicateByte 1 15))) (.invalidOptRandLength 15))
    let badSk (shape depth : UInt8) : ByteArray := sk.extract 0 64 ++ ⟨#[shape, depth]⟩ ++ sk.extract 66 82
    check "sign rejects bad structure (stateful)" (failsWith (sign msg ByteArray.empty (badSk 0 0) (some 0)) .invalidFxmssStructure)
    check "sign rejects bad structure (stateless)" (failsWith (sign msg ByteArray.empty (badSk 2 3) none) .invalidFxmssStructure)
    check "sign rejects BXMSS depth 65" (failsWith (sign msg ByteArray.empty (badSk 1 65) (some 0)) .invalidFxmssStructure)
    -- Exhaust all 4 UXMSS-3 stateful slots and verify exact sizes
    for ctr in [0:4] do
      match sign msg "ctx-rt".toUTF8 sk (some ctr.toUInt64) with
      | .ok sig =>
        check s!"uxmss-3 ctr {ctr} verifies" (verify msg sig "ctx-rt".toUTF8 pk)
        check s!"uxmss-3 ctr {ctr} exact size" (some sig.size == statefulSigSize sf ctr.toUInt64)
        check s!"uxmss-3 ctr {ctr} wrong ctx rejected" (!verify msg sig ByteArray.empty pk)
      | .error e =>
        check s!"uxmss-3 ctr {ctr} sign (got {e.name})" false
    -- BXMSS-3 stateful slots 0, 3, 7
    let some b3 := kgArr.find? (fun j => jStr j "name" == "bxmss-3-extra")
      | throw "missing bxmss-3-extra vector"
    let bsk := hx (jStr b3 "seckey")
    let bpk := hx (jStr b3 "pubkey")
    let bsf := hx (jStr b3 "structure")
    for ctr in #[0, 3, 7] do
      match sign msg ByteArray.empty bsk (some ctr.toUInt64) with
      | .ok sig =>
        check s!"bxmss-3 ctr {ctr} verifies" (verify msg sig ByteArray.empty bpk)
        check s!"bxmss-3 ctr {ctr} exact size" (some sig.size == statefulSigSize bsf ctr.toUInt64)
        check s!"bxmss-3 ctr {ctr} rejected under uxmss-3 pk" (!verify msg sig ByteArray.empty pk)
      | .error e =>
        check s!"bxmss-3 ctr {ctr} sign (got {e.name})" false

  runTest "State store-then-sign counter machine and lattice merge" do
    let kgArr ← getArr vecJson "keygen"
    let some u3 := kgArr.find? (fun j => jStr j "name" == "uxmss-3-extra")
      | throw "missing uxmss-3-extra vector"
    let sk := hx (jStr u3 "seckey")
    let pk := hx (jStr u3 "pubkey")
    let sf := hx (jStr u3 "structure")
    -- Registration validation
    check "register rejects bad pubkey len" (failsWith (KeyState.register (pk.extract 0 47) sf) (.invalidPubkeyLength 47))
    check "register rejects bad structure" (failsWith (KeyState.register pk ⟨#[0, 0]⟩) .invalidFxmssStructure)
    let st0 ← needE "register uxmss-3" ShrincsError.name (KeyState.register pk sf)
    check "initial nextCounter == some 0" (st0.nextCounter == some 0 && !st0.exhausted)
    -- Reserve all 4 slots of UXMSS-3: 0 -> 1 -> 2 -> 3 -> exhausted
    let (st1, c0) := st0.reserveNext
    check "reserve 0 advances to active 1 before signing" (c0 == some 0 && st1.nextCounter == some 1 && !st1.exhausted)
    let (st2, c1) := st1.reserveNext
    check "reserve 1 advances to active 2" (c1 == some 1 && st2.nextCounter == some 2 && !st2.exhausted)
    let (st3, c2) := st2.reserveNext
    check "reserve 2 advances to active 3" (c2 == some 2 && st3.nextCounter == some 3 && !st3.exhausted)
    let (st4, c3) := st3.reserveNext
    check "reserve 3 (last leaf) marks exhausted BEFORE signing" (c3 == some 3 && st4.nextCounter == none && st4.exhausted)
    let (st5, c4) := st4.reserveNext
    check "reserve after exhaustion returns none (stateless)" (c4 == none && st5 == st4 && st5.exhausted)
    -- Sign with reserved counters 0 and 3
    match sign "m0".toUTF8 ByteArray.empty sk c0, sign "m3".toUTF8 ByteArray.empty sk c3 with
    | .ok s0, .ok s3 =>
      check "store-then-sign c0 verifies" (verify "m0".toUTF8 s0 ByteArray.empty pk)
      check "store-then-sign c3 verifies" (verify "m3".toUTF8 s3 ByteArray.empty pk)
    | _, _ => check "store-then-sign signing succeeded" false
    -- BXMSS depth 64 UInt64 overflow protection
    let b64State : KeyState := { pubkey := pk, sfStructure := ⟨#[FXMSS_SHAPE_BALANCED, 64]⟩, counter := .active 0xFFFFFFFFFFFFFFFF }
    let (b64Next, b64Res) := b64State.reserveNext
    check "BXMSS-64 max UInt64 reserves max and marks exhausted (no wrap)"
      (b64Res == some 0xFFFFFFFFFFFFFFFF && b64Next.exhausted && b64Next.nextCounter == none)
    let (b64After, b64Res2) := b64Next.reserveNext
    check "BXMSS-64 after max returns none" (b64Res2 == none && b64After.exhausted)
    -- Merge semilattice properties
    let m12 := KeyState.merge st1 st2
    let m21 := KeyState.merge st2 st1
    check "merge takes max and is commutative" (m12 == st2 && m12 == m21)
    let mEx := KeyState.merge st1 st4
    let mExRev := KeyState.merge st4 st1
    check "exhaustion dominates all counters in merge" (mEx.exhausted && mEx == mExRev && mEx.nextCounter == none)
    check "markExhausted is permanent" (KeyState.merge st2 (st0.markExhausted) |>.exhausted)
    -- Conflicting sfStructure fails safe to exhausted and stays commutative
    let altKey : KeyState := { pubkey := pk, sfStructure := ⟨#[FXMSS_SHAPE_BALANCED, 3]⟩, counter := .active 0 }
    let conflict1 := KeyState.merge st1 altKey
    let conflict2 := KeyState.merge altKey st1
    check "sfStructure conflict fails safe to exhausted symmetrically"
      (conflict1.exhausted && conflict1 == conflict2)
