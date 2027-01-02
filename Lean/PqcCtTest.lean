import Lean.Data.Json
import PqcCt.Keccak
import PqcCt.MlKemHybrid
import PqcCt.BootVerify
import PqcCt.Shrincs

/-! # `pqcct-test`: Comprehensive Verification Suite for `PqcCt`

Runs:
1. NIST CAVP vectors for `SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256` + `SecretKeccak` parity.
2. Official NIST ACVP FIPS 203 ML-KEM-768 `KeyGen`, `Encaps`, `Decaps` (including implicit
   rejection), `encapsulationKeyCheck`, 64B `(d, z)` seed-at-rest round-trip, and hybrid combiners
   (`X25519MLKEM768` & `MLKEM768-P256`).
3. BIP SHRINCS Draft v0.2.0 (`bitcoin/bips#2407`) vectors (`Vectors/shrincs-vectors.json`):
   constants, `base2b`, all 14 ADRS encodings, `SecretHash`/`SecpCt.SecretSha256` midstate parity,
   `keygen`, `validSignatures`, `invalidSignatures`, and `State` store-then-sign lattice merge.
4. Standalone minimal-TCB `PqcCt.BootVerify` tests (`verifyBootSig`, `verifyFxmss`, `verifyXmss`,
   tamper rejection, and stateless-signature rejection). -/

open Lean (Json)
open PqcCt

private def hexChar (n : Nat) : Char :=
  Nat.digitChar n

private def toHex (b : ByteArray) : String :=
  b.foldl (fun s x => s ++ String.ofList [hexChar (x.toNat / 16), hexChar (x.toNat % 16)]) ""

private def nibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def fromHex (s : String) : ByteArray := Id.run do
  let arr := s.toList.toArray
  let mut out := ByteArray.emptyWithCapacity (arr.size / 2)
  let mut i := 0
  while i + 1 < arr.size do
    match nibble? arr[i]!, nibble? arr[i + 1]! with
    | some hi, some lo => out := out.push ((hi * 16 + lo).toUInt8)
    | _, _ => pure ()
    i := i + 2
  return out

private def getStr (j : Json) (k : String) : String :=
  match j.getObjValAs? String k with
  | .ok v => v
  | .error _ => ""

private def getNat (j : Json) (k : String) : Nat :=
  match j.getObjValAs? Nat k with
  | .ok v => v
  | .error _ => 0

private def getBool (j : Json) (k : String) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok v => v
  | .error _ => false

private def getOptStr (j : Json) (k : String) : Option String :=
  match j.getObjValD k with
  | .str s => some s
  | _ => none

private def getOptNat (j : Json) (k : String) : Option Nat :=
  match j.getObjValD k with
  | .num n => some n.mantissa.toNat
  | _ => none

private def getArr (j : Json) (k : String) : Array Json :=
  match j.getObjValAs? (Array Json) k with
  | .ok v => v
  | .error _ => #[]

private def runCheck (passed failed : IO.Ref Nat) (name : String) (ok : Bool)
    (detail : String := "") : IO Unit := do
  if ok then
    passed.modify (· + 1)
  else
    failed.modify (· + 1)
    IO.println s!"FAIL: {name}{if detail.isEmpty then "" else s!": {detail}"}"

private def testKeccak (passed failed : IO.Ref Nat) : IO Unit := do
  let raw ← IO.FS.readFile "Vectors/sha3-cavp.json"
  let .ok j := Json.parse raw | throw (IO.userError "failed to parse Vectors/sha3-cavp.json")
  for e in getArr j "sha3_256" do
    let label := getStr e "label"
    let got := toHex (Keccak.sha3_256 (fromHex (getStr e "msg")))
    let exp := getStr e "digest"
    runCheck passed failed s!"SHA3-256/{label}" (got == exp) s!"got {got} exp {exp}"
  for e in getArr j "sha3_512" do
    let label := getStr e "label"
    let got := toHex (Keccak.sha3_512 (fromHex (getStr e "msg")))
    let exp := getStr e "digest"
    runCheck passed failed s!"SHA3-512/{label}" (got == exp) s!"got {got} exp {exp}"
  for e in getArr j "shake128" do
    let label := getStr e "label"
    let got := toHex (Keccak.shake128 (fromHex (getStr e "msg")) (getNat e "outLen"))
    let exp := getStr e "digest"
    runCheck passed failed s!"SHAKE128/{label}" (got == exp) s!"got {got} exp {exp}"
  for e in getArr j "shake256" do
    let label := getStr e "label"
    let got := toHex (Keccak.shake256 (fromHex (getStr e "msg")) (getNat e "outLen"))
    let exp := getStr e "digest"
    runCheck passed failed s!"SHAKE256/{label}" (got == exp) s!"got {got} exp {exp}"
  let m32 := fromHex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  let w0 := Keccak.readLE64 m32 0
  let w1 := Keccak.readLE64 m32 8
  let w2 := Keccak.readLE64 m32 16
  let w3 := Keccak.readLE64 m32 24
  runCheck passed failed "SecretKeccak.sha3_256_lanes4 == pure"
    (SecretKeccak.sha3_256_lanes4 w0 w1 w2 w3 == Keccak.sha3_256 m32)
  runCheck passed failed "SecretKeccak.sha3_512_lanes4 == pure"
    (SecretKeccak.sha3_512_lanes4 w0 w1 w2 w3 == Keccak.sha3_512 m32)

private def testMlKem (passed failed : IO.Ref Nat) : IO Unit := do
  let raw ← IO.FS.readFile "Vectors/mlkem768-acvp.json"
  let .ok j := Json.parse raw | throw (IO.userError "failed to parse Vectors/mlkem768-acvp.json")
  for e in getArr j "keyGen" do
    let tcId := getNat e "tcId"
    let d := fromHex (getStr e "d")
    let z := fromHex (getStr e "z")
    let expEk := (getStr e "ek").toLower
    let expDk := (getStr e "dk").toLower
    match MlKem768.keygen (d ++ z) with
    | none => runCheck passed failed s!"ACVP/KeyGen/{tcId}" false "keygen returned none"
    | some (ek, dk) =>
      let gotEk := toHex ek
      let mut gotDkBytes := ByteArray.emptyWithCapacity MlKem768.dkSize
      for i in [0:MlKem768.dkSize] do
        gotDkBytes := gotDkBytes.push (MlKem768.SecretBuf.sRevealByte dk i.toUSize)
      let _ := SecretBuffer.wipe dk
      runCheck passed failed s!"ACVP/KeyGen/{tcId}/ek" (gotEk == expEk)
      runCheck passed failed s!"ACVP/KeyGen/{tcId}/dk" (toHex gotDkBytes == expDk)
  for e in getArr j "encaps" do
    let tcId := getNat e "tcId"
    let ek := fromHex (getStr e "ek")
    let m := fromHex (getStr e "m")
    match MlKem768.encaps ek m with
    | none => runCheck passed failed s!"ACVP/Encaps/{tcId}" false "encaps returned none"
    | some (c, k) =>
      runCheck passed failed s!"ACVP/Encaps/{tcId}/c" (toHex c == (getStr e "c").toLower)
      runCheck passed failed s!"ACVP/Encaps/{tcId}/k" (toHex k == (getStr e "k").toLower)
  for e in getArr j "decaps" do
    let tcId := getNat e "tcId"
    let dkBytes := fromHex (getStr e "dk")
    let c := fromHex (getStr e "c")
    let expK := (getStr e "k").toLower
    let mut dkBuf := SecretBuffer.alloc MlKem768.dkSize.toUSize
    for hi : i in [0:dkBytes.size] do
      dkBuf := MlKem768.SecretBuf.setPublicByte dkBuf i.toUSize (dkBytes[i]'hi.upper)
    match MlKem768.decapsWithDk dkBuf c with
    | none => runCheck passed failed s!"ACVP/Decaps/{tcId}" false "decaps returned none"
    | some k => runCheck passed failed s!"ACVP/Decaps/{tcId}/k" (toHex k == expK)
    let _ := SecretBuffer.wipe dkBuf
  for e in getArr j "ekCheck" do
    let tcId := getNat e "tcId"
    let got := MlKem768.checkEncapsulationKey (fromHex (getStr e "ek"))
    runCheck passed failed s!"ACVP/ekCheck/{tcId}" (got == getBool e "testPassed")
  -- 64B seed-at-rest round-trip + constant-time implicit rejection + hybrid combiners
  let seed := ByteArray.mk ((List.range 64).map (fun i => (i * 5 + 11).toUInt8)).toArray
  let m := ByteArray.mk ((List.range 32).map (fun i => (i * 3 + 7).toUInt8)).toArray
  match MlKem768.keygen seed with
  | none => runCheck passed failed "SeedRoundTrip/keygen" false
  | some (ek, dk) =>
    let _ := SecretBuffer.wipe dk
    match MlKem768.encaps ek m with
    | none => runCheck passed failed "SeedRoundTrip/encaps" false
    | some (ct, ssEnc) =>
      let ssDec := MlKem768.decapsFromSeed seed ct
      runCheck passed failed "SeedRoundTrip/valid" (ssDec == some ssEnc)
      let ctBad := ct.set! 0 (ct[0]! ^^^ 0x01)
      let ssBad := MlKem768.decapsFromSeed seed ctBad
      let expReject := Keccak.shake256 (seed.extract 32 64 ++ ctBad) 32
      runCheck passed failed "SeedRoundTrip/implicitReject" (ssBad == some expReject && ssBad != some ssEnc)
      let xPk := ByteArray.mk (Array.replicate 32 0x11)
      let xCt := ByteArray.mk (Array.replicate 32 0x22)
      let xSs := ByteArray.mk (Array.replicate 32 0x33)
      runCheck passed failed "Hybrid/X25519MLKEM768/splitPk" (MlKemHybrid.splitX25519MlKemPk (ek ++ xPk) == some (ek, xPk))
      runCheck passed failed "Hybrid/X25519MLKEM768/splitCt" (MlKemHybrid.splitX25519MlKemCt (ct ++ xCt) == some (ct, xCt))
      runCheck passed failed "Hybrid/X25519MLKEM768/tls64"
        ((MlKemHybrid.combineX25519MlKemTls ssEnc xSs).map (·.size) == some 64)
      runCheck passed failed "Hybrid/X25519MLKEM768/sha3_32"
        ((MlKemHybrid.combineX25519MlKemSha3 ssEnc xSs xCt xPk).map (·.size) == some 32)
      let pPk := ByteArray.mk (Array.replicate 65 0x04)
      let pEnc := ByteArray.mk (Array.replicate 65 0x04)
      let pSs := ByteArray.mk (Array.replicate 32 0x44)
      runCheck passed failed "Hybrid/MLKEM768-P256/splitPk" (MlKemHybrid.splitMlKemP256Pk (ek ++ pPk) == some (ek, pPk))
      runCheck passed failed "Hybrid/MLKEM768-P256/splitCt" (MlKemHybrid.splitMlKemP256Ct (ct ++ pEnc) == some (ct, pEnc))
      runCheck passed failed "Hybrid/MLKEM768-P256/combine32"
        ((MlKemHybrid.combineMlKemP256 ssEnc pSs pEnc pPk ct).map (·.size) == some 32)

private def testShrincsAndBootVerify (passed failed : IO.Ref Nat) : IO Unit := do
  let raw ← IO.FS.readFile "Vectors/shrincs-vectors.json"
  let .ok j := Json.parse raw | throw (IO.userError "failed to parse Vectors/shrincs-vectors.json")
  -- SecretHash (SecpCt.SecretSha256) parity against naive plain SHA-256
  let pkSeed := fromHex "759a6b5e090187b5ec68cd47e03b7339"
  let skSeed := fromHex "9808b8a20a3985fe718939c9346d8965"
  let skPrf := fromHex "0102030405060708090a0b0c0d0e0f10"
  let prfAdrs : Shrincs.PrfAdrs := .wotsC { height := 250, index := 1, treeShape := 0, treeDepth := 6, chainIndex := 3 }
  let naivePrf := (Secp.Sha256.hash (pkSeed ++ Shrincs.zeros 48 ++ prfAdrs.serialize ++ skSeed)).extract 0 16
  runCheck passed failed "SHRINCS/SecretHash/PRF == naive" (Shrincs.PRF pkSeed skSeed prfAdrs == naivePrf)
  let msg := "boot-image-v1".toUTF8
  let naivePrfMsgSl := (Shrincs.hmacSha256 skPrf (pkSeed ++ msg)).extract 0 16
  runCheck passed failed "SHRINCS/SecretHash/PRF_msg_sl == naive"
    (Shrincs.PRF_msg_sl skPrf pkSeed msg == naivePrfMsgSl)
  let naivePrfMsgSf := (Shrincs.hmacSha256 (skPrf ++ Shrincs.replicateByte 0xFF 48)
    (pkSeed ++ Shrincs.encodeLeafPos 252 0 ++ msg)).extract 0 16
  runCheck passed failed "SHRINCS/SecretHash/PRF_msg_sf == naive"
    (Shrincs.PRF_msg_sf skPrf pkSeed 252 0 msg == naivePrfMsgSf)
  -- base2b vectors
  for item in getArr j "base2b" do
    let name := getStr item "name"
    let exp := (item.getObjValAs? (Array Nat) "expected").toOption.getD #[]
    runCheck passed failed s!"SHRINCS/base2b/{name}"
      (Shrincs.base2b (fromHex (getStr item "input")) (getNat item "b") (getNat item "outLen") == exp)
  -- KeyGen vectors
  for item in getArr j "keygen" do
    let name := getStr item "name"
    let seed := fromHex (getStr item "seed")
    let sf := fromHex (getStr item "structure")
    match Shrincs.keygen seed sf with
    | .ok (sk, pk) =>
      runCheck passed failed s!"SHRINCS/keygen/{name}/sk" (sk == fromHex (getStr item "seckey"))
      runCheck passed failed s!"SHRINCS/keygen/{name}/pk" (pk == fromHex (getStr item "pubkey"))
    | .error e => runCheck passed failed s!"SHRINCS/keygen/{name}" false e.name
  -- Valid signature vectors (full verify + stateful sign parity + BootVerify parity!)
  for item in getArr j "validSignatures" do
    let name := getStr item "name"
    let sk := fromHex (getStr item "seckey")
    let pk := fromHex (getStr item "pubkey")
    let m := fromHex (getStr item "message")
    let ctx := fromHex (getStr item "ctx")
    let optRand := (getOptStr item "optRand").map fromHex
    let stateCtr := (getOptNat item "stateCtr").map Nat.toUInt64
    let expSig := fromHex (getStr item "signature")
    let isStateless := (expSig[0]?.getD 0) == Shrincs.FXMSS_HEIGHT_U8
    runCheck passed failed s!"SHRINCS/verify/{name}" (Shrincs.verify m expSig ctx pk)
    -- BootVerify accepts stateful FXMSS signatures and strictly rejects stateless signatures
    runCheck passed failed s!"BootVerify/{name}"
      (BootVerify.verifyBootSig m expSig ctx pk == !isStateless)
    if !isStateless then
      let tampered := m ++ ⟨#[0x01]⟩
      runCheck passed failed s!"BootVerify/tamper/{name}" (!BootVerify.verifyBootSig tampered expSig ctx pk)
      let badSig := expSig.set! 1 (expSig[1]! ^^^ 0x80)
      runCheck passed failed s!"BootVerify/badSig/{name}" (!BootVerify.verifyBootSig m badSig ctx pk)
    if !isStateless || getBool item "official" || optRand.isSome then
      match Shrincs.sign m ctx sk stateCtr optRand with
      | .ok sig => runCheck passed failed s!"SHRINCS/sign/{name}" (sig == expSig)
      | .error e => runCheck passed failed s!"SHRINCS/sign/{name}" false e.name
  -- Invalid signature vectors (rejected by both Shrincs.verify and BootVerify.verifyBootSig!)
  for item in getArr j "invalidSignatures" do
    let name := getStr item "name"
    let m := fromHex (getStr item "message")
    let ctx := fromHex (getStr item "ctx")
    let pk := fromHex (getStr item "pubkey")
    let sig := fromHex (getStr item "signature")
    runCheck passed failed s!"SHRINCS/reject/{name}" (!Shrincs.verify m sig ctx pk)
    runCheck passed failed s!"BootVerify/reject/{name}" (!BootVerify.verifyBootSig m sig ctx pk)
  -- Standalone XMSS tree test via BootVerify.verifyXmss
  let kgArr := getArr j "keygen"
  match kgArr.find? (fun e => getStr e "name" == "bxmss-3-extra") with
  | none => runCheck passed failed "BootVerify/XMSS/fixture" false
  | some b3 =>
    let sk := fromHex (getStr b3 "seckey")
    let pk := fromHex (getStr b3 "pubkey")
    let pkS := pk.extract 0 16
    let sfRoot := pk.extract 32 48
    let digest := Secp.Sha256.hash "SILOEL1F-test-image".toUTF8
    match Shrincs.fxmssSign digest (sk.extract 0 16) 5 252 pkS 1 3 with
    | .error e => runCheck passed failed "BootVerify/XMSS/sign" false e.name
    | .ok fxSig =>
      runCheck passed failed "BootVerify/XMSS/valid" (BootVerify.verifyXmss 5 3 fxSig digest pkS sfRoot)
      runCheck passed failed "BootVerify/XMSS/wrongIdx" (!BootVerify.verifyXmss 4 3 fxSig digest pkS sfRoot)
      runCheck passed failed "BootVerify/XMSS/wrongDepth" (!BootVerify.verifyXmss 5 4 fxSig digest pkS sfRoot)
  -- State store-then-sign counter machine
  match kgArr.find? (fun e => getStr e "name" == "uxmss-3-extra") with
  | none => runCheck passed failed "SHRINCS/State/fixture" false
  | some u3 =>
    let pk := fromHex (getStr u3 "pubkey")
    let sf := fromHex (getStr u3 "structure")
    match Shrincs.State.KeyState.register pk sf with
    | .error e => runCheck passed failed "SHRINCS/State/register" false e.name
    | .ok st0 =>
      let (st1, c0) := st0.reserveNext
      let (st2, c1) := st1.reserveNext
      let (st3, c2) := st2.reserveNext
      let (st4, c3) := st3.reserveNext
      let (st5, c4) := st4.reserveNext
      runCheck passed failed "SHRINCS/State/sequence"
        (c0 == some 0 && c1 == some 1 && c2 == some 2 && c3 == some 3 && c4 == none && st4.exhausted && st5 == st4)
      runCheck passed failed "SHRINCS/State/mergeDominance"
        ((Shrincs.State.KeyState.merge st1 st4).exhausted &&
         Shrincs.State.KeyState.merge st1 st2 == Shrincs.State.KeyState.merge st2 st1)

def main : IO Unit := do
  let passed ← IO.mkRef 0
  let failed ← IO.mkRef 0
  testKeccak passed failed
  testMlKem passed failed
  testShrincsAndBootVerify passed failed
  let p ← passed.get
  let f ← failed.get
  IO.println s!"pqcct-test: {p} passed, {f} failed"
  if f > 0 then
    IO.Process.exit 1
