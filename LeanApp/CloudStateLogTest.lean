import Winnow.Wallet.CloudStateLog
import Winnow.Wallet.CloudWalletBackup
import Winnow.Wallet.DeviceSync
import Winnow.Shrincs
import WinnowApp.Real
import WinnowApp.E2E
import Lean.Data.Json
import TestKit.Check
import TestKit.Fixtures

/-! `cloud-state-log-test`: end-to-end verification of Winnow's append-only encrypted iCloud
stateful log and BIP SHRINCS store-then-sign state protection.

Covers:
* Single-device append-only hash chain, bounded decoding, AES-256-GCM AAD sealing/opening;
* Tampering of every AAD-bound field (`version`, `network`, `walletID`, `deviceID`, `seq`, `prevHash`),
  header mismatch, ciphertext bit-flip, reordering, splicing, and CloudKit record mutation;
* End-to-end BIP SHRINCS keygen + store-then-sign counter advance + exhaustion dominance + real
  `Winnow.Shrincs.sign`/`verify` across stateful FXMSS leaves and stateless SLH-DSA fallback +
  BXMSS depth-64 `UInt64` max overflow guard;
* Store-then-sign commit failure refusal (offline CloudKit & account change block signing) and
  crash-before-sign durability (restarted controller never reuses a reserved counter);
* Multi-device deterministic replay, merge, idempotence, and missing-key tolerance;
* Rollback (peer & own stream), truncation, fork/equivocation (single-stream & cross-device merge),
  and `sfStructure` conflict detection failing safe to stateless fallback;
* Checkpoint compaction preserving `(seq, entryHash)` and all SHRINCS counter/exhaustion floors
  across pruned CloudKit history;
* Backward compatibility with v1/v2 `Lean/Vectors/cloud-backup.json`, v2 `BackupLogMeta` round-trip,
  end-to-end `CloudApp` restore preserving SHRINCS counter floors, and `shellCloudStateLogStore`
  CloudKit wire-format checks.

Run from `LeanApp/`. Exits 1 on any failure. -/

open Winnow Winnow.CloudStateLog WinnowApp Keys TestKit
open Tx (BitcoinNetwork)

def cloudOk {α} (x : Real.CloudM α) : TM α := ExceptT.mk do
  match ← x.run with
  | .ok a => pure (.ok a)
  | .error e => pure (.error e.description)

def cloudFails {α} (x : Real.CloudM α) : IO Bool := do
  return (← x.run) matches .error _

def cloudFailsWith {α} (x : Real.CloudM α) (expected : Real.CloudError) : IO Bool := do
  match ← x.run with
  | .ok _ => return false
  | .error e => return e == expected

def containsSub (haystack needle : String) : Bool := (haystack.splitOn needle).length > 1

def newKeys : IO (KeyStore IO) := do return inMemoryKeyStore (← IO.mkRef {})

def makeSeed (fill : UInt8) : ByteArray :=
  ByteArray.mk ((Array.range 48).map fun i => UInt8.ofNat ((fill.toNat + i * 7) % 256))

def makeShrincsKey (fill : UInt8) (shape depth : UInt8) : TM (ByteArray × ByteArray × ByteArray) := do
  let sf := ByteArray.mk #[shape, depth]
  match Winnow.Shrincs.keygen (makeSeed fill) sf with
  | .ok (sk, pk) => pure (sk, pk, sf)
  | .error e => throw s!"SHRINCS keygen failed: {e.name}"

def sampleAccount (id name : String) : MultisigAccountRecord :=
  { id, name, descriptor := s!"tr(desc-{id})", createdAtHeight := 42 }

def sampleSigner (id name : String) : SignerRecord :=
  { id, kind := .keys, name, keys := #["k1"], addedAt := 100.0 }

/-! ## 1. Single-device append-only hash chain, encryption, and bounded decoding -/

def singleDeviceHashChainAndBounds : TM Unit := do
  let key ← IO.getRandomBytes 32
  let wrongKey ← IO.getRandomBytes 32
  let e0 := mkGenesisEntry "signet" "deadbeef" "dev-A" 1_000 (.walletAddressAdvance 3 1)
  check "genesis has seq 0 and all-zero prevHash" (e0.seq == 0 && e0.prevHash == zeroHash && e0.entryHash.size == 32)
  let some e1 := mkNextEntry e0 2_000 (.profileRename "Vault" { time := 2_000, originator := 1 })
    | throw "mkNextEntry failed on e0"
  check "next entry increments seq and chains prevHash" (e1.seq == 1 && e1.prevHash == e0.entryHash)
  let some e2 := mkNextEntry e1 3_000 (.accountAdd (sampleAccount "acct-1" "Family") 100 none { time := 3_000, originator := 1 })
    | throw "mkNextEntry failed on e1"
  check "chain verifies cleanly from genesis"
    (match verifyChain "signet" "deadbeef" "dev-A" [e0, e1, e2] none with
     | .ok (some h) => h.seq == 2 && h.entryHash == e2.entryHash
     | _ => false)
  -- UInt64 overflow guard on mkNextEntry
  let maxEntry : StateLogEntry := { e0 with seq := 0xFFFF_FFFF_FFFF_FFFF }
  check "mkNextEntry refuses UInt64 seq overflow" ((mkNextEntry maxEntry 4_000 (.walletAddressAdvance 4 1)).isNone)
  -- Seal / encode / decode / open round-trip + secrecy
  let sealed ← match ← sealEntry key e2 with
    | .ok s => pure s
    | .error e => throw e.describe
  let wire ← match encodeSealedEntry sealed with
    | .ok b => pure b
    | .error e => throw e.describe
  check "sealed wire bytes hide plaintext event metadata"
    (!containsSub (String.fromUTF8! wire) "Family" && !containsSub (String.fromUTF8! wire) "tr(desc-acct-1)")
  let decoded ← match decodeSealedEntry wire with
    | .ok s => pure s
    | .error e => throw e.describe
  let opened ← match openEntry key decoded with
    | .ok e => pure e
    | .error e => throw e.describe
  check "seal/encode/decode/open round-trip matches exactly" (opened == e2)
  check "wrong wrapping key fails decryption" ((openEntry wrongKey decoded) matches .error (.cryptoFailed _))
  -- Bounded decoding rejections
  let oversized := ByteArray.mk (Array.replicate (maximumEntryBytes + 1) 0x20)
  check "oversized sealed entry refused" ((decodeSealedEntry oversized) matches .error (.oversized _))
  let oversizedPayload := ByteArray.mk (Array.replicate (maximumPayloadBytes + 1) 0x20)
  check "oversized plaintext entry refused" ((decodeEntry oversizedPayload) matches .error (.oversized _))
  check "invalid UTF-8 refused" ((decodeSealedEntry (ByteArray.mk #[0xFF, 0xFE])) matches .error (.decodingFailed _))
  let badGen := { sealed with seq := 0, prevHash := ByteArray.mk (Array.replicate 32 0x11) }
  check "genesis entry with non-zero prevHash refused" ((openEntry key badGen) matches .error .invalidGenesisPrevHash)
  let badNet := { sealed with network := "signet99" }
  check "unknown network refused" ((openEntry key badNet) matches .error .invalidNetwork)
  let badVer := { sealed with version := 2 }
  check "unsupported version refused" ((openEntry key badVer) matches .error .unsupportedVersion)

/-! ## 2. AAD binding & hash-chain tampering attacks -/

def aadAndHashChainTampering : TM Unit := do
  let key ← IO.getRandomBytes 32
  let nonce := ByteArray.mk (Array.replicate 12 0x42)
  let e0 := mkGenesisEntry "signet" "w1" "dev-A" 100 (.walletAddressAdvance 1 0)
  let some e1 := mkNextEntry e0 200 (.walletAddressAdvance 2 1) | throw "e1"
  let some e2 := mkNextEntry e1 300 (.walletAddressAdvance 3 2) | throw "e2"
  let s1 ← match sealEntryWithNonce key nonce e1 with | .ok s => pure s | .error e => throw e.describe
  -- Tamper every single AAD-bound field: (version, network, walletID, deviceID, seq, prevHash)
  check "tamper version fails" ((openEntry key { s1 with version := 99 }) matches .error _)
  check "tamper network fails AAD" ((openEntry key { s1 with network := "mainnet" }) matches .error (.cryptoFailed _))
  check "tamper walletID fails AAD" ((openEntry key { s1 with walletID := "w2" }) matches .error (.cryptoFailed _))
  check "tamper deviceID fails AAD" ((openEntry key { s1 with deviceID := "dev-B" }) matches .error (.cryptoFailed _))
  check "tamper seq fails AAD" ((openEntry key { s1 with seq := 2 }) matches .error (.cryptoFailed _))
  check "tamper prevHash fails AAD" ((openEntry key { s1 with prevHash := zeroHash }) matches .error (.cryptoFailed _))
  -- Tamper outer header fields bound via inner consistency
  check "tamper timestampMs fails header check" ((openEntry key { s1 with timestampMs := 999 }) matches .error .headerMismatch)
  check "tamper entryHash fails header check"
    ((openEntry key { s1 with entryHash := ByteArray.mk (Array.replicate 32 0xAA) }) matches .error .headerMismatch)
  -- Flip 1 bit in ciphertext
  let flipped := s1.ciphertext.set! 15 (s1.ciphertext[15]! ^^^ 0x01)
  check "ciphertext bit-flip fails GCM tag" ((openEntry key { s1 with ciphertext := flipped }) matches .error (.cryptoFailed _))
  -- Reordering / gap / splice attacks on chain verification
  check "reordered chain [e1, e0] rejected" ((verifyChain "signet" "w1" "dev-A" [e1, e0] none) matches .error (.brokenChain ..))
  check "gapped chain [e0, e2] rejected" ((verifyChain "signet" "w1" "dev-A" [e0, e2] none) matches .error (.brokenChain ..))
  let foreign := mkGenesisEntry "signet" "w2" "dev-A" 100 (.walletAddressAdvance 9 9)
  check "spliced foreign wallet entry rejected" ((verifyChain "signet" "w1" "dev-A" [foreign] none) matches .error (.brokenChain ..))
  let forgedHash := { e1 with timestampMs := 201 }
  check "body-modified entry rejected by hash check"
    ((verifyChain "signet" "w1" "dev-A" [e0, forgedHash] none) matches .error (.brokenChain ..))

/-! ## 3. End-to-end BIP SHRINCS store-then-sign, exhaustion dominance & UInt64 max guard -/

def shrincsStoreThenSignAndExhaustion (root : System.FilePath) : TM Unit := do
  let logCloud ← Real.MemoryStateLogStore.new
  let keys ← Real.memoryCloudKeys
  let ctl ← Real.CloudStateLogController.new logCloud.store keys
  let dir := root / "shrincs-sts"
  ctl.configure (some "signet") (some "w-shrincs") (some dir) (cloudEnabled := true)
  -- UXMSS depth 2 => exactly 3 stateful leaves (counters 0, 1, 2), then stateless SLH-DSA
  let (seckey, pubkey, sf) ← makeShrincsKey 0x11 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 2
  let regEntry ← cloudOk <| ctl.registerShrincsKey pubkey sf "primary-uxmss2"
  check "key registration appended as seq 0 locally and in CloudKit"
    (regEntry.seq == 0 && (← logCloud.count) == 1)
  let ctx := "winnow-tx".toUTF8
  let mut usedCounters : Array UInt64 := #[]
  for i in [0:3] do
    let msg := s!"tx-spend-{i}".toUTF8
    let (sig, ctr?) ← cloudOk <| ctl.signShrincsMessage seckey msg ctx
    let some ctr := ctr? | throw s!"expected stateful counter for sign #{i}"
    usedCounters := usedCounters.push ctr
    check s!"sign #{i} used stateful path (indicator < 255) and verifies"
      (sig.size > 0 && sig[0]! < Winnow.Shrincs.FXMSS_HEIGHT_U8 && Winnow.Shrincs.verify msg sig ctx pubkey)
  check "stateful counters advanced strictly 0, 1, 2" (usedCounters == #[0, 1, 2])
  let projAfter3 ← ctl.currentProjection
  let some ks3 := projAfter3.shrincsKey? pubkey | throw "missing key state after 3 signs"
  check "after final leaf (counter 2), key is already durably exhausted" (ks3.exhausted && ks3.isForcedStateless)
  -- 4th signature MUST fall back to stateless SLH-DSA and still verify!
  let msg4 := "tx-spend-stateless".toUTF8
  let (sig4, ctr4?) ← cloudOk <| ctl.signShrincsMessage seckey msg4 ctx
  check "4th signature uses stateless SLH-DSA fallback (ctr = none, indicator = 255) and verifies"
    (ctr4?.isNone && sig4.size == Winnow.Shrincs.SHRINCS_SL_SIGNATURE_SIZE &&
     sig4[0]! == Winnow.Shrincs.FXMSS_HEIGHT_U8 && Winnow.Shrincs.verify msg4 sig4 ctx pubkey)
  -- Explicit markShrincsExhausted dominates counter 0 immediately
  let (_, pubkey2, sf2) ← makeShrincsKey 0x22 Winnow.Shrincs.FXMSS_SHAPE_BALANCED 3
  discard <| cloudOk <| ctl.registerShrincsKey pubkey2 sf2 "bxmss3"
  discard <| cloudOk <| ctl.markShrincsExhausted pubkey2 "manual emergency exhaustion"
  let out2 ← cloudOk <| ctl.reserveShrincsCounter pubkey2
  check "markShrincsExhausted immediately forces stateless even at counter 0" (out2 matches .useStateless _)
  -- BXMSS depth 64 at UInt64 max: reserves UInt64.max and marks exhaustedAfter = true without wraparound
  let maxKey : ShrincsKeyState :=
    { pubkey := pubkey2, sfStructure := ByteArray.mk #[Winnow.Shrincs.FXMSS_SHAPE_BALANCED, 64],
      nextCounter := 0xFFFF_FFFF_FFFF_FFFF, exhausted := false, compromised := false }
  check "BXMSS-64 at UInt64.max reserves max and marks exhaustedAfter without wrap"
    (match maxKey.planReserve with
     | some (r, next, exh) => r == 0xFFFF_FFFF_FFFF_FFFF && exh && next.exhausted && next.planReserve.isNone
     | none => false)

/-! ## 4. Store-then-sign commit failure refusal & crash-before-sign durability -/

def commitFailureAndCrashBeforeSign (root : System.FilePath) : TM Unit := do
  let logCloud ← Real.MemoryStateLogStore.new
  let keys ← Real.memoryCloudKeys
  let dir := root / "crash-sts"
  let ctl ← Real.CloudStateLogController.new logCloud.store keys
  ctl.configure (some "signet") (some "w-crash") (some dir) (cloudEnabled := true)
  let (_, pubkey, sf) ← makeShrincsKey 0x33 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 5
  discard <| cloudOk <| ctl.registerShrincsKey pubkey sf "crash-key"
  -- 1. CloudKit offline during store-then-sign: signing MUST be refused, signFn NEVER invoked!
  logCloud.failingAppend.set true
  let signInvoked ← IO.mkRef false
  let resOffline ← (ctl.signWithStoreThenSign pubkey fun _ => do signInvoked.set true; return .ok ByteArray.empty).run
  check "CloudKit offline fails store-then-sign commit" (resOffline matches .error (.issue .offline))
  check "signFn is NEVER called when durable iCloud commit fails" (!(← signInvoked.get))
  -- Local durable advance ALREADY burned counter 0 so even when back online, counter 0 is NOT reused!
  logCloud.failingAppend.set false
  let (_, ctrAfterRecovery) ← cloudOk <| ctl.signWithStoreThenSign pubkey fun c => do
    signInvoked.set true; return .ok (ByteArray.mk #[(c.getD 99).toUInt8])
  check "after failed cloud commit, recovery skips burned counter 0 and issues counter 1"
    ((← signInvoked.get) && ctrAfterRecovery == some 1)
  -- 2. Account mismatch blocks store-then-sign (safely burning counter 2 locally so it can never be reused)
  logCloud.accountName.set "other-icloud-account"
  signInvoked.set false
  let resAcct ← (ctl.signWithStoreThenSign pubkey fun _ => do signInvoked.set true; return .ok ByteArray.empty).run
  check "account change refuses store-then-sign and never invokes signFn"
    (resAcct matches .error (.issue .accountChanged) && !(← signInvoked.get))
  logCloud.accountName.set "first-account"
  -- 3. Crash-before-sign: reserve counter 3 durably, then discard controller (simulating crash before signing)
  let r3 ← cloudOk <| ctl.reserveShrincsCounter pubkey
  check "pre-crash reservation skips burned counter 2 and commits counter 3"
    (match r3 with | .reserved 3 _ false => true | _ => false)
  -- Restart fresh controller on same wallet directory
  let restarted ← Real.CloudStateLogController.new logCloud.store keys
  restarted.configure (some "signet") (some "w-crash") (some dir) (cloudEnabled := true)
  let r4 ← cloudOk <| restarted.reserveShrincsCounter pubkey
  check "after crash-before-sign restart, next reservation advances to 4 (never reuses 3)"
    (match r4 with | .reserved 4 _ false => true | _ => false)

/-! ## 5. Multi-device deterministic replay, merge, idempotence & missing peer key -/

def multiDeviceReplayAndMerge (root : System.FilePath) : TM Unit := do
  let logCloud ← Real.MemoryStateLogStore.new
  let sharedKeys ← Real.memoryCloudKeys
  let devA ← Real.CloudStateLogController.new logCloud.store sharedKeys
  let devB ← Real.CloudStateLogController.new logCloud.store sharedKeys
  devA.configure (some "signet") (some "w-multi") (some (root / "multiA")) (cloudEnabled := true)
  devB.configure (some "signet") (some "w-multi") (some (root / "multiB")) (cloudEnabled := true)
  let (_, pubkey, sf) ← makeShrincsKey 0x44 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 6
  -- Device A registers key, reserves 0 & 1, adds account + signer + profile name
  discard <| cloudOk <| devA.registerShrincsKey pubkey sf "shared-key"
  discard <| cloudOk <| devA.reserveShrincsCounter pubkey
  discard <| cloudOk <| devA.reserveShrincsCounter pubkey
  discard <| cloudOk <| devA.appendEvent (.accountAdd (sampleAccount "a1" "Joint") 200 none { time := 10, originator := 1 }) (requireCloud := true)
  discard <| cloudOk <| devA.appendEvent (.signerAdd "02aa" (sampleSigner "s1" "Alice") { time := 11, originator := 1 }) (requireCloud := true)
  discard <| cloudOk <| devA.appendEvent (.profileRename "Treasury" { time := 12, originator := 1 }) (requireCloud := true)
  -- Device B polls A's stream
  let repB1 ← cloudOk <| devB.pollRemote
  check "Device B replays A's stream with zero alerts" (repB1.alerts.isEmpty && repB1.devicesChecked == 1 && repB1.entriesReplayed == 6)
  check "Device B sees SHRINCS floor nextCounter = 2"
    ((repB1.projection.shrincsKey? pubkey).map (·.nextCounter) == some 2)
  check "Device B receives account, signer, and profile name via Replica"
    (repB1.replicas.size == 1 &&
     repB1.replicas[0]!.accounts.any (·.name == "Joint") &&
     repB1.replicas[0]!.signers.any (·.2.name == "Alice") &&
     repB1.replicas[0]!.profileName == some ("Treasury", 12))
  -- Device B reserves next counter => MUST get 2 (never 0 or 1!)
  let resB ← cloudOk <| devB.reserveShrincsCounter pubkey
  check "Device B reserves counter 2 (never reuses A's 0 or 1)"
    (match resB with | .reserved 2 _ false => true | _ => false)
  -- Device A polls B's stream => sees nextCounter = 3
  let repA1 ← cloudOk <| devA.pollRemote
  check "Device A merges B's reservation to nextCounter = 3"
    (repA1.alerts.isEmpty && (repA1.projection.shrincsKey? pubkey).map (·.nextCounter) == some 3)
  -- Replay idempotence: polling again changes nothing
  let repA2 ← cloudOk <| devA.pollRemote
  check "repeated poll is idempotent" (repA2.alerts.isEmpty && repA2.projection == repA1.projection)
  -- Exhaustion on A dominates on B
  discard <| cloudOk <| devA.markShrincsExhausted pubkey "retired"
  let repB2 ← cloudOk <| devB.pollRemote
  check "exhaustion propagates to B and blocks stateful reservation"
    ((repB2.projection.shrincsKey? pubkey).map (·.exhausted) == some true &&
     (← cloudOk (devB.reserveShrincsCounter pubkey)) matches .useStateless _)
  -- Missing key on Device C does not crash or raise false alert
  let isolatedKeys ← Real.memoryCloudKeys
  let devC ← Real.CloudStateLogController.new logCloud.store isolatedKeys
  devC.configure (some "signet") (some "w-multi") (some (root / "multiC")) (cloudEnabled := true)
  discard <| cloudOk <| devC.appendEvent (.walletAddressAdvance 1 0) (requireCloud := true)
  let repA3 ← cloudOk <| devA.pollRemote
  check "peer whose wrapping key has not synced yet is counted as unreadKeysMissing without alert"
    (repA3.alerts.isEmpty && repA3.unreadKeysMissing == 1)

/-! ## 6. Rollback, truncation, fork/equivocation & conflict detection fail safe -/

def rollbackAndForkDetection (root : System.FilePath) : TM Unit := do
  -- (a) Peer rollback attack
  let cloud1 ← Real.MemoryStateLogStore.new
  let keys1 ← Real.memoryCloudKeys
  let devA ← Real.CloudStateLogController.new cloud1.store keys1
  let devB ← Real.CloudStateLogController.new cloud1.store keys1
  devA.configure (some "signet") (some "w-rb") (some (root / "rbA")) (cloudEnabled := true)
  devB.configure (some "signet") (some "w-rb") (some (root / "rbB")) (cloudEnabled := true)
  let (_, pubkey, sf) ← makeShrincsKey 0x55 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 5
  discard <| cloudOk <| devB.registerShrincsKey pubkey sf "rb-key"
  discard <| cloudOk <| devB.reserveShrincsCounter pubkey
  discard <| cloudOk <| devB.reserveShrincsCounter pubkey
  let some idB ← devB.currentDeviceID | throw "idB"
  let r1 ← cloudOk <| devA.pollRemote
  check "rollback setup: A observes B at seq 2" (r1.alerts.isEmpty && (r1.projection.headOf idB).map (·.seq) == some 2)
  -- Attacker rolls B's CloudKit log back to seq 0
  cloud1.rollbackDevice idB 0
  let r2 ← cloudOk <| devA.pollRemote
  check "peer rollback triggers IntegrityAlert.rollback and marks SHRINCS key compromised"
    (r2.alerts.any (· matches .rollback ..) &&
     (r2.projection.shrincsKey? pubkey).map (·.compromised) == some true)
  check "after rollback alert, Device A refuses stateful signing (forces stateless)"
    ((← cloudOk (devA.reserveShrincsCounter pubkey)) matches .useStateless _)

  -- (b) Own-stream rollback attack (single device)
  let cloud2 ← Real.MemoryStateLogStore.new
  let keys2 ← Real.memoryCloudKeys
  let solo ← Real.CloudStateLogController.new cloud2.store keys2
  solo.configure (some "signet") (some "w-ownrb") (some (root / "ownrb")) (cloudEnabled := true)
  discard <| cloudOk <| solo.registerShrincsKey pubkey sf "own-key"
  discard <| cloudOk <| solo.reserveShrincsCounter pubkey
  discard <| cloudOk <| solo.reserveShrincsCounter pubkey
  let some idSolo ← solo.currentDeviceID | throw "idSolo"
  cloud2.rollbackDevice idSolo 0
  let rOwn ← cloudOk <| solo.pollRemote
  check "own-stream rollback detected and forces stateless fallback"
    (rOwn.alerts.any (· matches .rollback ..) &&
     (← cloudOk (solo.reserveShrincsCounter pubkey)) matches .useStateless _)

  -- (c) Fork / equivocation attack (two different authentic entries at same (deviceID, seq))
  let cloud3 ← Real.MemoryStateLogStore.new
  let keys3 ← Real.memoryCloudKeys
  let obsA ← Real.CloudStateLogController.new cloud3.store keys3
  let peerB ← Real.CloudStateLogController.new cloud3.store keys3
  obsA.configure (some "signet") (some "w-fork") (some (root / "forkA")) (cloudEnabled := true)
  peerB.configure (some "signet") (some "w-fork") (some (root / "forkB")) (cloudEnabled := true)
  let e0 ← cloudOk <| peerB.registerShrincsKey pubkey sf "fork-key"
  let e1 ← cloudOk <| peerB.appendEvent (.walletAddressAdvance 5 0) (requireCloud := true)
  let some idPeerB ← peerB.currentDeviceID | throw "idPeerB"
  let _ ← cloudOk <| obsA.pollRemote
  -- Craft a validly sealed equivocating entry at seq = 1 with different event
  let keyB ← cloudOk <| keys3.load idPeerB
  let some e1Fork := mkNextEntry e0 (e1.timestampMs + 50) (.walletAddressAdvance 99 0) | throw "fork entry"
  let sealedFork ← match ← sealEntry keyB e1Fork with | .ok s => pure s | .error e => throw e.describe
  cloud3.injectEquivocation sealedFork
  let rFork ← cloudOk <| obsA.pollRemote
  check "fork/equivocation triggers IntegrityAlert.equivocation and forces stateless"
    (rFork.alerts.any (· matches .equivocation ..) &&
     (rFork.projection.shrincsKey? pubkey).map (·.compromised) == some true &&
     (← cloudOk (obsA.reserveShrincsCounter pubkey)) matches .useStateless _)

  -- (d) Stream truncation (peer stream vanished) + CloudKit ciphertext tampering
  let cloud4 ← Real.MemoryStateLogStore.new
  let keys4 ← Real.memoryCloudKeys
  let tA ← Real.CloudStateLogController.new cloud4.store keys4
  let tB ← Real.CloudStateLogController.new cloud4.store keys4
  tA.configure (some "signet") (some "w-trunc") (some (root / "truncA")) (cloudEnabled := true)
  tB.configure (some "signet") (some "w-trunc") (some (root / "truncB")) (cloudEnabled := true)
  discard <| cloudOk <| tB.registerShrincsKey pubkey sf "trunc-key"
  let some idTB ← tB.currentDeviceID | throw "idTB"
  discard <| cloudOk <| tA.pollRemote
  cloud4.dropDevice idTB
  let rTrunc ← cloudOk <| tA.pollRemote
  check "deleted peer stream triggers IntegrityAlert.truncated and marks compromised"
    (rTrunc.alerts.any (· matches .truncated ..) &&
     (rTrunc.projection.shrincsKey? pubkey).map (·.compromised) == some true)

  -- (e) CloudKit in-place record tampering caught during pollRemote
  let cloud5 ← Real.MemoryStateLogStore.new
  let keys5 ← Real.memoryCloudKeys
  let mA ← Real.CloudStateLogController.new cloud5.store keys5
  let mB ← Real.CloudStateLogController.new cloud5.store keys5
  mA.configure (some "signet") (some "w-tamp") (some (root / "tampA")) (cloudEnabled := true)
  mB.configure (some "signet") (some "w-tamp") (some (root / "tampB")) (cloudEnabled := true)
  let regB ← cloudOk <| mB.registerShrincsKey pubkey sf "tamp-key"
  let some idMB ← mB.currentDeviceID | throw "idMB"
  let rName := makeRecordName "w-tamp" idMB regB.seq
  cloud5.tamperRecord rName fun s => { s with ciphertext := s.ciphertext.set! 12 (s.ciphertext[12]! ^^^ 0xFF) }
  let rTamp ← cloudOk <| mA.pollRemote
  check "in-place CloudKit ciphertext tamper caught as brokenChain alert"
    (rTamp.alerts.any (· matches .brokenChain ..))

  -- (f) Pure merge safety: stale state cannot clear exhaustion/compromise; conflicting sfStructure fails safe
  let stale : ShrincsKeyState := { pubkey, sfStructure := sf, nextCounter := 0, exhausted := false, compromised := false }
  let exh : ShrincsKeyState := { pubkey, sfStructure := sf, nextCounter := 7, exhausted := true, compromised := false }
  let comp : ShrincsKeyState := { pubkey, sfStructure := sf, nextCounter := 3, exhausted := false, compromised := true }
  let diffSf : ShrincsKeyState := { pubkey, sfStructure := ByteArray.mk #[1, 4], nextCounter := 1, exhausted := false, compromised := false }
  check "stale merge never lowers counter or clears exhaustion"
    (let m := ShrincsKeyState.merge stale exh; m.nextCounter == 7 && m.exhausted && m == ShrincsKeyState.merge exh stale)
  check "stale merge never clears compromise"
    (let m := ShrincsKeyState.merge stale comp; m.nextCounter == 3 && m.compromised && m == ShrincsKeyState.merge comp stale)
  check "conflicting sfStructure flags compromised and commutes"
    (let m1 := ShrincsKeyState.merge stale diffSf; let m2 := ShrincsKeyState.merge diffSf stale; m1.compromised && m1 == m2)

/-! ## 7. Checkpoint compaction preserves high-water marks & SHRINCS floors -/

def checkpointCompactionPreservesFloors (root : System.FilePath) : TM Unit := do
  let logCloud ← Real.MemoryStateLogStore.new
  let sharedKeys ← Real.memoryCloudKeys
  let devA ← Real.CloudStateLogController.new logCloud.store sharedKeys
  devA.configure (some "signet") (some "w-cp") (some (root / "cpA")) (cloudEnabled := true)
  let (_, pk1, sf1) ← makeShrincsKey 0x61 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 5
  let (_, pk2, sf2) ← makeShrincsKey 0x62 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 5
  discard <| cloudOk <| devA.registerShrincsKey pk1 sf1 "key-active"
  discard <| cloudOk <| devA.reserveShrincsCounter pk1
  discard <| cloudOk <| devA.reserveShrincsCounter pk1
  discard <| cloudOk <| devA.registerShrincsKey pk2 sf2 "key-exhausted"
  discard <| cloudOk <| devA.markShrincsExhausted pk2 "retired"
  discard <| cloudOk <| devA.appendEvent (.walletAddressAdvance 11 4) (requireCloud := true)
  let some preHead ← devA.currentHead | throw "preHead"
  let cpEntry ← cloudOk <| devA.createCheckpoint
  check "checkpoint entry advances seq by +1 and chains from pre-checkpoint head"
    (cpEntry.seq == preHead.seq + 1 && cpEntry.prevHash == preHead.entryHash)
  let some idA ← devA.currentDeviceID | throw "idA"
  -- Prune ALL pre-checkpoint records from CloudKit!
  logCloud.pruneBefore idA cpEntry.seq
  check "CloudKit holds only compacted checkpoint entry" ((← logCloud.entriesForDevice idA).size == 1)
  -- Device A continues appending after compaction
  let postRes ← cloudOk <| devA.reserveShrincsCounter pk1
  check "Device A appends cleanly after compaction and issues counter 2"
    (match postRes with | .reserved 2 e false => e.seq == cpEntry.seq + 1 && e.prevHash == cpEntry.entryHash | _ => false)
  -- Brand-new Device B syncs from pruned CloudKit (starting directly at checkpoint entry!)
  let devB ← Real.CloudStateLogController.new logCloud.store sharedKeys
  devB.configure (some "signet") (some "w-cp") (some (root / "cpB")) (cloudEnabled := true)
  let repB ← cloudOk <| devB.pollRemote
  check "fresh Device B verifies & replays pruned checkpoint chain cleanly" (repB.alerts.isEmpty && repB.entriesReplayed == 2)
  check "Device B preserves pk1 nextCounter = 3, pk2 exhausted = true, and wallet indices"
    ((repB.projection.shrincsKey? pk1).map (·.nextCounter) == some 3 &&
     (repB.projection.shrincsKey? pk2).map (·.exhausted) == some true &&
     repB.projection.walletReceiveIndex == 11 &&
     repB.projection.walletChangeIndex == 4)
  let resB ← cloudOk <| devB.reserveShrincsCounter pk1
  check "Device B next reservation gets counter 3 (monotonic across compaction!)"
    (match resB with | .reserved 3 _ false => true | _ => false)

/-! ## 8. Backward compatibility (v1/v2 vectors), CloudApp restore & CloudKit shell adapter -/

def backwardCompatAndCloudAppIntegration (root : System.FilePath) : TM Unit := do
  -- (a) Existing Swift v1 & v2 backup vectors still decode identically and have stateLog = none
  let text ← IO.FS.readFile "../Lean/Vectors/cloud-backup.json"
  let j ← match Lean.Json.parse text with | .ok j => pure j | .error e => throw e
  let str (k : String) : TM String := match j.getObjValAs? String k with | .ok s => pure s | .error e => throw e
  let bundle ← match ImportBundle.decode (← str "bundle") with | .ok b => pure b | .error e => throw e.name
  let key := ofHex! (← str "key")
  let appState := ofHex! (← str "appState")
  let v1 ← need "swift v1" (CloudWalletBackup.decode (← str "v1").toUTF8)
  let v2 ← need "swift v2" (CloudWalletBackup.decode (← str "v2").toUTF8)
  check "v1 vector restores with stateLog = none"
    ((← need "v1 log" (v1.restoredStateLog key)).isNone && (← need "v1 bundle" (v1.restoredBundle key)) == bundle)
  check "v2 vector restores with stateLog = none"
    ((← need "v2 log" (v2.restoredStateLog key)).isNone && (← need "v2 bundle" (v2.restoredBundle key)) == bundle)
  let plainContents : CloudBackupContents := { bundle }
  let withApp : CloudBackupContents := { bundle, appState := some appState }
  check "v1/v2 CloudBackupContents digest unchanged byte-for-byte when stateLog = none"
    (hex plainContents.digest == (← str "digestWithoutAppState") &&
     hex withApp.digest == (← str "digestWithAppState"))
  -- (b) v2 CloudWalletBackup carrying BackupLogMeta round-trips & exposes via shared
  let (_, pk, sf) ← makeShrincsKey 0x77 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 4
  let cp : StateLogCheckpoint :=
    { compactedThroughSeq := 3
      compactedThroughHash := sha256 "head3".toUTF8
      shrincsKeys := [{ pubkey := pk, sfStructure := sf, nextCounter := 2, exhausted := false }] }
  let logMeta : BackupLogMeta :=
    { deviceID := "DEV-1", headSeq := 3, headHash := sha256 "head3".toUTF8, checkpoint := some cp }
  let withLog ← need "create withLog" (CloudWalletBackup.create bundle key (appState := some appState) (stateLog := some logMeta))
  check "v2 backup with BackupLogMeta round-trips restoredStateLog and shared.stateLog"
    ((← need "restoredStateLog" (withLog.restoredStateLog key)) == some logMeta &&
     (← need "shared" (withLog.shared key)).stateLog == some logMeta)
  check "CloudBackupContents digest changes when stateLog changes"
    (({ withApp with stateLog := some logMeta } : CloudBackupContents).digest != withApp.digest)
  -- (c) End-to-end CloudApp restore preserves SHRINCS counter floor on replacement phone!
  let cloud ← Real.MemoryCloud.new
  let sharedKeys ← Real.memoryCloudKeys
  let vars := [("WINNOW_E2E", "1"), ("WINNOW_E2E_RUN", "statelog"),
               ("WINNOW_E2E_ENTROPY", "05050505050505050505050505050505"),
               ("WINNOW_E2E_PEER", "127.0.0.1:1"), ("WINNOW_E2E_CHALLENGE", "51")]
  let .active mode := WinnowApp.E2E.resolve (fun k => vars.lookup k) | throw "e2e mode"
  let mkPhone (name : String) : TM (Backend × Real.CloudApp × String) := do
    let deps : Real.Deps := { keyStore := ← newKeys, networkParams := mode.networkParams, peerCount := 1,
                              importPeerWaitMs := 1_000, fetch := fun _ => throw (.other "offline") }
    let (b, _, app) ← Backend.realWithCloud deps (store := cloud.store) (keys := sharedKeys)
      (authenticate := fun _ => pure ()) (scheduleDelayMs := 20)
    let dir := (root / name / "signet").toString
    IO.FS.createDirAll dir
    return (b, app, dir)
  let (bA, appA, dirA) ← mkPhone "restoreLogA"
  discard <| bA.openWallet .signet dirA
  bA.cloudScene true
  let settings : Settings := { network := .signet, signet := { manualPeers := ["127.0.0.1:1"] } }
  bA.startNetworking settings
  discard <| bA.createWallet .signet dirA
  appA.configureCurrent
  discard <| cloudOk <| appA.stateLog.registerShrincsKey pk sf "phone-a-key"
  discard <| cloudOk <| appA.stateLog.reserveShrincsCounter pk
  discard <| cloudOk <| appA.stateLog.reserveShrincsCounter pk
  -- Upload backup carrying authenticated BackupLogMeta
  cloudOk <| appA.controller.update do
    let bdl ← appA.exportedBundle
    let st ← appA.cloudAppState bdl
    let lm ← appA.stateLog.backupLogMeta
    return { bundle := bdl, appState := some st.encoded, stateLog := lm }
  bA.cloudScene false
  bA.stopNetworking
  -- Replacement phone B restores from iCloud backup
  let (bB, appB, dirB) ← mkPhone "restoreLogB"
  discard <| bB.openWallet .signet dirB
  bB.discoverCloudBackups
  let some avail := (← bB.cloudStatus).available.head? | throw "phone B found no backup"
  let .restored _ _ _ ← bB.restoreCloudBackup .signet dirB avail.id | throw "restore failed"
  let resB ← cloudOk <| appB.stateLog.reserveShrincsCounter pk
  check "restored phone inherits SHRINCS counter floor (nextCounter = 2) from backup and issues 2"
    (match resB with | .reserved 2 _ false => true | _ => false)
  bB.stopNetworking
  -- (d) Shell CloudKit state-log store wire protocol verification
  let asked ← IO.mkRef (#[] : Array (String × Lean.Json))
  let script ← IO.mkRef (fun (_ : String) (_ : Lean.Json) => Lean.Json.null)
  let ask : Real.Ask := fun name args => do
    asked.modify (·.push (name, args))
    pure (Task.pure ((← script.get) name args))
  let obj := Lean.Json.mkObj
  let shellStore := Real.shellCloudStateLogStore ask
  let e0 := mkGenesisEntry "signet" "w-wire" "dev-wire" 1_700_000_000_000 (.walletAddressAdvance 1 0)
  let s0 ← match ← sealEntry key e0 with | .ok s => pure s | .error e => throw e.describe
  let s0Bytes ← match encodeSealedEntry s0 with | .ok b => pure b | .error e => throw e.describe
  let ckRec := obj [
    ("name", Lean.Json.str s0.recordName),
    ("type", Lean.Json.str Real.cloudStateLogRecordType),
    ("fields", obj [
      ("network", "signet"),
      ("walletID", "w-wire"),
      ("deviceID", "dev-wire"),
      ("seq", (0 : Nat)),
      ("prevHash", Lean.Json.str (hex s0.prevHash)),
      ("entryHash", Lean.Json.str (hex s0.entryHash)),
      ("savedAt", obj [("date", Lean.toJson (1_700_000_000.0 : Float))])
    ])
  ]
  script.set fun name _ => match name with
    | "cloudkit.account" => obj [("status", "available"), ("user", "_u")]
    | "cloudkit.save" => obj [("ok", true), ("record", ckRec)]
    | "cloudkit.query" => obj [("records", Lean.Json.arr #[ckRec]), ("more", false)]
    | "cloudkit.load" => obj [("record", ckRec), ("asset", Lean.Json.str (hex s0Bytes))]
    | _ => Lean.Json.null
  cloudOk <| shellStore.append s0 "_u"
  check "shellCloudStateLogStore.append sends WalletStateLogEntry with payload asset"
    ((← asked.get).any fun (n, args) => n == "cloudkit.save" &&
      (args.getObjValAs? String "type").toOption == some Real.cloudStateLogRecordType &&
      (args.getObjValAs? String "assetField").toOption == some "payload")
  let listed ← cloudOk <| shellStore.list "signet" "w-wire"
  check "shellCloudStateLogStore.list parses WalletStateLogEntry records"
    (listed.size == 1 && listed[0]!.recordName == s0.recordName && listed[0]!.seq == 0)
  -- seq >= 2^64 must be ignored rather than wrapping UInt64
  let overflowRec := obj [
    ("name", Lean.Json.str "log-w-wire-dev-wire-overflow"),
    ("type", Lean.Json.str Real.cloudStateLogRecordType),
    ("fields", obj [
      ("network", "signet"),
      ("walletID", "w-wire"),
      ("deviceID", "dev-wire"),
      ("seq", "18446744073709551616"),
      ("prevHash", Lean.Json.str (hex s0.prevHash)),
      ("entryHash", Lean.Json.str (hex s0.entryHash)),
      ("savedAt", obj [("date", Lean.toJson (1_700_000_000.0 : Float))])
    ])
  ]
  script.set fun name _ => match name with
    | "cloudkit.account" => obj [("status", "available"), ("user", "_u")]
    | "cloudkit.query" => obj [("records", Lean.Json.arr #[overflowRec]), ("more", false)]
    | _ => Lean.Json.null
  check "shellCloudStateLogStore.list rejects seq >= 2^64 without UInt64 wraparound"
    ((← cloudOk <| shellStore.list "signet" "w-wire").isEmpty)
  script.set fun name _ => match name with
    | "cloudkit.account" => obj [("status", "available"), ("user", "_u")]
    | "cloudkit.load" => obj [("record", ckRec), ("asset", Lean.Json.str (hex s0Bytes))]
    | _ => Lean.Json.null
  let loaded ← cloudOk <| shellStore.load s0.recordName "_u"
  check "shellCloudStateLogStore.load round-trips SealedLogEntry" (loaded == s0)
  check "shellCloudStateLogStore.append refuses wrong account"
    (← cloudFailsWith (shellStore.append s0 "_other") (.issue .accountChanged))

/-! ## 9. Security hardening tests (corrupt local state, checkpoint fork, lagging backup, offline restore) -/

def verifierSecurityHardeningTests (root : System.FilePath) : TM Unit := do
  let (_, pk, sf) ← makeShrincsKey 0x88 Winnow.Shrincs.FXMSS_SHAPE_UNBALANCED 5
  -- (a) Corrupted cloud-state-log.json fails safe and is NEVER silently wiped
  let cloud1 ← Real.MemoryStateLogStore.new
  let keys1 ← Real.memoryCloudKeys
  let corruptDir := root / "corrupt-state"
  let ctl1 ← Real.CloudStateLogController.new cloud1.store keys1
  ctl1.configure (some "signet") (some "w-corrupt") (some corruptDir) (cloudEnabled := true)
  discard <| cloudOk <| ctl1.registerShrincsKey pk sf "corrupt-key"
  IO.FS.writeFile (corruptDir / Real.LocalStateLogFile.fileName) "{not valid json"
  check "corrupted local state file fails safe with settingsUnreadable on reserve"
    (← cloudFailsWith (ctl1.reserveShrincsCounter pk) (.issue .settingsUnreadable))
  check "corrupted local state file was NOT wiped or overwritten"
    ((← IO.FS.readFile (corruptDir / Real.LocalStateLogFile.fileName)) == "{not valid json")
  -- (b) Checkpoint-hidden equivocation at first.seq == obs.seq + 1 with wrong prevHash
  let e0 := mkGenesisEntry "signet" "w-cpfork" "dev-F" 100 (.shrincsKeyRegister pk sf "k")
  let some e1a := mkNextEntry e0 200 (.walletAddressAdvance 1 0) | throw "e1a"
  let some e1b := mkNextEntry e0 201 (.walletAddressAdvance 2 0) | throw "e1b"
  let cpFork : StateLogCheckpoint :=
    { compactedThroughSeq := e1b.seq, compactedThroughHash := e1b.entryHash, knownHeads := [] }
  let some e2Fork := mkNextEntry e1b 300 (.checkpoint cpFork) | throw "e2Fork"
  check "checkpoint at obs.seq + 1 with forked prevHash is caught as equivocation"
    ((verifyChain "signet" "w-cpfork" "dev-F" [e2Fork] (some e1a.head)) matches .error (.equivocation ..))
  -- (c) Lagging BackupLogMeta causes NO false rollback; live rollback behind BackupLogMeta IS caught
  let some e2a := mkNextEntry e1a 300 (.walletAddressAdvance 3 0) | throw "e2a"
  let laggingMeta : BackupLogMeta := { deviceID := "dev-F", headSeq := e0.seq, headHash := e0.entryHash }
  let projAt2 := (StateLogProjection.empty.replayVerifiedChain "signet" "w-cpfork" "dev-F" [e0, e1a, e2a]).1
  let recLag := DeviceSync.reconcileWithStateLog "signet" "w-cpfork" projAt2 #[("dev-F", [e0, e1a, e2a])] #[laggingMeta] #[]
  check "lagging BackupLogMeta does NOT fire false rollback" (recLag.alerts.isEmpty)
  let aheadMeta : BackupLogMeta := { deviceID := "dev-F", headSeq := e2a.seq, headHash := e2a.entryHash }
  let recRolled := DeviceSync.reconcileWithStateLog "signet" "w-cpfork" StateLogProjection.empty #[("dev-F", [e0, e1a])] #[aheadMeta] #[]
  check "live CloudKit stream behind BackupLogMeta.headSeq triggers rollback alert"
    (recRolled.alerts.any (· matches .rollback ..))
  -- (d) Own-stream middle-entry deletion ([0, 2]) caught as brokenChain
  let cloud2 ← Real.MemoryStateLogStore.new
  let keys2 ← Real.memoryCloudKeys
  let ctl2 ← Real.CloudStateLogController.new cloud2.store keys2
  ctl2.configure (some "signet") (some "w-mid") (some (root / "mid-del")) (cloudEnabled := true)
  discard <| cloudOk <| ctl2.registerShrincsKey pk sf "mid-key"
  discard <| cloudOk <| ctl2.reserveShrincsCounter pk
  discard <| cloudOk <| ctl2.reserveShrincsCounter pk
  let some id2 ← ctl2.currentDeviceID | throw "id2"
  -- Delete middle record seq = 1 while leaving seq = 0 and seq = 2
  cloud2.records.modify fun rs => rs.filter fun r => !(r.deviceID == id2 && r.seq == 1)
  let repMid ← cloudOk <| ctl2.pollRemote
  check "own-stream middle record deletion [0, 2] triggers brokenChain and marks compromised"
    (repMid.alerts.any (· matches .brokenChain ..) &&
     (repMid.projection.shrincsKey? pk).map (·.compromised) == some true)
  -- (e) Offline restore with active SHRINCS key in static backup fails safe to stateless
  let cloud3 ← Real.MemoryCloud.new
  let keys3 ← Real.memoryCloudKeys
  let vars := [("WINNOW_E2E", "1"), ("WINNOW_E2E_RUN", "offrestore"),
               ("WINNOW_E2E_ENTROPY", "06060606060606060606060606060606"),
               ("WINNOW_E2E_PEER", "127.0.0.1:1"), ("WINNOW_E2E_CHALLENGE", "51")]
  let .active mode := WinnowApp.E2E.resolve (fun k => vars.lookup k) | throw "e2e mode"
  let mkPhone (name : String) : TM (Backend × Real.CloudApp × String) := do
    let deps : Real.Deps := { keyStore := ← newKeys, networkParams := mode.networkParams, peerCount := 1,
                              importPeerWaitMs := 1_000, fetch := fun _ => throw (.other "offline") }
    let (b, _, app) ← Backend.realWithCloud deps (store := cloud3.store) (keys := keys3)
      (authenticate := fun _ => pure ()) (scheduleDelayMs := 20)
    let dir := (root / name / "signet").toString
    IO.FS.createDirAll dir
    return (b, app, dir)
  let (b1, app1, dir1) ← mkPhone "offRestA"
  discard <| b1.openWallet .signet dir1
  b1.cloudScene true
  let settings : Settings := { network := .signet, signet := { manualPeers := ["127.0.0.1:1"] } }
  b1.startNetworking settings
  discard <| b1.createWallet .signet dir1
  app1.configureCurrent
  discard <| cloudOk <| app1.stateLog.registerShrincsKey pk sf "off-key"
  discard <| cloudOk <| app1.stateLog.reserveShrincsCounter pk
  cloudOk <| app1.controller.update do
    let bdl ← app1.exportedBundle
    let st ← app1.cloudAppState bdl
    let lm ← app1.stateLog.backupLogMeta
    return { bundle := bdl, appState := some st.encoded, stateLog := lm }
  b1.cloudScene false
  b1.stopNetworking
  -- Simulate state-log CloudKit endpoint unavailable during restore while backup record is readable
  cloud3.stateLog.failingLoad.set true
  let (b2, app2, dir2) ← mkPhone "offRestB"
  discard <| b2.openWallet .signet dir2
  b2.discoverCloudBackups
  let some avail := (← b2.cloudStatus).available.head? | throw "no backup for offRestB"
  let .restored _ _ _ ← b2.restoreCloudBackup .signet dir2 avail.id | throw "offRestB restore failed"
  cloud3.stateLog.failingLoad.set false
  let resOff ← cloudOk <| app2.stateLog.reserveShrincsCounter pk
  check "restore whose live state-log poll failed fails safe to stateless for active SHRINCS keys"
    (resOff matches .useStateless _)
  b2.stopNetworking

def main : IO UInt32 := runMain "cloud-state-log-test" do
  let root ← IO.FS.createTempDir
  runTest "singleDeviceHashChainAndBounds" singleDeviceHashChainAndBounds
  runTest "aadAndHashChainTampering" aadAndHashChainTampering
  runTest "shrincsStoreThenSignAndExhaustion" (shrincsStoreThenSignAndExhaustion root)
  runTest "commitFailureAndCrashBeforeSign" (commitFailureAndCrashBeforeSign root)
  runTest "multiDeviceReplayAndMerge" (multiDeviceReplayAndMerge root)
  runTest "rollbackAndForkDetection" (rollbackAndForkDetection root)
  runTest "checkpointCompactionPreservesFloors" (checkpointCompactionPreservesFloors root)
  runTest "backwardCompatAndCloudAppIntegration" (backwardCompatAndCloudAppIntegration root)
  runTest "verifierSecurityHardeningTests" (verifierSecurityHardeningTests root)
