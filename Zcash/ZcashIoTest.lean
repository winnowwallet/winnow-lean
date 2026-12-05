import WinnowZcash
import ZcashTestKit.FakeZaino
import TestKit.Check

/-! # zcash-io-test: ZainoClient routing, RPCs, fault injection, loopback curl, and tip cross-check

No external network access: tests run against `FakeZaino.mockPost` and `FakeZaino.fakeZainoServer` on
`127.0.0.1` via `curlHttp2Post`. -/

open Winnow Winnow.IO Winnow.Net Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO Winnow.Zcash.Sync
open TestKit ZcashTestKit

private def runNet {α} (what : String) (x : NetM α) : TM α := do
  match ← x.attempt with
  | .ok a => return a
  | .error e => throw s!"{what}: {e}"

private def mustFail {α} (name : String) (x : NetM α) (pred : NetError → Bool := fun _ => true) : TM Unit := do
  match ← x.attempt with
  | .ok _ => check name false "unexpectedly succeeded"
  | .error e => check name (pred e) s!"got {e}"

def urlAndRouting : TM Unit := do
  -- URL validation
  match validateServerURL "https://ZEC.ROCKS/" with
  | .ok (_, base) => check "normalizes uppercase host and trailing slash" (base == "https://zec.rocks:443") base
  | .error e => check "normalizes valid https URL" false e.description

  for bad in #[
    "", "zec.rocks:443", "ftp://zec.rocks:443", "https://user:pass@zec.rocks:443",
    "https://zec.rocks:0", "https://zec.rocks:70000", "https://zec.rocks/subpath",
    "https://zec.rocks?x=1"
  ] do
    check s!"rejects invalid URL '{bad}'" (!(validateServerURL bad).isOk)

  check "requireTls rejects plaintext http" (!(validateServerURL "http://127.0.0.1:9067" (requireTls := true)).isOk)
  check "allow plaintext http when requireTls := false" (validateServerURL "http://127.0.0.1:9067" (requireTls := false)).isOk

  -- Gateway routing
  let stRef ← IO.mkRef (makeFakeChain 3_600_000 3)
  let post := mockPost stRef

  -- Direct clearnet
  match ZainoClient.new .mainnet "https://zec.rocks:443" post {} with
  | .error e => check "clearnet ZainoClient constructs" false e.description
  | .ok c =>
    discard <| runNet "direct getLatestBlock" c.getLatestBlock
    let reqs := (← stRef.get).requests
    match reqs.back? with
    | some r =>
      check "direct request uses socks=none, timeout=30, Content-Type=application/grpc, no TE header"
        (r.socks.isNone && r.timeoutSeconds == 30 &&
         r.headers == [("Content-Type", "application/grpc")])
    | none => check "recorded direct request" false

  -- Tor-only routing
  let torProxy : PeerEndpoint := { host := "127.0.0.1", port := 9050 }
  let torCfg : PeerGatewayConfiguration := { networks := [.tor], torProxy := some torProxy }
  match ZainoClient.new .mainnet "https://zec.rocks:443" post torCfg with
  | .error e => check "Tor ZainoClient constructs" false e.description
  | .ok c =>
    discard <| runNet "tor getLatestBlock" c.getLatestBlock
    let reqs := (← stRef.get).requests
    match reqs.back? with
    | some r =>
      check "Tor request sets socks=torProxy and timeout=90"
        (r.socks == some torProxy && r.timeoutSeconds == 90)
    | none => check "recorded Tor request" false

  -- .onion URL under Tor vs clearnet-only
  let onionUrl := "https://kxn4wla7i4rczcpn7ljbtmtq4gd4xhtx6f6hxpze7qbfmu66atwsneqd.onion:443"
  check ".onion URL refused when only clearnet is enabled"
    (!(ZainoClient.new .mainnet onionUrl post { networks := [.clearnet] }).isOk)
  match ZainoClient.new .mainnet onionUrl post torCfg with
  | .error e => check ".onion URL accepted when Tor gateway enabled" false e.description
  | .ok c =>
    discard <| runNet "onion getLatestBlock" c.getLatestBlock
    let reqs := (← stRef.get).requests
    check ".onion request routes through torProxy" ((reqs.back?.map (·.socks)).join == some torProxy)

  -- I2P-only refuses gRPC completely before any network call
  let callsBefore := (← stRef.get).requests.size
  let i2pCfg : PeerGatewayConfiguration := { networks := [.i2p], i2pProxy := some { host := "127.0.0.1", port := 4447 } }
  check "I2P-only refuses ZainoClient construction with unavailable"
    (match ZainoClient.new .mainnet "https://zec.rocks:443" post i2pCfg with | .error (.http .unavailable) => true | _ => false)
  -- Also test runtime check if client's gateways are mutated
  let directClient ← match ZainoClient.new .mainnet "https://zec.rocks:443" post {} with
    | .ok c => pure c | .error e => throw e.description
  let i2pRuntime := { directClient with gateways := i2pCfg }
  mustFail "I2P-only refuses RPC at call time without posting" i2pRuntime.getLatestBlock
    (fun | .http .unavailable => true | _ => false)
  check "I2P-only issued zero requests" ((← stRef.get).requests.size == callsBefore)

  -- Invalid gateway configs refused
  check "empty networks refused" (!(ZainoClient.new .mainnet "https://zec.rocks:443" post { networks := [] }).isOk)
  check "tor without proxy refused" (!(ZainoClient.new .mainnet "https://zec.rocks:443" post { networks := [.tor] }).isOk)

def mockRpcs : TM Unit := do
  let stRef ← IO.mkRef (makeFakeChain 3_600_000 5)
  let c ← match ZainoClient.new .mainnet "https://fake.invalid:443" (mockPost stRef) with
    | .ok c => pure c | .error e => throw e.description

  let info ← runNet "getLightdInfo" c.getLightdInfo
  check "getLightdInfo returns mainnet info" (info.chainName == "main" && info.blockHeight == 3_600_004)

  let tip ← runNet "getLatestBlock" c.getLatestBlock
  check "getLatestBlock returns height 3600004" (tip.height == 3_600_004 && tip.hash.size == 32)

  let blk ← runNet "getBlock" (c.getBlock { height := 3_600_002 })
  check "getBlock returns block with ironwoodActions"
    (blk.height == 3_600_002 && blk.vtx.size == 1 &&
     ((blk.vtx[0]?.map (·.ironwoodActions.size)).getD 0) == 1)

  let range ← runNet "getBlockRange" (c.getBlockRange 3_600_000 3_600_004)
  check "getBlockRange returns 5 contiguous blocks"
    (range.size == 5 && (range[0]?.map (·.height)) == some 3_600_000 &&
     (range[4]?.map (·.height)) == some 3_600_004)

  let txHash := hashOfHeight (0x10 + 1) 3_600_001
  let rawTx ← runNet "getTransaction" (c.getTransaction { hash := txHash })
  check "getTransaction returns transaction at height 3600001" (rawTx.height == 3_600_001 && rawTx.data.size == 64)

  let sendOk ← runNet "sendTransaction ok" (c.sendTransaction (filledBytes 100 0xaa))
  check "sendTransaction succeeds with errorCode 0" (sendOk.errorCode == 0)
  stRef.modify fun s => { s with sendErrorCode := -25, sendErrorMessage := "bad-txns" }
  let sendErr ← runNet "sendTransaction error" (c.sendTransaction (filledBytes 100 0xaa))
  check "sendTransaction preserves negative errorCode" (sendErr.errorCode == -25 && sendErr.errorMessage == "bad-txns")

  let txs ← runNet "getTaddressTxids" (c.getTaddressTxids { address := "t1Fake" })
  check "getTaddressTxids returns stream" (txs.size == 5)

  let bal ← runNet "getTaddressBalance" (c.getTaddressBalance #["t1Fake"])
  check "getTaddressBalance returns 1 ZEC" (bal.valueZat == 100_000_000)

  let memAll ← runNet "getMempoolTx all" (c.getMempoolTx #[])
  let memExcl ← runNet "getMempoolTx excluded" (c.getMempoolTx #[filledBytes 4 (0x10 + 15)])
  check "getMempoolTx excludes matching prefix" (memAll.size == 1 && memExcl.isEmpty)

  let memStream ← runNet "getMempoolStream" c.getMempoolStream
  check "getMempoolStream returns stream" (memStream.size == 5)

  let ts ← runNet "getTreeState" (c.getTreeState { height := 3_600_002 })
  check "getTreeState returns ironwoodTree" (ts.network == "main" && ts.height == 3_600_002 && ts.ironwoodTree == "02")

  let roots ← runNet "getSubtreeRoots" (c.getSubtreeRoots { shieldedProtocol := .ironwood })
  check "getSubtreeRoots returns ironwood root" (roots.size == 1 && roots[0]?.map (·.completingBlockHeight) == some 3_600_004)

  let utxos ← runNet "getAddressUtxos" (c.getAddressUtxos { addresses := #["t1Fake"] })
  let utxosStream ← runNet "getAddressUtxosStream" (c.getAddressUtxosStream { addresses := #["t1Fake"] })
  check "getAddressUtxos and stream match" (utxos.addressUtxos == utxosStream && utxosStream.size == 1)

  let pong ← runNet "ping" (c.ping 100)
  check "ping returns entry/exit" (pong.entry == 1 && pong.exit == 2)

def loopbackCurl : TM Unit := do
  let srv ← fakeZainoServer (makeFakeChain 3_600_000 5)
  let c ← match ZainoClient.new .mainnet srv.url (curlHttp2Post) with
    | .ok c => pure c | .error e => throw e.description

  let info ← runNet "curl getLightdInfo" c.getLightdInfo
  check "curl loopback GetLightdInfo succeeds" (info.chainName == "main" && info.blockHeight == 3_600_004)

  let tip ← runNet "curl getLatestBlock" c.getLatestBlock
  check "curl loopback GetLatestBlock succeeds" (tip.height == 3_600_004)

  let blocks ← runNet "curl getBlockRange" (c.getBlockRange 3_600_000 3_600_004)
  check "curl loopback GetBlockRange returns 5 contiguous blocks" (blocks.size == 5)

  let ts ← runNet "curl getTreeState" (c.getTreeState { height := 3_600_004 })
  check "curl loopback GetTreeState succeeds" (ts.ironwoodTree == "02")

  let sendResp ← runNet "curl sendTransaction" (c.sendTransaction (filledBytes 64 0x42))
  check "curl loopback SendTransaction succeeds" (sendResp.errorCode == 0)

  -- Fault injection over real curl + loopback TCP
  srv.state.modify fun s => { s with fault := .httpStatus 503 }
  mustFail "curl loopback HTTP 503 rejected" c.getLatestBlock (fun | .http (.status 503) => true | _ => false)

  srv.state.modify fun s => { s with fault := .grpcStatus 12 "unimplemented" }
  mustFail "curl loopback grpc-status 12 rejected" c.getLatestBlock

  srv.state.modify fun s => { s with fault := .compressedFrame 1 }
  mustFail "curl loopback compressed frame rejected" c.getLatestBlock

  srv.state.modify fun s => { s with fault := .breakPrevHash 3_600_002 }
  mustFail "curl loopback prevHash discontinuity rejected" (c.getBlockRange 3_600_000 3_600_004)

def faultsAndContinuity : TM Unit := do
  let stRef ← IO.mkRef (makeFakeChain 3_600_000 5)
  let c ← match ZainoClient.new .mainnet "https://faults.invalid:443" (mockPost stRef) with
    | .ok c => pure c | .error e => throw e.description

  for (label, fault) in #[
    ("http 503", FaultMode.httpStatus 503),
    ("grpc status 13", .grpcStatus 13 "internal"),
    ("compressed frame", .compressedFrame 1),
    ("truncated payload", .truncatedPayload),
    ("truncated header", .truncatedHeader),
    ("trailing garbage", .trailingGarbage (ByteArray.mk #[0x00, 0x01])),
    ("empty unary body", .emptyBody),
    ("oversized frame header", .oversizedHeader 0x7fffffff),
    ("bad protobuf", .badProtobuf),
    ("wrong chainName", .wrongChain "test"),
    ("transport failure", .transportFailure "connection reset")
  ] do
    stRef.modify fun s => { s with fault }
    mustFail s!"fault '{label}' rejected on getLightdInfo" c.getLightdInfo

  -- wrongChain also rejected on getTreeState
  stRef.modify fun s => { s with fault := .wrongChain "test" }
  mustFail "wrong network rejected on getTreeState" (c.getTreeState { height := 3_600_002 })

  -- Range / continuity checks
  stRef.modify fun s => { s with fault := .none }
  mustFail "startHeight > endHeight rejected" (c.getBlockRange 3_600_004 3_600_000)

  stRef.modify fun s => { s with fault := .skipHeight 3_600_002 }
  mustFail "missing block in GetBlockRange rejected" (c.getBlockRange 3_600_000 3_600_004)

  stRef.modify fun s => { s with fault := .wrongHeight 3_600_002 3_600_099 }
  mustFail "wrong height in GetBlockRange rejected" (c.getBlockRange 3_600_000 3_600_004)

  stRef.modify fun s => { s with fault := .breakPrevHash 3_600_002 }
  mustFail "prevHash discontinuity in GetBlockRange rejected" (c.getBlockRange 3_600_000 3_600_004)

def crossCheck : TM Unit := do
  let ref1 ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x10))
  let ref2 ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x10))
  let c1 ← match ZainoClient.new .mainnet "https://primary.invalid:443" (mockPost ref1) with
    | .ok c => pure c | .error e => throw e.description
  let c2 ← match ZainoClient.new .mainnet "https://secondary.invalid:443" (mockPost ref2) with
    | .ok c => pure c | .error e => throw e.description

  -- Same height, matching hash
  let ok1 ← runNet "crossCheckTip same height" (crossCheckTip c1 c2)
  check "crossCheckTip succeeds when primary and secondary agree"
    (ok1.commonHeight == 3_600_005 && ok1.commonHash == hashOfHeight 0x10 3_600_005)

  -- Primary 1 block ahead of secondary (within maxTipSkew=2), common block 3_600_004 matches
  ref2.modify fun s => { s with blocks := s.blocks.pop }
  let ok2 ← runNet "crossCheckTip 1-block skew" (crossCheckTip c1 c2 (maxTipSkew := 2))
  check "crossCheckTip succeeds at commonHeight when skew <= maxTipSkew"
    (ok2.commonHeight == 3_600_004 && ok2.commonHash == hashOfHeight 0x10 3_600_004)

  -- Tip skew exceeding maxTipSkew=0 rejected
  mustFail "crossCheckTip rejects skew > maxTipSkew" (crossCheckTip c1 c2 (maxTipSkew := 0))

  -- Same server URL rejected (must be distinct)
  let c1Dup ← match ZainoClient.new .mainnet "https://PRIMARY.invalid/" (mockPost ref2) with
    | .ok c => pure c | .error e => throw e.description
  mustFail "crossCheckTip rejects identical normalized server URL" (crossCheckTip c1 c1Dup)

  -- Disagreeing block hash at same height rejected
  let refSplit ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x20))
  let cSplit ← match ZainoClient.new .mainnet "https://split.invalid:443" (mockPost refSplit) with
    | .ok c => pure c | .error e => throw e.description
  mustFail "crossCheckTip rejects fork/hash mismatch" (crossCheckTip c1 cSplit)

  -- Disagreeing consensusBranchId rejected
  let refBranch ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x10))
  refBranch.modify fun s => { s with info := { s.info with consensusBranchId := "37a5165b" } }
  let cBranch ← match ZainoClient.new .mainnet "https://old-branch.invalid:443" (mockPost refBranch) with
    | .ok c => pure c | .error e => throw e.description
  mustFail "crossCheckTip rejects consensusBranchId mismatch" (crossCheckTip c1 cBranch)

  -- Empty consensusBranchId on both servers rejected
  let refEmpty1 ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x10))
  let refEmpty2 ← IO.mkRef (makeFakeChain 3_600_000 6 (seed := 0x10))
  refEmpty1.modify fun s => { s with info := { s.info with consensusBranchId := "" } }
  refEmpty2.modify fun s => { s with info := { s.info with consensusBranchId := "" } }
  let cEmpty1 ← match ZainoClient.new .mainnet "https://empty1.invalid:443" (mockPost refEmpty1) with
    | .ok c => pure c | .error e => throw e.description
  let cEmpty2 ← match ZainoClient.new .mainnet "https://empty2.invalid:443" (mockPost refEmpty2) with
    | .ok c => pure c | .error e => throw e.description
  mustFail "crossCheckTip rejects empty consensusBranchId" (crossCheckTip cEmpty1 cEmpty2)

private def routeMockPost (routes : List (String × IO.Ref FakeZainoState)) : GrpcPost := fun req => do
  match routes.find? (fun (prefixUrl, _) => req.url.startsWith prefixUrl) with
  | some (_, stRef) => mockPost stRef req
  | none => throw (.http (.transport s!"no mock route for {req.url}"))

private def withForkBlocks (st : FakeZainoState) (forkStart : UInt64) (totalCount : Nat)
    (forkSeed : UInt8) : FakeZainoState := Id.run do
  let kept := st.blocks.filter (·.height < forkStart)
  let mut prevHash := match kept.back? with
    | some b => b.hash
    | none => if forkStart == 0 then filledBytes 32 0 else hashOfHeight 0x10 (forkStart - 1)
  let mut blocks := kept
  let mut treeStates := st.treeStates.filter (fun (h, _) => h < forkStart)
  let keptCount := kept.size
  let forkCount := if totalCount > keptCount then totalCount - keptCount else 0
  for i in [:forkCount] do
    let h := forkStart + i.toUInt64
    let hHash := hashOfHeight forkSeed h
    let blk : CompactBlock := {
      protoVersion := 4
      height := h
      hash := hHash
      prevHash
      time := 1_760_050_000 + i.toUInt32 * 25
      vtx := #[]
    }
    blocks := blocks.push blk
    treeStates := treeStates.push (h, {
      network := st.params.chainName
      height := h
      hash := Winnow.Net.displayHex hHash
      time := blk.time
      saplingTree := "00"
      orchardTree := "01"
      ironwoodTree := "02"
    })
    prevHash := hHash
  let tipHeight := match blocks.back? with | some b => b.height | none => forkStart
  return {
    st with
    blocks
    treeStates
    info := { st.info with blockHeight := tipHeight, estimatedHeight := tipHeight }
  }

def syncEngineTests : TM Unit := do
  let urlA := "https://zaino-a.invalid:443"
  let urlB := "https://zaino-b.invalid:443"
  let urlC := "https://zaino-c.invalid:443"
  let mkParams (urls : Array String) : Winnow.Zcash.NetworkParams :=
    { Winnow.Zcash.NetworkParams.mainnet with defaultServers := urls }

  -- 1. Multi-batch sync + Store persistence + cross-check pass (1-block tip skew within maxTipSkew=2)
  let refPrimary ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x10))
  let refSecondary ← IO.mkRef (makeFakeChain 3_600_000 11 (seed := 0x10)) -- 1 block behind
  let post := routeMockPost [(urlA, refPrimary), (urlB, refSecondary)]
  let batchesRef ← IO.mkRef (#[] : Array Nat)
  let rollbacksRef ← IO.mkRef (#[] : Array UInt64)
  let tmpStore : System.FilePath := s!"/tmp/winnow-zcash-sync-test-{← IO.monoMsNow}.json"
  try
    let cfg : SyncConfig := {
      params := mkParams #[urlA, urlB]
      post
      batchSize := 3
      maxTipSkew := 2
      storePath := some tmpStore
      onBatch := fun bs => batchesRef.modify (·.push bs.size)
      onRollback := fun h => rollbacksRef.modify (·.push h)
    }
    let initBirthday : SyncState := { network := .mainnet, birthdayHeight := 3_600_000 }
    let rep1 ← runNet "multi-batch sync" (Engine.sync cfg initBirthday)
    let batches ← batchesRef.get
    let loaded ← Store.load? tmpStore (some .mainnet)
    check "multi-batch sync initializes at birthday, syncs 4 batches (3,3,3,2), cross-checks, and persists"
      (rep1.startHeight == 3_600_001 &&
       rep1.endHeight == 3_600_011 &&
       rep1.blocksProcessed == 11 &&
       rep1.reorgsHandled == 0 &&
       rep1.rollbackTo.isNone &&
       rep1.upgradeRequired.isNone &&
       rep1.crossCheck == .verified 3_600_010 (hashOfHeight 0x10 3_600_010) &&
       rep1.state.syncedHeight == 3_600_011 &&
       rep1.state.syncedHash == hashOfHeight 0x10 3_600_011 &&
       rep1.state.anchors.size == 12 &&
       batches == #[3, 3, 3, 2] &&
       loaded == some rep1.state)

    -- 2. New-wallet GetTreeState init (birthdayHeight == 0 -> starts at primary tip)
    let newWalletBatches ← IO.mkRef (#[] : Array Nat)
    let repNew ← runNet "new-wallet init" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      onBatch := fun bs => newWalletBatches.modify (·.push bs.size)
    } { network := .mainnet, birthdayHeight := 0 })
    check "new-wallet init seeds at primary tip via GetTreeState with 0 forward blocks"
      (repNew.blocksProcessed == 0 &&
       repNew.state.syncedHeight == 3_600_011 &&
       repNew.state.syncedHash == hashOfHeight 0x10 3_600_011 &&
       (repNew.state.birthdayTreeState.map (·.height)) == some 3_600_011 &&
       repNew.state.anchors.size == 1 &&
       (← newWalletBatches.get).isEmpty)

    -- 3. Birthday clamping below ironwoodActivationHeight
    let ironwoodH := Winnow.Zcash.NetworkParams.mainnet.ironwoodActivationHeight
    let refIron ← IO.mkRef (makeFakeChain ironwoodH 5 (seed := 0x12))
    let repIron ← runNet "birthday clamped to ironwoodActivationHeight" (Engine.sync {
      params := mkParams #[urlA]
      post := routeMockPost [(urlA, refIron)]
      batchSize := 10
    } { network := .mainnet, birthdayHeight := 1_000_000, crossCheckEnabled := false })
    check "birthday below ironwoodActivationHeight clamps start to ironwoodActivationHeight"
      ((repIron.state.birthdayTreeState.map (·.height)) == some ironwoodH &&
       repIron.startHeight == ironwoodH + 1 &&
       repIron.endHeight == ironwoodH + 4 &&
       repIron.blocksProcessed == 4)

    -- 4. Primary failover (first server dead -> falls back to urlB and cross-checks urlC)
    let refDead ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x10))
    refDead.modify fun s => { s with fault := .transportFailure "connection refused" }
    let refBackup ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x10))
    let repFailover ← runNet "primary failover" (Engine.sync {
      params := mkParams #[urlA, urlB, urlC]
      post := routeMockPost [(urlA, refDead), (urlB, refBackup), (urlC, refPrimary)]
    } { network := .mainnet, birthdayHeight := 3_600_008 })
    check "primary failover selects reachable urlB and cross-checks against urlC"
      (repFailover.blocksProcessed == 3 &&
       repFailover.crossCheck == .verified 3_600_011 (hashOfHeight 0x10 3_600_011))

    -- 5. Cross-check fail-closed on hash mismatch, branchId mismatch, and excessive tip skew (no disk mutation)
    let preFailSaved ← Store.load? tmpStore (some .mainnet)
    let refSplit ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x99))
    mustFail "cross-check fails closed on fork hash mismatch" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post := routeMockPost [(urlA, refPrimary), (urlB, refSplit)]
      storePath := some tmpStore
    } rep1.state)
    check "fail-closed hash mismatch did not mutate persisted store"
      ((← Store.load? tmpStore (some .mainnet)) == preFailSaved)

    let refBadBranch ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x10))
    refBadBranch.modify fun s => { s with info := { s.info with consensusBranchId := "37a5165b" } }
    mustFail "cross-check fails closed on consensusBranchId mismatch" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post := routeMockPost [(urlA, refPrimary), (urlB, refBadBranch)]
      storePath := some tmpStore
    } rep1.state)

    let refFarBehind ← IO.mkRef (makeFakeChain 3_600_000 8 (seed := 0x10))
    mustFail "cross-check fails closed on tip skew > maxTipSkew" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post := routeMockPost [(urlA, refPrimary), (urlB, refFarBehind)]
      maxTipSkew := 2
    } rep1.state)

    -- 6. Cross-check warn-and-proceed when secondary is unreachable
    let refUnreach ← IO.mkRef (makeFakeChain 3_600_000 12 (seed := 0x10))
    refUnreach.modify fun s => { s with fault := .transportFailure "timed out" }
    let repWarn ← runNet "cross-check warn secondary unreachable" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post := routeMockPost [(urlA, refPrimary), (urlB, refUnreach)]
    } { network := .mainnet, birthdayHeight := 3_600_009 })
    check "unreachable secondary produces warnSecondaryUnreachable and proceeds with primary"
      (repWarn.blocksProcessed == 2 &&
       match repWarn.crossCheck with | .warnSecondaryUnreachable _ => true | _ => false)

    -- 7. Custom server skips cross-check (even with crossCheckEnabled := true and split server in defaultServers)
    let splitCallsBefore := (← refSplit.get).requests.size
    let repCustom ← runNet "custom server skips cross-check" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post := routeMockPost [(urlA, refPrimary), (urlB, refSplit)]
    } { network := .mainnet, birthdayHeight := 3_600_009, customServer := some urlA, crossCheckEnabled := true })
    check "customServer skips cross-check and never contacts default secondary"
      (repCustom.crossCheck == .skippedCustomServer &&
       repCustom.blocksProcessed == 2 &&
       (← refSplit.get).requests.size == splitCallsBefore)

    -- 8. 1-block reorg rollback (extension to 3_600_012 after replacing 3_600_011)
    refPrimary.modify fun s => withForkBlocks s 3_600_011 13 0x30
    refSecondary.modify fun s => withForkBlocks s 3_600_011 13 0x30
    rollbacksRef.set #[]
    batchesRef.set #[]
    let repReorg1 ← runNet "1-block reorg" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      batchSize := 5
      storePath := some tmpStore
      onBatch := fun bs => batchesRef.modify (·.push bs.size)
      onRollback := fun h => rollbacksRef.modify (·.push h)
    } rep1.state)
    check "1-block reorg rolls back to 3600010, replays 3600011..3600012, and persists"
      (repReorg1.reorgsHandled == 1 &&
       repReorg1.rollbackTo == some 3_600_010 &&
       (← rollbacksRef.get) == #[3_600_010] &&
       repReorg1.blocksProcessed == 2 &&
       repReorg1.state.syncedHeight == 3_600_012 &&
       repReorg1.state.syncedHash == hashOfHeight 0x30 3_600_012 &&
       (← Store.load? tmpStore (some .mainnet)) == some repReorg1.state)

    -- 9. Multi-block reorg rollback (3 blocks: fork at 3_600_010..3_600_014, rolling back to 3_600_009)
    refPrimary.modify fun s => withForkBlocks s 3_600_010 15 0x40
    refSecondary.modify fun s => withForkBlocks s 3_600_010 15 0x40
    rollbacksRef.set #[]
    let repReorg3 ← runNet "3-block reorg" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      batchSize := 2
      storePath := some tmpStore
      onRollback := fun h => rollbacksRef.modify (·.push h)
    } repReorg1.state)
    check "multi-block reorg rolls back to 3600009, replays 5 blocks (3600010..3600014), and persists"
      (repReorg3.reorgsHandled == 1 &&
       repReorg3.rollbackTo == some 3_600_009 &&
       (← rollbacksRef.get) == #[3_600_009] &&
       repReorg3.blocksProcessed == 5 &&
       repReorg3.state.syncedHeight == 3_600_014 &&
       repReorg3.state.syncedHash == hashOfHeight 0x40 3_600_014 &&
       (← Store.load? tmpStore (some .mainnet)) == some repReorg3.state)

    -- 9b. Same-height tip reorg (syncedHeight == primaryTip.height with different hash at tip)
    refPrimary.modify fun s => withForkBlocks s 3_600_014 15 0x45
    refSecondary.modify fun s => withForkBlocks s 3_600_014 15 0x45
    rollbacksRef.set #[]
    let repSameHeight ← runNet "same-height tip reorg" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      batchSize := 5
      storePath := some tmpStore
      onRollback := fun h => rollbacksRef.modify (·.push h)
    } repReorg3.state)
    check "same-height tip reorg rolls back to 3600013 and replays 3600014"
      (repSameHeight.reorgsHandled == 1 &&
       repSameHeight.rollbackTo == some 3_600_013 &&
       (← rollbacksRef.get) == #[3_600_013] &&
       repSameHeight.blocksProcessed == 1 &&
       repSameHeight.state.syncedHeight == 3_600_014 &&
       repSameHeight.state.syncedHash == hashOfHeight 0x45 3_600_014)

    -- 9c. Tip-shrinkage reorg (syncedHeight > primaryTip.height; skips getBlock above primaryTip.height)
    refPrimary.modify fun s =>
      let truncated := { s with blocks := s.blocks.filter (·.height ≤ 3_600_011) }
      { truncated with info := { truncated.info with blockHeight := 3_600_011, estimatedHeight := 3_600_011 } }
    refSecondary.modify fun s =>
      let truncated := { s with blocks := s.blocks.filter (·.height ≤ 3_600_011) }
      { truncated with info := { truncated.info with blockHeight := 3_600_011, estimatedHeight := 3_600_011 } }
    let reqsBeforeShrink := (← refPrimary.get).requests.size
    rollbacksRef.set #[]
    let repShrink ← runNet "tip-shrinkage reorg" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      batchSize := 5
      storePath := some tmpStore
      onRollback := fun h => rollbacksRef.modify (·.push h)
    } repSameHeight.state)
    let shrinkReqs := ((← refPrimary.get).requests.extract reqsBeforeShrink (← refPrimary.get).requests.size)
    let getBlockHeights ← shrinkReqs.foldlM (fun acc r => do
      if r.url.endsWith "GetBlock" then
        match (Grpc.decodeUnary r.body).toOption.bind (fun p => (BlockID.decode p).toOption) with
        | some bid => return acc.push bid.height
        | none => return acc
      else return acc) (#[] : Array UInt64)
    check "tip-shrinkage reorg skips GetBlock above tip and rolls back to 3600011"
      (repShrink.reorgsHandled == 1 &&
       repShrink.rollbackTo == some 3_600_011 &&
       (← rollbacksRef.get) == #[3_600_011] &&
       repShrink.blocksProcessed == 0 &&
       repShrink.state.syncedHeight == 3_600_011 &&
       repShrink.state.syncedHash == hashOfHeight 0x40 3_600_011 &&
       getBlockHeights == #[3_600_011])

    -- 9d. birthdayHeight > primaryTip.height refusal
    mustFail "birthdayHeight ahead of primary tip fails closed" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
    } { network := .mainnet, birthdayHeight := 3_600_999 })

    -- 10. Deep-reorg refusal (no anchor in state.anchors matches server)
    let truncatedAnchors := repReorg3.state.anchors.extract (repReorg3.state.anchors.size - 3) repReorg3.state.anchors.size
    let narrowState : SyncState := { repReorg3.state with anchors := truncatedAnchors }
    Store.save tmpStore narrowState
    refPrimary.modify fun s => withForkBlocks s 3_600_000 15 0x55
    refSecondary.modify fun s => withForkBlocks s 3_600_000 15 0x55
    rollbacksRef.set #[]
    mustFail "deep reorg beyond anchor window fails closed" (Engine.sync {
      params := mkParams #[urlA, urlB]
      post
      storePath := some tmpStore
      onRollback := fun h => rollbacksRef.modify (·.push h)
    } narrowState)
    check "deep reorg refusal does not call onRollback or overwrite disk state"
      ((← rollbacksRef.get).isEmpty &&
       (← Store.load? tmpStore (some .mainnet)) == some narrowState)

    -- 11. Unknown consensusBranchId upgrade interlock
    let refUnknown ← IO.mkRef (makeFakeChain 3_600_000 5 (seed := 0x10))
    refUnknown.modify fun s => { s with info := { s.info with consensusBranchId := "deadbeef" } }
    let repUpgrade ← runNet "unknown branchId interlock" (Engine.sync {
      params := mkParams #[urlA]
      post := routeMockPost [(urlA, refUnknown)]
    } { network := .mainnet, birthdayHeight := 3_600_000, crossCheckEnabled := false })
    check "unknown consensusBranchId triggers upgradeRequired interlock without advancing"
      (repUpgrade.upgradeRequired.isSome &&
       repUpgrade.blocksProcessed == 0 &&
       repUpgrade.state.syncedHeight == 0)

    -- 12. fetchTxWithDecoys: shuffled k+1 requests, dedupe & target exclusion, ignore decoy errors
    let refDecoy ← IO.mkRef (makeFakeChain 3_600_000 15 (seed := 0x10))
    let decoyClient ← match ZainoClient.new .mainnet urlA (mockPost refDecoy) with
      | .ok c => pure c | .error e => throw e.description
    let targetTxid := hashOfHeight 0x11 3_600_005
    let mut candidates : Array ByteArray := #[]
    -- Include 10 real txids, 2 missing 32-byte decoy txids, duplicates, targetTxid itself, and invalid length
    for i in [:10] do
      candidates := candidates.push (hashOfHeight 0x11 (3_600_000 + i.toUInt64))
    candidates := candidates
      |>.push targetTxid
      |>.push (filledBytes 16 0xaa)
      |>.push (filledBytes 32 0xee) -- missing on server (decoy error ignored)
      |>.push (filledBytes 32 0xef) -- missing on server (decoy error ignored)
      |>.push (hashOfHeight 0x11 3_600_000) -- duplicate
    let rawTx ← runNet "fetchTxWithDecoys" (Engine.fetchTxWithDecoys decoyClient targetTxid candidates (decoyCount := 10))
    let reqs := (← refDecoy.get).requests
    let txReqHashes ← reqs.foldlM (fun acc r => do
      if r.url.endsWith "GetTransaction" then
        match (Grpc.decodeUnary r.body).toOption.bind (fun p => (TxFilter.decode p).toOption) with
        | some f => return acc.push f.hash
        | none => return acc
      else return acc) (#[] : Array ByteArray)
    let distinctCount := txReqHashes.foldl (fun acc h => if acc.contains h then acc else acc.push h) (#[] : Array ByteArray) |>.size
    check "fetchTxWithDecoys issues k+1 distinct GetTransaction requests, ignores decoy errors, returns target"
      (rawTx.height == 3_600_005 &&
       rawTx.data.size == 64 &&
       txReqHashes.size == 11 &&
       distinctCount == 11 &&
       txReqHashes.contains targetTxid)

    -- Missing target fails fetchTxWithDecoys
    let missingTarget := filledBytes 32 0xdd
    mustFail "fetchTxWithDecoys fails when target txid is missing"
      (Engine.fetchTxWithDecoys decoyClient missingTarget candidates (decoyCount := 5))
  finally
    try IO.FS.removeFile tmpStore catch _ => pure ()

def main : IO UInt32 := runMain "zcash-io-test" (progress := true) do
  runTest "urlAndRouting" urlAndRouting
  runTest "mockRpcs" mockRpcs
  runTest "loopbackCurl" loopbackCurl
  runTest "faultsAndContinuity" faultsAndContinuity
  runTest "crossCheck" crossCheck
  runTest "syncEngine" syncEngineTests
