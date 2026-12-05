import WinnowZcash
import ZcashTestKit.FakeZaino
import TestKit.Check

/-! # zcash-io-test: ZainoClient routing, RPCs, fault injection, loopback curl, and tip cross-check

No external network access: tests run against `FakeZaino.mockPost` and `FakeZaino.fakeZainoServer` on
`127.0.0.1` via `curlHttp2Post`. -/

open Winnow Winnow.IO Winnow.Net Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO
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

def main : IO UInt32 := runMain "zcash-io-test" (progress := true) do
  runTest "urlAndRouting" urlAndRouting
  runTest "mockRpcs" mockRpcs
  runTest "loopbackCurl" loopbackCurl
  runTest "faultsAndContinuity" faultsAndContinuity
  runTest "crossCheck" crossCheck
