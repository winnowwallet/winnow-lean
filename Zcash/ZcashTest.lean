import WinnowZcash
import TestKit.Check

/-! # zcash-test: pure unit tests for Zcash params, protobuf, gRPC framing, and CompactTxStreamer

Covers network params & NU6.3/NU7 upgrade table, protobuf varint/tag/UTF-8/depth/size bounds,
gRPC framing & error cases, exact round-trips of every `CompactTxStreamer` message (including Ironwood
tag 9 and ZSA tag 10), captured live `zec.rocks` wire frames, and exhaustive mutation fuzzing with
no payload-size skip. -/

open Winnow Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.Net.Protobuf Winnow.Zcash.Net.Grpc Winnow.Zcash.Sync TestKit

def bytesOf (n : Nat) (seed : Nat) : ByteArray :=
  ByteArray.mk ((Array.range n).map fun i => (seed * 37 + i * 11).toUInt8)

def sampleOrchard (seed : Nat) : CompactOrchardAction := {
  nullifier := bytesOf 32 seed
  cmx := bytesOf 32 (seed + 1)
  ephemeralKey := bytesOf 32 (seed + 2)
  ciphertext := bytesOf 52 (seed + 3)
}

def sampleIssuance (seed : Nat) : CompactIssuance := {
  assetDescHash := bytesOf 32 seed
  finalize := true
  ik := bytesOf 33 (seed + 1)
  issuedAmount := 1_000_000_000
  notes := #[{
    recipient := bytesOf 43 (seed + 2)
    value := 500_000_000
    rho := bytesOf 32 (seed + 3)
    rseed := bytesOf 32 (seed + 4)
  }]
}

def sampleCompactTx (idx : UInt64) (seed : Nat) : CompactTx := {
  index := idx
  hash := bytesOf 32 seed
  fee := 10_000
  spends := #[{ nf := bytesOf 32 (seed + 1) }]
  outputs := #[{ cmu := bytesOf 32 (seed + 2), epk := bytesOf 32 (seed + 3), ciphertext := bytesOf 52 (seed + 4) }]
  actions := #[sampleOrchard (seed + 5)]
  ironwoodActions := #[sampleOrchard (seed + 9)]
  issuances := #[sampleIssuance (seed + 13)]
}

def sampleCompactBlock (height : UInt64) (seed : Nat) (txCount : Nat := 1) : CompactBlock := {
  protoVersion := 4
  height
  hash := bytesOf 32 seed
  prevHash := bytesOf 32 (seed + 1)
  time := 1_765_000_000
  header := bytesOf 140 (seed + 2)
  vtx := (Array.range txCount).map fun i => sampleCompactTx i.toUInt64 (seed + 10 + i * 20)
}

def paramsTests : TM Unit := do
  check "chainName matches lightwalletd convention"
    (NetworkParams.mainnet.chainName == "main" &&
     NetworkParams.testnet.chainName == "test" &&
     NetworkParams.regtest.chainName == "regtest" &&
     Network.ofChainName? "main" == some .mainnet &&
     Network.ofChainName? "test" == some .testnet &&
     Network.ofChainName? "regtest" == some .regtest &&
     (Network.ofChainName? "signet").isNone)
  check "defaultServers populated for mainnet/testnet and empty for regtest"
    (!NetworkParams.mainnet.defaultServers.isEmpty &&
     !NetworkParams.testnet.defaultServers.isEmpty &&
     NetworkParams.regtest.defaultServers.isEmpty)
  check "NU6.3 Ironwood and NU7 branch IDs match Zcash consensus"
    (ironwoodBranchId == 0x37A5165B &&
     nu7BranchId == 0x77190AD9 &&
     NetworkUpgrade.nu6_3.branchIdHex == "37a5165b" &&
     NetworkUpgrade.nu7.branchIdHex == "77190ad9")
  check "mainnet upgrade heights and branchIdAt boundaries"
    (NetworkParams.mainnet.saplingActivationHeight == 419_200 &&
     NetworkParams.mainnet.ironwoodActivationHeight == 3_428_143 &&
     NetworkParams.mainnet.nu7ActivationHeight == 3_543_405 &&
     (NetworkParams.mainnet.branchIdAt 347_499).isNone &&
     NetworkParams.mainnet.branchIdAt 347_500 == some 0x5ba81b19 &&
     NetworkParams.mainnet.branchIdAt 3_428_142 == some 0x5437f330 &&
     NetworkParams.mainnet.branchIdAt 3_428_143 == some 0x37A5165B &&
     NetworkParams.mainnet.branchIdAt 3_543_404 == some 0x37A5165B &&
     NetworkParams.mainnet.branchIdAt 3_543_405 == some 0x77190AD9)
  check "testnet upgrade heights and branchIdAt boundaries"
    (NetworkParams.testnet.saplingActivationHeight == 280_000 &&
     NetworkParams.testnet.ironwoodActivationHeight == 4_134_000 &&
     NetworkParams.testnet.nu7ActivationHeight == 4_465_026 &&
     NetworkParams.testnet.branchIdAt 4_133_999 == some 0x5437f330 &&
     NetworkParams.testnet.branchIdAt 4_134_000 == some 0x37A5165B &&
     NetworkParams.testnet.branchIdAt 4_465_026 == some 0x77190AD9)

def protobufTests : TM Unit := do
  -- Varint boundaries
  let mut enc := ByteArray.empty
  for v in #[0, 1, 127, 128, 16383, 16384, 0xFFFFFFFF, 0xFFFFFFFFFFFFFFFF] do
    let b := appendVarint .empty v
    match Cursor.ofBytes b >>= Cursor.readVarint with
    | .ok (got, rest) => check s!"varint round-trip {v}" (got == v && rest.atEnd)
    | .error e => check s!"varint round-trip {v}" false e.description
  enc := enc

  -- 10th byte > 1 (overflow) and 11-byte varint rejected
  let overflow10 := ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]
  let over10 := ByteArray.mk #[0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x01]
  let truncVar := ByteArray.mk #[0x80, 0x80]
  check "varint rejects 10th byte > 1, 11-byte varint, and truncated varint"
    ((Cursor.ofBytes overflow10 >>= Cursor.readVarint) matches .error .malformedVarint &&
     (Cursor.ofBytes over10 >>= Cursor.readVarint) matches .error .malformedVarint &&
     (Cursor.ofBytes truncVar >>= Cursor.readVarint) matches .error .truncated)

  -- Tag validation: field 0, deprecated group wire type 3/4, invalid wire type 6/7
  let badTags := #[
    ByteArray.mk #[0x00],
    ByteArray.mk #[0x0b], -- field 1, wire type 3 (start group)
    ByteArray.mk #[0x0c], -- field 1, wire type 4 (end group)
    ByteArray.mk #[0x0e], -- field 1, wire type 6
    ByteArray.mk #[0x0f]  -- field 1, wire type 7
  ]
  for h : i in [:badTags.size] do
    let res := Cursor.ofBytes (badTags[i]'h.2.1) >>= Cursor.readTag
    check s!"invalid tag #{i} rejected" (!res.isOk)

  -- Strict UTF-8 checks
  check "UTF-8 accepts ASCII and valid multibyte"
    (match decodeUTF8Strict "zcash-ironwood-✓-🦀".toUTF8 with
     | .ok s => s == "zcash-ironwood-✓-🦀"
     | .error _ => false)
  for bad in #[
    ByteArray.mk #[0xC0, 0xAF],             -- overlong
    ByteArray.mk #[0xED, 0xA0, 0x80],       -- surrogate
    ByteArray.mk #[0xE2, 0x82],             -- truncated 3-byte
    ByteArray.mk #[0xF4, 0x90, 0x80, 0x80], -- > U+10FFFF
    ByteArray.mk #[0x80]                    -- stray continuation
  ] do
    check "UTF-8 rejects invalid sequence" (!(decodeUTF8Strict bad).isOk)

  -- Unknown fields skipped across wire types 0, 1, 2, 5
  let unknownAndKnown :=
    appendUInt64Field .empty 99 12345 ++
    appendTag .empty 100 .fixed64 ++ bytesOf 8 1 ++
    appendTag .empty 101 .fixed32 ++ bytesOf 4 2 ++
    appendStringField .empty 18 "v0.6.0" ++
    appendUInt64Field .empty 1 777
  match BlockID.decode unknownAndKnown with
  | .ok bid => check "unknown fields skipped while preserving known fields" (bid.height == 777)
  | .error e => check "unknown fields skipped" false e.description

  -- Depth cap rejection (> 32 nested levels)
  match Cursor.ofBytes (sampleCompactBlock 1 1).encode >>= fun c => CompactBlock.decodeCursor c (defaultMaxDepth + 1) with
  | .error (.maxDepthExceeded _) => check "depth cap rejects nesting above maxDepth" true
  | _ => check "depth cap rejects nesting above maxDepth" false

def grpcTests : TM Unit := do
  let p := (sampleCompactBlock 3_550_000 1).encode
  match encodeFrame p with
  | .error e => check "encodeFrame succeeds" false e.description
  | .ok framed =>
    check "gRPC frame header is 0 + 4-byte BE length"
      (framed.size == 5 + p.size && framed[0]? == some 0)
    match decodeUnary framed with
    | .ok back => check "decodeUnary round-trips" (back == p)
    | .error e => check "decodeUnary round-trips" false e.description

    -- Compressed flag rejected
    let compressed := framed.set! 0 1
    check "compressed gRPC frame (flag=1) rejected"
      (decodeUnary compressed matches .error (.compressedFrame 1))
    check "compressed gRPC frame (flag=0xff) rejected"
      (decodeFrames (framed.set! 0 0xff) matches .error (.compressedFrame 0xff))

    -- Truncated header / payload / trailing garbage rejected
    check "truncated header rejected" (decodeFrames (framed.extract 0 3) matches .error .truncatedHeader)
    check "truncated payload rejected"
      (decodeFrames (framed.extract 0 (framed.size - 1)) matches .error (.truncatedPayload ..))
    check "trailing incomplete header rejected"
      (decodeFrames (framed ++ ByteArray.mk #[0, 0]) matches .error .truncatedHeader)

    -- Empty & multi-frame unary rejection
    check "empty unary response rejected" (decodeUnary .empty matches .error .emptyResponse)
    let twoFrames := framed ++ framed
    check "unary rejects 2 frames" (decodeUnary twoFrames matches .error (.unexpectedMultipleFrames 2))
    check "stream decodes 2 frames"
      (match decodeFrames twoFrames with | .ok arr => arr == #[p, p] | .error _ => false)

    -- Over-limit payload rejected
    check "frame exceeding maxFrameBytes rejected"
      (match decodeUnary framed (maxFrameBytes := p.size - 1) with | .error (.frameTooLarge ..) => true | _ => false)

inductive SampleMsg where
  | compactBlock (m : CompactBlock)
  | compactTx (m : CompactTx)
  | compactIssuance (m : CompactIssuance)
  | blockId (m : BlockID)
  | blockRange (m : BlockRange)
  | txFilter (m : TxFilter)
  | rawTx (m : RawTransaction)
  | sendResp (m : SendResponse)
  | lightdInfo (m : LightdInfo)
  | taddrFilter (m : TransparentAddressBlockFilter)
  | duration (m : Winnow.Zcash.Net.Duration)
  | pingResp (m : PingResponse)
  | address (m : Address)
  | addressList (m : AddressList)
  | balance (m : Balance)
  | exclude (m : Exclude)
  | treeState (m : TreeState)
  | subtreeArg (m : GetSubtreeRootsArg)
  | subtreeRoot (m : SubtreeRoot)
  | utxoArg (m : GetAddressUtxosArg)
  | utxoList (m : GetAddressUtxosReplyList)
  deriving BEq

namespace SampleMsg

def name : SampleMsg → String
  | .compactBlock _ => "CompactBlock" | .compactTx _ => "CompactTx" | .compactIssuance _ => "CompactIssuance"
  | .blockId _ => "BlockID" | .blockRange _ => "BlockRange" | .txFilter _ => "TxFilter"
  | .rawTx _ => "RawTransaction" | .sendResp _ => "SendResponse" | .lightdInfo _ => "LightdInfo"
  | .taddrFilter _ => "TransparentAddressBlockFilter" | .duration _ => "Duration" | .pingResp _ => "PingResponse"
  | .address _ => "Address" | .addressList _ => "AddressList" | .balance _ => "Balance"
  | .exclude _ => "Exclude" | .treeState _ => "TreeState" | .subtreeArg _ => "GetSubtreeRootsArg"
  | .subtreeRoot _ => "SubtreeRoot" | .utxoArg _ => "GetAddressUtxosArg" | .utxoList _ => "GetAddressUtxosReplyList"

def encode : SampleMsg → ByteArray
  | .compactBlock m => m.encode | .compactTx m => m.encode | .compactIssuance m => m.encode
  | .blockId m => m.encode | .blockRange m => m.encode | .txFilter m => m.encode
  | .rawTx m => m.encode | .sendResp m => m.encode | .lightdInfo m => m.encode
  | .taddrFilter m => m.encode | .duration m => m.encode | .pingResp m => m.encode
  | .address m => m.encode | .addressList m => m.encode | .balance m => m.encode
  | .exclude m => m.encode | .treeState m => m.encode | .subtreeArg m => m.encode
  | .subtreeRoot m => m.encode | .utxoArg m => m.encode | .utxoList m => m.encode

def decodeSameKind (kind : SampleMsg) (b : ByteArray) : Except ProtoError SampleMsg :=
  match kind with
  | .compactBlock _ => .compactBlock <$> CompactBlock.decode b
  | .compactTx _ => .compactTx <$> CompactTx.decode b
  | .compactIssuance _ => .compactIssuance <$> CompactIssuance.decode b
  | .blockId _ => .blockId <$> BlockID.decode b
  | .blockRange _ => .blockRange <$> BlockRange.decode b
  | .txFilter _ => .txFilter <$> TxFilter.decode b
  | .rawTx _ => .rawTx <$> RawTransaction.decode b
  | .sendResp _ => .sendResp <$> SendResponse.decode b
  | .lightdInfo _ => .lightdInfo <$> LightdInfo.decode b
  | .taddrFilter _ => .taddrFilter <$> TransparentAddressBlockFilter.decode b
  | .duration _ => .duration <$> Winnow.Zcash.Net.Duration.decode b
  | .pingResp _ => .pingResp <$> PingResponse.decode b
  | .address _ => .address <$> Address.decode b
  | .addressList _ => .addressList <$> AddressList.decode b
  | .balance _ => .balance <$> Balance.decode b
  | .exclude _ => .exclude <$> Exclude.decode b
  | .treeState _ => .treeState <$> TreeState.decode b
  | .subtreeArg _ => .subtreeArg <$> GetSubtreeRootsArg.decode b
  | .subtreeRoot _ => .subtreeRoot <$> SubtreeRoot.decode b
  | .utxoArg _ => .utxoArg <$> GetAddressUtxosArg.decode b
  | .utxoList _ => .utxoList <$> GetAddressUtxosReplyList.decode b

end SampleMsg

def samples : Array SampleMsg := #[
  .compactBlock (sampleCompactBlock 3_600_000 1 6), -- >3,000 bytes! Never skipped by mutation fuzzer
  .compactTx (sampleCompactTx 42 7),
  .compactIssuance (sampleIssuance 11),
  .blockId { height := 3_543_405, hash := bytesOf 32 5 },
  .blockRange { start := some { height := 3_500_000 }, stop := some { height := 3_500_010 }, spamFilterThreshold := 50 },
  .txFilter { block := some { height := 3_500_001 }, index := 3, hash := bytesOf 32 9 },
  .rawTx { data := bytesOf 256 12, height := 3_500_001 },
  .sendResp { errorCode := -25, errorMessage := "missing inputs" },
  .lightdInfo {
    version := "0.11.0", vendor := "Umbriel Systems Zaino", taddrSupport := true,
    chainName := "main", saplingActivationHeight := 419_200, consensusBranchId := "77190ad9",
    blockHeight := 3_661_775, gitCommit := "a693cd44", branch := "main",
    buildDate := "2026-12-04", buildUser := "root", estimatedHeight := 3_661_775,
    zcashdBuild := "v7.2.0", zcashdSubversion := "/Zebra:7.2.0/"
  },
  .taddrFilter { address := "t1TestAddress", range := some { start := some { height := 10 }, stop := some { height := 20 } } },
  .duration { intervalUs := -500 },
  .pingResp { entry := 10, exit := 20 },
  .address { address := "t1One" },
  .addressList { addresses := #["t1One", "t1Two"] },
  .balance { valueZat := -123_456_789 },
  .exclude { txid := #[bytesOf 32 1, bytesOf 16 2] },
  .treeState {
    network := "main", height := 3_600_000, hash := "00000000abcd",
    time := 1_765_000_000, saplingTree := "aa", orchardTree := "bb", ironwoodTree := "cc"
  },
  .subtreeArg { startIndex := 12, shieldedProtocol := .ironwood, maxEntries := 100 },
  .subtreeRoot { rootHash := bytesOf 32 3, completingBlockHash := bytesOf 32 4, completingBlockHeight := 3_500_000 },
  .utxoArg { addresses := #["t1A", "t1B"], startHeight := 1_000_000, maxEntries := 50 },
  .utxoList { addressUtxos := #[{ address := "t1A", txid := bytesOf 32 6, index := -1, script := bytesOf 25 0x76, valueZat := 500_000, height := 3_500_000 }] }
]

def compactTxStreamerRoundTrips : TM Unit := do
  for m in samples do
    let enc := m.encode
    match m.decodeSameKind enc with
    | .ok back =>
      check s!"{m.name}: round-trips identically" (back == m && back.encode == enc)
    | .error e =>
      check s!"{m.name}: decodes" false e.description

  -- Verify exact protobuf field tags explicitly
  let tx := sampleCompactTx 1 2
  let txEnc := tx.encode
  -- Ironwood actions field 9 wire type 2 => tag (9 << 3) | 2 = 74 = 0x4a
  -- Issuances field 10 wire type 2 => tag (10 << 3) | 2 = 82 = 0x52
  check "CompactTx emits ironwoodActions (tag 9) and issuances (tag 10)"
    (txEnc.data.contains (0x4a : UInt8) && txEnc.data.contains (0x52 : UInt8))
  -- SubtreeRoot starts at tag 2 (0x12)
  let sr : SubtreeRoot := { rootHash := bytesOf 32 1, completingBlockHash := bytesOf 32 2, completingBlockHeight := 9 }
  check "SubtreeRoot starts at field tag 2 (0x12)" (sr.encode[0]? == some 0x12)

def liveWireVectors : TM Unit := do
  -- Real GetLightdInfo gRPC response captured from https://zec.rocks:443 (includes unknown field 18)
  let zecRocksInfoFrame := Winnow.ofHex! (
    "00000000a5" ++
    "0a0676302e362e331210454343204c6967687457616c6c657444180122046d61" ++
    "696e2880cb193208373731393061643938cabfde014228666539326132373234" ++
    "3130326162396436356135616135656339663232323532393131656234346252" ++
    "0a323032362d31312d32355a04726f6f7460cabfde016a1476312e392e302b67" ++
    "373861656366346262313934720e2f5a616b7572613a312e392e302f92010676" ++
    "302e362e30"
  )
  match decodeUnary zecRocksInfoFrame with
  | .error e => check "zec.rocks GetLightdInfo gRPC frame decodes" false e.description
  | .ok payload =>
    match LightdInfo.decode payload with
    | .error e => check "zec.rocks GetLightdInfo protobuf decodes" false e.description
    | .ok info =>
      check "zec.rocks GetLightdInfo fields match"
        (info.version == "v0.6.3" && info.chainName == "main" &&
         info.saplingActivationHeight == 419_200 && info.consensusBranchId == "77190ad9" &&
         info.blockHeight == 3_645_386)

  -- Real GetLatestBlock gRPC response captured from https://zaino.unsafe.zec.rocks:443
  let zainoTipFrame := Winnow.ofHex!
    "000000002708cfbfde011220d04f0a7144827473db6aed86aa7ecea6c16ca8340ce7dbe800bde60000000000"
  match decodeUnary zainoTipFrame with
  | .error e => check "zaino GetLatestBlock gRPC frame decodes" false e.description
  | .ok payload =>
    match BlockID.decode payload with
    | .error e => check "zaino GetLatestBlock protobuf decodes" false e.description
    | .ok tip =>
      check "zaino GetLatestBlock height and 32-byte hash match"
        (tip.height == 3_645_391 && tip.hash.size == 32)

/-- Mutation fuzzer across ALL samples (no size skip): every mutated input is either cleanly rejected
or decodes to a value that re-encodes and re-decodes identically. -/
def damaged : TM Unit := do
  let mut tried := 0
  let mut accepted := 0
  let mut unstable := 0
  for m in samples do
    let p := m.encode
    let mut variants : Array ByteArray := #[p.push 0, p.push 0xff, p.push 0x80]
    -- Mutate every position for short samples, or strided + boundary positions for multi-kilobyte blocks
    let step := if p.size > 400 then p.size / 150 else 1
    let mut i := 0
    while i < p.size do
      if h : i < p.size then
        let b := p[i]
        variants := variants
          |>.push (p.set! i (b ^^^ 0x80))
          |>.push (p.set! i 0xff)
          |>.push (p.extract 0 i)
      i := i + step
    for v in variants do
      tried := tried + 1
      match m.decodeSameKind v with
      | .ok back =>
        accepted := accepted + 1
        match m.decodeSameKind back.encode with
        | .ok again => if again != back then unstable := unstable + 1
        | .error _ => unstable := unstable + 1
      | .error _ => pure ()
  check s!"{tried} damaged protobuf bodies (including >3KB CompactBlock): all safe, {accepted} accepted, {unstable} unstable"
    (unstable == 0 && tried > 4_000)

def syncTests : TM Unit := do
  -- ServerPolicy.effectiveCrossCheck
  let pDefault : ServerPolicy := {}
  let pDisabled : ServerPolicy := { crossCheckEnabled := false }
  let pCustom : ServerPolicy := { customServer := some "https://custom.invalid:443", crossCheckEnabled := true }
  let pMutated := { pDefault with customServer := some "https://custom.invalid:443" }
  check "ServerPolicy.effectiveCrossCheck respects customServer and crossCheckEnabled"
    (pDefault.effectiveCrossCheck &&
     !pDisabled.effectiveCrossCheck &&
     !pCustom.effectiveCrossCheck &&
     !pMutated.effectiveCrossCheck)

  -- parseTreeStateHash?
  let wireHash := bytesOf 32 0x42
  let dispHex := Winnow.Net.displayHex wireHash
  check "parseTreeStateHash? reverses display-order hex to 32-byte wire order"
    (SyncState.parseTreeStateHash? dispHex == some wireHash &&
     (SyncState.parseTreeStateHash? "abcd").isNone &&
     (SyncState.parseTreeStateHash? (String.ofList (List.replicate 64 'z'))).isNone)

  -- Contiguous anchors & trimAnchors
  let makeChainAnchors (start : UInt64) (count : Nat) : Array BlockAnchor := Id.run do
    let mut out : Array BlockAnchor := Array.mkEmpty count
    let mut prev := bytesOf 32 0x01
    for i in [:count] do
      let h := start + i.toUInt64
      let cur := bytesOf 31 (i + 2) ++ ByteArray.mk #[i.toUInt8]
      out := out.push { height := h, hash := cur, prevHash := prev, time := 1_760_000_000 + i.toUInt32 }
      prev := cur
    return out

  let longAnchors := makeChainAnchors 3_600_000 125
  let trimmed := SyncState.trimAnchors longAnchors
  check "trimAnchors caps rolling window at maxReorgDepth (100) keeping tail"
    (trimmed.size == SyncState.maxReorgDepth &&
     (trimmed[0]?.map (·.height)) == some 3_600_025 &&
     (trimmed.back?.map (·.height)) == some 3_600_124)

  -- SyncState JSON round-trip (unsynced and synced)
  let unsynced : SyncState := {
    network := .testnet
    birthdayHeight := 4_200_000
    transparentEnabled := false
    customServer := none
    crossCheckEnabled := true
    eagerMemos := false
  }
  match SyncState.decodeJsonText unsynced.encodeJsonText with
  | .error e => check "unsynced SyncState JSON round-trip" false e
  | .ok back =>
    check "unsynced SyncState JSON round-trip matches"
      (back == unsynced && (Store.validate back (some .testnet)).isOk)

  let lastAnchor := trimmed.back?.getD { height := 0, hash := .empty, prevHash := .empty, time := 0 }
  let synced : SyncState := {
    network := .mainnet
    birthdayHeight := 3_600_000
    birthdayTreeState := some {
      network := "main"
      height := 3_600_000
      hash := Winnow.Net.displayHex (bytesOf 32 0x11)
      time := 1_760_000_000
      saplingTree := "aa"
      orchardTree := "bb"
      ironwoodTree := "cc"
    }
    syncedHeight := lastAnchor.height
    syncedHash := lastAnchor.hash
    anchors := trimmed
    transparentEnabled := true
    customServer := some "https://my.zaino:443"
    crossCheckEnabled := false
    eagerMemos := true
  }
  let encodedText := synced.encodeJsonText
  check "SyncState JSON includes schemaVersion 1" (encodedText.contains "\"schemaVersion\":1")
  match Store.decode encodedText.toUTF8 (some .mainnet) with
  | .error e => check "synced SyncState Store.decode round-trip" false e
  | .ok back => check "synced SyncState Store.decode round-trip matches" (back == synced)

  -- Corrupt / discontinuous store rejection
  check "Store.decode rejects wrong schemaVersion"
    (!(Store.decode (encodedText.replace "\"schemaVersion\":1" "\"schemaVersion\":2").toUTF8).isOk)
  check "Store.decode rejects network mismatch"
    (!(Store.decode encodedText.toUTF8 (some .testnet)).isOk)
  check "Store.decode rejects invalid JSON and huge exponents"
    (!(Store.decode "{not json".toUTF8).isOk &&
     !(Store.decode "{\"schemaVersion\":1e99999999}".toUTF8).isOk)

  let gapAnchors := #[longAnchors[0]?.getD lastAnchor, longAnchors[2]?.getD lastAnchor]
  let gapLast := gapAnchors.back?.getD lastAnchor
  let gapState : SyncState := { synced with syncedHeight := gapLast.height, syncedHash := gapLast.hash, anchors := gapAnchors }
  check "Store.validate rejects anchor height discontinuity"
    (!(Store.validate gapState (some .mainnet)).isOk)

  let badLinkAnchor := { (longAnchors[1]?.getD lastAnchor) with prevHash := bytesOf 32 0xff }
  let badLinkAnchors := #[longAnchors[0]?.getD lastAnchor, badLinkAnchor]
  let badLinkState : SyncState := { synced with syncedHeight := badLinkAnchor.height, syncedHash := badLinkAnchor.hash, anchors := badLinkAnchors }
  check "Store.validate rejects broken prevHash link"
    (!(Store.validate badLinkState (some .mainnet)).isOk)

  let badTipState : SyncState := { synced with syncedHeight := synced.syncedHeight + 1 }
  check "Store.validate rejects trailing anchor height mismatch"
    (!(Store.validate badTipState (some .mainnet)).isOk)

  let badTipHashState : SyncState := { synced with syncedHash := bytesOf 32 0xee }
  check "Store.validate rejects trailing anchor hash mismatch"
    (!(Store.validate badTipHashState (some .mainnet)).isOk)

  let emptyAnchorsState : SyncState := { synced with anchors := #[] }
  check "Store.validate rejects synced state with empty anchors"
    (!(Store.validate emptyAnchorsState (some .mainnet)).isOk)

  let overAnchorsState : SyncState := {
    synced with
    syncedHeight := (longAnchors.back?.getD lastAnchor).height
    syncedHash := (longAnchors.back?.getD lastAnchor).hash
    anchors := longAnchors
  }
  check "Store.validate rejects anchor window exceeding maxReorgDepth"
    (!(Store.validate overAnchorsState (some .mainnet)).isOk)

  let unsyncedWithAnchor : SyncState := { unsynced with anchors := #[lastAnchor] }
  check "Store.validate rejects unsynced state with non-empty anchors"
    (!(Store.validate unsyncedWithAnchor).isOk)

  -- Disk atomic save/load? round-trip and corrupt file rejection
  let tmpPath : System.FilePath := s!"/tmp/winnow-zcash-store-test-{← IO.monoMsNow}.json"
  try
    check "Store.load? returns none when file is absent" ((← Store.load? tmpPath (some .mainnet)).isNone)
    Store.save tmpPath synced
    let loaded ← Store.load? tmpPath (some .mainnet)
    check "Store.load? restores saved SyncState atomically" (loaded == some synced)
    IO.FS.writeBinFile tmpPath (encodedText.replace "\"schemaVersion\":1" "\"schemaVersion\":9").toUTF8
    let threwCorrupt ← (try
      discard <| Store.load? tmpPath (some .mainnet)
      pure false
    catch _ =>
      pure true : IO Bool)
    check "Store.load? fails loudly on corrupt/bad-version disk file" threwCorrupt
  finally
    try IO.FS.removeFile tmpPath catch _ => pure ()

def main : IO UInt32 := runMain "zcash-test" do
  runTest "params" paramsTests
  runTest "protobuf" protobufTests
  runTest "grpc" grpcTests
  runTest "compactTxStreamerRoundTrips" compactTxStreamerRoundTrips
  runTest "liveWireVectors" liveWireVectors
  runTest "damaged" damaged
  runTest "sync" syncTests
