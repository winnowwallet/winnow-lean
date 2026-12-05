import WinnowZcash

/-! # Fake Zaino / lightwalletd server and fault injector

Provides both:
* an in-memory `GrpcPost` mock (`mockPost`) recording every `GrpcRequest` (URL, headers, SOCKS proxy,
  framed body) and supporting deterministic fault injection;
* a loopback TCP HTTP/1.1 gRPC server (`fakeZainoServer`) on `127.0.0.1` so `curlHttp2Post` exercises
  real socket I/O and HTTP header/trailer parsing without external network access. -/

namespace ZcashTestKit
open Winnow Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO
open Winnow.Net (PeerEndpoint)
open Winnow.IO (NetError NetM spawn)

def filledBytes (size : Nat) (tag : UInt8) : ByteArray :=
  ByteArray.mk (Array.replicate size tag)

def hashOfHeight (seed : UInt8) (h : UInt64) : ByteArray :=
  let base := filledBytes 24 seed
  base ++ Winnow.u64LE h

inductive FaultMode where
  | none
  | httpStatus (code : Nat)
  | grpcStatus (code : Nat) (message : String := "injected error")
  | compressedFrame (flag : UInt8 := 1)
  | truncatedPayload
  | truncatedHeader
  | trailingGarbage (extra : ByteArray)
  | emptyBody
  | oversizedHeader (claimedLen : UInt32)
  | badProtobuf
  | wrongChain (chainName : String)
  | breakPrevHash (atHeight : UInt64)
  | skipHeight (atHeight : UInt64)
  | wrongHeight (atHeight reported : UInt64)
  | transportFailure (reason : String)
  deriving BEq, Inhabited

structure FakeZainoState where
  params : NetworkParams := NetworkParams.mainnet
  info : LightdInfo := {
    version := "0.11.0-fake"
    vendor := "Winnow FakeZaino"
    taddrSupport := true
    chainName := "main"
    saplingActivationHeight := 419_200
    consensusBranchId := NetworkUpgrade.nu7.branchIdHex
    blockHeight := 3_600_005
    estimatedHeight := 3_600_005
    zcashdBuild := "v7.2.0"
    zcashdSubversion := "/Zebra:7.2.0/"
  }
  blocks : Array CompactBlock := #[]
  treeStates : Array (UInt64 × TreeState) := #[]
  transactions : Array (ByteArray × RawTransaction) := #[]
  utxos : Array GetAddressUtxosReply := #[]
  subtreeRoots : Array SubtreeRoot := #[]
  mempool : Array CompactTx := #[]
  sendErrorCode : Int32 := 0
  sendErrorMessage : String := ""
  fault : FaultMode := .none
  requests : Array GrpcRequest := #[]
  heardMethods : Array String := #[]
  deriving Inhabited

/-- Builds a contiguous synthetic chain of `count` blocks starting at `startHeight`. -/
def makeFakeChain (startHeight : UInt64) (count : Nat) (seed : UInt8 := 0x10)
    (params : NetworkParams := NetworkParams.mainnet) : FakeZainoState := Id.run do
  let mut blocks : Array CompactBlock := Array.mkEmpty count
  let mut treeStates : Array (UInt64 × TreeState) := Array.mkEmpty count
  let mut prevHash := if startHeight == 0 then filledBytes 32 0 else hashOfHeight seed (startHeight - 1)
  for i in [:count] do
    let h := startHeight + i.toUInt64
    let hHash := hashOfHeight seed h
    let tx : CompactTx := {
      index := 0
      hash := hashOfHeight (seed + 1) h
      fee := 10_000
      spends := #[{ nf := hashOfHeight (seed + 2) h }]
      outputs := #[{ cmu := hashOfHeight (seed + 3) h, epk := hashOfHeight (seed + 4) h, ciphertext := filledBytes 52 (seed + 5) }]
      actions := #[{ nullifier := hashOfHeight (seed + 6) h, cmx := hashOfHeight (seed + 7) h,
                     ephemeralKey := hashOfHeight (seed + 8) h, ciphertext := filledBytes 52 (seed + 9) }]
      ironwoodActions := #[{ nullifier := hashOfHeight (seed + 10) h, cmx := hashOfHeight (seed + 11) h,
                             ephemeralKey := hashOfHeight (seed + 12) h, ciphertext := filledBytes 52 (seed + 13) }]
    }
    let blk : CompactBlock := {
      protoVersion := 4
      height := h
      hash := hHash
      prevHash
      time := 1_760_000_000 + i.toUInt32 * 25
      vtx := #[tx]
    }
    blocks := blocks.push blk
    treeStates := treeStates.push (h, {
      network := params.chainName
      height := h
      hash := Winnow.Net.displayHex hHash
      time := blk.time
      saplingTree := "00"
      orchardTree := "01"
      ironwoodTree := "02"
    })
    prevHash := hHash
  let tipHeight := if count == 0 then startHeight else startHeight + (count - 1).toUInt64
  return {
    params
    info := {
      version := "0.11.0-fake"
      vendor := "Winnow FakeZaino"
      taddrSupport := true
      chainName := params.chainName
      saplingActivationHeight := params.saplingActivationHeight
      consensusBranchId := NetworkUpgrade.nu7.branchIdHex
      blockHeight := tipHeight
      estimatedHeight := tipHeight
      zcashdBuild := "v7.2.0"
      zcashdSubversion := "/Zebra:7.2.0/"
    }
    blocks
    treeStates
    transactions := blocks.map fun b =>
      let txHash := match b.vtx[0]? with | some t => t.hash | none => b.hash
      (txHash, { data := filledBytes 64 seed, height := b.height })
    utxos := #[{
      address := "t1FakeAddress0000000000000000000000"
      txid := hashOfHeight (seed + 1) tipHeight
      index := 0
      script := filledBytes 25 0x76
      valueZat := 100_000_000
      height := tipHeight
    }]
    subtreeRoots := #[{
      rootHash := filledBytes 32 (seed + 14)
      completingBlockHash := prevHash
      completingBlockHeight := tipHeight
    }]
    mempool := #[{
      index := 0
      hash := filledBytes 32 (seed + 15)
      ironwoodActions := #[{ nullifier := filledBytes 32 (seed + 16), cmx := filledBytes 32 (seed + 17),
                             ephemeralKey := filledBytes 32 (seed + 18), ciphertext := filledBytes 52 (seed + 19) }]
    }]
  }

private def methodNameFromPath (path : String) : String :=
  match path.splitOn servicePrefix with
  | [_, m] => m
  | _ => path

private def applyBodyFault (fault : FaultMode) (encodedBody : ByteArray) : GrpcResponse :=
  match fault with
  | .httpStatus code => { status := code, body := .empty }
  | .grpcStatus code msg => { status := 200, body := .empty, grpcStatus := some code, grpcMessage := some msg }
  | .compressedFrame flag =>
    let patched := if encodedBody.size > 0 then encodedBody.set! 0 flag else ByteArray.mk #[flag, 0, 0, 0, 0]
    { status := 200, body := patched, grpcStatus := some 0 }
  | .truncatedPayload =>
    let cut := if encodedBody.size > 5 then encodedBody.extract 0 (encodedBody.size - 1) else ByteArray.mk #[0, 0, 0, 0, 4, 1, 2]
    { status := 200, body := cut, grpcStatus := some 0 }
  | .truncatedHeader =>
    { status := 200, body := encodedBody ++ ByteArray.mk #[0, 0, 1], grpcStatus := some 0 }
  | .trailingGarbage extra =>
    { status := 200, body := encodedBody ++ extra, grpcStatus := some 0 }
  | .emptyBody =>
    { status := 200, body := .empty, grpcStatus := some 0 }
  | .oversizedHeader claimedLen =>
    let body := ByteArray.mk #[0] ++ Winnow.u32BE claimedLen ++ ByteArray.mk #[0x08, 0x01]
    { status := 200, body, grpcStatus := some 0 }
  | .badProtobuf =>
    let frame := match Grpc.encodeFrame (ByteArray.mk #[0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x02]) with
      | .ok f => f | .error _ => .empty
    { status := 200, body := frame, grpcStatus := some 0 }
  | _ => { status := 200, body := encodedBody, grpcStatus := some 0 }

private def frameOne (payload : ByteArray) : ByteArray :=
  match Grpc.encodeFrame payload with
  | .ok f => f
  | .error _ => .empty

private def frameMany (payloads : Array ByteArray) : ByteArray :=
  match Grpc.encodeFrames payloads with
  | .ok f => f
  | .error _ => .empty

/-- Processes one gRPC method + framed request against `FakeZainoState`. -/
def handleFakeRpc (st : FakeZainoState) (method : String) (reqFrame : ByteArray) : IO GrpcResponse := do
  let reqBytes ← match Grpc.decodeUnary reqFrame with
    | .ok p => pure p
    | .error e => return { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
  let rawResp : GrpcResponse ← match method with
    | "GetLightdInfo" =>
      let info := match st.fault with
        | .wrongChain name => { st.info with chainName := name }
        | _ => st.info
      pure { status := 200, body := frameOne info.encode, grpcStatus := some 0 }
    | "GetLatestBlock" =>
      match st.blocks.back? with
      | some tip => pure { status := 200, body := frameOne (BlockID.encode { height := tip.height, hash := tip.hash }), grpcStatus := some 0 }
      | none => pure { status := 200, body := .empty, grpcStatus := some 5, grpcMessage := some "no blocks" }
    | "GetBlock" =>
      match BlockID.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok bid =>
        let found := st.blocks.find? fun b =>
          if !bid.hash.isEmpty then b.hash == bid.hash else b.height == bid.height
        match found with
        | some b => pure { status := 200, body := frameOne b.encode, grpcStatus := some 0 }
        | none => pure { status := 200, body := .empty, grpcStatus := some 5, grpcMessage := some "block not found" }
    | "GetBlockRange" =>
      match BlockRange.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok r =>
        let sH := (r.start.map (·.height)).getD 0
        let eH := (r.stop.map (·.height)).getD 0
        let mut selected := st.blocks.filter fun b => sH ≤ b.height && b.height ≤ eH
        selected := selected.filterMap fun b =>
          match st.fault with
          | .skipHeight h => if b.height == h then none else some b
          | .breakPrevHash h =>
            if b.height == h then some { b with prevHash := filledBytes 32 0xff } else some b
          | .wrongHeight h rep =>
            if b.height == h then some { b with height := rep } else some b
          | _ => some b
        pure { status := 200, body := frameMany (selected.map CompactBlock.encode), grpcStatus := some 0 }
    | "GetTransaction" =>
      match TxFilter.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok f =>
        match st.transactions.find? (fun (h, _) => h == f.hash) with
        | some (_, tx) => pure { status := 200, body := frameOne tx.encode, grpcStatus := some 0 }
        | none => pure { status := 200, body := .empty, grpcStatus := some 5, grpcMessage := some "tx not found" }
    | "SendTransaction" =>
      match RawTransaction.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok _ =>
        let resp : SendResponse := { errorCode := st.sendErrorCode, errorMessage := st.sendErrorMessage }
        pure { status := 200, body := frameOne resp.encode, grpcStatus := some 0 }
    | "GetTreeState" =>
      match BlockID.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok bid =>
        match st.treeStates.find? (fun (h, _) => h == bid.height) with
        | some (_, ts) =>
          let ts' := match st.fault with | .wrongChain name => { ts with network := name } | _ => ts
          pure { status := 200, body := frameOne ts'.encode, grpcStatus := some 0 }
        | none => pure { status := 200, body := .empty, grpcStatus := some 5, grpcMessage := some "tree state not found" }
    | "GetTaddressTxids" =>
      pure { status := 200, body := frameMany (st.transactions.map (·.2.encode)), grpcStatus := some 0 }
    | "GetTaddressBalance" =>
      let total : Int64 := st.utxos.foldl (fun acc u => acc + u.valueZat) 0
      pure { status := 200, body := frameOne (Balance.encode { valueZat := total }), grpcStatus := some 0 }
    | "GetMempoolTx" =>
      match Exclude.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok ex =>
        let kept := st.mempool.filter fun tx => !(ex.txid.any fun pref => tx.hash.extract 0 pref.size == pref)
        pure { status := 200, body := frameMany (kept.map CompactTx.encode), grpcStatus := some 0 }
    | "GetMempoolStream" =>
      pure { status := 200, body := frameMany (st.transactions.map (·.2.encode)), grpcStatus := some 0 }
    | "GetSubtreeRoots" =>
      pure { status := 200, body := frameMany (st.subtreeRoots.map SubtreeRoot.encode), grpcStatus := some 0 }
    | "GetAddressUtxos" =>
      pure { status := 200, body := frameOne (GetAddressUtxosReplyList.encode { addressUtxos := st.utxos }), grpcStatus := some 0 }
    | "GetAddressUtxosStream" =>
      pure { status := 200, body := frameMany (st.utxos.map GetAddressUtxosReply.encode), grpcStatus := some 0 }
    | "Ping" =>
      match Duration.decode reqBytes with
      | .error e => pure { status := 200, body := .empty, grpcStatus := some 3, grpcMessage := some e.description }
      | .ok _ => pure { status := 200, body := frameOne (PingResponse.encode { entry := 1, exit := 2 }), grpcStatus := some 0 }
    | other =>
      pure { status := 200, body := .empty, grpcStatus := some 12, grpcMessage := some s!"unknown method {other}" }
  if rawResp.grpcStatus != some 0 then
    return rawResp
  return applyBodyFault st.fault rawResp.body

/-- In-memory `GrpcPost` backed by `FakeZainoState`. -/
def mockPost (stateRef : IO.Ref FakeZainoState) : GrpcPost := fun req => do
  let st ← stateRef.get
  let method := methodNameFromPath req.url
  stateRef.modify fun s => { s with requests := s.requests.push req, heardMethods := s.heardMethods.push method }
  if let .transportFailure reason := st.fault then
    throw (.http (.transport reason))
  let resp ← handleFakeRpc st method req.body
  if resp.body.size > req.maximumBytes then
    throw (.http .tooLarge)
  return resp

/-! ## Loopback TCP HTTP/1.1 gRPC fixture for `curlHttp2Post` -/

structure FakeZainoServer where
  endpoint : PeerEndpoint
  url : String
  state : IO.Ref FakeZainoState

private def findHeaderEnd (buf : ByteArray) : Option Nat := Id.run do
  if buf.size < 4 then return none
  for i in [0 : buf.size - 3] do
    if h : i + 3 < buf.size then
      if buf[i]'(by omega) == 13 && buf[i + 1]'(by omega) == 10 &&
         buf[i + 2]'(by omega) == 13 && buf[i + 3]'(by omega) == 10 then
        return some i
  return none

private def parseHttpRequestHead (head : String) : String × Nat := Id.run do
  let lines := (head.replace "\r\n" "\n").splitOn "\n"
  let path := match lines.head? with
    | some reqLine => match reqLine.splitOn " " with
      | _ :: p :: _ => p
      | _ => ""
    | none => ""
  let mut contentLength : Nat := 0
  for line in lines.drop 1 do
    match line.splitOn ":" with
    | k :: vs =>
      if k.trimAscii.toString.toLower == "content-length" then
        if let some n := (":".intercalate vs).trimAscii.toString.toNat? then
          contentLength := n
    | [] => pure ()
  return (path, contentLength)

/-- Starts a loopback HTTP/1.1 gRPC server on `127.0.0.1` compatible with `curlHttp2Post`. -/
def fakeZainoServer (initial : FakeZainoState := makeFakeChain 3_600_000 5) : IO FakeZainoServer := do
  let stateRef ← IO.mkRef initial
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
  server.listen 32
  let port := (← server.getSockName).port
  spawn do
    let keep := server
    repeat
      let sock ← keep.accept.block
      spawn do
        try
          let mut buf := ByteArray.empty
          let mut headerEnd : Option Nat := none
          while headerEnd.isNone && buf.size < 65_536 do
            let some chunk ← (sock.recv? 8192).block | break
            if chunk.isEmpty then break
            buf := buf ++ chunk
            headerEnd := findHeaderEnd buf
          if let some hEnd := headerEnd then
            let headBytes := buf.extract 0 hEnd
            let headStr := Winnow.Text.decodeUTF8Lossy headBytes
            let (path, contentLen) := parseHttpRequestHead headStr
            if contentLen ≤ 16 * 1024 * 1024 then
              let mut body := buf.extract (hEnd + 4) buf.size
              while body.size < contentLen do
                let some chunk ← (sock.recv? 65536).block | break
                if chunk.isEmpty then break
                body := body ++ chunk
              let reqBody := body.extract 0 (min body.size contentLen)
              let method := methodNameFromPath path
              let st ← stateRef.get
              stateRef.modify fun s => { s with heardMethods := s.heardMethods.push method }
              unless st.fault matches .transportFailure _ do
                let resp ← handleFakeRpc st method reqBody
                let grpcHdr := match resp.grpcStatus with
                  | some gs =>
                    let msgHdr := match resp.grpcMessage with
                      | some m => s!"grpc-message: {m}\r\n"
                      | none => ""
                    s!"grpc-status: {gs}\r\n{msgHdr}"
                  | none => ""
                let hdr := s!"HTTP/1.1 {resp.status} OK\r\nContent-Type: application/grpc\r\n{grpcHdr}Content-Length: {resp.body.size}\r\nConnection: close\r\n\r\n"
                (sock.send (hdr.toUTF8 ++ resp.body)).block
                (sock.shutdown).block
                discard <| (sock.recv? 1024).block
        catch _ => pure ()
        try (sock.shutdown).block catch _ => pure ()
  let endpoint : PeerEndpoint := { host := "127.0.0.1", port }
  return { endpoint, url := s!"http://127.0.0.1:{port}", state := stateRef }

end ZcashTestKit
