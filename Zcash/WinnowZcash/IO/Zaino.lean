import Winnow.IO.Base
import Winnow.IO.Gateways
import Winnow.IO.Http
import WinnowZcash.Params
import WinnowZcash.Net.Grpc
import WinnowZcash.Net.CompactBlock

/-! # Zaino / lightwalletd gRPC client (`CompactTxStreamer`)

Uses `Winnow.IO` routing (`PeerGatewayConfiguration`, `parseURL`, `permitsURL`, `NetError`, `NetM`,
`PeerEndpoint`) without modifying `../Lean`.

The HTTP/2 transport is injected as `GrpcPost`:
* in production iOS, `LeanNative`'s `http.request` capability (`POST` with `Content-Type: application/grpc`,
  no `TE: trailers`);
* in macOS/Linux tests and `zcash-live-check`, `curlHttp2Post` using `curl --http2 --proto =http,https
  --max-redirs 0` and `--socks5-hostname` when routed through Tor. -/

namespace Winnow.Zcash.IO
open Winnow Winnow.IO Winnow.Net Winnow.Zcash Winnow.Zcash.Net

def servicePrefix : String := "/cash.z.wallet.sdk.rpc.CompactTxStreamer/"
def defaultMaxGrpcBytes : Nat := 16 * 1024 * 1024
def defaultMaxBlockRange : Nat := 10_000

/-- An HTTP POST matching `LeanNative`'s `http.request` capability. -/
structure GrpcRequest where
  url : String
  headers : List (String × String) := [("Content-Type", "application/grpc")]
  body : ByteArray
  maximumBytes : Nat := defaultMaxGrpcBytes
  timeoutSeconds : Nat := 30
  socks : Option PeerEndpoint := none
  deriving Inhabited

/-- The HTTP response; `grpcStatus`/`grpcMessage` are populated when trailers/headers are exposed
(e.g. `curlHttp2Post`) and `none` under `LeanNative` `http.request`. -/
structure GrpcResponse where
  status : Nat
  body : ByteArray
  grpcStatus : Option Nat := none
  grpcMessage : Option String := none
  deriving Inhabited

abbrev GrpcPost := GrpcRequest → NetM GrpcResponse

/-! ## URL validation and gateway routing -/

/-- Validates a Zaino/lightwalletd server base URL (`http` or `https`, non-empty host, no credentials,
valid port, no query/fragment/subpath) and returns its normalized `scheme://host:port` base. -/
def validateServerURL (raw : String) (requireTls : Bool := false) : Except NetError (ParsedURL × String) := do
  let some u := parseURL raw | throw (.http .unavailable)
  unless permitsURL u do throw (.http .unavailable)
  let scheme := u.scheme.toLower
  if requireTls && scheme != "https" then throw (.http .unavailable)
  unless u.rest.isEmpty || u.rest == "/" do throw (.http .unavailable)
  let port := u.port.getD (if scheme == "https" then 443 else 80)
  let hostLower := u.host.toLower
  let renderedHost := if hostLower.contains ':' then s!"[{hostLower}]" else hostLower
  let canonical := s!"{scheme}://{renderedHost}:{port}"
  return ({ u with scheme, host := hostLower, port := some port, rest := "" }, canonical)

/-- Resolves the SOCKS5 gateway for `url` under `gateways`:
* rejects invalid gateway configs and `.i2p` targets (no I2P outproxy for gRPC);
* refuses clearnet targets on I2P-only configurations (`!gateways.permitsHTTP`);
* routes `.onion` targets through `torProxy` (never clearnet);
* routes clearnet targets direct when `.clearnet` is enabled, else through `torProxy`. -/
def resolveRoute (gateways : PeerGatewayConfiguration) (u : ParsedURL) :
    Except NetError (Option PeerEndpoint × Nat) := do
  unless gateways.isValid do throw (.http .unavailable)
  match PeerNetwork.ofHost u.host with
  | .i2p => throw (.http .unavailable)
  | .tor =>
    unless gateways.networks.contains .tor && PeerGatewayConfiguration.validProxy gateways.torProxy do
      throw (.http .unavailable)
    return (gateways.torProxy, 90)
  | .clearnet =>
    unless gateways.permitsHTTP do throw (.http .unavailable)
    let proxy := gateways.httpProxy
    unless proxy.isNone || PeerGatewayConfiguration.validProxy proxy do throw (.http .unavailable)
    return (proxy, if proxy.isSome then 90 else 30)

/-! ## `curl` HTTP/2 transport for tests and CLI tools -/

private def hasCRLF (s : String) : Bool :=
  s.toList.any fun c => c == '\r' || c == '\n' || c.toNat == 0

private def parseHeaderBlock (headerText : String) : Option Nat × Option Nat × Option String := Id.run do
  let normalized := headerText.replace "\r\n" "\n"
  let lines := normalized.splitOn "\n"
  let mut httpStatus : Option Nat := none
  let mut grpcStatus : Option Nat := none
  let mut grpcMessage : Option String := none
  for line in lines do
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then continue
    if trimmed.startsWith "HTTP/" then
      match trimmed.splitOn " " with
      | _ :: codeStr :: _ =>
        if let some code := codeStr.toNat? then
          httpStatus := some code
      | _ => pure ()
    else
      match trimmed.splitOn ":" with
      | k :: vs =>
        let key := k.trimAscii.toString.toLower
        let value := (":".intercalate vs).trimAscii.toString
        if key == "grpc-status" then
          grpcStatus := value.toNat?
        else if key == "grpc-message" then
          grpcMessage := some value
      | [] => pure ()
  return (httpStatus, grpcStatus, grpcMessage)

/-- One HTTP/2 POST using `curl --http2 --proto =http,https --max-redirs 0`, with `--socks5-hostname`
when a proxy is configured. Never sends `TE: trailers` so behavior matches iOS `NSURLSession`. -/
def curlHttp2Post (curl : String := "curl") : GrpcPost := fun req => do
  let some parsed := parseURL req.url | throw (.http .unavailable)
  unless permitsURL parsed do throw (.http .unavailable)
  if let some p := req.socks then
    unless PeerGatewayConfiguration.validProxy (some p) do throw (.http .unavailable)
  for (k, v) in req.headers do
    if k.isEmpty || hasCRLF k || hasCRLF v then throw (.http .unavailable)
  let (hh, hpath) ← IO.FS.createTempFile
  hh.flush
  drop hh
  try
    let mut args := #[
      "-sS", "--http2", "--proto", "=http,https", "--max-redirs", "0", "--no-keepalive",
      "--connect-timeout", toString req.timeoutSeconds,
      "--speed-limit", "1", "--speed-time", toString req.timeoutSeconds,
      "--max-time", toString req.timeoutSeconds,
      "-D", hpath.toString, "-o", "-", "-X", "POST", "-H", "Expect:", "--data-binary", "@-"
    ]
    for (k, v) in req.headers do
      args := args ++ #["-H", s!"{k}: {v}"]
    if let some p := req.socks then
      let proxyAddr := if p.host.contains ':' then s!"[{p.host}]:{p.port}" else s!"{p.host}:{p.port}"
      args := args ++ #["--socks5-hostname", proxyAddr]
    args := args ++ #["--", req.url]
    let child ← IO.Process.spawn { cmd := curl, args, stdout := .piped, stderr := .piped, stdin := .piped }
    let (stdinHandle, child) ← child.takeStdin
    stdinHandle.write req.body
    stdinHandle.flush
    drop stdinHandle
    let mut body := ByteArray.empty
    let mut truncated := false
    repeat
      let chunk ← child.stdout.read 65_536
      if chunk.isEmpty then break
      body := body ++ chunk
      if body.size > req.maximumBytes then
        truncated := true
        child.kill
        break
    let err ← child.stderr.readToEnd
    let code ← child.wait
    let headerText ← try IO.FS.readFile hpath catch _ => pure ""
    let (httpStatus, grpcStatus, grpcMessage) := parseHeaderBlock headerText
    match httpStatus with
    | none =>
      if truncated then throw (.http .tooLarge)
      throw (.http (.transport s!"curl exited {code}: {err.trimAscii}"))
    | some st =>
      if truncated then throw (.http .tooLarge)
      if code != 0 then throw (.http (.transport s!"curl exited {code}: {err.trimAscii}"))
      return { status := st, body, grpcStatus, grpcMessage }
  finally
    try IO.FS.removeFile hpath catch _ => pure ()
where
  drop {α : Type} (_ : α) : IO Unit := pure ()

/-! ## `ZainoClient` -/

structure ZainoClient where
  params : NetworkParams
  baseUrl : String
  parsedBase : ParsedURL
  post : GrpcPost
  gateways : PeerGatewayConfiguration := {}
  requireTls : Bool := false
  maxResponseBytes : Nat := defaultMaxGrpcBytes
  maxBlockRange : Nat := defaultMaxBlockRange

namespace ZainoClient

def new (params : NetworkParams) (serverUrl : String) (post : GrpcPost)
    (gateways : PeerGatewayConfiguration := {}) (requireTls : Bool := false)
    (maxResponseBytes : Nat := defaultMaxGrpcBytes) : Except NetError ZainoClient := do
  let (parsedBase, baseUrl) ← validateServerURL serverUrl requireTls
  let _ ← resolveRoute gateways parsedBase
  return { params, baseUrl, parsedBase, post, gateways, requireTls, maxResponseBytes }

private def mapGrpcError (e : Grpc.GrpcError) : NetError :=
  match e with
  | .frameTooLarge .. => .http .tooLarge
  | _ => .other s!"gRPC framing error: {e.description}"

private def mapProtoError (e : Protobuf.ProtoError) : NetError :=
  .other s!"protobuf decode error: {e.description}"

private def callRaw (c : ZainoClient) (method : String) (requestPayload : ByteArray)
    (timeoutOverride : Option Nat := none) : NetM ByteArray := do
  let (socks, defaultTimeout) ← match resolveRoute c.gateways c.parsedBase with
    | .ok r => pure r
    | .error e => throw e
  let framedReq ← match Grpc.encodeFrame requestPayload c.maxResponseBytes with
    | .ok f => pure f
    | .error e => throw (mapGrpcError e)
  let url := c.baseUrl ++ servicePrefix ++ method
  let resp ← c.post {
    url
    headers := [("Content-Type", "application/grpc")]
    body := framedReq
    maximumBytes := c.maxResponseBytes
    timeoutSeconds := timeoutOverride.getD defaultTimeout
    socks
  }
  if resp.status != 200 then
    throw (.http (.status resp.status))
  if resp.body.size > c.maxResponseBytes then
    throw (.http .tooLarge)
  if let some st := resp.grpcStatus then
    if st != 0 then
      let msg := resp.grpcMessage.getD ""
      throw (.other s!"gRPC status {st}{if msg.isEmpty then "" else ": " ++ msg}")
  return resp.body

private def callUnary {Req Resp : Type} (c : ZainoClient) (method : String)
    (encodeReq : Req → ByteArray) (decodeResp : ByteArray → Except Protobuf.ProtoError Resp)
    (req : Req) : NetM Resp := do
  let body ← c.callRaw method (encodeReq req)
  let payload ← match Grpc.decodeUnary body c.maxResponseBytes with
    | .ok p => pure p
    | .error e => throw (mapGrpcError e)
  match decodeResp payload with
  | .ok r => return r
  | .error e => throw (mapProtoError e)

private def callStream {Req Resp : Type} (c : ZainoClient) (method : String)
    (encodeReq : Req → ByteArray) (decodeResp : ByteArray → Except Protobuf.ProtoError Resp)
    (req : Req) : NetM (Array Resp) := do
  let body ← c.callRaw method (encodeReq req)
  let frames ← match Grpc.decodeFrames body c.maxResponseBytes with
    | .ok fs => pure fs
    | .error e => throw (mapGrpcError e)
  let mut out := Array.mkEmpty frames.size
  for f in frames do
    match decodeResp f with
    | .ok r => out := out.push r
    | .error e => throw (mapProtoError e)
  return out

/-! ### `CompactTxStreamer` RPCs -/

def getLightdInfo (c : ZainoClient) : NetM LightdInfo := do
  let info ← c.callUnary "GetLightdInfo" Empty.encode LightdInfo.decode {}
  if info.chainName != c.params.chainName then
    throw (.other s!"chain mismatch: expected {c.params.chainName}, got {info.chainName}")
  return info

def getLatestBlock (c : ZainoClient) : NetM BlockID := do
  let tip ← c.callUnary "GetLatestBlock" ChainSpec.encode BlockID.decode {}
  if tip.hash.size != 32 then
    throw (.other s!"invalid tip block hash length {tip.hash.size}")
  return tip

def getBlock (c : ZainoClient) (id : BlockID) : NetM CompactBlock := do
  let blk ← c.callUnary "GetBlock" BlockID.encode CompactBlock.decode id
  if blk.hash.size != 32 then
    throw (.other s!"invalid compact block hash length {blk.hash.size} at height {blk.height}")
  return blk

/-- Fetches consecutive compact blocks in `[startHeight, endHeight]` inclusive, verifying:
* `startHeight ≤ endHeight` and range size ≤ `c.maxBlockRange`;
* exact count `endHeight - startHeight + 1`;
* sequential heights `startHeight, startHeight + 1, ...`;
* 32-byte `hash` on every block and `prevHash == prev.hash` continuity across every adjacent pair. -/
def getBlockRange (c : ZainoClient) (startHeight endHeight : UInt64)
    (spamFilterThreshold : UInt64 := 0) : NetM (Array CompactBlock) := do
  if startHeight > endHeight then
    throw (.other s!"invalid block range {startHeight}..{endHeight}")
  let count := (endHeight - startHeight).toNat + 1
  if count > c.maxBlockRange then
    throw (.other s!"block range {count} exceeds limit {c.maxBlockRange}")
  let req : BlockRange := {
    start := some { height := startHeight }
    stop := some { height := endHeight }
    spamFilterThreshold
  }
  let blocks ← c.callStream "GetBlockRange" BlockRange.encode CompactBlock.decode req
  if blocks.size != count then
    throw (.other s!"block range {startHeight}..{endHeight}: expected {count} blocks, got {blocks.size}")
  for h : i in [:blocks.size] do
    let blk := blocks[i]'(h.2.1)
    let expectedHeight := startHeight + i.toUInt64
    if blk.height != expectedHeight then
      throw (.other s!"block height mismatch: expected {expectedHeight}, got {blk.height}")
    if blk.hash.size != 32 then
      throw (.other s!"invalid hash length {blk.hash.size} at height {blk.height}")
    if hPrev : i > 0 then
      have hi : i < blocks.size := h.2.1
      let prev := blocks[i - 1]'(by omega)
      if blk.prevHash.size != 32 then
        throw (.other s!"invalid prevHash length {blk.prevHash.size} at height {blk.height}")
      if blk.prevHash != prev.hash then
        throw (.other s!"prevHash discontinuity at height {blk.height}")
  return blocks

def getTransaction (c : ZainoClient) (filter : TxFilter) : NetM RawTransaction :=
  c.callUnary "GetTransaction" TxFilter.encode RawTransaction.decode filter

def sendTransaction (c : ZainoClient) (rawTx : ByteArray) (height : UInt64 := 0) : NetM SendResponse :=
  c.callUnary "SendTransaction" RawTransaction.encode SendResponse.decode { data := rawTx, height }

def getTaddressTxids (c : ZainoClient) (filter : TransparentAddressBlockFilter) : NetM (Array RawTransaction) :=
  c.callStream "GetTaddressTxids" TransparentAddressBlockFilter.encode RawTransaction.decode filter

def getTaddressBalance (c : ZainoClient) (addresses : Array String) : NetM Balance :=
  c.callUnary "GetTaddressBalance" AddressList.encode Balance.decode { addresses }

def getMempoolTx (c : ZainoClient) (excludeTxids : Array ByteArray := #[]) : NetM (Array CompactTx) :=
  c.callStream "GetMempoolTx" Exclude.encode CompactTx.decode { txid := excludeTxids }

def getMempoolStream (c : ZainoClient) : NetM (Array RawTransaction) :=
  c.callStream "GetMempoolStream" Empty.encode RawTransaction.decode {}

def getTreeState (c : ZainoClient) (id : BlockID) : NetM TreeState := do
  let ts ← c.callUnary "GetTreeState" BlockID.encode TreeState.decode id
  if ts.network != c.params.chainName then
    throw (.other s!"tree state network mismatch: expected {c.params.chainName}, got {ts.network}")
  return ts

def getSubtreeRoots (c : ZainoClient) (arg : GetSubtreeRootsArg) : NetM (Array SubtreeRoot) :=
  c.callStream "GetSubtreeRoots" GetSubtreeRootsArg.encode SubtreeRoot.decode arg

def getAddressUtxos (c : ZainoClient) (arg : GetAddressUtxosArg) : NetM GetAddressUtxosReplyList :=
  c.callUnary "GetAddressUtxos" GetAddressUtxosArg.encode GetAddressUtxosReplyList.decode arg

def getAddressUtxosStream (c : ZainoClient) (arg : GetAddressUtxosArg) : NetM (Array GetAddressUtxosReply) :=
  c.callStream "GetAddressUtxosStream" GetAddressUtxosArg.encode GetAddressUtxosReply.decode arg

def ping (c : ZainoClient) (intervalUs : Int64 := 0) : NetM PingResponse :=
  c.callUnary "Ping" Duration.encode PingResponse.decode { intervalUs }

end ZainoClient

/-! ## Multi-server tip cross-check -/

structure TipCrossCheck where
  commonHeight : UInt64
  commonHash : ByteArray
  primaryTip : BlockID
  secondaryTip : BlockID
  primaryInfo : LightdInfo
  secondaryInfo : LightdInfo
  deriving BEq, Inhabited

/-- Compares the chain tip across two **distinct** servers (`primary` and `secondary`).
Verifies both serve `primary.params.chainName`, agree on `consensusBranchId`, have tips within
`maxTipSkew` blocks, and have the exact same 32-byte block hash at `min primaryTip.height secondaryTip.height`. -/
def crossCheckTip (primary secondary : ZainoClient) (maxTipSkew : Nat := 2) : NetM TipCrossCheck := do
  if primary.baseUrl == secondary.baseUrl then
    throw (.other s!"cross-check requires two distinct servers (both are {primary.baseUrl})")
  if primary.params.network != secondary.params.network then
    throw (.other "cross-check servers must share the same Zcash network")
  let pInfo ← primary.getLightdInfo
  let sInfo ← secondary.getLightdInfo
  if pInfo.consensusBranchId.isEmpty || sInfo.consensusBranchId.isEmpty then
    throw (.other "empty consensusBranchId from server")
  if pInfo.consensusBranchId.toLower != sInfo.consensusBranchId.toLower then
    throw (.other s!"consensusBranchId mismatch: {pInfo.consensusBranchId} vs {sInfo.consensusBranchId}")
  let pTip ← primary.getLatestBlock
  let sTip ← secondary.getLatestBlock
  let skew := if pTip.height ≥ sTip.height then (pTip.height - sTip.height).toNat
              else (sTip.height - pTip.height).toNat
  if skew > maxTipSkew then
    throw (.other s!"tip height skew {skew} exceeds {maxTipSkew} ({pTip.height} vs {sTip.height})")
  let commonHeight := min pTip.height sTip.height
  let pHash ← if pTip.height == commonHeight then pure pTip.hash
              else do
                let blk ← primary.getBlock { height := commonHeight }
                if blk.height != commonHeight then
                  throw (.other s!"primary returned height {blk.height} for {commonHeight}")
                pure blk.hash
  let sHash ← if sTip.height == commonHeight then pure sTip.hash
              else do
                let blk ← secondary.getBlock { height := commonHeight }
                if blk.height != commonHeight then
                  throw (.other s!"secondary returned height {blk.height} for {commonHeight}")
                pure blk.hash
  if pHash != sHash then
    throw (.other s!"tip hash mismatch at height {commonHeight}: {Winnow.Net.displayHex pHash} vs {Winnow.Net.displayHex sHash}")
  return {
    commonHeight
    commonHash := pHash
    primaryTip := pTip
    secondaryTip := sTip
    primaryInfo := pInfo
    secondaryInfo := sInfo
  }

end Winnow.Zcash.IO
