import WinnowZcash
import ZcashTestKit.FakeNode
import TestKit.Check

/-! # zcash-io-test: one Zcash peer connection, against peers made here

The connection (`WinnowZcash/IO/Transport.lean`) over real sockets on the loopback interface, to fake nodes
that behave and that do not: the handshake and what it sends; each peer the wallet refuses; a question and its
answer; blocks collected, and collected short when the node says one is missing; the bound on what a peer can
make the wallet hold; what arrives unasked and who hears it; the keepalive; and a closed connection. No network
beyond this machine, and no real node. -/

open Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO TestKit ZcashTestKit
open Winnow (compactSize)
open Winnow.Net (PeerEndpoint)
open Winnow.IO (NetError NetM PeerError StreamItem spawn)

def mainnet := NetworkParams.mainnet
def testnet := NetworkParams.testnet

def filled (size : Nat) (tag : UInt8) : ByteArray := ByteArray.mk (Array.replicate size tag)

/-- The value, or the test aborts saying what failed. -/
def runNet {α} (what : String) (x : NetM α) : TM α := do
  match ← x.attempt with
  | .ok a => return a
  | .error e => throw s!"{what}: {e}"

def connectedTo (e : PeerEndpoint) (params : NetworkParams := mainnet) (pingIntervalMs : Nat := 60_000)
    (readIdleTimeoutMs : Nat := 150_000) (backlogByteLimit : Nat := PeerConnection.defaultBacklogByteLimit) :
    TM PeerConnection := do
  let c ← PeerConnection.new e params (pingIntervalMs := pingIntervalMs) (readIdleTimeoutMs := readIdleTimeoutMs)
    (backlogByteLimit := backlogByteLimit)
  runNet "connect" (c.connect 5_000)
  return c

def outcomeText {α} : Except NetError α → String
  | .ok _ => "accepted"
  | .error e => e.description

def sameMessage (a b : PeerMessage) : Bool := a.command == b.command && a.payload == b.payload

/-! ## The handshake -/

def handshake : TM Unit := do
  let node ← fakeNode mainnet (userAgent := "/Zebra:7.2.0/") (startHeight := 3_644_000)
  let c ← PeerConnection.new node.endpoint mainnet (localStartHeight := 3_600_000)
  check "a connection is not connected before it is made" (!(← c.isConnected))
  check "and speaks our version until the peer has said its own" ((← c.negotiatedVersion) == 170_190)
  runNet "connect" (c.connect 5_000)
  check "after the handshake it is connected" (← c.isConnected)
  check "it knows what the peer calls itself" ((← c.peerUserAgent) == "/Zebra:7.2.0/") (← c.peerUserAgent)
  check "and the height and services the peer reported" ((← c.peerStartHeight) == 3_644_000 && (← c.peerServices) == 1)
  discard <| waitUntil 2_000 (do return (← node.heard.get).size ≥ 2)
  let heard : Array PeerMessage ← node.heard.get
  check "the node heard a version and a verack, and nothing else" (heard.size == 2 && (heard.map (·.command)) == #["version", "verack"])
    s!"{heard.map (·.command)}"
  match (heard[0]? : Option PeerMessage) with
  | some (.version v) =>
    check "our version: protocol 170190, no services in either place, our name, the height given, no relay"
      (v.version == 170_190 && v.services == 0 && v.sender.services == 0 && v.userAgent == "/winnow:0.1/" &&
        v.startHeight == 3_600_000 && !v.relay)
      s!"version {v.version}, services {v.services}, agent {v.userAgent}, height {v.startHeight}"
    check "and a nonce and the time" (v.nonce != 0 && v.timestamp > 1_700_000_000)
  | _ => check "the first thing the node heard is our version" false
  check "connecting again while connected does nothing" ((← (c.connect 5_000).attempt) matches .ok ())
  c.disconnect
  check "disconnecting closes it" (!(← c.isConnected))
  check "and a connection we closed ourselves was closed by nothing" ((← c.closedBy).isNone)
  let again ← (c.connect 5_000).attempt
  check "and a closed connection cannot be reopened" (again matches .error (.peer .notConnected)) (outcomeText again)

/-! ## Peers the wallet refuses -/

def refusedPeers : TM Unit := do
  let old ← fakeNode mainnet (version := 170_180)
  let c ← PeerConnection.new old.endpoint mainnet
  let r ← (c.connect 5_000).attempt
  check "a mainnet peer below 170190 is refused, saying so"
    (match r with | .error (.peer (.handshakeFailed why)) => why == "protocol version 170180 is older than 170190" | _ => false)
    (outcomeText r)
  check "the connection is closed" (!(← c.isConnected))
  check "and what the peer sent is still known" (((← c.peerVersion).map (·.version)) == some 170_180)

  let onTestnet ← fakeNode testnet (version := 170_180)
  let t ← connectedTo onTestnet.endpoint testnet
  check "the same version is accepted on testnet, where it is the least" (← t.isConnected)
  check "and the two sides speak the lower version" ((← t.negotiatedVersion) == 170_180) s!"{← t.negotiatedVersion}"
  t.disconnect

  let newer ← fakeNode mainnet (version := 170_200)
  let n ← connectedTo newer.endpoint
  check "with a newer peer the two sides speak ours" ((← n.negotiatedVersion) == 170_190) s!"{← n.negotiatedVersion}"
  n.disconnect

  let light ← fakeNode mainnet (services := 0)
  let l ← PeerConnection.new light.endpoint mainnet
  let r ← (l.connect 5_000).attempt
  check "a peer that is not a full node is refused"
    (match r with | .error (.peer (.handshakeFailed why)) => why == "not a full node (NODE_NETWORK is not set)" | _ => false)
    (outcomeText r)

  let quiet ← fakeNode mainnet (silent := true)
  let q ← PeerConnection.new quiet.endpoint mainnet
  let start ← IO.monoMsNow
  let r ← (q.connect 400).attempt
  let took := (← IO.monoMsNow) - start
  check "a peer that accepts and says nothing times out at the deadline given"
    ((r matches .error (.peer .timeout)) && took ≥ 350 && took < 3_000) s!"{outcomeText r} after {took} ms"
  check "and is closed" (!(← q.isConnected))

  -- a node on another network: its first bytes are not this network's
  let other ← fakeNode testnet (onAccept := fun raw => raw ((PeerMessage.verack).framed testnet))
  let o ← PeerConnection.new other.endpoint mainnet
  let r ← (o.connect 5_000).attempt
  check "bytes under another network's magic end the connection as a framing error"
    (r matches .error (.framing _)) (outcomeText r)
  check "and the connection remembers that this is what closed it" ((← o.closedBy) matches some (.framing _))

  let nobody ← PeerConnection.new { host := "127.0.0.1", port := 1 } mainnet
  let start ← IO.monoMsNow
  let r ← (nobody.connect 5_000).attempt
  check "a port nothing listens on fails at once, as a disconnection"
    ((r matches .error (.peer (.disconnected _))) && (← IO.monoMsNow) - start < 3_000) (outcomeText r)

/-! ## Questions and answers -/

def blockBytes (tag : UInt8) (size : Nat := 1_000) : ByteArray := filled size tag

/-- A node that serves three headers to any `getheaders`, and to a `getdata` one `block` per block asked for,
tagged by the hash's first byte, stopping with a `notfound` at a hash that begins 0xEE. -/
def servingNode (askedVersion : IO.Ref (Option Int32)) : IO FakeNode :=
  fakeNode mainnet (answer := fun send m => do
    match m with
    | .getheaders g =>
      askedVersion.set (some g.version)
      send (.headers #[{ fixed := filled 140 1, solution := filled 1_344 2 }, { fixed := filled 140 3, solution := filled 1_344 4 },
                       { fixed := filled 140 5, solution := filled 36 6 }])
    | .getdata items =>
      for item in items do
        match item with
        | .block h =>
          if h[0]! == 0xEE then
            send (.notfound #[item])
            return
          send (.block (blockBytes h[0]!))
        | _ => pure ()
    | _ => pure ())

def exchanges : TM Unit := do
  let asked ← IO.mkRef none
  let node ← servingNode asked
  let c ← connectedTo node.endpoint
  let reply ← (c.request (.getheaders { version := ← c.negotiatedVersion, locatorHashes := #[mainnet.genesisHash] }) #["headers"] 5_000).attempt
  check "a getheaders is answered with the headers the node sent"
    (match reply with
     | .ok (.headers hs) => hs.size == 3 && hs[0]!.fixed == filled 140 1 && hs[2]!.solution == filled 36 6
     | _ => false)
    (outcomeText reply)
  check "and it carried the version the two sides speak" ((← asked.get) == some 170_190)
  check "a ping is answered" ((← (c.ping 5_000).attempt) matches .ok ())

  let want (tags : Array UInt8) : PeerMessage := .getdata (tags.map fun t => .block (filled 32 t))
  let got ← (c.requestMany (want #[7, 8, 9]) "block" 3 (timeoutMs := 5_000) (stopOn := #["notfound"])).attempt
  check "three blocks asked for arrive, in order"
    (match got with
     | .ok r => r.stopped.isNone && r.messages.size == 3 &&
         (r.messages.map fun | .block raw => raw[0]! | _ => (0 : UInt8)) == (#[7, 8, 9] : Array UInt8)
     | _ => false)
    (outcomeText got)

  let start ← IO.monoMsNow
  let short ← (c.requestMany (want #[10, 0xEE, 11]) "block" 3 (timeoutMs := 30_000) (stopOn := #["notfound"])).attempt
  let took := (← IO.monoMsNow) - start
  check "a notfound ends the collection with what had arrived, and is handed back"
    (match short with
     | .ok r => r.messages.size == 1 &&
         (match r.stopped with | some (.notfound items) => items == #[.block (filled 32 0xEE)] | _ => false)
     | _ => false)
    (outcomeText short)
  check "without waiting for the deadline" (took < 5_000) s!"{took} ms"
  check "the connection is still open" (← c.isConnected)

  let start ← IO.monoMsNow
  let unanswered ← (c.request .mempool #["inv"] (timeoutMs := 300)).attempt
  let took := (← IO.monoMsNow) - start
  check "a question the node does not answer times out at its deadline"
    ((unanswered matches .error (.peer .timeout)) && took ≥ 250 && took < 3_000) s!"{outcomeText unanswered} after {took} ms"
  check "and a timeout leaves the connection open" (← c.isConnected)
  let none ← (c.requestMany .mempool "block" 0).attempt
  check "a collection of nothing is refused" (none matches .error (.other _))
  c.disconnect

/-- What limits what a peer can make the wallet hold: exactly at the bound the blocks arrive, and one byte
under it the connection goes. -/
def burst : TM Unit := do
  let asked ← IO.mkRef none
  let node ← servingNode asked
  let want : PeerMessage := .getdata #[.block (filled 32 1), .block (filled 32 2), .block (filled 32 3)]
  let fits ← connectedTo node.endpoint
  let got ← (fits.requestMany want "block" 3 (timeoutMs := 5_000) (maxTotalBytes := some 3_000)).attempt
  check "a burst exactly at its byte bound arrives" (match got with | .ok r => r.messages.size == 3 | _ => false) (outcomeText got)
  check "that peer stays connected" (← fits.isConnected)
  fits.disconnect
  let over ← connectedTo node.endpoint
  let refused ← (over.requestMany want "block" 3 (timeoutMs := 5_000) (maxTotalBytes := some 2_999)).attempt
  check "a burst one byte past its bound is a protocol violation"
    (match refused with
     | .error (.peer (.protocolViolation why)) => why == "block burst of 3000 bytes exceeds the 2999-byte bound"
     | _ => false)
    (outcomeText refused)
  check "and it tears the connection down" (!(← over.isConnected))

/-! ## What arrives unasked -/

def unsolicited : TM Unit := do
  let hangUp ← IO.Promise.new
  let batch : Array PeerMessage := #[
    .inv #[.block (filled 32 1)],
    .block (blockBytes 2),                                   -- not held: nobody asked
    .tx (filled 300 3),
    .tx (filled (PeerConnection.maximumRelayedTransactionBytes + 1) 4),   -- too large to be gossip worth holding
    .addr #[],                                               -- not held
    .reject "tx" 0x10 "bad-txns-in-belowout" (filled 32 5),
    .headers #[{ fixed := filled 140 6, solution := filled 36 7 }],
    .unknown "sendcmpct" (filled 9 8)]
  let node ← fakeNode mainnet (hangUp := some hangUp) (answer := fun send m => do
    if m matches .mempool then for x in batch do send x)
  let c ← connectedTo node.endpoint
  let stream ← c.events
  let seen ← IO.mkRef (#[] : Array PeerEvent)
  let ended ← IO.mkRef false
  spawn do
    repeat
      match ← stream.next with
      | .value e => seen.modify (·.push e)
      | .finished _ => ended.set true; break
  runNet "send" (c.send .mempool)
  let wanted := #[batch[0]!, batch[2]!, batch[5]!, batch[6]!, batch[7]!]
  discard <| waitUntil 5_000 (do return (← seen.get).size ≥ wanted.size)
  IO.sleep 200
  let got := (← seen.get).filterMap fun | .message m => some m | .disconnected => none
  check "a subscriber hears what arrives unasked, in order, except what is never held"
    (got.size == wanted.size && (got.zip wanted).all fun (a, b) => sameMessage a b)
    s!"{got.map (·.command)}"
  check "a block and an address list nobody asked for, and an oversized transaction, are dropped"
    (!(got.any fun m => m.command == "block" || m.command == "addr" || m.payload.size > 400_000))
  check "none of it closes the connection" (← c.isConnected)

  -- a question waiting when the peer goes
  let waiting ← IO.mkRef (none : Option (Except NetError PeerMessage))
  spawn do waiting.set (some (← (c.request .getaddr #["addr"] (timeoutMs := 30_000)).attempt))
  IO.sleep 100
  hangUp.resolve ()
  let gone ← waitUntil 5_000 (do return !(← c.isConnected))
  check "when the peer hangs up the connection closes" gone
  discard <| waitUntil 2_000 (do return (← waiting.get).isSome && (← ended.get))
  check "what waited on it fails as a disconnection"
    (match ← waiting.get with | some (.error (.peer (.disconnected _))) => true | _ => false)
    (match ← waiting.get with | some r => outcomeText r | none => "still waiting")
  check "and the subscriber is told, then its stream ends"
    ((← ended.get) && (match (← seen.get).back? with | some .disconnected => true | _ => false))

/-! ## Peers that break the rules -/

def violations : TM Unit := do
  let node ← fakeNode mainnet (answer := fun send m => do
    match m with
    | .mempool => send (.unknown "headers" (compactSize 161))        -- one header more than a message may hold
    | .getaddr => send (.unknown "alert" (filled 2_000 1))
    | _ => pure ())
  let c ← connectedTo node.endpoint
  let r ← (c.request .mempool #["headers"] (timeoutMs := 5_000)).attempt
  check "a message that does not decode is a protocol violation, naming the message"
    (match r with | .error (.peer (.protocolViolation why)) => why.startsWith "headers: " | _ => false) (outcomeText r)
  check "and closes the connection" (!(← c.isConnected))
  check "which remembers why" ((← c.closedBy) matches some (.peer (.protocolViolation _)))

  let small ← connectedTo node.endpoint (backlogByteLimit := 1_000)
  runNet "send" (small.send .getaddr)
  let gone ← waitUntil 5_000 (do return !(← small.isConnected))
  check "an unasked message larger than the whole buffer closes the connection" gone
  let after ← (small.send .getaddr).attempt
  check "and nothing more can be sent on it" (after matches .error (.peer .notConnected)) (outcomeText after)
  let zero ← (PeerConnection.new node.endpoint mainnet (backlogByteLimit := 0)).toBaseIO
  check "a connection with no buffer at all cannot be made" (zero matches .error _)

/-! ## The keepalive -/

def keepalive : TM Unit := do
  let pings ← IO.mkRef 0
  let answering ← fakeNode mainnet (answer := fun _ m => do if m matches .ping _ then pings.modify (· + 1))
  let alive ← connectedTo answering.endpoint (pingIntervalMs := 100) (readIdleTimeoutMs := 1_500)
  IO.sleep 2_000
  check "a peer answering the keepalive outlives the idle timeout" (← alive.isConnected)
  check "the keepalive pings on its interval" ((← pings.get) ≥ 3) s!"{← pings.get} pings in two seconds"
  alive.disconnect
  let silent ← fakeNode mainnet (pongs := false)
  let quiet ← connectedTo silent.endpoint (pingIntervalMs := 100) (readIdleTimeoutMs := 1_500)
  let start ← IO.monoMsNow
  let waiting ← IO.mkRef (none : Option (Except NetError PeerMessage))
  spawn do waiting.set (some (← (quiet.request (.ping 1) #["pong"] (timeoutMs := 30_000)).attempt))
  let gone ← waitUntil 8_000 (do return !(← quiet.isConnected))
  let took := (← IO.monoMsNow) - start
  check "a silent peer is torn down after the idle timeout" (gone && took ≥ 1_450) s!"{took} ms"
  discard <| waitUntil 2_000 (do return (← waiting.get).isSome)
  check "what waited on it fails, naming the silence"
    (match ← waiting.get with
     | some (.error (.peer (.disconnected why))) => why.startsWith "no bytes received for"
     | _ => false)
    (match ← waiting.get with | some r => outcomeText r | none => "still waiting")

/-! ## A closed connection -/

def closedPeer : TM Unit := do
  for kind in ["request", "requestMany", "send"] do
    let peer ← PeerConnection.new { host := "127.0.0.1", port := 1 } mainnet
    peer.disconnect
    let outcome ← IO.mkRef (none : Option (Except NetError Unit))
    spawn do
      let r ← (match kind with
        | "request" => discard <| peer.request (.ping 1) #["pong"] (timeoutMs := 90_000)
        | "requestMany" => discard <| peer.requestMany (.ping 1) "pong" 1 (timeoutMs := 90_000)
        | _ => peer.send (.ping 1) : NetM Unit).attempt
      outcome.set (some r)
    let done ← waitUntil 5_000 (do return (← outcome.get).isSome)
    check s!"a closed peer refuses at once, without waiting for a deadline ({kind})"
      (done && (match ← outcome.get with | some (.error (.peer .notConnected)) => true | _ => false))
      (match ← outcome.get with | some r => outcomeText r | none => "still waiting")
  let peer ← PeerConnection.new { host := "127.0.0.1", port := 1 } mainnet
  peer.disconnect
  let stream ← peer.events
  let ended ← IO.mkRef false
  spawn do if (← stream.next) matches .finished _ then ended.set true
  check "a subscriber to a closed connection gets a stream that has already ended" (← waitUntil 2_000 ended.get)

def main : IO UInt32 := runMain "zcash-io-test" (progress := true) do
  runTest "handshake" handshake
  runTest "refusedPeers" refusedPeers
  runTest "exchanges" exchanges
  runTest "burst" burst
  runTest "unsolicited" unsolicited
  runTest "violations" violations
  runTest "keepalive" keepalive
  runTest "closedPeer" closedPeer
