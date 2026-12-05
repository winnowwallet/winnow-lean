import Winnow.IO.Transport
import WinnowZcash.Net.Messages

/-! # One Zcash peer

The Bitcoin wallet's connection (`Winnow.IO.PeerConnection`, in `../Lean/Winnow/IO/Transport.lean`), copied and
made Zcash's: that one is typed to Bitcoin's messages and refuses a peer without compact filters, which no Zcash
node has. The shape is the same on purpose. The mutable state sits in one `IO.Ref`; every transition is an
atomic `modifyGet` over it, and the effects (socket writes, resolving waiters, notifying subscribers) happen
outside it. Each connection has one dedicated receive thread; timeouts and the keepalive run on libuv timers.
Addresses, the SOCKS5 gateway, the framer, the event streams and the error types are the Bitcoin package's own,
used unchanged.

What is different:

* The handshake sends protocol 170190 with services 0 and refuses a peer whose `version` rules it out
  (`refusal?`: too old for this chain since NU7, or not a full node). It sends no `sendheaders`: Zcash never
  took BIP130, and a new block is announced by `inv`.
* There is no `feefilter` to record.
* A collection (`requestMany`) can be ended early by a message that says the rest is not coming. Blocks are
  fetched as `getdata` answered by one `block` each, and a node that lacks one answers `notfound`; without this
  the wallet would wait out the whole deadline for a block that was never going to arrive.
* `negotiatedVersion` is kept, since Zebra drops a `getheaders` that does not carry exactly it.

Nothing here knows what the wallet owns. A message is delivered to whoever asked for it or to every subscriber,
and that is all a peer can observe of this module: what was requested and when. -/

namespace Winnow.Zcash.IO
open Winnow.Zcash.Net Std.Net Std.Async
open Winnow.Net (MessageFramer PeerEndpoint VersionMessage)
open Winnow.IO (NetError NetM PeerError EventStream after spawn monoMs wallSeconds randomU64 wireErrorText)

/-- Unsolicited things a peer tells us outside request/response exchanges. -/
inductive PeerEvent where
  | message (m : PeerMessage)
  | disconnected
  deriving Inhabited

abbrev PeerStream := EventStream PeerEvent NetError

/-- What `requestMany` gathered: the messages asked for, in the order they came, and the message that ended the
collection before all of them had, when one did. -/
structure Collected where
  messages : Array PeerMessage
  stopped : Option PeerMessage := none
  deriving Inhabited

structure PendingRequest where
  id : Nat
  commands : Array String
  promise : IO.Promise (Except NetError PeerMessage)

structure PendingCollector where
  id : Nat
  command : String
  /-- commands that end the collection at once, with what has arrived (`notfound`, for blocks) -/
  stopOn : Array String
  expected : Nat
  received : Array PeerMessage
  promise : IO.Promise (Except NetError Collected)
  /-- the burst's byte bound (`maxTotalBytes`), and the payload bytes received so far -/
  maxTotalBytes : Option Nat := none
  receivedBytes : Nat := 0

structure ConnState where
  /-- the peer's `version`, once it has sent one (kept even when it is the reason the peer was refused) -/
  peerVersion : Option VersionMessage := none
  isConnected : Bool := false
  permanentlyClosed : Bool := false
  didTeardown : Bool := false
  /-- what closed the connection, when something other than `disconnect` did -/
  closedBy : Option NetError := none
  hasConnection : Bool := false
  socket : Option TCP.Socket.Client := none
  ready : Option (IO.Promise (Except NetError Unit)) := none
  framer : MessageFramer
  pending : Array PendingRequest := #[]
  collectors : Array PendingCollector := #[]
  backlog : Array (PeerMessage × Nat) := #[]
  backlogBytes : Nat := 0
  subscribers : Array PeerStream := #[]
  nextId : Nat := 0
  lastReceivedAt : Nat := 0

initialize connectionCounter : IO.Ref Nat ← IO.mkRef 0

structure PeerConnection where
  uid : Nat
  endpoint : PeerEndpoint
  params : NetworkParams
  /-- the height our `version` reports -/
  localStartHeight : Int32
  backlogByteLimit : Nat
  pingIntervalMs : Nat
  readIdleTimeoutMs : Nat
  /-- An external SOCKS5 gateway (a Tor or I2P proxy): dialled instead of the peer, which is named to it
  unresolved. -/
  socksProxy : Option PeerEndpoint := none
  state : IO.Ref ConnState

instance : BEq PeerConnection := ⟨fun a b => a.uid == b.uid⟩

namespace PeerConnection

def backlogLimit : Nat := 256
/-- Room for one message of the largest size there is, and some more. -/
def defaultBacklogByteLimit : Nat := 2 * maxPayloadSize
/-- A transaction a peer sends unasked is not read past this size. The wallet asks for the transactions it
wants; what arrives unasked is gossip, and nothing is lost by not holding the largest of it. -/
def maximumRelayedTransactionBytes : Nat := 400_000

def new (endpoint : PeerEndpoint) (params : NetworkParams) (localStartHeight : Int32 := 0)
    (backlogByteLimit : Nat := defaultBacklogByteLimit) (pingIntervalMs : Nat := 60_000)
    (readIdleTimeoutMs : Nat := 150_000) (socksProxy : Option PeerEndpoint := none) : IO PeerConnection := do
  if backlogByteLimit == 0 then throw (IO.userError "the gossip buffer needs a positive ceiling")
  let uid ← connectionCounter.modifyGet fun n => (n, n + 1)
  let now ← monoMs
  return { uid, endpoint, params, localStartHeight, backlogByteLimit, pingIntervalMs, readIdleTimeoutMs, socksProxy,
           state := ← IO.mkRef { framer := { magic := params.magic }, lastReceivedAt := now } }

def peerVersion (c : PeerConnection) : BaseIO (Option VersionMessage) := do return (← c.state.get).peerVersion
def peerServices (c : PeerConnection) : BaseIO UInt64 := do return ((← c.state.get).peerVersion.map (·.services)).getD 0
def peerUserAgent (c : PeerConnection) : BaseIO String := do return ((← c.state.get).peerVersion.map (·.userAgent)).getD ""
def peerStartHeight (c : PeerConnection) : BaseIO Int32 := do return ((← c.state.get).peerVersion.map (·.startHeight)).getD 0
/-- The version both sides speak: the lower of the peer's and ours (ours, before the peer has said). -/
def negotiatedVersion (c : PeerConnection) : BaseIO Int32 := do
  return ((← c.state.get).peerVersion.map (Net.negotiatedVersion ·.version)).getD protocolVersion.toInt32
def isConnected (c : PeerConnection) : BaseIO Bool := do return (← c.state.get).isConnected
/-- Why the connection closed, if the peer or the wire closed it: the error it was torn down with. After
`disconnect`, or while it is open, nothing. A send on a closed connection says only `notConnected`; this says
what happened. -/
def closedBy (c : PeerConnection) : BaseIO (Option NetError) := do return (← c.state.get).closedBy

private def awaitPromise {α} (p : IO.Promise (Except NetError α)) : NetM α := do
  match ← IO.wait p.result? with
  | some (.ok a) => pure a
  | some (.error e) => throw e
  | none => throw (.peer (.disconnected "closed"))

/-! ## Teardown -/

def teardown (c : PeerConnection) (error : Option NetError) : IO Unit := do
  let taken ← c.state.modifyGet fun st =>
    if st.didTeardown then (none, st)
    else (some (st.socket, st.ready, st.pending, st.collectors, st.subscribers),
          { st with didTeardown := true, closedBy := error, isConnected := false, hasConnection := false, socket := none,
                    ready := none, pending := #[], collectors := #[], backlog := #[], backlogBytes := 0,
                    subscribers := #[] })
  let some (sock, ready, pending, collectors, subscribers) := taken | return
  if let some s := sock then
    try s.native.cancelRecv catch _ => pure ()
    try discard <| s.shutdown.toIO catch _ => pure ()
  let failure := error.getD (.peer (.disconnected "closed"))
  if let some r := ready then r.resolve (.error failure)
  for p in pending do p.promise.resolve (.error failure)
  for col in collectors do col.promise.resolve (.error failure)
  for s in subscribers do
    s.yield .disconnected
    s.finish error

/-- Cleanly closes the connection and finishes every event stream. -/
def disconnect (c : PeerConnection) : IO Unit := do
  c.state.modify fun st => { st with permanentlyClosed := true }
  c.teardown none

/-! ## Sending and waiting -/

def send (c : PeerConnection) (m : PeerMessage) : NetM Unit := do
  let st ← c.state.get
  let some sock := st.socket | throw (.peer .notConnected)
  if st.didTeardown then throw (.peer .notConnected)
  match ← (sock.send (m.framed c.params)).block.toBaseIO with
  | .ok () => pure ()
  | .error e => throw (.peer (.disconnected (toString e)))

private def expire (c : PeerConnection) (id : Nat) : IO Unit := do
  let (p, col) ← c.state.modifyGet fun st =>
    let p := st.pending.find? (·.id == id)
    let col := st.collectors.find? (·.id == id)
    ((p, col), { st with pending := st.pending.filter (·.id != id), collectors := st.collectors.filter (·.id != id) })
  if let some p := p then p.promise.resolve (.error (.peer .timeout))
  if let some col := col then col.promise.resolve (.error (.peer .timeout))

private def scheduleTimeout (c : PeerConnection) (id : Nat) (ms : Nat) : IO Unit :=
  after ms (c.expire id)

private def takeFromBacklog (st : ConnState) (i : Nat) : PeerMessage × ConnState :=
  let (m, bytes) := st.backlog[i]!
  (m, { st with backlog := st.backlog.eraseIdx! i, backlogBytes := st.backlogBytes - bytes })

private def purge (st : ConnState) (pred : PeerMessage → Bool) : ConnState :=
  let (drop, keep) := st.backlog.partition (pred ·.1)
  { st with backlog := keep, backlogBytes := st.backlogBytes - drop.foldl (· + ·.2) 0 }

/-- A closed (or never opened) peer has no one left to resolve a waiter, so registering one would only sleep
until its deadline. -/
private def isOpen (st : ConnState) : Bool := st.hasConnection && !st.didTeardown

/-- Registers a waiter for the first message among `commands` (the backlog is consulted first); a closed peer
refuses with `notConnected` instead of registering. -/
private def register (c : PeerConnection) (commands : Array String) (purgeFirst : Bool) :
    NetM (Sum PeerMessage (Nat × IO.Promise (Except NetError PeerMessage))) := do
  let p ← IO.Promise.new
  let r ← c.state.modifyGet fun st =>
    if !isOpen st then (none, st) else
    let st := if purgeFirst then purge st (commands.contains ·.command) else st
    match st.backlog.findIdx? (commands.contains ·.1.command) with
    | some i => let (m, st) := takeFromBacklog st i; (some (.inl m), st)
    | none =>
      let id := st.nextId
      (some (.inr (id, p)), { st with nextId := id + 1, pending := st.pending.push { id, commands, promise := p } })
  match r with
  | some r => return r
  | none => throw (.peer .notConnected)

private def waitFor (c : PeerConnection) (commands : Array String) (timeoutMs : Nat) : NetM PeerMessage := do
  match ← c.register commands false with
  | .inl m => return m
  | .inr (id, p) =>
    c.scheduleTimeout id timeoutMs
    awaitPromise p

/-- Sends a request and awaits the first response among `commands`. What the backlog held of those commands
is dropped first: an answer is what comes after the question. -/
def request (c : PeerConnection) (m : PeerMessage) (commands : Array String) (timeoutMs : Nat := 30_000) :
    NetM PeerMessage := do
  match ← c.register commands true with
  | .inl reply => c.send m; return reply
  | .inr (id, p) =>
    c.scheduleTimeout id timeoutMs
    try c.send m
    catch e =>
      c.state.modify fun st => { st with pending := st.pending.filter (·.id != id) }
      throw e
    awaitPromise p

private def burstTooLarge (command : String) (bytes limit : Nat) : NetError :=
  .peer (.protocolViolation s!"{command} burst of {bytes} bytes exceeds the {limit}-byte bound")

/-- Sends a request and collects `count` responses of one command (the `block`s a `getdata` asks for). A
message whose command is in `stopOn` ends the collection at once with what has arrived, and is returned as
`stopped`. A burst past `maxTotalBytes` payload bytes tears the connection down with a protocol violation. -/
def requestMany (c : PeerConnection) (m : PeerMessage) (command : String) (count : Nat) (timeoutMs : Nat := 60_000)
    (maxTotalBytes : Option Nat := none) (stopOn : Array String := #[]) : NetM Collected := do
  if count == 0 then throw (.other "requestMany: count must be positive")
  let p ← IO.Promise.new
  let id ← c.state.modifyGet fun st =>
    if !isOpen st then (none, st) else
    let st := purge st (fun x => x.command == command || stopOn.contains x.command)
    let id := st.nextId
    let col : PendingCollector := { id, command, stopOn, expected := count, received := #[], promise := p, maxTotalBytes }
    (some id, { st with nextId := id + 1, collectors := st.collectors.push col })
  let some id := id | throw (.peer .notConnected)
  c.scheduleTimeout id timeoutMs
  try
    c.send m
    awaitPromise p
  catch e =>
    c.state.modify fun st => { st with collectors := st.collectors.filter (·.id != id) }
    throw e

/-- Manual ping: sends a nonce and waits for any pong. -/
def ping (c : PeerConnection) (timeoutMs : Nat := 10_000) : NetM Unit := do
  discard <| c.request (.ping (← randomU64)) #["pong"] timeoutMs

/-- A multicast stream of unsolicited messages; each caller gets its own, bounded as the backlog is: a stalled
subscriber holds at most `backlogLimit` messages and `backlogByteLimit` payload bytes, the oldest going
first. -/
def events (c : PeerConnection) : IO PeerStream := do
  let id ← c.state.modifyGet fun st => (st.nextId, { st with nextId := st.nextId + 1 })
  let s : PeerStream ← EventStream.new id backlogLimit (some c.backlogByteLimit)
  s.onCancel.set (c.state.modify fun st => { st with subscribers := st.subscribers.filter (·.id != id) })
  let added ← c.state.modifyGet fun st =>
    if st.didTeardown then (false, st) else (true, { st with subscribers := st.subscribers.push s })
  if !added then s.finish none
  return s

/-! ## Inbound -/

private inductive Inbound where
  | none
  | resolve (p : IO.Promise (Except NetError PeerMessage)) (m : PeerMessage)
  | collected (p : IO.Promise (Except NetError Collected)) (got : Collected)
  | burstTooLarge (p : IO.Promise (Except NetError Collected)) (e : NetError)
  | notify (subs : Array PeerStream) (m : PeerMessage) (bytes : Nat)
  | teardown (e : NetError)

private def handleInbound (c : PeerConnection) (command : String) (payload : ByteArray) : IO Unit := do
  match PeerMessage.decode command payload with
  | .error e => c.teardown (some (.peer (.protocolViolation s!"{command}: {wireErrorText e}")))
  | .ok message =>
    match message with
    | .ping n => discard <| (c.send (.pong n)).attempt
    | _ =>
      let bytes := payload.size
      let action ← c.state.modifyGet fun st =>
        let isPong := match message with | .pong _ => true | _ => false
        if isPong && !st.pending.any (·.commands.contains "pong") then (Inbound.none, st)
        else match st.pending.find? (·.commands.contains command) with
        | some p => (.resolve p.promise message, { st with pending := st.pending.filter (·.id != p.id) })
        | none =>
          match st.collectors.find? (fun col => col.command == command || col.stopOn.contains command) with
          | some col =>
            let without := { st with collectors := st.collectors.filter (·.id != col.id) }
            if col.command != command then
              (.collected col.promise { messages := col.received, stopped := some message }, without)
            else
              let received := col.received.push message
              let receivedBytes := col.receivedBytes + bytes
              if col.maxTotalBytes.any (receivedBytes > ·) then
                (.burstTooLarge col.promise (burstTooLarge command receivedBytes (col.maxTotalBytes.getD 0)), without)
              else if received.size ≥ col.expected then
                (.collected col.promise { messages := received }, without)
              else (.none, { st with collectors := st.collectors.map fun x =>
                if x.id == col.id then { col with received, receivedBytes } else x })
          | none =>
            if bytes > c.backlogByteLimit then
              (.teardown (.peer (.protocolViolation
                s!"unsolicited {message.command} of {bytes} bytes exceeds the {c.backlogByteLimit}-byte buffer")), st)
            else
              let kept := match message with
                -- a block or an address list nobody asked for is not held
                | .block _ | .addr _ => false
                | .tx raw => raw.size ≤ maximumRelayedTransactionBytes
                | _ => true
              if !kept then (.none, st) else
              let rec trim (b : Array (PeerMessage × Nat)) (n : Nat) (fuel : Nat) : Array (PeerMessage × Nat) × Nat :=
                match fuel with
                | 0 => (b, n)
                | fuel + 1 =>
                  if b.size > backlogLimit || n > c.backlogByteLimit then trim (b.extract 1 b.size) (n - b[0]!.2) fuel
                  else (b, n)
              let (b, n) := trim (st.backlog.push (message, bytes)) (st.backlogBytes + bytes) (st.backlog.size + 2)
              (.notify st.subscribers message bytes, { st with backlog := b, backlogBytes := n })
      match action with
      | .none => pure ()
      | .resolve p m => p.resolve (.ok m)
      | .collected p got => p.resolve (.ok got)
      -- torn down before the caller hears of it, so the caller never sees a connection that is still open
      | .burstTooLarge p e => c.teardown (some e); p.resolve (.error e)
      | .notify subs m bytes => for s in subs do s.yield (.message m) bytes
      | .teardown e => c.teardown (some e)

private partial def drainFrames (c : PeerConnection) : IO Unit := do
  let next ← c.state.modifyGet fun st =>
    if st.didTeardown then (Sum.inl none, st)
    else match st.framer.nextMessage with
      | .error e => (.inl (some e), st)
      | .ok (none, _) => (.inl none, st)
      | .ok (some m, f) => (.inr m, { st with framer := f })
  match next with
  | .inl none => pure ()
  | .inl (some e) => c.teardown (some (.framing e))
  | .inr (command, payload) =>
    c.handleInbound command payload
    c.drainFrames

private partial def receiveLoop (c : PeerConnection) (sock : TCP.Socket.Client) : IO Unit := do
  if (← c.state.get).didTeardown then return
  match ← (sock.recv? ((1 : UInt64) <<< 22)).block.toBaseIO with
  | .error e => c.teardown (some (.peer (.disconnected (toString e))))
  | .ok none => c.teardown (some (.peer (.disconnected "connection closed")))
  | .ok (some chunk) =>
    if chunk.isEmpty then c.teardown (some (.peer (.disconnected "empty read"))); return
    let now ← monoMs
    c.state.modify fun st => { st with lastReceivedAt := now, framer := st.framer.append chunk }
    c.drainFrames
    c.receiveLoop sock

/-! ## Keepalive -/

/-- One keepalive beat: tear down after `readIdleTimeoutMs` of silence, else ping. -/
private partial def keepaliveTick (c : PeerConnection) : IO Unit := do
  let st ← c.state.get
  if st.didTeardown then return
  let silence := (← monoMs) - st.lastReceivedAt
  if silence > c.readIdleTimeoutMs then
    c.teardown (some (.peer (.disconnected s!"no bytes received for {silence / 1000}.{(silence % 1000) / 100} seconds")))
    return
  match ← (c.send (.ping (← randomU64))).attempt with
  | .error e => c.teardown (some e)
  | .ok () => after c.pingIntervalMs c.keepaliveTick

private def startKeepalive (c : PeerConnection) : IO Unit := after c.pingIntervalMs c.keepaliveTick

/-! ## Connect / handshake -/

private def exchangeVersion (c : PeerConnection) (timeoutMs : Nat) : NetM Unit := do
  let timestamp := Int64.ofInt (← wallSeconds)
  try
    c.send (.version (ourVersion timestamp (← randomU64) c.localStartHeight))
    let theirs ← c.waitFor #["version"] timeoutMs
    let .version v := theirs | throw (.peer (.handshakeFailed "expected version"))
    c.state.modify fun st => { st with peerVersion := some v }
    if let some why := refusal? c.params v then throw (.peer (.handshakeFailed why))
    -- The peer's verack may already be in the backlog: the waiter consults it first.
    c.send .verack
    discard <| c.waitFor #["verack"] timeoutMs
  catch e =>
    -- The receive loop may have closed the connection under the handshake for a reason of its own (bytes that
    -- are not this network's, say). That reason is the failure, not the `notConnected` the next step then met.
    let cause := match e, (← c.state.get).closedBy with
      | .peer .notConnected, some why => why
      | _, _ => e
    c.teardown (some cause)
    throw cause
  c.state.modify fun st => { st with isConnected := true }
  c.startKeepalive

/-- TCP connect (through `socksProxy` when set), then the version handshake. A peer the wallet cannot use
(`refusal?`) fails with `handshakeFailed` and the reason, and `peerVersion` still says what it sent. -/
def connect (c : PeerConnection) (timeoutMs : Nat := 20_000) : NetM Unit := do
  let sock ← TCP.Socket.Client.mk
  let ready ← IO.Promise.new
  let go ← c.state.modifyGet fun st =>
    if st.permanentlyClosed then (some false, st)
    else if st.hasConnection then (none, st)
    else (some true, { st with hasConnection := true, socket := some sock, ready := some ready })
  match go with
  | none => return
  | some false => throw (.peer .notConnected)
  | some true => pure ()
  -- through a gateway, the proxy is dialled and the peer named to it inside the same deadline
  let target := c.socksProxy.getD c.endpoint
  let dial ← (do
      let addr ← Winnow.IO.PeerConnection.resolveAddress target.host target.port
      sock.connect addr
      match c.socksProxy with
      | none => return Except.ok ()
      | some _ => Winnow.IO.PeerConnection.negotiateSOCKS5 sock c.endpoint : Async (Except PeerError Unit)).toIO
  discard <| IO.mapTask (t := dial) fun r => ready.resolve (match r with
    | .ok (.ok ()) => .ok ()
    | .ok (.error e) => .error (.peer e)
    | .error e => .error (.peer (.disconnected (toString e))))
  after timeoutMs (ready.resolve (.error (.peer .timeout)))
  match ← IO.wait ready.result? with
  | some (.ok ()) => pure ()
  | some (.error e) => c.teardown (some e); throw e
  | none => let e := NetError.peer (.disconnected "closed"); c.teardown (some e); throw e
  c.state.modify fun st => { st with ready := none }
  spawn (c.receiveLoop sock)
  c.exchangeVersion timeoutMs

end PeerConnection
end Winnow.Zcash.IO
