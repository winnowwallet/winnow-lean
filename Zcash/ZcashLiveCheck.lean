import WinnowZcash
import Winnow.IO.Transport

/-! # zcash-live-check: a handshake and one request with a real Zcash node

    zcash-live-check [host[:port]] [testnet]

With no host it asks the network's DNS seeders in turn until one answers. It exchanges `version` and `verack`
as the wallet will, then asks for the headers after the first block and looks at what comes back. It sends
nothing else and holds no key. It is a check by hand that the message code in `WinnowZcash/Net` agrees with a
node that is not ours; `zcash-test` is the one CI runs. -/

open Winnow Winnow.IO Winnow.Zcash Winnow.Zcash.Net Std.Net Std.Async
open Winnow.Net (MessageFramer displayHex GetHeadersMessage)

/-- The next whole message, reading from the socket until there is one. -/
partial def nextMessage (sock : TCP.Socket.Client) (framer : IO.Ref MessageFramer) : IO (String × ByteArray) := do
  match (← framer.get).nextMessage with
  | .error e => throw (IO.userError s!"framing: {e.name}")
  | .ok (some m, f) => framer.set f; return m
  | .ok (none, f) =>
    match ← (sock.recv? 65536).block with
    | some data => framer.set (f.append data); nextMessage sock framer
    | none => throw (IO.userError "the peer closed the connection")

def send (sock : TCP.Socket.Client) (params : NetworkParams) (m : Zcash.Net.PeerMessage) : IO Unit :=
  (sock.send (m.framed params)).block

def u32At (b : ByteArray) (off : Nat) : UInt32 := (readLE b off 4).toUInt32

def talk (params : NetworkParams) (host : String) (port : UInt16) : IO Unit := do
  IO.println s!"{host}:{port} ({params.network.name})"
  let sock ← TCP.Socket.Client.mk
  let addr ← (PeerConnection.resolveAddress host port).block
  (sock.connect addr).block
  let framer ← IO.mkRef ({ magic := params.magic } : MessageFramer)
  send sock params (.version (ourVersion (Int64.ofInt (← wallSeconds)) (← randomU64) 0))
  let mut theirs : Option Winnow.Net.VersionMessage := none
  let mut acknowledged := false
  while theirs.isNone || !acknowledged do
    let (command, payload) ← nextMessage sock framer
    match Zcash.Net.PeerMessage.decode command payload with
    | .ok (.version v) =>
      IO.println s!"  version {v.version}, services 0x{(Nat.toDigits 16 v.services.toNat).asString}, {v.userAgent}, at height {v.startHeight}"
      theirs := some v
      send sock params .verack
    | .ok .verack => acknowledged := true
    | .ok (.ping n) => send sock params (.pong n)
    | .ok m => IO.println s!"  (before the handshake ended: {m.command}, {payload.size} bytes)"
    | .error _ => throw (IO.userError s!"a {command} of {payload.size} bytes did not decode")
  let some v := theirs | throw (IO.userError "no version")
  if let some why := refusal? params v then throw (IO.userError s!"this peer would be refused: {why}")
  IO.println s!"  handshake complete; the two sides speak {negotiatedVersion v.version}"
  send sock params (.getheaders { version := negotiatedVersion v.version, locatorHashes := #[params.genesisHash] })
  let mut headers : Option (Array RawHeader) := none
  while headers.isNone do
    let (command, payload) ← nextMessage sock framer
    match Zcash.Net.PeerMessage.decode command payload with
    | .ok (.headers hs) => headers := some hs
    | .ok (.ping n) => send sock params (.pong n)
    | .ok m => IO.println s!"  ({m.command}, {payload.size} bytes)"
    | .error _ => throw (IO.userError s!"a {command} of {payload.size} bytes did not decode")
  let some hs := headers | throw (IO.userError "no headers")
  if hs.isEmpty then throw (IO.userError "the peer sent no headers after the first block")
  let first := hs[0]!
  let last := hs[hs.size - 1]!
  unless first.previousHash == params.genesisHash do
    throw (IO.userError s!"the first header does not follow the first block: it follows {displayHex first.previousHash}")
  -- each header names the one before it by the hash of all of it, which needs the proof-of-work hash this
  -- package does not have yet; what can be said now is that each is the size a header is
  let sizes := hs.all fun h => h.fixed.size == 140 && (h.solution.size == 1344 || h.solution.size == 36)
  IO.println s!"  {hs.size} headers after the first block; block 1 follows it; every one is 140 bytes and a solution of {first.solution.size}: {sizes}"
  IO.println s!"  block 1: version {u32At first.fixed 0}, time {u32At first.fixed 100}, bits 0x{(Nat.toDigits 16 (u32At first.fixed 104).toNat).asString}"
  IO.println s!"  block {hs.size}: version {u32At last.fixed 0}, time {u32At last.fixed 100}"
  unless sizes && hs.size == 160 do throw (IO.userError "not the 160 full headers a node on this chain sends")

def main (args : List String) : IO UInt32 := do
  let testnet := args.contains "testnet"
  let params := if testnet then NetworkParams.testnet else NetworkParams.mainnet
  let named := args.filter (· != "testnet")
  let targets : List (String × UInt16) := match named with
    | [] => params.dnsSeeds.toList.map fun h => (h, params.defaultPort)
    | hs => hs.map fun h => match h.splitOn ":" with
      | [host, port] => (host, (port.toNat?.getD params.defaultPort.toNat).toUInt16)
      | _ => (h, params.defaultPort)
  -- a peer that says nothing must not hold this up for ever
  discard <| IO.asTask (prio := .dedicated) do
    IO.sleep 45_000
    IO.eprintln "zcash-live-check: no answer in 45 seconds"
    (IO.Process.exit 2 : IO Unit)
  for (host, port) in targets do
    try
      talk params host port
      IO.println "zcash-live-check: ok"
      (IO.Process.exit 0 : IO Unit)
    catch e => IO.println s!"  {e}"
  IO.println "zcash-live-check: no peer answered as a Zcash node should"
  IO.Process.exit 1
