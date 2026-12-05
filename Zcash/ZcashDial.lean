import WinnowZcash
import Winnow.IO.Transport
import Winnow.IO.Seeds

/-! # zcash-dial: which Zcash nodes will talk to a wallet, right now

    zcash-dial [testnet] [--seconds N] [host[:port] …]

With no hosts it asks every DNS seeder of the network for all the addresses it has and tries each one. Each
endpoint gets the handshake the wallet sends (`ourVersion`: protocol 170190, no services, not asking for
transactions) and, if the peer answers, a `verack`; nothing else is sent. One line of JSON per endpoint goes to
standard output, then a summary to standard error.

A Zcash node takes a fixed number of inbound connections (125 for Zebra's defaults) and closes any more without
a word, so at any moment most listening nodes refuse a newcomer. Which ones have room is not something a
wallet can know without trying, and it changes from minute to minute. This is the trying, made repeatable: the
peer census runs it several times a day and keeps score, as it does for Bitcoin.

The outcomes:
* `accepted`: the peer sent its version and acknowledged ours. Its protocol version, services, user agent and
  height are reported, and whether the wallet would keep it (`refusal?`).
* `refused`: the connection opened and then closed, or was reset, before a version arrived: the node is there
  and has no room, or wants nothing from this address.
* `unreachable`: the connection did not open.
* `silent`: it opened, and nothing came in the time allowed.
* `garbled`: something came that is not a Zcash message for this network. -/

open Winnow Winnow.IO Winnow.Zcash Winnow.Zcash.Net Std.Net Std.Async
open Winnow.Net (MessageFramer VersionMessage)

structure Outcome where
  host : String
  port : UInt16
  result : String := "silent"
  detail : String := ""
  version : Option VersionMessage := none
  milliseconds : Nat := 0

def Outcome.json (params : NetworkParams) (o : Outcome) : String :=
  let base := s!"\"host\":{jsonString o.host},\"port\":{o.port},\"result\":{jsonString o.result},\"ms\":{o.milliseconds}"
  let detail := if o.detail.isEmpty then "" else s!",\"detail\":{jsonString o.detail}"
  let peer := match o.version with
    | some v =>
      let keep := match refusal? params v with
        | none => ",\"usable\":true"
        | some why => s!",\"usable\":false,\"why\":{jsonString why}"
      s!",\"version\":{v.version},\"services\":{v.services},\"userAgent\":{jsonString (v.userAgent.take 256).toString},\"height\":{v.startHeight}{keep}"
    | none => ""
  "{" ++ base ++ peer ++ detail ++ "}"

/-- The exchange on an open connection, until both sides have acknowledged or the peer stops: the outcome and
a word on it. -/
partial def converse (params : NetworkParams) (sock : TCP.Socket.Client) (progress : IO.Ref Outcome)
    (framer : MessageFramer) (gotVersion gotVerack : Bool) (received : Nat) : IO (String × String) := do
  if gotVersion && gotVerack then return ("accepted", "")
  match framer.nextMessage with
  | .error e => return ("garbled", e.name)
  | .ok (some (command, payload), f) =>
    match PeerMessage.decode command payload with
    | .ok (.version v) =>
      progress.modify fun o => { o with version := some v }
      (sock.send (PeerMessage.verack.framed params)).block
      converse params sock progress f true gotVerack received
    | .ok .verack => converse params sock progress f gotVersion true received
    | .ok (.ping n) =>
      (sock.send ((PeerMessage.pong n).framed params)).block
      converse params sock progress f gotVersion gotVerack received
    | .ok _ => converse params sock progress f gotVersion gotVerack received
    | .error _ => return ("garbled", s!"{command} of {payload.size} bytes")
  | .ok (none, f) =>
    match ← (sock.recv? 65536).block.toBaseIO with
    | .ok (some data) => converse params sock progress (f.append data) gotVersion gotVerack (received + data.size)
    -- closed or reset: before anything came it is a refusal, and after the peer's version it still is one,
    -- since a wallet could not have gone on
    | .ok none =>
      return ("refused", if gotVersion then "closed after its version" else if received == 0 then "closed at once" else "closed mid-message")
    | .error e => return ("refused", toString e)

/-- One endpoint: connect, exchange versions, stop. It blocks for as long as the peer keeps the connection open
and says nothing; the caller gives up on it by the clock and reports what `progress` holds by then. -/
def dial (params : NetworkParams) (host : String) (port : UInt16) (progress : IO.Ref Outcome) : IO Unit := do
  let started ← IO.monoMsNow
  let attempt : IO (String × String) := do
    let sock ← TCP.Socket.Client.mk
    let addr ← (PeerConnection.resolveAddress host port).block
    match ← (sock.connect addr).block.toBaseIO with
    | .error e => return ("unreachable", toString e)
    | .ok _ =>
      progress.modify fun o => { o with result := "silent", detail := "" }
      (sock.send ((PeerMessage.version (ourVersion (Int64.ofInt (← wallSeconds)) (← randomU64) 0)).framed params)).block
      converse params sock progress { magic := params.magic } false false 0
  let (result, detail) ← match ← attempt.toBaseIO with
    | .ok r => pure r
    | .error e => pure ((if (← progress.get).result == "silent" then "refused" else "unreachable"), toString e)
  let now ← IO.monoMsNow
  progress.modify fun o => { o with result, detail, milliseconds := now - started }

/-- Every IPv4 and IPv6 address a name has, as text. -/
def addressesOf (host : String) (port : UInt16) : IO (Array String) := do
  try
    let addrs ← (DNS.getAddrInfo host (toString port)).block
    return addrs.map fun
      | .v4 a => toString a
      | .v6 a => toString a
  catch _ => return #[]

def main (args : List String) : IO UInt32 := do
  let testnet := args.contains "testnet"
  let params := if testnet then NetworkParams.testnet else NetworkParams.mainnet
  let rec opts (xs : List String) (seconds : Nat) (hosts : List String) : Nat × List String :=
    match xs with
    | "--seconds" :: n :: rest => opts rest (n.toNat?.getD seconds) hosts
    | "testnet" :: rest => opts rest seconds hosts
    | h :: rest => opts rest seconds (hosts ++ [h])
    | [] => (seconds, hosts)
  let (seconds, named) := opts args 12 []
  let mut targets : Array (String × UInt16) := #[]
  if named.isEmpty then
    for seed in params.dnsSeeds do
      for a in ← addressesOf seed params.defaultPort do
        unless targets.contains (a, params.defaultPort) do targets := targets.push (a, params.defaultPort)
    IO.eprintln s!"zcash-dial: {targets.size} addresses from {params.dnsSeeds.size} seeders ({params.network.name})"
  else
    for h in named do
      -- an IPv6 address has several colons and is taken whole; "host:port" has one
      match h.splitOn ":" with
      | [host, port] => targets := targets.push (host, (port.toNat?.getD params.defaultPort.toNat).toUInt16)
      | _ => targets := targets.push (h, params.defaultPort)
  let cells ← targets.mapM fun (host, port) => do
    let cell ← IO.mkRef ({ host, port, result := "unreachable", detail := "did not connect in time" } : Outcome)
    discard <| IO.asTask (prio := .dedicated) (dial params host port cell)
    pure cell
  -- by the clock: a peer that holds the connection open and says nothing is not waited for
  let deadline := (← IO.monoMsNow) + seconds * 1000
  let mut waiting := true
  while waiting do
    IO.sleep 200
    let outcomes ← cells.mapM (·.get)
    let settled := outcomes.all fun o => o.result == "accepted" || o.result == "refused" || o.result == "garbled" ||
      (o.result == "unreachable" && o.detail != "did not connect in time")
    waiting := !settled && (← IO.monoMsNow) < deadline
  let outcomes ← cells.mapM (·.get)
  let out ← IO.getStdout
  for o in outcomes do
    out.putStrLn (o.json params)
  out.flush
  let count (r : String) := (outcomes.filter (·.result == r)).size
  let usable := (outcomes.filter fun o => o.result == "accepted" && (o.version.bind (refusal? params)).isNone).size
  IO.eprintln s!"zcash-dial: {outcomes.size} tried: {count "accepted"} accepted ({usable} the wallet would keep), {count "refused"} refused, {count "unreachable"} unreachable, {count "silent"} silent, {count "garbled"} garbled"
  IO.Process.exit 0
