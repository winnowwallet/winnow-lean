import WinnowZcash

/-! # zcash-live-check: a handshake and one request with a real Zcash node

    zcash-live-check [host[:port]] [testnet]

With no host it asks the network's DNS seeders in turn until one answers. It connects as the wallet does
(`Winnow.Zcash.IO.PeerConnection`: `version` and `verack`), pings, then asks for the headers after the first
block and looks at what comes back. It sends nothing else and holds no key. It is a check by hand that the
connection and the message code agree with a node that is not ours; `zcash-test` and `zcash-io-test` are the
ones CI runs. -/

open Winnow Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO
open Winnow.Net (displayHex)
open Winnow.IO (NetM)

def u32At (b : ByteArray) (off : Nat) : UInt32 := (readLE b off 4).toUInt32

/-- The value, or an `IO` error saying which step failed and how. -/
def step {α} (what : String) (x : NetM α) : IO α := do
  match ← x.attempt with
  | .ok a => return a
  | .error e => throw (IO.userError s!"{what}: {e.description}")

def talk (params : NetworkParams) (host : String) (port : UInt16) : IO Unit := do
  IO.println s!"{host}:{port} ({params.network.name})"
  let peer ← PeerConnection.new { host, port } params
  try
    let connected ← (peer.connect 15_000).attempt
    if let some v ← peer.peerVersion then
      IO.println s!"  version {v.version}, services 0x{String.ofList (Nat.toDigits 16 v.services.toNat)}, {v.userAgent}, at height {v.startHeight}"
    if let .error e := connected then throw (IO.userError s!"connect: {e.description}")
    IO.println s!"  handshake complete; the two sides speak {← peer.negotiatedVersion}"
    let before ← IO.monoMsNow
    step "ping" (peer.ping 10_000)
    IO.println s!"  ping answered in {(← IO.monoMsNow) - before} ms"
    let reply ← step "getheaders"
      (peer.request (.getheaders { version := ← peer.negotiatedVersion, locatorHashes := #[params.genesisHash] }) #["headers"] 20_000)
    let .headers hs := reply | throw (IO.userError "the answer to getheaders was not headers")
    if hs.isEmpty then throw (IO.userError "the peer sent no headers after the first block")
    let first := hs[0]!
    let last := hs[hs.size - 1]!
    unless first.previousHash == params.genesisHash do
      throw (IO.userError s!"the first header does not follow the first block: it follows {displayHex first.previousHash}")
    -- each header names the one before it by the hash of all of it, which needs the proof-of-work hash this
    -- package does not have yet; what can be said now is that each is the size a header is
    let sizes := hs.all fun h => h.fixed.size == 140 && (h.solution.size == 1344 || h.solution.size == 36)
    IO.println s!"  {hs.size} headers after the first block; block 1 follows it; every one is 140 bytes and a solution of {first.solution.size}: {sizes}"
    IO.println s!"  block 1: version {u32At first.fixed 0}, time {u32At first.fixed 100}, bits 0x{String.ofList (Nat.toDigits 16 (u32At first.fixed 104).toNat)}"
    IO.println s!"  block {hs.size}: version {u32At last.fixed 0}, time {u32At last.fixed 100}"
    unless sizes && hs.size == 160 do throw (IO.userError "not the 160 full headers a node on this chain sends")
  finally
    peer.disconnect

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
