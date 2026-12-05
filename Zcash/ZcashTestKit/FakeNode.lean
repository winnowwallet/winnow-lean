import WinnowZcash

/-! # A fake Zcash peer

A local listener that speaks just enough of the protocol to be connected to, and can be told to misbehave: what
`zcash-io-test`'s connections are made to. It is the Bitcoin test kit's fake node (`../Lean/TestKit/FakeNode.lean`)
with Zcash's messages and a memory of what it heard. -/

namespace ZcashTestKit
open Winnow.Zcash Winnow.Zcash.Net
open Winnow.Net (MessageFramer PeerEndpoint)
open Winnow.IO (spawn)

structure FakeNode where
  endpoint : PeerEndpoint
  /-- every message it has been sent, in order, over all its connections -/
  heard : IO.Ref (Array PeerMessage)

/-- A node that accepts any number of connections. To each `version` it answers with its own (`version`,
`services`, `userAgent`, `startHeight`) and a `verack`, unless `silent`, when it accepts and never speaks. It
answers pings unless `pongs` is off, and hands every other message and each ping to `answer` with a way to
send; a message goes out exactly as given, so `.unknown "headers" bytes` is a `headers` with any body.
`onAccept` runs when a connection opens, with a way to send raw bytes. Resolving `hangUp` closes its
connections, and any made later, from the node's side. -/
def fakeNode (params : NetworkParams) (version : Int32 := 170_190) (services : UInt64 := 1)
    (userAgent : String := "/fake-zebra:0/") (startHeight : Int32 := 0) (silent : Bool := false)
    (pongs : Bool := true)
    (onAccept : (ByteArray → IO Unit) → IO Unit := fun _ => pure ())
    (answer : (PeerMessage → IO Unit) → PeerMessage → IO Unit := fun _ _ => pure ())
    (hangUp : Option (IO.Promise Unit) := none) : IO FakeNode := do
  let heard ← IO.mkRef #[]
  let server ← Std.Async.TCP.Socket.Server.mk
  server.bind (.v4 ⟨Std.Net.IPv4Addr.ofParts 127 0 0 1, 0⟩)
  server.listen 16
  let port := (← server.getSockName).port
  spawn do
    let keep := server
    repeat
      let sock ← keep.accept.block
      spawn do
        let raw (bytes : ByteArray) : IO Unit := (sock.send bytes).block
        let send (m : PeerMessage) : IO Unit := raw (m.framed params)
        if let some p := hangUp then
          discard <| IO.mapTask (fun _ => discard <| sock.shutdown.toIO) p.result?
        onAccept raw
        let mut framer : MessageFramer := { magic := params.magic }
        repeat
          let some chunk ← (sock.recv? 65536).block | break
          if chunk.isEmpty then break
          framer := framer.append chunk
          let mut alive := true
          repeat
            match framer.nextMessage with
            | .ok (some (cmd, payload), f) =>
              framer := f
              if let .ok m := PeerMessage.decode cmd payload then
                heard.modify (·.push m)
                if !silent then
                  match m with
                  | .version _ =>
                    send (.version { version, services, timestamp := 0, receiver := .unspecified,
                                     sender := .unspecified, nonce := 9, userAgent, startHeight, relay := false })
                    send .verack
                  | _ =>
                    if let (.ping n, true) := (m, pongs) then send (.pong n)
                    answer send m
            | .ok (none, _) => break
            | .error _ => alive := false; break
          if !alive then break
        discard <| sock.shutdown.toIO
  return { endpoint := { host := "127.0.0.1", port }, heard }

/-- Polls `cond` until it holds or `ms` have passed; what it was at the end. -/
def waitUntil (ms : Nat) (cond : IO Bool) (every : UInt32 := 20) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  while (← IO.monoMsNow) < deadline do
    if ← cond then return true
    IO.sleep every
  cond

end ZcashTestKit
