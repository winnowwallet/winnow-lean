import Winnow.Net.Messages
import Winnow.Net.Framing
import WinnowZcash.Params
import WinnowZcash.Net.Inventory

/-! # The messages Winnow exchanges with Zcash peers

`version` and `getheaders` are byte for byte Bitcoin's, so Bitcoin's types serve (`Winnow.Net.VersionMessage`,
`GetHeadersMessage`); what differs is the numbers put in them. Two things about `getheaders` are Zebra's own:
its version field must equal the version the two sides settled on (the lower of theirs and ours), or Zebra
drops the message as malformed; and an answer holds at most 160 headers, where Bitcoin's holds 2,000.

A header here is still bytes: the 140 that are hashed for the proof of work, and the Equihash solution after
them. What they mean, and whether they are valid, is the header chain's business. A block and a transaction
are bytes too, for the same reason. -/

namespace Winnow.Zcash.Net
open Winnow Winnow.Net

/-- The most headers one `headers` message holds (Zebra's `MAX_HEADERS_PER_MESSAGE`). -/
def maxHeaders : UInt64 := 160
/-- The most addresses one `addr` message holds. -/
def maxAddresses : UInt64 := 1_000
/-- The fixed part of a block header: version, previous hash, merkle root, block commitments, time, bits and
the 32-byte nonce. -/
def headerFixedSize : Nat := 140
/-- An Equihash (200, 9) solution is 1,344 bytes, and regtest's (48, 5) is 36; nothing longer is a header. -/
def maxSolutionSize : Nat := 1_344

/-- A block header as it arrives. -/
structure RawHeader where
  fixed : ByteArray
  solution : ByteArray
  deriving BEq, Inhabited

namespace RawHeader

def serialized (h : RawHeader) : ByteArray := h.fixed ++ varBytes h.solution

def read : Wire RawHeader := do
  let fixed ← Wire.bytes headerFixedSize
  let solution ← Wire.varData maxSolutionSize
  return { fixed, solution }

/-- The hash of the block before this one, in wire order. -/
def previousHash (h : RawHeader) : ByteArray := h.fixed.extract 4 36

end RawHeader

inductive PeerMessage where
  | version (m : VersionMessage)
  | verack
  | ping (nonce : UInt64)
  | pong (nonce : UInt64)
  | getaddr
  | addr (addresses : Array PeerAddress)
  | inv (items : Array InventoryItem)
  | getdata (items : Array InventoryItem)
  | notfound (items : Array InventoryItem)
  | getheaders (m : GetHeadersMessage)
  | headers (hs : Array RawHeader)
  | block (raw : ByteArray)
  | tx (raw : ByteArray)
  | mempool
  /-- What a peer says when it refuses something: the command refused, a code, a reason, and for a block or
  transaction its hash. It is read and can be shown; nothing is ever done because of one. -/
  | reject (message : String) (code : UInt8) (reason : String) (data : ByteArray)
  | unknown (command : String) (payload : ByteArray)
  deriving Inhabited

namespace PeerMessage

def command : PeerMessage → String
  | .version _ => "version" | .verack => "verack" | .ping _ => "ping" | .pong _ => "pong"
  | .getaddr => "getaddr" | .addr _ => "addr" | .inv _ => "inv" | .getdata _ => "getdata"
  | .notfound _ => "notfound" | .getheaders _ => "getheaders" | .headers _ => "headers"
  | .block _ => "block" | .tx _ => "tx" | .mempool => "mempool" | .reject .. => "reject" | .unknown c _ => c

def payload : PeerMessage → ByteArray
  | .version m => m.serialized
  | .verack | .getaddr | .mempool => .empty
  | .ping n | .pong n => u64LE n
  | .addr xs => xs.foldl (fun d a => d ++ a.serialized true) (compactSize xs.size.toUInt64)
  | .inv items | .getdata items | .notfound items => inventorySerialized items
  | .getheaders m => m.serialized
  | .headers hs => hs.foldl (fun d h => d ++ h.serialized ++ compactSize 0) (compactSize hs.size.toUInt64)
  | .block raw | .tx raw => raw
  | .reject message code reason data => Winnow.Net.varString message ++ ByteArray.mk #[code] ++ Winnow.Net.varString reason ++ data
  | .unknown _ p => p

private def empty (payload : ByteArray) (m : PeerMessage) : Except WireError PeerMessage :=
  if payload.size != 0 then .error (.trailingBytes payload.size) else .ok m

private def nonce (payload : ByteArray) : Except WireError UInt64 :=
  Wire.eval (do let n ← Wire.u64; Wire.requireEnd; return n) payload

/-- A message from its command and body. A body over 2 MiB is refused whatever it is; a command this wallet
does not use comes back as `unknown`, to be ignored. -/
def decode (command : String) (payload : ByteArray) : Except WireError PeerMessage :=
  if payload.size > maxPayloadSize then .error (.malformed s!"{command} of {payload.size} bytes") else
  match command with
  | "version" => .version <$> VersionMessage.decode payload
  | "verack" => empty payload .verack
  | "ping" => .ping <$> nonce payload
  | "pong" => .pong <$> nonce payload
  | "getaddr" => empty payload .getaddr
  | "mempool" => empty payload .mempool
  | "addr" => Wire.eval (do
      let count ← Wire.varInt
      if count > maxAddresses then throw (.malformed s!"addr count {count}")
      let mut xs : Array PeerAddress := #[]
      for _ in [0:count.toNat] do xs := xs.push (← PeerAddress.read true)
      Wire.requireEnd
      return PeerMessage.addr xs) payload
  | "inv" => .inv <$> inventoryDecode payload
  | "getdata" => .getdata <$> inventoryDecode payload
  | "notfound" => .notfound <$> inventoryDecode payload
  | "getheaders" => .getheaders <$> GetHeadersMessage.decode payload
  | "headers" => Wire.eval (do
      let count ← Wire.varInt
      if count > maxHeaders then throw (.malformed s!"headers count {count}")
      let mut hs : Array RawHeader := #[]
      for _ in [0:count.toNat] do
        hs := hs.push (← RawHeader.read)
        let txCount ← Wire.varInt
        if txCount != 0 then throw (.malformed s!"headers txn_count {txCount}")
      Wire.requireEnd
      return PeerMessage.headers hs) payload
  | "block" => .ok (.block payload)
  | "tx" => .ok (.tx payload)
  | "reject" => Wire.eval (do
      let message ← Wire.varString 12
      let code ← Wire.u8
      let reason ← Wire.varString 111
      let data ← Wire.bytes (← Wire.remaining)
      return PeerMessage.reject message code reason data) payload
  | c => .ok (.unknown c payload)

/-- The message as it goes on the wire for `params`' network. -/
def framed (m : PeerMessage) (params : NetworkParams) : ByteArray :=
  MessageFramer.frame m.command m.payload params.magic

end PeerMessage

/-- The version both sides speak after the handshake: the lower of the two. Zebra insists a `getheaders`
carry exactly this. -/
def negotiatedVersion (theirs : Int32) : Int32 :=
  if theirs.toUInt32 < protocolVersion then theirs else protocolVersion.toInt32

/-- Our `version`, for a peer whose address we do not say and from an address we do not have: services 0,
since this wallet serves nothing, in the header and in the sender's address alike (Zebra notes a peer whose two
disagree). -/
def ourVersion (timestamp : Int64) (nonce : UInt64) (startHeight : Int32) (relay : Bool := false) : VersionMessage :=
  { version := protocolVersion.toInt32, services := 0, timestamp, receiver := .unspecified, sender := .unspecified,
    nonce, userAgent, startHeight, relay }

/-- Why a peer's `version` rules it out, if it does: too old for this chain (`minPeerVersion`), or not a full node. -/
def refusal? (params : NetworkParams) (v : VersionMessage) : Option String :=
  if v.version.toUInt32 < params.minPeerVersion then
    some s!"protocol version {v.version} is older than {params.minPeerVersion}"
  else if v.services &&& 1 == 0 then some "not a full node (NODE_NETWORK is not set)"
  else none

end Winnow.Zcash.Net
