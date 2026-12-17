import WinnowZcash
import TestKit.Check

/-! # zcash-test: the Zcash peer protocol's messages, without a network

Every message kind there and back; one `version` against bytes written out by hand from Zebra's own writer;
the limits Zebra enforces, each from both sides of the line; framing under Zcash's magic bytes; and what
decoding makes of damaged bytes. Run from `Zcash/`. -/

open Winnow Winnow.Zcash Winnow.Zcash.Net TestKit
open Winnow.Net (VersionMessage MessageFramer displayHex)

def bytesOf (n : Nat) (seed : Nat) : ByteArray := ByteArray.mk ((Array.range n).map fun i => (seed * 37 + i * 11).toUInt8)

def sampleHeader (seed : Nat) (solution : Nat := 1344) : RawHeader :=
  { fixed := bytesOf 140 seed, solution := bytesOf solution (seed + 1) }

/-- One of each kind, with every field away from its default. -/
def samples : Array PeerMessage := #[
  .version (ourVersion 0x65700000 0x1122334455667788 3_600_000 true),
  .version { version := 170_180, services := 0x10001, timestamp := 1, receiver := .unspecified,
             sender := { services := 1, ip := bytesOf 16 3, port := 8233 }, nonce := 7,
             userAgent := "/Zebra:7.2.0/", startHeight := 3_650_000, relay := false },
  .verack, .ping 0xdeadbeef01020304, .pong 5, .getaddr, .mempool,
  .addr #[{ services := 1, ip := bytesOf 16 9, port := 8233, time := some 0x65000000 },
          { services := 0x2000001, ip := bytesOf 16 10, port := 18233, time := some 1 }],
  .inv #[.tx (bytesOf 32 1), .block (bytesOf 32 2), .wtx (bytesOf 32 3) (bytesOf 32 4), .error, .filteredBlock (bytesOf 32 5)],
  .getdata #[.block (bytesOf 32 6), .wtx (bytesOf 32 7) (bytesOf 32 8)],
  .notfound #[.wtx (bytesOf 32 9) (bytesOf 32 10)],
  .getheaders { version := 170_190, locatorHashes := #[bytesOf 32 11, bytesOf 32 12], stopHash := bytesOf 32 13 },
  .headers #[sampleHeader 20, sampleHeader 21, sampleHeader 22 36],
  .block (bytesOf 2_000 30), .tx (bytesOf 9_165 31),
  .reject "tx" 0x10 "bad-txns-in-belowout" (bytesOf 32 40),
  .unknown "sendcmpct" (bytesOf 9 41)]

def roundTrips : TM Unit := do
  for m in samples do
    match PeerMessage.decode m.command m.payload with
    | .ok back => check s!"{m.command}: decoded, it serializes to the same bytes" (back.command == m.command && back.payload == m.payload)
    | .error e => check s!"{m.command}: decodes" false "refused"
  -- an error entry's 32 bytes are ignored, so only its type survives
  match inventoryDecode (u32LE 0 ++ bytesOf 32 99 |> fun e => compactSize 1 ++ e) with
  | .ok items => check "inv: an error entry is read whatever its hash" (items == #[.error])
  | .error e => check "inv: an error entry is read whatever its hash" false "refused"

/-- Our own `version`, against bytes written by hand in the order Zebra's `Codec::write_body` writes them:
version, services, time, the receiver's and the sender's addresses (services, sixteen address bytes, port most
significant byte first), nonce, user agent, start height, relay. -/
def versionBytes : TM Unit := do
  let ours := ourVersion 0x0000000065700000 0x1122334455667788 3_600_000
  let want := ofHex! ("e2980200" ++ "0000000000000000" ++ "0000706500000000" ++
    "0000000000000000" ++ "00000000000000000000000000000000" ++ "0000" ++
    "0000000000000000" ++ "00000000000000000000000000000000" ++ "0000" ++
    "8877665544332211" ++ "0c" ++ "2f77696e6e6f773a302e312f" ++ "80ee3600" ++ "00")
  check "version: ours is the bytes Zebra's writer would write" (ours.serialized == want) (hex ours.serialized)
  check "version: 170210, no services, not asking for transactions" (ours.version == 170_210 && ours.services == 0 && !ours.relay)
  -- a version without the relay byte, as an old peer sends it, still reads
  match PeerMessage.decode "version" (want.extract 0 (want.size - 1)) with
  | .ok (.version v) => check "version: a missing relay byte reads as true" v.relay
  | _ => check "version: a missing relay byte reads as true" false
  let cut (n : Nat) := (PeerMessage.decode "version" (want.extract 0 n)).isOk
  check "version: cut short anywhere before the relay byte, it is refused"
    ((List.range (want.size - 1)).all fun n => !cut n)
  let longAgent := (ourVersion 0 0 0).serialized.extract 0 80 ++ compactSize 257 ++ bytesOf 257 1 ++ u32LE 0 ++ ⟨#[0]⟩
  check "version: a user agent of 257 bytes is refused" (!(PeerMessage.decode "version" longAgent).isOk)

def versions : TM Unit := do
  check "negotiated version: the lower of the two" (negotiatedVersion 170_180 == 170_180 && negotiatedVersion 170_210 == 170_210 &&
    negotiatedVersion 170_220 == 170_210)
  let peer (version : Int32) (services : UInt64) : VersionMessage := { (ourVersion 0 0 0) with version, services }
  check "a mainnet peer at 170210 that is a full node is accepted" ((refusal? .mainnet (peer 170_210 1)).isNone)
  check "a mainnet peer at 170190 is refused, and a testnet one at 170180 accepted"
    ((refusal? .mainnet (peer 170_190 1)).isSome && (refusal? .testnet (peer 170_180 1)).isNone)
  check "a peer that is not a full node is refused" ((refusal? .mainnet (peer 170_210 ((1 : UInt64) <<< 16))).isSome)
  check "the three networks' first bytes, ports and first blocks"
    (NetworkParams.mainnet.magic == ⟨#[0x24, 0xe9, 0x27, 0x64]⟩ && NetworkParams.testnet.magic == ⟨#[0xfa, 0x1a, 0xf9, 0xbf]⟩ &&
     NetworkParams.regtest.magic == ⟨#[0xaa, 0xe8, 0x3f, 0x5f]⟩ && NetworkParams.mainnet.defaultPort == 8233 &&
     NetworkParams.testnet.defaultPort == 18233 &&
     displayHex NetworkParams.mainnet.genesisHash == "00040fe8ec8471911baa1db1266ea15dd06b4a8a5c453883c000b031973dce08" &&
     NetworkParams.mainnet.genesisHash.size == 32 && NetworkParams.mainnet.genesisHash[0]! == 0x08 &&
     NetworkParams.testnet.genesisHash.size == 32 && NetworkParams.regtest.genesisHash.size == 32)
  check "the networks by name" ((Network.ofString? "testnet") == some .testnet && (Network.ofString? "signet").isNone &&
    (NetworkParams.of .regtest).network == .regtest)

def limits : TM Unit := do
  let headers (n : Nat) : ByteArray := (PeerMessage.headers ((Array.range n).map fun i => sampleHeader i 36)).payload
  check "headers: 160 are read" ((PeerMessage.decode "headers" (headers 160)).isOk)
  check "headers: 161 are refused" (!(PeerMessage.decode "headers" (headers 161)).isOk)
  let one := sampleHeader 1
  check "headers: a header that claims transactions is refused"
    (!(PeerMessage.decode "headers" (compactSize 1 ++ one.serialized ++ compactSize 1)).isOk)
  check "headers: a solution of 1,345 bytes is refused"
    (!(PeerMessage.decode "headers" (compactSize 1 ++ (sampleHeader 1 1345).serialized ++ compactSize 0)).isOk)
  check "headers: the previous hash is bytes 4 to 36" (one.previousHash == one.fixed.extract 4 36 && one.previousHash.size == 32)
  let inv (n : Nat) : ByteArray := compactSize n.toUInt64 ++ ByteArray.mk (Array.replicate (36 * n) 2 |>.mapIdx fun i b => if i % 36 == 0 then b else 0)
  check "inv: 50,000 entries are read" ((PeerMessage.decode "inv" (inv 50_000)).isOk)
  check "inv: 50,001 are refused" (!(PeerMessage.decode "inv" (inv 50_001)).isOk)
  for t in [4, 6, 0x40000001] do
    check s!"inv: type {t} is refused" (!(inventoryDecode (compactSize 1 ++ u32LE t.toUInt32 ++ bytesOf 32 1)).isOk)
  check "inv: a transaction by both hashes is 68 bytes, and by one 36"
    ((InventoryItem.wtx (bytesOf 32 1) (bytesOf 32 2)).serialized.size == 68 && (InventoryItem.tx (bytesOf 32 1)).serialized.size == 36)
  check "inv: a byte too many or too few is refused"
    (!(inventoryDecode (inventorySerialized #[.block (bytesOf 32 1)] ++ ⟨#[0]⟩)).isOk &&
     !(inventoryDecode ((inventorySerialized #[.wtx (bytesOf 32 1) (bytesOf 32 2)]).extract 0 68)).isOk)
  let addr (n : Nat) : ByteArray := compactSize n.toUInt64 ++ ByteArray.mk (Array.replicate (30 * n) 0)
  check "addr: 1,000 are read and 1,001 refused" ((PeerMessage.decode "addr" (addr 1_000)).isOk && !(PeerMessage.decode "addr" (addr 1_001)).isOk)
  let big := ByteArray.mk (Array.replicate (maxPayloadSize + 1) 0)
  check "a body one byte over 2 MiB is refused whatever the command"
    (!(PeerMessage.decode "block" big).isOk && !(PeerMessage.decode "tx" big).isOk && !(PeerMessage.decode "whatever" big).isOk &&
     (PeerMessage.decode "block" (big.extract 0 maxPayloadSize)).isOk)
  check "verack, getaddr and mempool with a body are refused"
    (!(PeerMessage.decode "verack" ⟨#[0]⟩).isOk && !(PeerMessage.decode "getaddr" ⟨#[0]⟩).isOk && !(PeerMessage.decode "mempool" ⟨#[0]⟩).isOk)
  check "a ping of seven bytes or nine is refused" (!(PeerMessage.decode "ping" (bytesOf 7 1)).isOk && !(PeerMessage.decode "ping" (bytesOf 9 1)).isOk)

def framing : TM Unit := do
  let m := PeerMessage.getdata #[.wtx (bytesOf 32 7) (bytesOf 32 8)]
  let wire := m.framed .mainnet ++ (PeerMessage.verack).framed .mainnet
  let f : MessageFramer := { magic := NetworkParams.mainnet.magic }
  match (f.append wire).nextMessage with
  | .ok (some (command, payload), rest) =>
    check "a framed message comes back with its command and body" (command == "getdata" && payload == m.payload)
    match rest.nextMessage with
    | .ok (some (c2, p2), _) => check "and the one after it" (c2 == "verack" && p2.isEmpty)
    | _ => check "and the one after it" false
  | _ => check "a framed message comes back with its command and body" false
  check "the header is 24 bytes and begins with the network's four" (wire.extract 0 4 == NetworkParams.mainnet.magic &&
    (PeerMessage.verack.framed .mainnet).size == 24)
  let bitcoin : MessageFramer := { magic := ⟨#[0xf9, 0xbe, 0xb4, 0xd9]⟩ }
  check "under Bitcoin's magic bytes it is refused, and under testnet's"
    ((match (bitcoin.append wire).nextMessage with | .error .badMagic => true | _ => false) &&
     (match (({ magic := NetworkParams.testnet.magic } : MessageFramer).append wire).nextMessage with | .error .badMagic => true | _ => false))
  let damaged := wire.set! 30 (wire[30]! ^^^ 1)
  check "one bit of the body changed, the checksum refuses it"
    (match (f.append damaged).nextMessage with | .error (.checksumMismatch _) => true | _ => false)
  check "half a message is not yet a message"
    (match (f.append (wire.extract 0 40)).nextMessage with | .ok (none, _) => true | _ => false)

/-- Every sample with each of its bytes changed in turn, cut at each length, and with a byte added: decoding
answers one way or the other each time, and what it accepts it can write again. -/
def damaged : TM Unit := do
  let mut tried := 0
  let mut accepted := 0
  let mut unstable := 0
  for m in samples do
    let p := m.payload
    if p.size > 3_000 then continue
    let variants : Array ByteArray := Id.run do
      let mut vs := #[p.push 0, p.push 0xff]
      for i in [0:p.size] do
        vs := vs.push (p.set! i (p[i]! ^^^ 0x80)) |>.push (p.set! i 0xff) |>.push (p.extract 0 i)
      vs
    for v in variants do
      tried := tried + 1
      match PeerMessage.decode m.command v with
      | .ok back =>
        accepted := accepted + 1
        -- whatever is accepted is a message: writing it and reading it again changes nothing
        match PeerMessage.decode back.command back.payload with
        | .ok again => if again.payload != back.payload then unstable := unstable + 1
        | .error _ => unstable := unstable + 1
      | .error _ => pure ()
  check s!"{tried} damaged bodies: each is refused or is a message that reads back the same ({accepted} accepted)"
    (unstable == 0 && tried > 5_000)

def main : IO UInt32 := runMain "zcash-test" do
  runTest "roundTrips" roundTrips
  runTest "versionBytes" versionBytes
  runTest "versions" versions
  runTest "limits" limits
  runTest "framing" framing
  runTest "damaged" damaged
