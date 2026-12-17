import Winnow.Bytes
import Winnow.Net.Wire

/-! # Zcash's networks

What tells one Zcash network from another on the wire, and from Bitcoin: the four magic bytes that begin every
message, the port, where to ask for peers, and the first block. Every value here is as Zebra has it
(`zebra-chain/src/parameters/constants.rs`, `zebra-network/src/config.rs` and `constants.rs`, at commit
bedbc4d of 2026-12): zcashd, where they first appeared, stopped in July 2026, and Zebra is the network now.

Zcash's peer protocol is Bitcoin's from 2016 with its own numbers: the same 24-byte message header, the same
checksum, the same shape of `version`. It never took Bitcoin's later additions (no compact block filters, no
`sendheaders`, no witness flag), and it added one of its own: an inventory type for a transaction named by
both its identifier and its authorizing data. -/

namespace Winnow.Zcash

inductive Network where
  | mainnet
  | testnet
  | regtest
  deriving BEq, Repr, Inhabited, DecidableEq

namespace Network

def name : Network → String
  | .mainnet => "mainnet" | .testnet => "testnet" | .regtest => "regtest"

def ofString? : String → Option Network
  | "mainnet" => some .mainnet | "testnet" => some .testnet | "regtest" => some .regtest | _ => none

end Network

/-- The version this wallet speaks: the one Zebra 8 speaks, which NU8 (ZIP 280, mainnet
block 3,685,000) made the least a mainnet node accepts. -/
def protocolVersion : UInt32 := 170_210

/-- What this wallet calls itself to peers. -/
def userAgent : String := "/winnow:0.1/"

/-- The largest message body: 2 MiB (Zebra's `MAX_PROTOCOL_MESSAGE_LEN`). A block is at most 2,000,000 bytes. -/
def maxPayloadSize : Nat := 2 * 1024 * 1024

structure NetworkParams where
  network : Network
  /-- The four bytes every message begins with. -/
  magic : ByteArray
  defaultPort : UInt16
  /-- Names whose addresses are peers. Regtest has none: its one peer is given. -/
  dnsSeeds : Array String
  /-- The first block's hash, in the order it travels (the reverse of how it is written). -/
  genesisHash : ByteArray
  /-- The oldest protocol version a peer may speak and still be on this chain: since NU8 on mainnet,
  and since NU7 on testnet (ZIP 204 gives the two different numbers from NU7 on). -/
  minPeerVersion : UInt32

namespace NetworkParams

def mainnet : NetworkParams where
  network := .mainnet
  magic := ⟨#[0x24, 0xe9, 0x27, 0x64]⟩
  defaultPort := 8233
  dnsSeeds := #["dnsseed.z.cash", "dnsseed.str4d.xyz", "mainnet.seeder.zfnd.org",
                "mainnet.seeder.shieldedinfra.net", "seeder.zec.rocks"]
  genesisHash := Winnow.Net.ofDisplayHex! "00040fe8ec8471911baa1db1266ea15dd06b4a8a5c453883c000b031973dce08"
  minPeerVersion := 170_210

def testnet : NetworkParams where
  network := .testnet
  magic := ⟨#[0xfa, 0x1a, 0xf9, 0xbf]⟩
  defaultPort := 18233
  dnsSeeds := #["dnsseed.testnet.z.cash", "seeder.testnet.zec.rocks", "testnet.seeder.zfnd.org"]
  genesisHash := Winnow.Net.ofDisplayHex! "05a60a92d99d85997cce3b87616c089f6124d7342af37106edc76126334a2c38"
  minPeerVersion := 170_180

def regtest : NetworkParams where
  network := .regtest
  magic := ⟨#[0xaa, 0xe8, 0x3f, 0x5f]⟩
  defaultPort := 18344
  dnsSeeds := #[]
  genesisHash := Winnow.Net.ofDisplayHex! "029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"
  minPeerVersion := 170_180

def of : Network → NetworkParams
  | .mainnet => mainnet | .testnet => testnet | .regtest => regtest

end NetworkParams

end Winnow.Zcash
