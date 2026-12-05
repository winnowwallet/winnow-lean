import Winnow.Bytes
import Winnow.Net.Wire

/-! # Zcash's networks and consensus upgrades

Chain parameters for Zaino / lightwalletd gRPC (`chainName`, default public endpoints) and Zcash network
upgrade activation heights and consensus branch IDs from Zebra (`zebra-chain/src/parameters/constants.rs` and
`network_upgrade.rs`). -/

namespace Winnow.Zcash

inductive Network where
  | mainnet
  | testnet
  | regtest
  deriving BEq, Repr, Inhabited, DecidableEq

namespace Network

def name : Network → String
  | .mainnet => "mainnet"
  | .testnet => "testnet"
  | .regtest => "regtest"

def ofString? : String → Option Network
  | "mainnet" => some .mainnet
  | "testnet" => some .testnet
  | "regtest" => some .regtest
  | _ => none

/-- The chain identifier used by lightwalletd / Zaino (`LightdInfo.chainName`, `TreeState.network`). -/
def chainName : Network → String
  | .mainnet => "main"
  | .testnet => "test"
  | .regtest => "regtest"

def ofChainName? : String → Option Network
  | "main" => some .mainnet
  | "test" => some .testnet
  | "regtest" => some .regtest
  | _ => none

end Network

inductive NetworkUpgrade where
  | overwinter
  | sapling
  | blossom
  | heartwood
  | canopy
  | nu5
  | nu6
  | nu6_1
  | nu6_2
  | nu6_3
  | nu7
  deriving BEq, Repr, Inhabited, DecidableEq

namespace NetworkUpgrade

def name : NetworkUpgrade → String
  | .overwinter => "Overwinter"
  | .sapling => "Sapling"
  | .blossom => "Blossom"
  | .heartwood => "Heartwood"
  | .canopy => "Canopy"
  | .nu5 => "NU5"
  | .nu6 => "NU6"
  | .nu6_1 => "NU6.1"
  | .nu6_2 => "NU6.2"
  | .nu6_3 => "NU6.3"
  | .nu7 => "NU7"

def branchId : NetworkUpgrade → UInt32
  | .overwinter => 0x5ba81b19
  | .sapling => 0x76b809bb
  | .blossom => 0x2bb40e60
  | .heartwood => 0xf5b9230b
  | .canopy => 0xe9ff75a6
  | .nu5 => 0xc2d6d0b4
  | .nu6 => 0xc8e71055
  | .nu6_1 => 0x4dec4df0
  | .nu6_2 => 0x5437f330
  | .nu6_3 => 0x37a5165b
  | .nu7 => 0x77190ad9

/-- Lowercase 8-character hex encoding matching `LightdInfo.consensusBranchId`. -/
def branchIdHex (u : NetworkUpgrade) : String :=
  let v := u.branchId
  let b : ByteArray := ⟨#[(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]⟩
  Winnow.hex b

end NetworkUpgrade

def ironwoodBranchId : UInt32 := NetworkUpgrade.nu6_3.branchId
def nu7BranchId : UInt32 := NetworkUpgrade.nu7.branchId

structure UpgradeActivation where
  upgrade : NetworkUpgrade
  activationHeight : UInt64
  branchId : UInt32 := upgrade.branchId
  deriving BEq, Repr, Inhabited

structure NetworkParams where
  network : Network
  /-- Chain name as reported by `GetLightdInfo` (`"main"`, `"test"`, `"regtest"`). -/
  chainName : String
  /-- Default Zaino / lightwalletd HTTPS gRPC endpoints. Regtest has none. -/
  defaultServers : Array String
  /-- Genesis block hash in wire (internal little-endian) byte order. -/
  genesisHash : ByteArray
  saplingActivationHeight : UInt64
  ironwoodActivationHeight : UInt64
  nu7ActivationHeight : UInt64
  /-- Ordered ascending by `activationHeight`. -/
  upgrades : Array UpgradeActivation
  deriving BEq, Inhabited

namespace NetworkParams

def mainnetUpgrades : Array UpgradeActivation := #[
  { upgrade := .overwinter, activationHeight := 347_500 },
  { upgrade := .sapling, activationHeight := 419_200 },
  { upgrade := .blossom, activationHeight := 653_600 },
  { upgrade := .heartwood, activationHeight := 903_000 },
  { upgrade := .canopy, activationHeight := 1_046_400 },
  { upgrade := .nu5, activationHeight := 1_687_104 },
  { upgrade := .nu6, activationHeight := 2_726_400 },
  { upgrade := .nu6_1, activationHeight := 3_146_400 },
  { upgrade := .nu6_2, activationHeight := 3_364_600 },
  { upgrade := .nu6_3, activationHeight := 3_428_143 },
  { upgrade := .nu7, activationHeight := 3_543_405 }
]

def testnetUpgrades : Array UpgradeActivation := #[
  { upgrade := .overwinter, activationHeight := 207_500 },
  { upgrade := .sapling, activationHeight := 280_000 },
  { upgrade := .blossom, activationHeight := 584_000 },
  { upgrade := .heartwood, activationHeight := 903_800 },
  { upgrade := .canopy, activationHeight := 1_028_500 },
  { upgrade := .nu5, activationHeight := 1_842_420 },
  { upgrade := .nu6, activationHeight := 2_976_000 },
  { upgrade := .nu6_1, activationHeight := 3_536_500 },
  { upgrade := .nu6_2, activationHeight := 4_052_000 },
  { upgrade := .nu6_3, activationHeight := 4_134_000 },
  { upgrade := .nu7, activationHeight := 4_465_026 }
]

def regtestUpgrades : Array UpgradeActivation := #[
  { upgrade := .nu6_3, activationHeight := 1 },
  { upgrade := .nu7, activationHeight := 1 }
]

def mainnet : NetworkParams where
  network := .mainnet
  chainName := Network.mainnet.chainName
  defaultServers := #[
    "https://zec.rocks:443",
    "https://eu.zec.stardust.rest:443",
    "https://zaino.unsafe.zec.rocks:443"
  ]
  genesisHash := Winnow.Net.ofDisplayHex! "00040fe8ec8471911baa1db1266ea15dd06b4a8a5c453883c000b031973dce08"
  saplingActivationHeight := 419_200
  ironwoodActivationHeight := 3_428_143
  nu7ActivationHeight := 3_543_405
  upgrades := mainnetUpgrades

def testnet : NetworkParams where
  network := .testnet
  chainName := Network.testnet.chainName
  defaultServers := #[
    "https://testnet.zec.rocks:443",
    "https://zaino.testnet.unsafe.zec.rocks:443"
  ]
  genesisHash := Winnow.Net.ofDisplayHex! "05a60a92d99d85997cce3b87616c089f6124d7342af37106edc76126334a2c38"
  saplingActivationHeight := 280_000
  ironwoodActivationHeight := 4_134_000
  nu7ActivationHeight := 4_465_026
  upgrades := testnetUpgrades

def regtest : NetworkParams where
  network := .regtest
  chainName := Network.regtest.chainName
  defaultServers := #[]
  genesisHash := Winnow.Net.ofDisplayHex! "029f11d80ef9765602235e1bc9727e3eb6ba20839319f761fee920d63401e327"
  saplingActivationHeight := 1
  ironwoodActivationHeight := 1
  nu7ActivationHeight := 1
  upgrades := regtestUpgrades

def of : Network → NetworkParams
  | .mainnet => mainnet
  | .testnet => testnet
  | .regtest => regtest

/-- The active network upgrade at `height`, or `none` if before the first upgrade in `p.upgrades`. -/
def upgradeAt (p : NetworkParams) (height : UInt64) : Option UpgradeActivation :=
  p.upgrades.foldl (fun acc u => if u.activationHeight ≤ height then some u else acc) none

/-- The consensus branch ID active at `height`. -/
def branchIdAt (p : NetworkParams) (height : UInt64) : Option UInt32 :=
  (p.upgradeAt height).map (·.branchId)

end NetworkParams

end Winnow.Zcash
