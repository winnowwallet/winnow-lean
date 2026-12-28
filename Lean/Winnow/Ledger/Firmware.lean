import Winnow.Ledger.Client

/-! # The Ledger's firmware and Bitcoin app, checked before trusting or signing with its key

Not from upstream. In December 2026 Ledger confirmed a signing randomness flaw affecting:

* older versions of Ledger's Bitcoin app (below 2.6.0, which used `CX_RND_TRNG` instead of BIP-340
  synthetic nonces `CX_RND_PROVIDED` for Taproot Schnorr signatures);
* older Ledger OS releases whose underlying SDK randomness API carried the bias (fixed in Nano X 2.8.2,
  Nano S Plus 1.7.2, Stax 1.11.2, Flex 1.7.2, and Nano Gen5 1.2.2).

Every account Winnow builds with a Ledger is Taproot (`tr(NUMS, sortedmulti_a(…))`), so the Ledger's key
in such an account is directly affected.

What this module does about it, and no more:

* reads the OS version and model from the Ledger's home screen (the Bitcoin app cannot say what OS it
  runs on, so pairing checks the OS before the app is opened);
* reads the Bitcoin app's name and version (`0xB0 0x01`) whenever the Bitcoin app is open — at pairing,
  policy registration, address verification, and signing — and refuses any Bitcoin app older than
  `bitcoinAppFloor` (2.6.0) on every model;
* holds the lowest OS version this phone accepts per model, in one table (`floor?`);
* gives verdicts the app shows and acts on (`verdict`, `bitcoinAppVerdict`).

An unknown model with no published floor is `unlisted`, not `current`: the phone says it could not judge
its OS, while still enforcing the Bitcoin app floor. A key that signed on older firmware or an older
Bitcoin app is not made safe by updating; `Winnow.SignerFirmware` records what a key's Ledger ran when
the key was read, and the app treats a key with no record as unchecked. -/

namespace Winnow.Ledger
open Keys

namespace Firmware

/-- Maximum length of a version string accepted from a Ledger (matches `SignerFirmware.ofJV`). -/
def maximumVersionLength : Nat := 32

/-- `major.minor.patch`; `pre` for a version with a suffix (`2.6.0-rc1`), which sorts before its release. -/
structure Version where
  major : Nat
  minor : Nat
  patch : Nat
  pre : Bool := false
  deriving Inhabited, BEq, Repr

namespace Version

/-- Digits only, and at most six of them: a version number, not a number a hostile device chose. -/
def component? (s : String) : Option Nat :=
  if s.isEmpty || s.length > 6 || !s.all Char.isDigit then none else s.toNat?

/-- "2.6.0", "2.6" (patch 0), "2.6.0-rc1". Anything longer than `maximumVersionLength` or containing
control/non-ASCII characters is not a version. -/
def parse? (text : String) : Option Version := do
  unless text.length ≤ maximumVersionLength && text.all (fun c => ' ' ≤ c && c.toNat < 0x7F) do failure
  let (numbers, pre) := match text.splitOn "-" with
    | [n] => (n, false)
    | n :: _ => (n, true)
    | [] => (text, false)
  match numbers.splitOn "." with
  | [a, b] => some { major := ← component? a, minor := ← component? b, patch := 0, pre }
  | [a, b, c] => some { major := ← component? a, minor := ← component? b, patch := ← component? c, pre }
  | _ => none

/-- `a` is older than `b`. -/
def older (a b : Version) : Bool :=
  if a.major != b.major then a.major < b.major
  else if a.minor != b.minor then a.minor < b.minor
  else if a.patch != b.patch then a.patch < b.patch
  else a.pre && !b.pre

def text (v : Version) : String := s!"{v.major}.{v.minor}.{v.patch}"

end Version

/-- The models Ledger's target ids name (`LedgerHQ/ledger-secure-sdk` `bolos_target.h`). -/
inductive Model where
  | nanoS | nanoX | nanoSPlus | stax | flex | nanoGen5
  | other (targetID : UInt32)
  deriving Inhabited, BEq, Repr

def Model.ofTargetID (id : UInt32) : Model :=
  match id with
  | 0x3110_0004 => .nanoS
  | 0x3300_0004 => .nanoX
  | 0x3310_0004 => .nanoSPlus
  | 0x3320_0004 => .stax
  | 0x3330_0004 => .flex
  | 0x3340_0004 => .nanoGen5
  | unknown => .other unknown

def Model.name : Model → String
  | .nanoS => "Nano S" | .nanoX => "Nano X" | .nanoSPlus => "Nano S Plus" | .stax => "Stax" | .flex => "Flex"
  | .nanoGen5 => "Nano Gen5" | .other _ => "Ledger"

/-- The oldest OS this phone accepts on a model, from Ledger's December 2026 SDK randomness-API advisory.
Nano S (no BLE, end-of-life without Bitcoin app 2.6.0) and unknown future target IDs stay `unlisted` here
while the Bitcoin app floor (`bitcoinAppFloor`) still applies to every model. -/
def floor? : Model → Option Version
  | .nanoX => some { major := 2, minor := 8, patch := 2 }
  | .nanoSPlus => some { major := 1, minor := 7, patch := 2 }
  | .stax => some { major := 1, minor := 11, patch := 2 }
  | .flex => some { major := 1, minor := 7, patch := 2 }
  | .nanoGen5 => some { major := 1, minor := 2, patch := 2 }
  | _ => none

/-- The oldest Ledger Bitcoin app this phone accepts on any model: version 2.6.0 switched Taproot Schnorr
signing from `CX_RND_TRNG` to BIP-340 synthetic nonces (`CX_RND_PROVIDED`). -/
def bitcoinAppFloor : Version := { major := 2, minor := 6, patch := 0 }

/-- Ledger Bitcoin app names (`LedgerHQ/app-bitcoin` `Makefile` `APPNAME`). -/
def isBitcoinAppName (name : String) : Bool :=
  name == "Bitcoin" || name == "Bitcoin Test" || name == "Bitcoin Recovery"

/-- Whether the open Bitcoin app matches the wallet's network ("Bitcoin" / "Bitcoin Recovery" on
mainnet; "Bitcoin Test" on signet/testnet/regtest). -/
def isBitcoinAppForNetwork (name : String) (isMainnet : Bool) : Bool :=
  if isMainnet then name == "Bitcoin" || name == "Bitcoin Recovery"
  else name == "Bitcoin Test"

end Firmware

/-- What a Ledger said about itself on its home screen. -/
structure DeviceFirmware where
  targetID : UInt32
  /-- The OS version as the device wrote it. -/
  os : String
  deriving Inhabited, BEq, Repr

/-- What the Ledger's Bitcoin app said about itself via `0xB0 0x01`. -/
structure BitcoinApp where
  name : String
  version : String
  deriving Inhabited, BEq, Repr

namespace Firmware

/-- What the phone makes of a Ledger's firmware or Bitcoin app version. -/
inductive Verdict where
  /-- At or above the floor for its model (or for the Bitcoin app). -/
  | current
  /-- Below the floor: the version it must reach. -/
  | outdated (floor : Version)
  /-- No floor is known for this model. -/
  | unlisted
  /-- The device's version text is not a version. -/
  | unreadable
  deriving Inhabited, BEq, Repr

def verdictOf (targetID : UInt32) (os : String) : Verdict :=
  match Version.parse? os with
  | none => .unreadable
  | some version =>
    match floor? (Model.ofTargetID targetID) with
    | none => .unlisted
    | some floor => if version.older floor then .outdated floor else .current

def verdict (f : DeviceFirmware) : Verdict := verdictOf f.targetID f.os

def bitcoinAppVerdict (version : String) : Verdict :=
  match Version.parse? version with
  | none => .unreadable
  | some v => if v.older bitcoinAppFloor then .outdated bitcoinAppFloor else .current

/-- A new key may be read from this Ledger's OS: `current` and `unlisted` (a valid version on an unlisted
future model, still gated by `allowsBitcoinApp`) pass; `outdated` and `unreadable` fail closed. -/
def Verdict.allowsPairing : Verdict → Bool
  | .current | .unlisted => true
  | .outdated _ | .unreadable => false

/-- Whether a Bitcoin app version may pair, register a policy, or sign Taproot spends: only `current`
(>= 2.6.0). Unreadable or outdated versions fail closed. -/
def Verdict.allowsBitcoinApp : Verdict → Bool
  | .current => true
  | _ => false

/-- "Nano X, OS 2.8.2". -/
def describe (f : DeviceFirmware) : String := s!"{(Model.ofTargetID f.targetID).name}, OS {f.os}"

/-- "Nano X, OS 2.8.2, Bitcoin app 2.6.0", or "Nano X, OS 2.8.0" when no Bitcoin app version was recorded. -/
def describeWithApp (f : DeviceFirmware) (bitcoinApp : Option String) : String :=
  match bitcoinApp with
  | some app => s!"{describe f}, Bitcoin app {app}"
  | none => describe f

/-- The OS verdict in a sentence, for the pairing screen and the signer's detail. -/
def Verdict.sentence (v : Verdict) (f : DeviceFirmware) : String :=
  match v with
  | .current => s!"{describe f}: checked."
  | .outdated floor =>
    s!"{describe f}: too old. Ledger OS older than {floor.text} has a signing randomness flaw. Update it in Ledger's own app, then check again."
  | .unlisted =>
    s!"{describe f}: no minimum OS version is listed for this model, so Winnow could not judge its OS. Keep it on Ledger's latest."
  | .unreadable => s!"{(Model.ofTargetID f.targetID).name}: Winnow could not read that version."

/-- The Bitcoin app verdict in a sentence, for pairing, policy registration, and signing refusals. -/
def Verdict.bitcoinAppSentence (v : Verdict) (app : BitcoinApp) : String :=
  match v with
  | .current => s!"{app.name} app {app.version}: checked."
  | .outdated floor =>
    s!"{app.name} app {app.version}: too old. Ledger's Bitcoin app older than {floor.text} can leak Taproot keys when signing. Update the Bitcoin app in Ledger's own app, then try again."
  | .unlisted | .unreadable =>
    s!"Winnow could not read the Bitcoin app version. Update the Bitcoin app to {bitcoinAppFloor.text} or later in Ledger's own app, then try again."

end Firmware

/-- What answered: the home screen with the firmware, or an app that cannot say. -/
inductive FirmwareReading where
  | home (firmware : DeviceFirmware)
  /-- An app is open (its name and version): the OS version is not readable from inside it. -/
  | inApp (name version : String)
  deriving Inhabited, BEq, Repr

namespace Client

/-- The OS's own commands, answered on the home screen and (the first) inside every app. They take
P2 = 0, not the Bitcoin app's protocol version. -/
def appAndVersionAPDU : APDU := { cla := 0xB0, ins := 0x01, p1 := 0, p2 := 0 }
def osVersionAPDU : APDU := { cla := 0xE0, ins := 0x01, p1 := 0, p2 := 0 }

/-- One length-prefixed ASCII string. -/
def lengthPrefixedText : Reader String := do
  let n ← Reader.u8
  let bytes ← Reader.bytes n.toNat
  match ascii? bytes with
  | some s => return s
  | none => throw "not text"

/-- The name the home screen answers with. -/
def homeScreenName : String := "BOLOS"

/-- What is running, and its version: format 1, then name and version, each length-prefixed (flags may
follow). On the home screen the name is `BOLOS` and the version is the OS's. -/
def appAndVersion : Program (String × String) := do
  let reply ← request appAndVersionAPDU
  let parsed : Reader (String × String) := do
    unless (← Reader.u8) == 1 do throw "format"
    let name ← lengthPrefixedText
    let version ← lengthPrefixedText
    return (name, version)
  match parsed.run reply with
  | .ok (r, _) => return r
  | .error _ => throw (LedgerError.protocolViolation "a version answer that does not parse")

/-- The home screen's own answer: the target id (the model), then the OS version, length-prefixed (flags
and the other chip's version follow and are not read). -/
def osVersion : Program DeviceFirmware := do
  let reply ← request osVersionAPDU
  let parsed : Reader DeviceFirmware := do
    let targetID := (readBE (← Reader.bytes 4) 0 4).toUInt32
    let os ← lengthPrefixedText
    return { targetID, os }
  match parsed.run reply with
  | .ok (f, _) => return f
  | .error _ => throw (LedgerError.protocolViolation "a firmware answer that does not parse")

/-- Reads the firmware if the Ledger is on its home screen. With an app open it says which, and asks the
device nothing more: the OS's version is not the app's to give. The two answers on the home screen must
agree on the version. -/
def readFirmware : Program FirmwareReading := do
  let (name, version) ← appAndVersion
  unless name == homeScreenName do return .inApp name version
  let firmware ← osVersion
  unless firmware.os == version do
    throw (LedgerError.mismatch "the Ledger gave two different firmware versions")
  return .home firmware

/-- Reads the open Bitcoin app's name and version (`0xB0 0x01`). Throws `appNotOpen` when the Ledger is
on its home screen (`BOLOS`) or another app is open. -/
def readBitcoinApp : Program BitcoinApp := do
  let (name, version) ← appAndVersion
  unless Firmware.isBitcoinAppName name do throw .appNotOpen
  return { name, version }

end Client
end Winnow.Ledger
