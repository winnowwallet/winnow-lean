import Winnow.Ledger.Client

/-! # The Ledger's firmware, read before its key is trusted

Not from upstream. On 2026-12-10 a public report said Ledger devices running an OS older than 2.6.0 can
expose the private key of a Taproot address "under certain conditions", and that Taproot funds were being
taken. As of this writing Ledger has confirmed nothing, the mechanism is not public, and the report names
no device model. Every account Winnow builds with a Ledger is Taproot (`tr(NUMS, sortedmulti_a(…))`), so
the Ledger's key in such an account is the kind of key the report is about.

What this module does about it, and no more:

* reads the OS version and the model from the Ledger's home screen (the Bitcoin app cannot say what OS it
  runs on, so the check happens before the app is opened);
* holds the lowest OS version this phone accepts per model, in one table (`floor?`);
* gives a verdict the app shows and acts on (`verdict`).

A model the report gives no version for is `unlisted`, not `current`: the phone says it could not judge.
A key that signed on older firmware is not made safe by updating; `Winnow.SignerFirmware` records what a
key's Ledger ran when the key was read, and the app treats a key with no record as unchecked. -/

namespace Winnow.Ledger
open Keys

namespace Firmware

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

/-- "2.6.0", "2.6" (patch 0), "2.6.0-rc1". Anything else is not a version. -/
def parse? (text : String) : Option Version := do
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

/-- The models Ledger's target ids name. -/
inductive Model where
  | nanoS | nanoX | nanoSPlus | stax | flex
  | other (targetID : UInt32)
  deriving Inhabited, BEq, Repr

def Model.ofTargetID (id : UInt32) : Model :=
  match id with
  | 0x3110_0004 => .nanoS
  | 0x3300_0004 => .nanoX
  | 0x3310_0004 => .nanoSPlus
  | 0x3320_0004 => .stax
  | 0x3330_0004 => .flex
  | unknown => .other unknown

def Model.name : Model → String
  | .nanoS => "Nano S" | .nanoX => "Nano X" | .nanoSPlus => "Nano S Plus" | .stax => "Stax" | .flex => "Flex"
  | .other _ => "Ledger"

/-- The oldest OS this phone accepts on a model, where a version is known for it.

The one entry is the report's: "below OS 2.6.0", and the Nano X is the model whose OS is numbered 2.x.
The report names no model and Ledger has published nothing, so every other model has no entry and is
judged `unlisted`. When Ledger publishes the affected versions, this table is the one place to change. -/
def floor? : Model → Option Version
  | .nanoX => some { major := 2, minor := 6, patch := 0 }
  | _ => none

end Firmware

/-- What a Ledger said about itself on its home screen. -/
structure DeviceFirmware where
  targetID : UInt32
  /-- The OS version as the device wrote it. -/
  os : String
  deriving Inhabited, BEq, Repr

namespace Firmware

/-- What the phone makes of a Ledger's firmware. -/
inductive Verdict where
  /-- At or above the floor for its model. -/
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

/-- A new key may be read from this Ledger: everything but firmware known to be too old. An `unlisted`
model is let through, said as such; refusing it would refuse every Stax and Flex on a report that does
not name them. -/
def Verdict.allowsPairing : Verdict → Bool
  | .outdated _ => false
  | _ => true

/-- "Nano X, OS 2.6.1". -/
def describe (f : DeviceFirmware) : String := s!"{(Model.ofTargetID f.targetID).name}, OS {f.os}"

/-- The verdict in a sentence, for the pairing screen and the signer's detail. -/
def Verdict.sentence (v : Verdict) (f : DeviceFirmware) : String :=
  match v with
  | .current => s!"{describe f}: checked."
  | .outdated floor =>
    s!"{describe f}: too old. A report says a Ledger older than OS {floor.text} can expose Taproot keys. Update it in Ledger's own app, then check again."
  | .unlisted =>
    s!"{describe f}: no affected version is published for this model, so Winnow could not judge it. Keep it on Ledger's latest."
  | .unreadable => s!"{describe f}: Winnow could not read that version."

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

end Client
end Winnow.Ledger
