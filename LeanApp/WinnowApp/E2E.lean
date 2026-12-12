import Std.Data.HashSet
import Winnow.Keys.BIP39
import Winnow.Wallet.Characters
import Winnow.Wallet.SwiftJSON
import Winnow.IO.Base
import WinnowApp.Pure

/-! # E2EMode.swift: the launch-environment test mode

Inert unless the shell reports a debug build (`build` capability; Swift compiles the mode out of
Release with `#if DEBUG`) and the app is launched with `WINNOW_E2E=1`. Then:

* storage moves to `Application Support/BTCSwiftE2E-<run>` and the Keychain to the service
  `org.btc-swift.wallet.e2e.<run>` (settings live in the storage directory, so the defaults suite moves
  with it); `WINNOW_E2E_RESET=1` wipes both;
* the wallet's entropy is pinned (`WINNOW_E2E_ENTROPY`, hex) — without it the launch fails closed, because
  capture runs publish their screenshots;
* a manual peer (`WINNOW_E2E_PEER`, which sets `peerCount := 1`), the network (`WINNOW_E2E_NETWORK`), and a
  clipboard control file (`WINNOW_E2E_CONTROL_FILE`) can be set; sync runs at a fast 500 ms cadence, tailnet
  gateway discovery stays off, and device authentication / Keychain user-presence prompts are skipped;
* `WINNOW_E2E_LEDGER=<entropy hex>` makes a simulated Ledger with that seed the app's Ledger, advertising
  nearby to the home's scan (and onboarding then shows its Bluetooth card); set but unreadable, the launch
  fails closed. Optional `WINNOW_E2E_LEDGER_OS` / `WINNOW_E2E_LEDGER_MODEL` pin the simulated Ledger's
  reported firmware for firmware-floor journeys;
* `WINNOW_E2E_CLOUD=<directory>` gives the run an iCloud of files in that directory, backups and their keys
  side by side (`Real.directoryCloudStore`), in place of none: two runs with different seeds and one directory
  are two devices of one person. Without it test mode never uses iCloud;
* events are appended to `story-events.jsonl` in the run's storage directory, refusing any field that
  looks like a secret.

Differences: `safeRunID` keeps ASCII letters and digits (Swift keeps any `Character.isLetter` /
`isNumber`); the journal writes `fields` with sorted keys (Swift's dictionary order is unspecified); there
is no `WINNOW_E2E_MNEMONIC` (Swift's other way to pin the seed, which no run used). -/

namespace WinnowApp.E2E
open Winnow

structure Mode where
  runID : String
  peer : Option String := none
  entropy : Option ByteArray := none
  reset : Bool := false
  forcedNetwork : Option Network := none
  controlFile : Option String := none
  /-- `WINNOW_E2E_LEDGER`: the entropy (hex) of a simulated Ledger's seed, which then answers in place of
  Bluetooth. `some none` when it is set but unreadable, which the launch refuses rather than fall back to
  the radio. -/
  ledgerEntropy : Option (Option ByteArray) := none
  /-- Optional `WINNOW_E2E_LEDGER_OS` firmware version override for the simulated Ledger. -/
  ledgerOS : Option String := none
  /-- Optional `WINNOW_E2E_LEDGER_MODEL` (`nanoS`, `nanoX`, `nanoSPlus`, `stax`, `flex`, `nanoGen5`, `other`) for the simulated Ledger. -/
  ledgerModel : Option String := none
  /-- Optional `WINNOW_E2E_LEDGER_APP` Bitcoin app version override for the simulated Ledger. -/
  ledgerApp : Option String := none
  /-- Optional `WINNOW_E2E_LEDGER_IN_APP=1` to start the simulated Ledger with the Bitcoin app open. -/
  ledgerInApp : Bool := false
  /-- `WINNOW_E2E_CLOUD`: a directory standing in for the person's iCloud. -/
  cloudDirectory : Option String := none

inductive Resolution where
  | inactive
  | active (m : Mode)
  | missingPinnedEntropy

def keychainServicePrefix : String := "org.btc-swift.wallet.e2e"

/-- `BitcoinNetwork(rawValue:)`. -/
def networkOfRaw : String → Option Network
  | "mainnet" => some .mainnet
  | "signet" => some .signet
  | "regtest" => some .regtest
  | _ => none

/-- `E2EMode.resolve(environment:)`, over a lookup of the launch environment. The seed comes only from
`WINNOW_E2E_ENTROPY`; Swift's `WINNOW_E2E_MNEMONIC` went unused by every run and is gone (#68), so a run
that sets only it fails closed (records-test's `testModeSeed`). -/
def resolve (env : String → Option String) : Resolution :=
  if env "WINNOW_E2E" != some "1" then .inactive else
  match (env "WINNOW_E2E_ENTROPY").bind Wire.dataOfHex? with
  | none => .missingPinnedEntropy
  | some e =>
    .active
      { runID := (env "WINNOW_E2E_RUN").getD "main"
        peer := env "WINNOW_E2E_PEER"
        entropy := some e
        reset := env "WINNOW_E2E_RESET" == some "1"
        forcedNetwork := (env "WINNOW_E2E_NETWORK").bind networkOfRaw
        controlFile := env "WINNOW_E2E_CONTROL_FILE"
        ledgerEntropy := (env "WINNOW_E2E_LEDGER").map fun h =>
          (Wire.dataOfHex? h).filter fun e => 16 ≤ e.size && e.size ≤ 32 && e.size % 4 == 0
        ledgerOS := env "WINNOW_E2E_LEDGER_OS"
        ledgerModel := env "WINNOW_E2E_LEDGER_MODEL"
        ledgerApp := env "WINNOW_E2E_LEDGER_APP"
        ledgerInApp := env "WINNOW_E2E_LEDGER_IN_APP" == some "1"
        cloudDirectory := (env "WINNOW_E2E_CLOUD").filter (·.startsWith "/") }

namespace Mode

def safeRunID (m : Mode) : String :=
  String.ofList (m.runID.toList.map fun c => if c.isAlphanum || c == '.' || c == '-' then c else '_')

def storageDirectoryName (m : Mode) : String := s!"BTCSwiftE2E-{m.runID}"
def keychainService (m : Mode) : String := s!"{keychainServicePrefix}.{m.safeRunID}"

/-- `Control`: what the runner writes to the control file while the app runs; read when needed. -/
structure Control where
  clipboard : Option String := none

def control (m : Mode) : IO (Option Control) := do
  let some path := m.controlFile | return none
  let text ← try IO.FS.readFile path catch _ => return none
  match Lean.Json.parse text with
  | .ok j => return some { clipboard := (j.getObjValAs? String "clipboard").toOption }
  | .error _ => return none

end Mode

/-! ## The journal -/

def forbiddenFieldNames : List String := ["entropy", "mnemonic", "privatekey", "secretnonce", "seedhex"]

/-- `Character.isWhitespace` of a cluster: its first scalar has Unicode White_Space. -/
def isWhitespaceCluster (c : String) : Bool :=
  match c.toList.head? with
  | some ch =>
    let n := ch.toNat
    (0x09 ≤ n && n ≤ 0x0D) || n == 0x20 || n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) ||
      n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000
  | none => false

/-- `looksSecret`: any window of 12–24 consecutive words that is a valid BIP39 mnemonic, or an extended
private key prefix anywhere. -/
def looksSecret (value : String) : Bool := Id.run do
  let mut words : Array String := #[]
  let mut cur := ""
  for c in Characters.characters value do
    if isWhitespaceCluster c then
      if !cur.isEmpty then words := words.push cur
      cur := ""
    else cur := cur ++ c
  if !cur.isEmpty then words := words.push cur
  if words.size ≤ 512 then
    for length in [24, 21, 18, 15, 12] do
      if words.size ≥ length then
        for start in [0:words.size - length + 1] do
          let candidate := " ".intercalate (words.extract start (start + length)).toList
          if (Keys.BIP39.validate candidate).isOk then return true
  let lower := value.toLower
  for p in ["xprv", "tprv", "yprv", "zprv", "vprv", "uprv"] do
    if (lower.splitOn p).length > 1 then return true
  return false

def Mode.carriesThisRunsSeed (m : Mode) (value : String) : Bool := Id.run do
  let some e := m.entropy | return false
  if e.isEmpty then return false
  let haystack := value.toLower
  if (haystack.splitOn (hex e)).length > 1 then return true
  match Keys.BIP39.mnemonic e with
  | .ok words => return (haystack.splitOn words.toLower).length > 1
  | .error _ => return false

/-- ISO 8601 (`JSONEncoder.dateEncodingStrategy = .iso8601`): `2026-10-27T05:31:00Z`. -/
def iso8601 (secondsSince1970 : Int) : String :=
  let days := secondsSince1970 / 86400
  let secs := secondsSince1970 % 86400
  -- civil-from-days (H. Hinnant)
  let z := days + 719468
  let era := (if z ≥ 0 then z else z - 146096) / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let mo := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if mo ≤ 2 then 1 else 0)
  let pad (n : Int) (w : Nat) := let s := toString n.toNat; String.ofList (List.replicate (w - s.length) '0') ++ s
  s!"{pad y 4}-{pad mo 2}-{pad d 2}T{pad (secs / 3600) 2}:{pad (secs % 3600 / 60) 2}:{pad (secs % 60) 2}Z"

/-- The journal's field-name rule: a key whose letters, lowercased, contain a forbidden name. (Swift keeps
any `Character.isLetter`; the app's keys are ASCII literals.) -/
def refusesFieldName (key : String) : Bool :=
  let normalized := String.ofList (key.toLower.toList.filter Char.isAlpha)
  forbiddenFieldNames.any fun f => (normalized.splitOn f).length > 1

/-- `journal(_:fields:)`: one JSON line appended to `<support>/BTCSwiftE2E-<run>/story-events.jsonl`,
or nothing at all when a field name or value looks like a secret (fail closed). -/
def Mode.journal (m : Mode) (support : String) (name : String) (fields : List (String × String)) : IO Unit := do
  if fields.any (refusesFieldName ·.1) then return
  if fields.any (looksSecret ·.2) then return
  if fields.any (m.carriesThisRunsSeed ·.2) then return
  let dir := System.FilePath.mk support / m.storageDirectoryName
  try IO.FS.createDirAll dir catch _ => return
  let path := dir / "story-events.jsonl"
  let sorted := fields.toArray.qsort (fun a b => a.1 < b.1)
  let fieldsText := ",".intercalate (sorted.toList.map fun (k, v) => SwiftJSON.escape k ++ ":" ++ SwiftJSON.escape v)
  let line := "{\"version\":1,\"timestamp\":" ++ SwiftJSON.escape (iso8601 (← IO.wallSeconds)) ++
    ",\"name\":" ++ SwiftJSON.escape name ++ ",\"fields\":{" ++ fieldsText ++ "}}\n"
  try
    let h ← IO.FS.Handle.mk path .append
    h.putStr line
    h.flush
    IO.setAccessRights path { user := { read := true, write := true } }
  catch _ => pure ()

end WinnowApp.E2E
