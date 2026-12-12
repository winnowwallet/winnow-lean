import LeanNative.Journey
import LeanNative.Journey.English
import WinnowApp.Ids
import WinnowApp.Format
import Journeys.Host

/-! # The journeys' app side: fast English steps, launch helpers, and screen drivers

Every journey uses `LeanNative.Journey.English` (`journey "Title" "Story" (slug := "...") where`) with
structured English steps, visible-English UI actions, visual QA checkpoints, and Bitcoin Core assertions
(`Journeys/Host.lean`). Using explicit `btn` (`Find.button`) and `lbl` (`Find.labeled`) skips multi-candidate
XCTest polling while recording exact visible-English labels in `journeys.json`. -/

namespace WinnowJourneys
open Lean LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Direct button finder: skips `English.resolveClickFind`'s 2-second multi-candidate poll while still recording
the visible button label (`"the button <label>"`) for `journey-qa`. -/
abbrev btn (label : String) : Find := .button label

/-- Direct labeled-row finder: skips `SeeTarget String`'s multi-candidate poll while recording `<label>`. -/
abbrev lbl (label : String) : Find := .labeled label

/-- Runs one structured English `step` that yields a value (delegating to `LeanNative.Journey.English.runStep`). -/
def stepResult (claim : String) (body : UI α) : UI α := do
  let out ← IO.mkRef (none : Option α)
  LeanNative.Journey.English.runStep claim do
    out.set (some (← body))
  match ← out.get with
  | some a => pure a
  | none => failure s!"step {claim}: produced no result"

/-- Scrolls to the element; the journey fails if it cannot be brought into view. -/
def scrolled (f : Find) : UI Unit := do
  unless ← scrollTo f do failure s!"{f.describe} cannot be scrolled into view"

/-- The element, now. -/
def here (f : Find) : UI Unit := waitFor f 0

/-- The one booted simulator matching the runner's recorded runtime and model. Refuse ambiguity rather
than changing another simulator's appearance. -/
def captureSimulator (device listed : Json) (requested : Option String := none) : Except String String := do
  let runtime ← device.getObjValAs? String "runtime"
  let kind ← device.getObjValAs? String "type"
  let devices ← (← (← listed.getObjVal? "devices").getObjVal? runtime).getArr?
  let candidates := devices.filter fun d =>
    (d.getObjValAs? String "state").toOption == some "Booted" &&
    (d.getObjValAs? String "deviceTypeIdentifier").toOption == some kind &&
    requested.all (fun id => (d.getObjValAs? String "udid").toOption == some id ||
      (d.getObjValAs? String "name").toOption == some id)
  match candidates.toList with
  | [d] => d.getObjValAs? String "udid"
  | _ => .error s!"expected one booted capture simulator, found {candidates.size}"

/-- Cached UDID of the booted capture simulator for this run. -/
private initialize captureSimUDID : IO.Ref (Option String) ← IO.mkRef none

/-- Records an English visual QA `checkpoint` (`<name>`), plus the opposite light/dark simulator variant
(`<name>-dark` or `<name>-light`). Prefers the exact `simulatorUdid` recorded by `scripts/ui-fixture start`
so other booted simulators on the same host never collide. Headless records the checkpoint snapshot only. -/
def themedCheckpoint (name : String) (claim : String) (prepare : UI Unit := pure ()) : UI Unit := do
  checkpoint name claim
  if (← read).mode == .wire then return
  prepare
  let simctl (args : Array String) : IO String := do
    let out ← IO.Process.output { cmd := "/usr/bin/xcrun", args := #["simctl"] ++ args }
    if out.exitCode != 0 then failure s!"capture simctl: {out.stderr.trimAscii}"
    return out.stdout.trimAscii.copy
  let id ← match ← captureSimUDID.get with
    | some cached => pure cached
    | none =>
      let some configPath ← IO.getEnv "WINNOW_UI_CONFIG" | failure "no UI fixture for themed capture"
      let cfg ← readJson configPath
      let direct? := (← IO.getEnv "LEANNATIVE_SIMULATOR_UDID") <|> (cfg.getObjValAs? String "simulatorUdid").toOption
      match direct? with
      | some udid =>
        captureSimUDID.set (some udid)
        pure udid
      | none =>
        let device ← field cfg "device"
        let listed ← simctl #["list", "devices", "booted", "--json"]
        let requested ← IO.getEnv "UI_SIMULATOR"
        match Json.parse listed >>= (fun devices => captureSimulator device devices requested) with
        | .ok id =>
          captureSimUDID.set (some id)
          pure id
        | .error e => failure e
  let previous ← simctl #["ui", id, "appearance"]
  unless previous == "light" || previous == "dark" do failure s!"unknown appearance: {previous}"
  let other := if previous == "light" then "dark" else "light"
  try
    discard <| simctl #["ui", id, "appearance", other]
    pause 0.15
    shot (name ++ "-" ++ other)
  finally
    discard <| simctl #["ui", id, "appearance", previous]
    pause 0.1

/-- The number a text shows ("1,000,000 sats" is 1000000). -/
def amount (f : Find) : UI (Option Nat) := do return digits (← text f)

/-! ## One journey's run of the app -/

def funding : Nat := 5000000
def payment : Nat := 1000000
def smallCoin : Nat := 3000000
def recoveryPayment : Nat := 500000
def silentPayment : Nat := 150000
/-- The builder's shortest recovery delay: one day. -/
def recoveryBlocks : Nat := 144

def randomHex (bytes : Nat) : IO String := do
  let b ← IO.getRandomBytes bytes.toUSize
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  return String.ofList (b.toList.flatMap fun x => [digit (x.toNat / 16), digit (x.toNat % 16)])

/-- One journey's run of the app: the fixture, and the clipboard control file (`WINNOW_E2E_CONTROL_FILE`). -/
structure Run where
  host : Host
  control : String

def Run.new (name : String) : IO Run := do
  let host ← Host.load
  return { host, control := s!"{host.fixture}/control-{name}-{← randomHex 4}.json" }

/-- What the app's Paste buttons read next (written atomically via rename). -/
def Run.clipboard (r : Run) (text : String) : IO Unit := do
  let tmp := r.control ++ ".tmp"
  IO.FS.writeFile tmp (Json.mkObj [("clipboard", Json.str text)]).compress
  IO.FS.rename tmp r.control

/-- The app in test mode on the fixture's node, with a fresh seed; `extra` adds or overrides env vars. -/
def Run.launch (r : Run) (run : String) (extra : List (String × String) := []) : UI Unit := do
  let base := [("WINNOW_E2E", "1"), ("WINNOW_E2E_RUN", run), ("WINNOW_E2E_RESET", "1"),
    ("WINNOW_E2E_ENTROPY", ← randomHex 16), ("WINNOW_E2E_NETWORK", "regtest"),
    ("WINNOW_E2E_PEER", s!"127.0.0.1:{r.host.p2p}"), ("WINNOW_E2E_CONTROL_FILE", r.control)]
  LeanNative.Journey.launch (base.filter (fun (k, _) => !(extra.any (·.1 == k))) ++ extra)

/-- Pastes `text` through the app's Paste button `button`. -/
def Run.paste [IntoClick α] (r : Run) (text : String) (button : α) : UI Unit := do
  r.clipboard text
  click button

/-! ## Onboarding and home -/

/-- Creates the wallet (creation opens it): the home screen with its balance. With the simulated Ledger
(`bluetooth`), onboarding ends with the Bluetooth card over the home instead, which the journey answers. -/
def createWallet (bluetooth := false) : UI Unit := do
  waitFor createWalletButton 60
  click (btn "Create new wallet")
  if bluetooth then
    waitFor bluetoothIntroCard 60
    see "Find your Ledger nearby"
  else
    waitFor receiveButton 60

def balance : UI (Option Nat) := amount balanceText

/-- The balance reaches `target` (the wallet's, or `f`'s). -/
def waitForBalance (target : Nat) (f : Find := balanceText) (within : Float := 90) : UI Unit := do
  see f is (WinnowApp.satsText target) (within := within)

def waitSynced : UI Unit := do
  see (Find.id syncSummaryText) is "Up to date" (within := 60)

/-- Back to Home: closes Send if presented and pops pushed screens until Home (`receiveButton`, and neither
Settings' `networkSyncButton` nor Sync's `syncStatus`) is active. -/
def backToWalletList : UI Unit := do
  for _ in [0:12] do
    if ← exists? closeSendButton then
      try tap closeSendButton catch _ => pure ()
      discard <| gone? closeSendButton 2
      continue
    if (← exists? receiveButton) && !(← exists? networkSyncButton) && !(← exists? syncStatus) then
      return
    if ← exists? .back then
      try tap .back catch _ => pure ()
    pause 0.2
  waitFor receiveButton 10

/-- The home's Settings button: Appearance, Network, Security, Backup. -/
def openSettings : UI Unit := do
  click (btn "Settings")
  waitFor networkSyncButton 10

/-- Settings → Security → Multisig accounts: Create, Join and the accounts. -/
def openMultisigAccounts : UI Unit := do
  openSettings
  click (btn "Multisig accounts")
  waitFor multisigBuildButton 10

/-- The home's account row: its page. -/
def openAccountRow (account : String) : UI Unit := do
  waitFor (multisigAccount account) 30
  click (Find.id (multisigAccount account))

/-! ## Receive -/

namespace Receive

/-- Opens Receive and reads the address it shows. -/
def address : UI String := do
  click (btn "Receive")
  unless ← exists? closeReceiveButton 5 do
    if ← exists? receiveButton then tap receiveButton
  waitFor receiveAddress 90
  let address ← text receiveAddress
  expect (address.startsWith "bcrt1") s!"not a regtest address: {address}"
  return address

def close : UI Unit := click (btn "Done")

end Receive

/-! ## Send -/

namespace Send

/-- The destination pasted and the amount typed, and the review opened. -/
def fill (r : Run) (destination : String) (sats : Nat) : UI Unit := do
  r.paste destination (btn "Paste")
  enter (toString sats) into (Find.id amountField)
  click (btn "Review payment")
  waitFor sendButton 30

/-- The review's destination and amount are what was entered; the fee it shows. -/
def expectReview (destination : String) (sats : Nat) : UI Nat := do
  see (Find.id reviewDestination) is destination
  see (lbl "Amount") is (WinnowApp.satsText sats)
  let fee := (← amount reviewFee).getD 0
  expect (fee > 0) "the review shows no fee"
  return fee

/-- Sends the reviewed payment; the transaction the node receives. -/
def send (h : Host) : UI String := do
  let before ← h.mempool
  click (btn "Send payment")
  h.newMempoolTransaction before 60

/-- Send, From: the account: the review names the signatures it needs; "Sign and continue" signs here and
opens the collection step. -/
def fromAccount (r : Run) (account destination : String) (sats : Nat) (needs : String) : UI Unit := do
  backToWalletList
  click (btn "Send")
  waitFor (sendFrom account) 10
  click (Find.id (sendFrom account))
  waitFor sendSourceNote 10
  fill r destination sats
  seeContains (lbl "Signatures") needs
  see (Find.id sendButton) is "Sign and continue"
  click (btn "Sign and continue")
  waitUntil 90 "the collection step did not open" do
    return (← exists? multisigSignatureCount) || (← exists? (.nav "Collect signatures"))
  scrolled multisigSignatureCount

/-- A rate as the app shows it ("0.1 sat/vB", "1,000 sat/vB"), in thousandths of sat/vB. -/
def rateMilli (shown : String) : Option Nat :=
  let n := ((shown.splitOn " sat/vB").head!).replace "," ""
  match n.splitOn "." with
  | [w] => w.toNat?.map (· * 1000)
  | [w, f] => do
    let w ← w.toNat?
    let f ← (String.ofList ((f ++ "000").toList.take 3)).toNat?
    pure (w * 1000 + f)
  | _ => none

/-- Thousandths of sat/vB as a rate to type: `50` is "0.05". -/
def rateText (milli : Nat) : String :=
  let frac := milli % 1000
  if frac == 0 then toString (milli / 1000) else
  let three := (toString (1000 + frac)).toList.drop 1
  s!"{milli / 1000}.{String.ofList (three.reverse.dropWhile (· == '0')).reverse}"

/-- The form's folded Fee: its priority, the resolved rate, the Network floor and the override. -/
def openFee : UI Unit := do
  unless ← exists? feeOverrideField do
    click (Find.id sendFeeDisclosure)
  waitFor feeOverrideField 10

/-- The Fee's Network floor, once the peers have reported one (their BIP133 feefilter), in thousandths of sat/vB. -/
def floorMilli : UI Nat := do
  openFee
  scrolled feeFloorText
  let found ← IO.mkRef 0
  waitUntil 60 "the peers reported no relay floor" do
    found.set ((rateMilli (← text feeFloorText)).getD 0)
    return (← found.get) > 0
  found.get

/-- The Fee's override typed; the rate the form resolves it to, once it has. -/
def override (rate : String) : UI String := do
  openFee
  enter rate into "Override (sat/vB, optional)"
  let resolved ← IO.mkRef ""
  waitUntil 30 s!"the override {rate} resolved to no rate" do
    resolved.set (← text resolvedRateText)
    return (← resolved.get).endsWith " sat/vB"
  resolved.get

end Send

/-! ## A fee bump -/

namespace Bump

/-- Bump fee on the payment screen, once the wallet offers it for this payment. -/
def start : UI Unit := do
  waitUntil 30 "the payment screen offers no Bump fee" do scrollTo bumpFeeButton
  click (btn "Bump fee")
  waitUntil 30 "the sheet shows no current rate" do return (← text bumpCurrentRate) != "—"

/-- A higher rate typed and reviewed: the replacement's fee. -/
def review (rate : String) : UI Nat := do
  enter rate into "Higher rate (sat/vB)"
  click (btn "Review replacement")
  waitFor bumpReplacementFee 30
  let some fee ← amount bumpReplacementFee | failure "the review shows no replacement fee"
  return fee

/-- Signs and broadcasts the replacement; the transaction the node receives. -/
def replace (h : Host) : UI String := do
  see (Find.id bumpSignButton) is "Sign & replace"
  let before ← h.mempool
  click (btn "Sign & replace")
  let replacement ← h.newMempoolTransaction before 60
  waitFor (btn "Done") 30
  return replacement

end Bump

/-! ## The collection step -/

namespace Collect

/-- The count `target` shows (`1 of 2`) reaches `expected`. -/
def countIs (target : String) (expected : String) (within : Float := 60) : UI Unit := do
  see (lbl target) is expected (within := within)

/-- The PSBT the step shows, a BIP174 v0 one. -/
def psbt : UI String := do
  scrolled multisigPSBTText
  let p ← text multisigPSBTText
  expect (p.startsWith "cHNidP8BA" && !p.startsWith "cHNidP8BAg") s!"not a BIP174 v0 PSBT: {p.take 40}"
  return p

/-- A co-signer's signed copy added. -/
def add (r : Run) (signed : String) : UI Unit := do
  r.paste signed (btn "Paste from clipboard")
  click (btn "Combine")

/-- The phone finalizes and broadcasts; the transaction the node receives. -/
def broadcast (h : Host) : UI String := do
  let before ← h.mempool
  click (btn "Finalize and broadcast")
  see "Waiting for confirmation" (within := 30)
  h.newMempoolTransaction before 30

end Collect

/-! ## The account builder and the account page -/

namespace Builder

def start : UI Unit := do
  click (btn "Create an account")
  waitFor multisigBuildNameField 20

def name (n : String) : UI Unit := do enter n into "Name"

/-- Another Winnow's key, pasted into the member picker. -/
def addPastedMember (r : Run) (keyExpression : String) : UI Unit := do
  r.clipboard keyExpression
  click (btn "Add a member")
  click (btn "Paste keys from the clipboard")
  seeNo (Find.id signerPickerPasteButton) (within := 10)

/-- Recovery after a delay, turned on; the delay the builder proposes. -/
def turnOnRecovery : UI String := do
  turnOn "Recovery after a delay"
  see "Any 1 of the 3 members" (within := 10)
  scrolled multisigBuildRecoveryDaysStepper
  text (.text "^After about \\d+ days \\(")

private def delayText : UI String := text (.text "^After about \\d+ days \\(") 5

/-- The recovery delay brought down to `days` via the stepper's hold-to-repeat. -/
def setRecoveryDays (days : Nat) : UI Unit := do
  let dec : Find := decrement multisigBuildRecoveryDaysStepper
  for _ in [0:5] do
    let now := (digits ((← delayText).splitOn " days").head!).getD 0
    if now ≤ days then break
    let remaining := now - days
    if remaining ≤ 4 then tap dec (times := remaining) else press dec (Float.ofNat (min 16 (max 4 (remaining / 10 + 2))))
  see s!"After about {days} days ({days * 144} blocks)"

/-- Creates the account; its descriptor. -/
def create : UI String := do
  click (btn "Create account")
  waitFor multisigBuildCreated 30
  see "Account created"
  scrolled multisigCreatedDescriptor
  let descriptor ← text multisigCreatedDescriptor
  expect (descriptor.startsWith "tr(") s!"not a descriptor: {descriptor}"
  return descriptor

def openAccount : UI Unit := click (btn "Open the account")

end Builder

namespace Account

def receiveAddress : UI String := do
  waitFor multisigReceiveAddress 20
  text multisigReceiveAddress

end Account

/-! ## Signers and the Ledger -/

namespace Ledger

/-- Onboarding's Bluetooth card answered Continue, then the nearby Ledger card answered Not now. -/
def notNow : UI Unit := do
  click (btn "Continue")
  waitFor ledgerNearbyCard 30
  see "nearby."
  click (btn "Not now")
  seeNo (Find.id ledgerNearbyCard) (within := 10)
  waitFor receiveButton 10

/-- Settings → Security → Hardware wallets and keys → Pair a Ledger, named `name`. -/
def pair (name : String) : UI Unit := do
  openSettings
  click (btn "Hardware wallets and keys")
  click (btn "Pair a Ledger")
  enter name into "Name"
  click (btn "Pair")
  waitFor (btn name) 60
  see name

/-- The Ledger derives the address the page shows; what it said. -/
def verifyAddress : UI String := do
  click (btn "Verify on Ledger")
  waitFor ledgerVerifyResult 60
  text ledgerVerifyResult

end Ledger

/-! ## Person cards, Saved recipients, Profiles, and stand-in iCloud -/

/-- Types a person's name on Receive and produces their address and reusable card. -/
def makeCardFor (name : String) : UI Unit := do
  enter name into "Their name"
  unless ← exists? personCardText 1 do
    let button ← state makePersonCardButton
    if button.present && button.enabled then
      try click (Find.id makePersonCardButton) catch _ => pure ()
  waitFor personCardText 30

/-- Whether a backup in the stand-in iCloud was saved after `marker` was written. -/
def savedSince (cloud marker : System.FilePath) : IO Bool := do
  let since := (← marker.metadata).modified
  for entry in ← cloud.readDir do
    if entry.fileName.endsWith ".backup" && decide ((← entry.path.metadata).modified > since) then return true
  return false

namespace People

/-- Adds a saved recipient from a person card JSON. -/
def addFromCard (r : Run) (cardText : String) (name : Option String := none) : UI Unit := do
  unless ← exists? addPersonToolbarButton do
    click (btn "Saved recipients")
    waitFor addPersonToolbarButton 10
  click (btn "Add")
  waitFor personPasteButton 10
  r.paste cardText (btn "Paste from clipboard")
  if let some n := name then
    enter n into "Name"
  waitUntil 20 "the card did not read as fresh addresses" do
    if !(← exists? personPayToCaption) then
      discard <| scrollTo personPayToCaption
    if ← exists? personPayToCaption then
      return (← text personPayToCaption 1) == "Fresh address each payment"
    return false
  see "Fresh address each payment" (within := 5)
  isEnabled (btn "Save") (within := 10)
  click (btn "Save")
  seeNo (Find.id personSaveButton) (within := 20)
  waitFor addPersonToolbarButton 20

end People

namespace Profiles

/-- Opens the Home's Profiles sheet by tapping the open profile's name. -/
def openSheet : UI Unit := do
  waitFor walletNameButton 10
  click (Find.id walletNameButton)
  waitFor renameWalletButton 10

/-- Renames the open profile (from Settings or the Profiles sheet). -/
def rename (newName : String) : UI Unit := do
  click (btn "Rename this profile")
  waitFor renameWalletField 10
  enter newName into (Find.id renameWalletField)
  if ← exists? saveWalletNameButton 1 then
    let button ← state saveWalletNameButton
    if button.present && button.enabled then
      try click (btn "Save") catch _ => pure ()
  seeNo (Find.id renameWalletField) (within := 20)

end Profiles

end WinnowJourneys
