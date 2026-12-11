import LeanNative.Journey
import LeanNative.Journey.English
import WinnowApp.Ids
import WinnowApp.Format
import Journeys.Host

/-! # The journeys' app side: English steps, the launch, and the screens as a person uses them

Each journey is written in `LeanNative.Journey.English` (`journey "Title" "Story" (slug := "...") where`)
using structured English steps, visible-English actions (`click`, `enter ... into`, `choose ... from`,
`turnOn`/`turnOff`, `see`, `see ... is`, `seeNo`, `isEnabled`, `isDisabled`), and visual QA checkpoints
(`checkpoint`, `themedCheckpoint`). Screen helpers keep driver mechanics (stepper repeats, scrolling, clipboard
fixture) out of the stories, using visible English labels for unique controls and `WinnowApp.Ids` where rows
are dynamic, repeated, or unlabeled. -/

namespace WinnowJourneys
open Lean LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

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
than changing another simulator's appearance. `device.json` is supplied by LeanNative's existing runner. -/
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

/-- Cached UDID of the booted capture simulator for this shard run. -/
private initialize captureSimUDID : IO.Ref (Option String) ← IO.mkRef none

/-- Records an English visual QA `checkpoint` (`<name>`), plus real light/dark simulator variants for the
homepage gallery. The fresh test wallet uses System appearance. Changes only the test simulator, without
navigating away from a sheet or losing its state, and restores its appearance even when a screenshot fails.
Optional framing uses the existing scroll helper after the primary checkpoint shot. Headless records the
checkpoint snapshot only. -/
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
      let some config ← IO.getEnv "WINNOW_UI_CONFIG" | failure "no UI fixture for themed capture"
      let device ← field (← readJson config) "device"
      let listed ← simctl #["list", "devices", "booted", "--json"]
      let requested := (← IO.getEnv "LEANNATIVE_SIMULATOR_UDID") <|> (← IO.getEnv "UI_SIMULATOR")
      match Json.parse listed >>= (fun devices => captureSimulator device devices requested) with
      | .ok id =>
        captureSimUDID.set (some id)
        pure id
      | .error e => failure e
  let previous ← simctl #["ui", id, "appearance"]
  unless previous == "light" || previous == "dark" do failure s!"unknown appearance: {previous}"
  let other := if previous == "light" then "dark" else "light"
  shot (name ++ "-" ++ previous)
  try
    discard <| simctl #["ui", id, "appearance", other]
    pause 0.35
    shot (name ++ "-" ++ other)
  finally
    discard <| simctl #["ui", id, "appearance", previous]
    pause 0.25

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

/-- One journey's run of the app: the fixture, and the file test mode's Paste buttons read
(`WINNOW_E2E_CONTROL_FILE`). -/
structure Run where
  host : Host
  control : String

def Run.new (name : String) : IO Run := do
  let host ← Host.load
  return { host, control := s!"{host.fixture}/control-{name}-{← randomHex 4}.json" }

/-- The control file with `key` set to `value`, the rest kept (the clipboard and the faults side by side):
written beside it, then renamed over it, so the app never reads half a file. -/
def Run.setControl (r : Run) (key : String) (value : Json) : IO Unit := do
  let current ← try pure ((Json.parse (← IO.FS.readFile r.control)).toOption.getD (Json.mkObj []))
    catch _ => pure (Json.mkObj [])
  let tmp := r.control ++ ".tmp"
  IO.FS.writeFile tmp (current.setObjVal! key value).compress
  IO.FS.rename tmp r.control

/-- What the app's Paste buttons read next. -/
def Run.clipboard (r : Run) (text : String) : IO Unit := r.setControl "clipboard" (Json.str text)

/-- The next `times` of Winnow's own operations at `point` fail (test mode's `WinnowApp.Faults`: `store.write.<file>`,
`broadcast`, `feeRate`, `receive.fresh`, `export`, `peers.reset`, `payment.details`), saying
"A failure the journey asked for (<point>)." The shell's capabilities fail by `failNext` instead. -/
def Run.fail (r : Run) (point : String) (times : Nat := 1) : IO Unit := do
  let current ← try pure ((Json.parse (← IO.FS.readFile r.control)).toOption.getD (Json.mkObj []))
    catch _ => pure (Json.mkObj [])
  let faults := (current.getObjValAs? (Array Json) "faults").toOption.getD #[]
  let fault := Json.mkObj [("id", Json.str (← randomHex 6)), ("point", Json.str point), ("times", toJson times)]
  r.setControl "faults" (toJson (faults.push fault))

/-- The text of a failure a journey asked for (`Run.fail`), wherever the app shows it. -/
def journeyFaultText : String := "A failure the journey asked for"

/-- The message of a failure a journey asked for (`Run.fail`), wherever the app shows it. -/
def journeyFault : Find := .text journeyFaultText

/-- The app in test mode on the fixture's node, as its only peer, with a fresh seed; `extra` adds to the
environment or replaces in it. -/
def Run.launch (r : Run) (run : String) (extra : List (String × String) := []) : UI Unit := do
  let base := [("WINNOW_E2E", "1"), ("WINNOW_E2E_RUN", run), ("WINNOW_E2E_RESET", "1"),
    ("WINNOW_E2E_ENTROPY", ← randomHex 16), ("WINNOW_E2E_NETWORK", "regtest"),
    ("WINNOW_E2E_PEER", s!"127.0.0.1:{r.host.p2p}"), ("WINNOW_E2E_PEER_COUNT", "1"),
    ("WINNOW_E2E_SYNC_INTERVAL", "3"), ("WINNOW_E2E_CONTROL_FILE", r.control)]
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
  shot "01-onboarding"
  click "Create new wallet"
  if bluetooth then
    waitFor bluetoothIntroCard 60
    see "Find your Ledger nearby"
  else
    waitFor receiveButton 60
    waitFor balanceText 30

def balance : UI (Option Nat) := amount balanceText

/-- The balance reaches `target` (the wallet's, or `f`'s). -/
def waitForBalance (target : Nat) (f : Find := balanceText) (within : Float := 90) : UI Unit := do
  see f is (WinnowApp.satsText target) (within := within)

def waitSynced : UI Unit := do
  see (Find.id syncSummaryText) is "Up to date" (within := 60)

/-- Back to the home: the Send sheet closed, and whatever is pushed (Settings, the builder and the account it
opened) popped. -/
def backToWalletList : UI Unit := do
  for _ in [0:12] do
    if ← exists? closeSendButton then
      try tap closeSendButton catch _ => pure ()
      discard <| gone? closeSendButton 2
      continue
    if ← exists? receiveButton then break
    if ← exists? .back then
      try tap .back catch _ => pure ()
    pause 0.5
  waitFor receiveButton 10
  waitFor balanceText 10

/-- The home's Settings button: Appearance, Network, Security, Backup. -/
def openSettings : UI Unit := do
  waitFor settingsButton 10
  click "Settings"
  waitFor networkSyncButton 10

/-- Settings → Security → Multisig accounts: Create, Join and the accounts. -/
def openMultisigAccounts : UI Unit := do
  openSettings
  scrolled multisigAccountsButton
  click "Multisig accounts"
  waitFor multisigBuildButton 10

/-- The home's account row: its page. -/
def openAccountRow (account : String) : UI Unit := do
  waitFor (multisigAccount account) 30
  scrolled (multisigAccount account)
  click (Find.id (multisigAccount account))

/-! ## Receive -/

namespace Receive

/-- Opens Receive and reads the address it shows. The first address of a run on a simulator just booted can take
longer than 30 s (the first journey of a CI shard timed out at 30 twice: #133, #134). -/
def address : UI String := do
  click "Receive"
  -- If Home was still settling when tapped and the Receive sheet did not open, tap once more rather than
  -- waiting 90 s on Home.
  unless ← exists? closeReceiveButton 5 do
    if ← exists? receiveButton then tap receiveButton
  waitFor receiveAddress 90
  let address ← text receiveAddress
  expect (address.startsWith "bcrt1") s!"not a regtest address: {address}"
  return address

def close : UI Unit := click "Done"

end Receive

/-! ## Send -/

namespace Send

/-- The destination pasted and the amount typed, and the review opened. -/
def fill (r : Run) (destination : String) (sats : Nat) : UI Unit := do
  r.paste destination "Paste"
  enter (toString sats) into (Find.id amountField)
  click "Review payment"
  waitFor sendButton 30

/-- The review's destination and amount are what was entered; the fee it shows. -/
def expectReview (destination : String) (sats : Nat) : UI Nat := do
  see (Find.id reviewDestination) is destination
  see "Amount" is (WinnowApp.satsText sats)
  let fee := (← amount reviewFee).getD 0
  expect (fee > 0) "the review shows no fee"
  return fee

/-- Sends the reviewed payment; the transaction the node receives. -/
def send (h : Host) : UI String := do
  let before ← h.mempool
  click "Send payment"
  h.newMempoolTransaction before 60

/-- Send, From: the account: the review names the signatures it needs; "Sign and continue" signs here and
opens the collection step. -/
def fromAccount (r : Run) (account destination : String) (sats : Nat) (needs : String) : UI Unit := do
  backToWalletList
  click "Send"
  waitFor (sendFrom account) 10
  click (Find.id (sendFrom account))
  waitFor sendSourceNote 10
  fill r destination sats
  seeContains "Signatures" needs
  scrolled sendButton
  see (Find.id sendButton) is "Sign and continue"
  click "Sign and continue"
  -- the collection step replaces the review once this phone's signature is filed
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
    scrolled sendFeeDisclosure
    click (Find.id sendFeeDisclosure)
  waitFor feeOverrideField 10

/-- The Fee's Network floor, once the peers have reported one (their BIP133 feefilter), in thousandths of
sat/vB. -/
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
  scrolled feeOverrideField
  enter rate into "Override (sat/vB, optional)"
  let resolved ← IO.mkRef ""
  waitUntil 30 s!"the override {rate} resolved to no rate" do
    resolved.set (← text resolvedRateText)
    return (← resolved.get).endsWith " sat/vB"
  resolved.get

/-- On the review: the wallet's balance reaches `target` (the review's folded Transaction details show what it
holds now), the review left open. -/
def waitForReviewBalance (target : Nat) : UI Unit := do
  unless ← exists? reviewBalance do
    scrolled reviewDetailsDisclosure
    click (Find.id reviewDetailsDisclosure)
  see "Balance now" is (WinnowApp.satsText target) (within := 90)

/-- With the sent payment's details open: waits for the node to request the payment, and reads its txid. A list
holds only the rows on screen, so both are scrolled to. -/
def relayedTxid : UI String := do
  waitUntil 30 "the node did not request the payment" do scrollTo (.text "^Relayed to 1 peer")
  see "Relayed to 1 peer" (within := 10)
  scrolled (.text "^[0-9a-f]{64}$")
  text (.text "^[0-9a-f]{64}$")

end Send

/-! ## A fee bump -/

namespace Bump

/-- Bump fee on the payment screen, once the wallet offers it for this payment (a payment of its own still
awaiting confirmation): the sheet with the payment's current rate. -/
def start : UI Unit := do
  waitUntil 30 "the payment screen offers no Bump fee" do scrollTo bumpFeeButton
  click "Bump fee"
  waitUntil 30 "the sheet shows no current rate" do return (← text bumpCurrentRate) != "—"

/-- A higher rate typed (over the suggestion the sheet filled in) and reviewed: the replacement's fee. -/
def review (rate : String) : UI Nat := do
  enter rate into "Higher rate (sat/vB)"
  click "Review replacement"
  waitFor bumpReplacementFee 30
  let some fee ← amount bumpReplacementFee | failure "the review shows no replacement fee"
  return fee

/-- Signs and broadcasts the replacement; the transaction the node receives. -/
def replace (h : Host) : UI String := do
  scrolled bumpSignButton
  see (Find.id bumpSignButton) is "Sign & replace"
  let before ← h.mempool
  click "Sign & replace"
  let replacement ← h.newMempoolTransaction before 60
  waitFor (.button "Done") 30
  return replacement

end Bump

/-! ## The collection step -/

namespace Collect

/-- The count `target` shows (`1 of 2`) reaches `expected`. -/
def countIs [SeeTarget α] (target : α) (expected : String) (within : Float := 60) : UI Unit := do
  see target is expected (within := within)

/-- The PSBT the step shows, a BIP174 v0 one. -/
def psbt : UI String := do
  scrolled multisigPSBTText
  let p ← text multisigPSBTText
  -- v0 opens with the unsigned transaction (global key 0x00), v2 with its version (0x02: "cHNidP8BAg")
  expect (p.startsWith "cHNidP8BA" && !p.startsWith "cHNidP8BAg") s!"not a BIP174 v0 PSBT: {p.take 40}"
  return p

/-- A co-signer's signed copy added. -/
def add (r : Run) (signed : String) : UI Unit := do
  r.paste signed "Paste from clipboard"
  click "Combine"

/-- The phone finalizes and broadcasts; the transaction the node receives. -/
def broadcast (h : Host) : UI String := do
  scrolled multisigBroadcastButton
  let before ← h.mempool
  click "Finalize and broadcast"
  see "Waiting for confirmation" (within := 30)
  h.newMempoolTransaction before 30

end Collect

/-! ## The account builder and the account page -/

namespace Builder

def start : UI Unit := do
  click "Create an account"
  waitFor multisigBuildNameField 20

def name (n : String) : UI Unit := do enter n into "Name"

/-- Another Winnow's key, pasted into the member picker. -/
def addPastedMember (r : Run) (keyExpression : String) : UI Unit := do
  r.clipboard keyExpression
  click "Add a member"
  click "Paste keys from the clipboard"
  -- the app reads the clipboard on a task of its own, and the sheet closes when it has: the next member's key
  -- must not reach the clipboard before then, or this paste reads it and the next one adds nothing
  seeNo (Find.id signerPickerPasteButton) (within := 10)

/-- A paired Ledger, chosen in the member picker. -/
def addLedgerMember (ledgerName : String) : UI Unit := do
  click "Add a member"
  waitFor (.button ledgerName) 10
  click ledgerName

/-- Recovery after a delay, turned on; the delay the builder proposes. -/
def turnOnRecovery : UI String := do
  turnOn "Recovery after a delay"
  see "Any 1 of the 3 members" (within := 10)
  scrolled multisigBuildRecoveryDaysStepper
  text (.text "^After about \\d+ days \\(")

/-- The delay stepper's text, now. -/
private def delayText : UI String := text (.text "^After about \\d+ days \\(") 5

/-- The recovery delay brought down to `days`. The stepper's step is a day, and held down it repeats faster
and faster: held 10 s it goes from 181 to 74 days, 14 s to one day; 16 s leaves a margin. The last few days
are single taps. -/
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
  click "Create account"
  waitFor multisigBuildCreated 30
  see "Account created"
  scrolled multisigCreatedDescriptor
  let descriptor ← text multisigCreatedDescriptor
  expect (descriptor.startsWith "tr(") s!"not a descriptor: {descriptor}"
  return descriptor

def openAccount : UI Unit := click "Open the account"

end Builder

namespace Account

/-- The account page's receive address. -/
def receiveAddress : UI String := do
  waitFor multisigReceiveAddress 20
  text multisigReceiveAddress

end Account

/-! ## Signers and the Ledger -/

namespace Ledger

/-- Onboarding's Bluetooth card answered Continue, then the card the scan brings for the simulated Ledger
answered Not now: the home, with no card left to come. -/
def notNow : UI Unit := do
  click "Continue"
  waitFor ledgerNearbyCard 30
  see "nearby."
  click "Not now"
  seeNo (Find.id ledgerNearbyCard) (within := 10)
  waitFor receiveButton 10

/-- Settings → Security → Hardware wallets and keys → Pair a Ledger, named `name`. -/
def pair (name : String) : UI Unit := do
  openSettings
  scrolled signersButton
  click "Hardware wallets and keys"
  click "Pair a Ledger"
  enter name into "Name"
  click "Pair"
  waitFor (.button name) 60
  see name

/-- The Ledger derives the address the page shows; what it said. -/
def verifyAddress : UI String := do
  click "Verify on Ledger"
  waitFor ledgerVerifyResult 60
  text ledgerVerifyResult

end Ledger

/-! ## Person cards, Saved recipients, Profiles, and stand-in iCloud -/

/-- A person's name typed on Receive, and their address and card made. On a phone closing the keyboard already
makes them (the name's return does what the button does; seen on CI's simulator, 2026-11-15), and the button
is then gone; the headless driver only sets the text, and the button is what makes them. -/
def makeCardFor (name : String) : UI Unit := do
  enter name into "Their name"
  unless ← exists? personCardText 2 do
    let button ← state makePersonCardButton
    if button.present && button.enabled then
      -- gone between the look and the tap, the card is there: the wait below says
      try click (Find.id makePersonCardButton) catch _ => pure ()
  waitFor personCardText 30

/-- Whether a backup in the stand-in iCloud was saved after `marker` was written. -/
def savedSince (cloud marker : System.FilePath) : IO Bool := do
  let since := (← marker.metadata).modified
  for entry in ← cloud.readDir do
    if entry.fileName.endsWith ".backup" && decide ((← entry.path.metadata).modified > since) then return true
  return false

namespace People

/-- Adds a saved recipient from a person card or `winnowcard1p…` code. Starts on either the Send sheet or
Saved recipients: opens Saved recipients if needed, taps Add, pastes `cardText`, optionally types `name`,
waits for `"Fresh address each payment"`, and saves (returning to Saved recipients). -/
def addFromCard (r : Run) (cardText : String) (name : Option String := none) : UI Unit := do
  unless ← exists? addPersonToolbarButton do
    scrolled savedRecipientsButton
    click "Saved recipients"
    waitFor addPersonToolbarButton 10
  click "Add"
  waitFor personPasteButton 10
  r.paste cardText "Paste from clipboard"
  if let some n := name then
    scrolled personNameField
    enter n into "Name"
  waitUntil 20 "the card did not read as fresh addresses" do
    if !(← exists? personPayToCaption) then
      discard <| scrollTo personPayToCaption
    if ← exists? personPayToCaption then
      return (← text personPayToCaption 1) == "Fresh address each payment"
    return false
  see "Fresh address each payment" (within := 5)
  scrolled personSaveButton
  isEnabled "Save" (within := 10)
  click "Save"
  seeNo (Find.id personSaveButton) (within := 20)
  waitFor addPersonToolbarButton 20

end People

namespace Profiles

/-- Opens the Home's Profiles sheet by tapping the open profile's name. -/
def openSheet : UI Unit := do
  waitFor walletNameButton 10
  scrolled walletNameButton
  click (Find.id walletNameButton)
  waitFor renameWalletButton 10

/-- Renames the open profile (from Settings or the Profiles sheet). On a simulator, typing into
`renameWalletField` submits on return and closes the sheet; headless, `saveWalletNameButton` saves it. -/
def rename (newName : String) : UI Unit := do
  scrolled renameWalletButton
  click "Rename this profile"
  waitFor renameWalletField 10
  enter newName into (Find.id renameWalletField)
  if ← exists? saveWalletNameButton 1 then
    let button ← state saveWalletNameButton
    if button.present && button.enabled then
      try click "Save" catch _ => pure ()
  seeNo (Find.id renameWalletField) (within := 20)

end Profiles

end WinnowJourneys
