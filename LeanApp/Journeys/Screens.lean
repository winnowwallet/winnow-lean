import LeanNative.Journey
import WinnowApp.Ids
import Journeys.Host

/-! # The journeys' app side: steps, the launch, and the screens as a person uses them

A journey is a list of named steps. Each step is a few of these helpers, named for what a person does on a
screen (`createWallet`, `Send.fill`, `Builder.setRecoveryDays`), with the driver mechanics (which control, how
long to hold a stepper, when to scroll) kept here. The controls are named by `WinnowApp.Ids`, the same
definitions the views use, so a control a journey names but no view gives does not compile.

A step that cannot be done fails with the step's name, the driver's reason and what was on screen, so the
journeys themselves carry no messages or timeouts beyond the few waits that are longer than the driver's. -/

namespace WinnowJourneys
open Lean LeanNative.Journey WinnowApp.Ids

/-- A named phase of a journey, logged with its time; a failure inside says which step it was in. -/
def step (name : String) (body : UI α) : UI α := do
  let start ← IO.monoMsNow
  try
    let a ← body
    let ms := (← IO.monoMsNow) - start
    say s!"  ✓ {name} ({ms / 1000}.{ms % 1000 / 100} s)"
    pure a
  catch e => failure s!"{name}: {e}"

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

/-- Keep the gallery's original screenshot, plus real light/dark variants for the homepage. The fresh
test wallet uses System appearance. Change only the test simulator, without navigating away from a
sheet or losing its state, and restore its appearance even when a screenshot fails. Optional framing
uses the existing scroll helper after the original shot. Headless stays as-is. -/
def themedShot (name : String) (prepare : UI Unit := pure ()) : UI Unit := do
  shot name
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
      let requested ← IO.getEnv "UI_SIMULATOR"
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

/-- The message of a failure a journey asked for (`Run.fail`), wherever the app shows it. -/
def journeyFault : Find := .text "A failure the journey asked for"

/-- The app in test mode on the fixture's node, as its only peer, with a fresh seed; `extra` adds to the
environment or replaces in it. -/
def Run.launch (r : Run) (run : String) (extra : List (String × String) := []) : UI Unit := do
  let base := [("WINNOW_E2E", "1"), ("WINNOW_E2E_RUN", run), ("WINNOW_E2E_RESET", "1"),
    ("WINNOW_E2E_ENTROPY", ← randomHex 16), ("WINNOW_E2E_NETWORK", "regtest"),
    ("WINNOW_E2E_PEER", s!"127.0.0.1:{r.host.p2p}"), ("WINNOW_E2E_PEER_COUNT", "1"),
    ("WINNOW_E2E_SYNC_INTERVAL", "3"), ("WINNOW_E2E_CONTROL_FILE", r.control)]
  LeanNative.Journey.launch (base.filter (fun (k, _) => !(extra.any (·.1 == k))) ++ extra)

/-- Pastes `text` through the app's Paste button `button`. -/
def Run.paste (r : Run) (text : String) (button : Find) : UI Unit := do
  r.clipboard text
  tap button

/-! ## Onboarding and home -/

/-- Taps `button` and waits up to `within` seconds for `arrived` to hold, retrying the tap every
`retryEvery` seconds while `button` stays present, enabled, and hittable (hosted simulators occasionally
drop a single tap while SwiftUI views or sheets settle). -/
def tapToAdvance (button : Find) (what : String) (arrived : UI Bool)
    (retryEvery : Float := 5) (within : Float := 30) : UI Unit := do
  let deadline := (← IO.monoMsNow) + (within * 1000).toUInt64.toNat
  tap button
  if ← arrived then return
  let mut nextRetry := (← IO.monoMsNow) + (retryEvery * 1000).toUInt64.toNat
  repeat
    if ← arrived then return
    let now ← IO.monoMsNow
    if now ≥ deadline then break
    if now ≥ nextRetry then
      let st ← state button
      if !(← arrived) && st.present && st.enabled && st.hittable then
        try tap button catch _ => pure ()
        if ← arrived then return
      nextRetry := (← IO.monoMsNow) + (retryEvery * 1000).toUInt64.toNat
    pause 0.25
  unless ← arrived do failure what

/-- Creates the wallet (creation opens it): the home screen with its balance. With the simulated Ledger
(`bluetooth`), onboarding ends with the Bluetooth card over the home instead, which the journey answers. -/
def createWallet (bluetooth := false) : UI Unit := do
  waitFor createWalletButton 90
  shot "01-onboarding"
  let target := if bluetooth then bluetoothIntroCard else receiveButton
  tapToAdvance createWalletButton s!"{target} does not appear within 60 s" (exists? target)
    (retryEvery := 10) (within := 60)
  unless bluetooth do waitFor balanceText 30

def balance : UI (Option Nat) := amount balanceText

/-- The balance reaches `target` (the wallet's, or `f`'s). -/
def waitForBalance (target : Nat) (f : Find := balanceText) : UI Unit :=
  waitUntil 90 s!"the balance did not reach {target}" (every := 0.25) do return (← amount f) == some target

def waitSynced : UI Unit :=
  waitUntil 60 "sync is not Up to date" do return (← text syncSummaryText) == "Up to date"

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
  waitFor receiveButton 30
  waitFor balanceText 30

/-- The home's Settings button: Appearance, Network, Security, Backup. -/
def openSettings : UI Unit := do
  waitFor settingsButton 20
  tapToAdvance settingsButton "networkSyncButton does not appear within 30 s" (exists? networkSyncButton)
    (retryEvery := 5) (within := 30)

/-- Settings → Security → Multisig accounts: Create, Join and the accounts. -/
def openMultisigAccounts : UI Unit := do
  openSettings
  scrolled multisigAccountsButton
  tap multisigAccountsButton
  waitFor multisigBuildButton 10

/-- The home's account row: its page. -/
def openAccountRow (account : String) : UI Unit := do
  waitFor (multisigAccount account) 30
  scrolled (multisigAccount account)
  tap (multisigAccount account)

/-! ## Receive -/

namespace Receive

/-- Opens Receive and reads the address it shows. The first address of a run on a simulator just booted can take
longer than 30 s (the first journey of a CI shard timed out at 30 twice: #133, #134), and tapping Receive while
Home settles can drop, so the sheet opening itself is retried before waiting on the address. -/
def address : UI String := do
  tapToAdvance receiveButton "closeReceiveButton does not appear within 30 s" (exists? closeReceiveButton)
    (retryEvery := 5) (within := 30)
  waitFor receiveAddress 90
  let address ← text receiveAddress
  expect (address.startsWith "bcrt1") s!"not a regtest address: {address}"
  return address

def close : UI Unit := tap closeReceiveButton

end Receive

/-! ## Send -/

namespace Send

/-- The destination pasted and the amount typed, and the review opened. -/
def fill (r : Run) (destination : String) (sats : Nat) : UI Unit := do
  r.paste destination pasteDestinationButton
  type amountField (toString sats)
  tap reviewButton
  waitFor sendButton 30

/-- The review's destination and amount are what was entered; the fee it shows. -/
def expectReview (destination : String) (sats : Nat) : UI Nat := do
  expectEq "the reviewed destination" (← text reviewDestination) destination
  expectEq "the reviewed amount" (← amount reviewAmount) (some sats)
  let fee := (← amount reviewFee).getD 0
  expect (fee > 0) "the review shows no fee"
  return fee

/-- Sends the reviewed payment; the transaction the node receives. -/
def send (h : Host) : UI String := do
  let before ← h.mempool
  tap sendButton
  h.newMempoolTransaction before 60

/-- Send, From: the account: the review names the signatures it needs; "Sign and continue" signs here and
opens the collection step. -/
def fromAccount (r : Run) (account destination : String) (sats : Nat) (needs : String) : UI Unit := do
  backToWalletList
  tap openSendButton
  waitFor (sendFrom account) 10
  tap (sendFrom account)
  waitFor sendSourceNote 10
  fill r destination sats
  let signatures ← text reviewSignatures
  expect ((signatures.splitOn needs).length > 1) s!"review: {signatures}"
  scrolled sendButton
  expectEq "the review's button" (← text sendButton) "Sign and continue"
  tap sendButton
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
    tap sendFeeDisclosure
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
  type feeOverrideField rate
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
    tap reviewDetailsDisclosure
  waitUntil 90 s!"the review's balance did not reach {target}" (every := 0.25) do
    return (← amount reviewBalance) == some target

/-- With the sent payment's details open: waits for the node to request the payment, and reads its txid. A list
holds only the rows on screen, so both are scrolled to. -/
def relayedTxid : UI String := do
  waitUntil 30 "the node did not request the payment" do scrollTo (.text "^Relayed to 1 peer")
  scrolled (.text "^[0-9a-f]{64}$")
  text (.text "^[0-9a-f]{64}$")

end Send

/-! ## A fee bump -/

namespace Bump

/-- Bump fee on the payment screen, once the wallet offers it for this payment (a payment of its own still
awaiting confirmation): the sheet with the payment's current rate. -/
def start : UI Unit := do
  waitUntil 30 "the payment screen offers no Bump fee" do scrollTo bumpFeeButton
  tap bumpFeeButton
  waitUntil 30 "the sheet shows no current rate" do return (← text bumpCurrentRate) != "—"

/-- A higher rate typed (over the suggestion the sheet filled in) and reviewed: the replacement's fee. -/
def review (rate : String) : UI Nat := do
  type bumpRateField rate
  tap bumpReviewButton
  waitFor bumpReplacementFee 30
  let some fee ← amount bumpReplacementFee | failure "the review shows no replacement fee"
  return fee

/-- Signs and broadcasts the replacement; the transaction the node receives. -/
def replace (h : Host) : UI String := do
  scrolled bumpSignButton
  expectEq "the sheet's button" (← text bumpSignButton) "Sign & replace"
  let before ← h.mempool
  tap bumpSignButton
  let replacement ← h.newMempoolTransaction before 60
  waitFor (.button "Done") 30
  return replacement

end Bump

/-! ## The collection step -/

namespace Collect

/-- The count `f` shows (`1 of 2`) reaches `expected`. -/
def countIs (f : Find) (expected : String) (within : Float := 60) : UI Unit :=
  waitUntil within s!"{f.describe} is not {expected}" (every := 0.3) do return (← text f 1) == expected

/-- The PSBT the step shows, a BIP174 v0 one. -/
def psbt : UI String := do
  scrolled multisigPSBTText
  let p ← text multisigPSBTText
  -- v0 opens with the unsigned transaction (global key 0x00), v2 with its version (0x02: "cHNidP8BAg")
  expect (p.startsWith "cHNidP8BA" && !p.startsWith "cHNidP8BAg") s!"not a BIP174 v0 PSBT: {p.take 40}"
  return p

/-- A co-signer's signed copy added. -/
def add (r : Run) (signed : String) : UI Unit := do
  r.paste signed psbtPasteButton
  tap addPSBTButton

/-- The phone finalizes and broadcasts; the transaction the node receives. -/
def broadcast (h : Host) : UI String := do
  scrolled multisigBroadcastButton
  let before ← h.mempool
  tap multisigBroadcastButton
  waitFor broadcastPending 30
  h.newMempoolTransaction before 30

end Collect

/-! ## The account builder and the account page -/

namespace Builder

def start : UI Unit := do
  tap multisigBuildButton
  waitFor multisigBuildNameField 20

def name (n : String) : UI Unit := type multisigBuildNameField n

/-- Another Winnow's key, pasted into the member picker. -/
def addPastedMember (r : Run) (keyExpression : String) : UI Unit := do
  r.clipboard keyExpression
  tap multisigBuildAddMemberButton
  tap signerPickerPasteButton
  -- the app reads the clipboard on a task of its own, and the sheet closes when it has: the next member's key
  -- must not reach the clipboard before then, or this paste reads it and the next one adds nothing
  expectGone signerPickerPasteButton 10

/-- A paired Ledger, chosen in the member picker. -/
def addLedgerMember (ledgerName : String) : UI Unit := do
  tap multisigBuildAddMemberButton
  waitFor (.button ledgerName) 10
  tap (.button ledgerName)

/-- Recovery after a delay, turned on; the delay the builder proposes. -/
def turnOnRecovery : UI String := do
  tap multisigBuildRecoveryToggle
  waitFor (.beginning "Any 1 of the 3 members") 10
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
  expectEq "the delay" (← delayText) s!"After about {days} days ({days * 144} blocks)"

/-- Creates the account; its descriptor. -/
def create : UI String := do
  tap multisigBuildCreateButton
  waitFor multisigBuildCreated 30
  scrolled multisigCreatedDescriptor
  let descriptor ← text multisigCreatedDescriptor
  expect (descriptor.startsWith "tr(") s!"not a descriptor: {descriptor}"
  return descriptor

def openAccount : UI Unit := tap multisigOpenAccountButton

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
  tap allowBluetoothButton
  waitFor ledgerNearbyCard 30
  tap ledgerNotNowButton
  expectGone ledgerNearbyCard 10
  waitFor receiveButton 10

/-- Settings → Security → Hardware wallets and keys → Pair a Ledger, named `name`. -/
def pair (name : String) : UI Unit := do
  openSettings
  scrolled signersButton
  tap signersButton
  tap signersPairLedgerButton
  type ledgerNameField name
  tap ledgerPairButton
  waitFor (.button name) 60

/-- The Ledger derives the address the page shows; what it said. -/
def verifyAddress : UI String := do
  tap ledgerVerifyButton
  waitFor ledgerVerifyResult 60
  let verified ← text ledgerVerifyResult
  return verified

end Ledger

/-! ## Person cards, Saved recipients, Profiles, and stand-in iCloud -/

/-- A person's name typed on Receive, and their address and card made. On a phone closing the keyboard already
makes them (the name's return does what the button does; seen on CI's simulator, 2026-11-15), and the button
is then gone; the headless driver only sets the text, and the button is what makes them. -/
def makeCardFor (name : String) : UI Unit := do
  type personCardNameField name
  unless ← exists? personCardText 2 do
    let button ← state makePersonCardButton
    if button.present && button.enabled then
      -- gone between the look and the tap, the card is there: the wait below says
      try tap makePersonCardButton catch _ => pure ()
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
    tap savedRecipientsButton
    waitFor addPersonToolbarButton 10
  tap addPersonToolbarButton
  waitFor personPasteButton 10
  r.paste cardText personPasteButton
  if let some n := name then
    scrolled personNameField
    type personNameField n
  waitUntil 20 "the card did not read as fresh addresses" do
    if !(← exists? personPayToCaption) then
      discard <| scrollTo personPayToCaption
    if ← exists? personPayToCaption then
      return (← text personPayToCaption 1) == "Fresh address each payment"
    return false
  scrolled personSaveButton
  waitUntil 10 "Save did not enable" do return (← state personSaveButton).enabled
  tap personSaveButton
  expectGone personSaveButton 20
  waitFor addPersonToolbarButton 20

end People

namespace Profiles

/-- Opens the Home's Profiles sheet by tapping the open profile's name. -/
def openSheet : UI Unit := do
  waitFor walletNameButton 20
  scrolled walletNameButton
  tapToAdvance walletNameButton "renameWalletButton does not appear within 30 s" (exists? renameWalletButton)
    (retryEvery := 5) (within := 30)

/-- Renames the open profile (from Settings or the Profiles sheet). On a simulator, typing into
`renameWalletField` submits on return and closes the sheet; headless, `saveWalletNameButton` saves it. -/
def rename (newName : String) : UI Unit := do
  scrolled renameWalletButton
  tap renameWalletButton
  waitFor renameWalletField 10
  type renameWalletField newName
  if ← exists? saveWalletNameButton 1 then
    let button ← state saveWalletNameButton
    if button.present && button.enabled then
      try tap saveWalletNameButton catch _ => pure ()
  expectGone renameWalletField 20

end Profiles

end WinnowJourneys
