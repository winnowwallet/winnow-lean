import LeanNative.Journey
import LeanNative.Journey.English
import Journeys.Screens

/-! # Journeys in which the shell's answers fail

Headless only (`failNext`): the fake shell answers a capability as the system does when it fails, and the app
must show the failure where the person is, then go on when the next answer is good. Each step is one of the
failure screens `Model.fail` routes to (the journeys' `coverage.json` names the ones still never shown). -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- What the app says when the Keychain answers as a locked device's does (`errSecInteractionNotAllowed`). -/
def keychainLockedText : String := "can only be unlocked while Winnow is on screen and the device is unlocked"
def keychainLocked : Find := .text keychainLockedText

/-- With device authentication asked for as on a phone (`WINNOW_E2E_DEVICE_AUTH=1`): the person cancelling it
before creating the wallet, the Keychain refusing the new wallet's key, the person cancelling before the recovery
phrase, the Keychain refusing to read the phrase under the authentication, the person cancelling before the backup
file, and the Keychain refusing to delete the wallet. In a simulator the shell is the real one:
the journey says so and does nothing. -/
def capabilityFailures : Journey :=
  journey "Device authentication cancels and Keychain errors stay contained"
    "Running headless with device authentication enabled, cancelling auth before wallet creation, recovery phrase reveal, or backup file export leaves state intact, while Keychain errors surface clear explanations where the person is."
    (slug := "capabilityFailures")
  where
    unless ← headless do
      log "the shell's answers fail only headless"
      return
    let r ← Run.new "capfail"
    r.launch "capfail" [("WINNOW_E2E_DEVICE_AUTH", "1")]

    step "Abort 'auth' before 'Create new wallet' and remain on onboarding" do
      waitFor createWalletButton 60
      failNext "auth"
      click "Create new wallet"
      isEnabled "Create new wallet" (within := 10)
      seeNo (Find.id receiveButton) (within := 1)
      seeNo keychainLocked (within := 1)

    step "Inject 'keychain.add' error on create, see the notice, then create via 'Create new wallet'" do
      failNext "keychain.add"
      click "Create new wallet"
      see keychainLockedText (within := 20)
      checkpoint "fail-01-create" "Onboarding explains the Keychain error saying 'device is unlocked'"
      createWallet
      seeNo keychainLocked (within := 5)

    step "Abort 'auth' before 'Show recovery phrase' and stay in Settings" do
      openSettings
      scrolled revealPhraseButton
      failNext "auth"
      click "Show recovery phrase"
      isEnabled "Show recovery phrase" (within := 10)
      seeNo (Find.nav "Recovery phrase") (within := 1)
      seeNo keychainLocked (within := 1)

    step "Inject 'keychain.get' error on 'Show recovery phrase' and display the Backup notice" do
      -- the read made under the authentication, not the app's own reads in the background
      failNext "keychain.get" (when := [("context", "*")])
      click "Show recovery phrase"
      see keychainLockedText (within := 20)
      checkpoint "fail-02-reveal" "Backup section displays the Keychain error saying 'device is unlocked'"
      seeNo (Find.nav "Recovery phrase") (within := 1)

    step "Abort 'auth' before exporting a backup file with 'Include recovery phrase'" do
      scrolled exportBundleButton
      click "Save a backup file"
      -- only a file with the recovery phrase is asked for as showing the phrase is
      turnOn "Include recovery phrase"
      failNext "auth"
      click "Create backup file"
      click (Find.alert "Export with phrase")
      isEnabled "Create backup file" (within := 10)
      seeNo "Includes your recovery words" (within := 1)
      click "Close"

    step "Inject 'keychain.delete' error on deletion and display 'Could not delete the wallet'" do
      scrolled (.button "Delete wallet from this device")
      click "Delete wallet from this device"
      failNext "keychain.delete" (times := 10)
      failNext "keychain.clear" (times := 10)
      click (Find.alert "Delete wallet")
      see "Could not delete the wallet" (within := 30)
      checkpoint "fail-03-delete" "Alert displays 'Could not delete the wallet'"
      click (Find.alert "OK")

/-- Winnow's own operations made to fail (`Run.fail`, test mode's `WinnowApp.Faults`) and user-facing input
errors: an unreadable backup file, a fresh receive address, a label's save, a person's invalid paste and save
failure, the backup file export, resetting peers, a malformed multisig descriptor, and an invalid signer key.
Each failure is shown and screenshotted where the person is so the UI can be reviewed, nothing breaks, and the
next try works. The control file is the host's, so this runs in a simulator as headless. -/
def backendFailures : Journey :=
  journey "App-level backend faults and malformed inputs explain themselves and recover on retry"
    "Injected faults and malformed inputs across file import, Receive fresh address, label saving, Saved recipients, backup file export, peer reset, multisig descriptor join, and signer key entry each surface an inline message and complete on retry."
    (slug := "backendFailures")
  where
    let r ← Run.new "backendfail"
    r.launch "backendfail"

    step "Paste malformed data on 'Restore from a file' and see the parse error" do
      waitFor importWalletButton 60
      click "Restore from a file"
      waitFor importVerifyButton 20
      r.paste "not-json" "Paste from clipboard"
      scrolled importVerifyButton
      click "Import and verify"
      see "The data couldn’t be read" (within := 20)
      checkpoint "fail-09-import" "Restore from a file shows \"The data couldn’t be read\""
      click "Close"
      seeNo (Find.id importVerifyButton) (within := 10)

    step "Create the wallet via 'Create new wallet'" do
      createWallet
      see "Receive"

    let shown ← stepResult "Fault on 'New address' shows the fault notice and recovers on the next tap" do
      let shown ← Receive.address
      r.fail "receive.fresh"
      click "New address"
      see journeyFaultText (within := 20)
      checkpoint "fail-10-receive" "Receive displays 'A failure the journey asked for' while keeping the address"
      see (Find.id receiveAddress) is shown
      click "New address"
      waitUntil 20 "Receive did not show a fresh address" do return (← text receiveAddress) != shown
      seeNo journeyFault (within := 5)
      pure shown

    step "Fault on 'Save label' reports the error and saves 'Rent' on retry" do
      click "Label this address"
      enter "Rent" into (Find.id receiveAddressLabelField)
      r.fail "store.write.receive-labels.json"
      click "Save label"
      see journeyFaultText (within := 20)
      checkpoint "fail-11-label" "Label editor displays 'A failure the journey asked for'"
      click "Save label"
      see "Edit label" (within := 20)
      Receive.close

    step "Saved recipients blocks malformed input, reports a save fault, and saves 'Alice' on retry" do
      click "Send"
      scrolled savedRecipientsButton
      click "Saved recipients"
      waitFor addPersonToolbarButton 10
      click "Add"
      waitFor personPasteButton 10
      r.paste "not-a-bitcoin-address" "Paste from clipboard"
      see "That isn't a valid Bitcoin address" (within := 20)
      checkpoint "fail-14-person-paste" "Add person displays \"That isn't a valid Bitcoin address\""
      r.paste shown "Paste from clipboard"
      scrolled personNameField
      enter "Alice" into "Name"
      scrolled personSaveButton
      isEnabled "Save" (within := 10)
      r.fail "store.write.people.json"
      click "Save"
      see journeyFaultText (within := 20)
      checkpoint "fail-15-person-save" "Add person displays 'A failure the journey asked for' on save"
      click "Save"
      seeNo (Find.id personSaveButton) (within := 20)
      see "Alice" (within := 20)
      click "Done"
      seeNo (Find.id addPersonToolbarButton) (within := 10)
      click (Find.id closeSendButton)
      seeNo (Find.id closeSendButton) (within := 10)

    step "Fault on 'Create backup file' reports the error and completes on retry" do
      openSettings
      scrolled exportBundleButton
      click "Save a backup file"
      r.fail "export"
      click "Create backup file"
      see journeyFaultText (within := 20)
      checkpoint "fail-12-export" "Backup file sheet displays 'A failure the journey asked for'"
      click "Create backup file"
      see "Recovery words are not included" (within := 20)
      click "Close"

    step "Fault on 'Reset and shuffle peers' reports the error on Peers and routing" do
      scrolled networkPeersButton
      click "Peers and routing"
      scrolled (.button "Reset and shuffle peers")
      click "Reset and shuffle peers"
      r.fail "peers.reset"
      click (Find.alert "Reset and shuffle peers")
      see journeyFaultText (within := 20)
      checkpoint "fail-13-peers" "Peers and routing displays 'A failure the journey asked for'"

    step "Paste a malformed descriptor in 'Join an account' and malformed key in 'Save keys someone sent'" do
      click Find.back
      scrolled multisigAccountsButton
      click "Multisig accounts"
      waitFor multisigAddButton 10
      click "Join an account"
      waitFor multisigDescriptorPasteButton 10
      r.paste "tr(not-a-descriptor)" "Paste"
      see "The operation couldn’t be completed" (within := 20)
      checkpoint "fail-16-multisig-descriptor" "Join an account displays \"The operation couldn’t be completed\""
      click Find.back
      click Find.back
      scrolled signersButton
      click "Hardware wallets and keys"
      waitFor signersAddKeysButton 10
      click "Save keys someone sent"
      waitFor signerKeysPasteButton 10
      enter "Desk" into "Name"
      r.paste "not-a-key" "Paste keys"
      waitFor signerKeysError 20
      let keyErr ← text signerKeysError
      expect (!keyErr.isEmpty) "signerKeysError was empty"
      see "Paste keys"
      checkpoint "fail-17-signer-keys" "Save keys screen displays 'Paste keys' and the validation error for 'Desk'"

/-- A payment whose broadcast fails (Winnow's `broadcast` point), and its fee bump's: each is said on the screen
the person is on, the node is given nothing, and the next try works. (A payment's details are loaded only for a
send whose outputs the wallet does not hold, one made on another device: `payment.details` is for such a journey.) -/
def paymentFailures : Journey :=
  journey "Broadcast faults on Send and Bump fee stay on screen and retry cleanly"
    "When broadcasting a payment or its fee-bump replacement faults, Winnow shows the error in place, leaves the node's mempool untouched, and sends cleanly on retry."
    (slug := "paymentFailures")
  where
    let r ← Run.new "payfail"
    let h := r.host
    r.launch "payfail"
    createWallet

    step "Fund the wallet to '5,000,000 sats' on regtest" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding

    let destination ← h.bankAddress
    let txid ← stepResult "Fault on 'Send payment' keeps the mempool clean and retries to 'Waiting for confirmation'" do
      click "Send"
      Send.fill r destination payment
      discard <| Send.expectReview destination payment
      let before ← h.mempool
      r.fail "broadcast"
      click "Send payment"
      see journeyFaultText (within := 30)
      checkpoint "fail-20-send" "Send review displays 'A failure the journey asked for'"
      expectEq "the node's mempool" (← h.mempool) before
      click "Edit payment"
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview destination payment
      let txid ← Send.send h
      h.expectPays txid destination payment
      see "Waiting for confirmation" (within := 30)
      pure txid

    step "Fault on 'Sign & replace' keeps the original payment and retries the fee bump" do
      backToWalletList
      scrolled (historyPayment txid)
      click (Find.id (historyPayment txid))
      Bump.start
      let current := (digits (← text bumpCurrentRate)).getD 1
      discard <| Bump.review (toString (current + 5))
      let before ← h.mempool
      r.fail "broadcast"
      scrolled bumpSignButton
      click "Sign & replace"
      see journeyFaultText (within := 30)
      checkpoint "fail-22-bump" "Bump fee sheet displays 'A failure the journey asked for'"
      expectEq "the node's mempool" (← h.mempool) before
      discard <| Bump.replace h

end WinnowJourneys
