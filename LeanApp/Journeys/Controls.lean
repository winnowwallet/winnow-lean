import LeanNative.Journey
import LeanNative.Journey.English
import Journeys.Screens

/-! # Targeted journeys for settings, signers/people/send, and multisig lifecycle controls

Walks real user-facing controls that the main happy-path and failure journeys do not reach:
- `settingsAndSyncControls`: onboarding iCloud re-check, Appearance picker, Sync now + diagnostics copy,
  Block explorer presets/custom URL + "What this trades away", Chain verification from genesis, gateway
  re-check, Recovery phrase copy, and Design papers;
- `signersPeopleAndSendControls`: Receive copy/label cancel/save/remove + own display name + external
  explorer confirmation, Signers add/open/rename/remove, Saved recipients add/rename/choose/clear/card/remove,
  Send fee priority + New payment, Payment detail label edit + recipient save/remove + sender label/attach/send/remove;
- `multisigLifecycleAndNestedBuilder`: Bluetooth card skip, Builder multi-key member add/remove, threshold
  and recovery steppers, recovery key paste/remove, nested account pick + member remove + empty account remove,
  New receive address, and reopening/discarding a multisig draft. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Settings, network, sync diagnostics, explorer, chain verification from genesis, recovery copy, and papers. -/
def settingsAndSyncControls : Journey :=
  journey "Settings, sync diagnostics, explorer presets, chain verification, phrase copy, and design papers"
    "Walks onboarding iCloud re-check, Appearance switching, Sync now and diagnostics copy, Block explorer presets and custom URL, Chain verification from genesis, gateway checks, recovery phrase copy, and Design papers."
    (slug := "settingsAndSyncControls")
  where
    let r ← Run.new "controls-settings"
    r.launch "controls-settings"

    step "Create the wallet via 'Create new wallet' and reach 'Up to date'" do
      waitFor createWalletButton 60
      if ← exists? checkCloudAgainButton 2 then
        isEnabled (Find.id checkCloudAgainButton) (within := 10)
        click (Find.id checkCloudAgainButton)
      createWallet
      waitSynced

    step "Switch 'Appearance' to 'Dark' and back to 'System'" do
      openSettings
      choose "Dark" from "Appearance"
      see "Dark" (within := 10)
      choose "System" from "Appearance"
      see "System" (within := 10)

    step "Run 'Sync now' and copy diagnostics via 'Copy sync diagnostics'" do
      click "Sync"
      see "Status" is "Up to date" (within := 20)
      here syncHeaderTip
      scrolled (.button "Sync now")
      click "Sync now"
      see "Status" is "Up to date" (within := 20)
      scrolled copySyncDiagnosticsButton
      click "Copy sync diagnostics"
      see "Diagnostics copied" (within := 10)
      click Find.back
      waitFor networkExplorerButton 10

    step "Configure 'Block explorer' presets, 'Custom' URL, and 'What this trades away'" do
      scrolled networkExplorerButton
      click "Block explorer"
      see "blockstream.info" (within := 10)
      choose "mempool.space" from "Block explorer"
      see "mempool.space" (within := 10)
      choose "Custom" from "Block explorer"
      enter "https://esplora.example/api" into "Esplora-compatible website URL"
      see "Selected: https://esplora.example/api" (within := 10)
      scrolled (.button "What this trades away")
      click "What this trades away"
      waitFor (.nav "The Read Side") 10
      click "Done"
      seeNo (Find.nav "The Read Side") (within := 10)
      choose "blockstream.info" from "Block explorer"
      see "blockstream.info" (within := 10)
      click Find.back
      waitFor chainVerificationButton 10

    step "Toggle 'Verify the chain from genesis' on, sync to 'Up to date', and turn it off" do
      scrolled chainVerificationButton
      click "Chain verification"
      turnOn "Verify the chain from genesis"
      see "Turning this off later" (within := 10)
      click Find.back
      waitFor networkSyncButton 10
      click "Sync"
      see "Status" is "Up to date" (within := 30)
      click Find.back
      waitFor chainVerificationButton 10
      scrolled chainVerificationButton
      click "Chain verification"
      turnOff "Verify the chain from genesis"
      seeNo "Turning this off later" (within := 10)
      click Find.back
      waitFor networkPeersButton 10

    step "Run 'Check gateways and reconnect' on 'Peers and routing'" do
      scrolled networkPeersButton
      click "Peers and routing"
      scrolled checkPeerGateways
      click "Check gateways and reconnect"
      waitUntil 30 "the peers page shows no connected peer after reconnect" (every := 1) do
        scrolled (.button "Refresh")
        tap (.button "Refresh")
        exists? peerEndpoint
      see "Connected peers"
      click Find.back
      waitFor networkSyncButton 10

    step "Open 'Show recovery phrase' and tap 'Copy recovery phrase'" do
      scrolled revealPhraseButton
      click "Show recovery phrase"
      waitFor (.nav "Recovery phrase") 20
      scrolled (.button "Copy recovery phrase")
      click "Copy recovery phrase"
      see "Copied for 2 minutes" (within := 10)
      click "Close"
      seeNo (Find.nav "Recovery phrase") (within := 10)

    step "Open 'Design papers' and read 'A phone wallet'" do
      scrolled (.button "Design papers")
      click "Design papers"
      waitFor (.nav "Design papers") 10
      click "A phone wallet"
      waitFor (.nav "A phone wallet") 10
      click "Design papers"
      waitFor (.nav "Design papers") 10
      click "Done"
      seeNo (Find.nav "Design papers") (within := 10)

/-- Receive labels & own name, Signer rename/remove, Saved recipients & priority send, and Payment detail actions. -/
def signersPeopleAndSendControls : Journey :=
  journey "Receive labels, signer management, saved recipients, priority send, and payment detail actions"
    "Exercises Receive copy and address labels, Hardware wallets and keys add/rename/remove, Saved recipients add/rename/card/choose/remove, High priority Send with New payment, and sent/received payment detail actions."
    (slug := "signersPeopleAndSendControls")
  where
    let r ← Run.new "controls-people"
    let h := r.host
    let run ← randomHex 4
    let bob ← h.coreSigner s!"ui-ctrl-bob-{run}"
    try
      r.launch "controls-people"
      createWallet
      waitSynced

      let address ← stepResult "Copy address and save 'Salary' label on 'Receive'" do
        let addr ← Receive.address
        click "Copy"
        see "Copied" (within := 10)
        -- cancel a label edit
        scrolled (.button "Label this address")
        click "Label this address"
        waitFor receiveAddressLabelField 10
        enter "Temporary" into (Find.id receiveAddressLabelField)
        click "Cancel"
        see "Label this address" (within := 10)
        -- save and then remove a label
        click "Label this address"
        waitFor receiveAddressLabelField 10
        enter "Invoice 1" into (Find.id receiveAddressLabelField)
        click "Save label"
        see "Invoice 1" (within := 10)
        scrolled (.button "Edit label")
        click "Edit label"
        waitFor (.button "Remove label") 10
        click "Remove label"
        see "Label this address" (within := 10)
        -- save a label to carry onto the incoming payment
        click "Label this address"
        waitFor receiveAddressLabelField 10
        enter "Salary" into (Find.id receiveAddressLabelField)
        click "Save label"
        see "Salary" (within := 10)
        -- explorer confirmation alert, cancelled
        scrolled (.button "View address")
        click "View address"
        waitFor (.alert "Cancel") 10
        click (Find.alert "Cancel")
        Receive.close
        pure addr

      step "Save signer 'Bob', rename to 'Robert', and tap 'Remove signer'" do
        openSettings
        scrolled signersButton
        click "Hardware wallets and keys"
        waitFor signersAddKeysButton 10
        scrolled signersAddKeysButton
        click "Save keys someone sent"
        waitFor signerKeysNameField 10
        enter "Bob" into "Name"
        r.paste bob.keyExpression "Paste keys"
        isEnabled "Save" (within := 10)
        click "Save"
        waitFor (.button "Bob") 20
        click "Bob"
        waitFor signerNameField 10
        enter "Robert" into "Name"
        click Find.back
        waitFor (.button "Robert") 20
        click "Robert"
        waitFor signerRemoveButton 10
        scrolled signerRemoveButton
        click "Remove signer"
        seeNo (Find.button "Robert") (within := 20)
        backToWalletList

      let fundTx ← stepResult "Fund the labeled receive address to '5,000,000 sats'" do
        let tx ← h.fund address funding
        waitForBalance funding
        pure tx

      let carolAddr ← h.bankAddress
      let sentTx ← stepResult "Add 'Carol', rename to 'Caroline', pick 'High' fee, send, and remove" do
        click "Send"
        waitFor savedRecipientsButton 10
        click "Saved recipients"
        waitFor addPersonToolbarButton 10
        click "Add"
        waitFor personPasteButton 10
        r.paste carolAddr "Paste from clipboard"
        scrolled personNameField
        enter "Carol" into "Name"
        scrolled personSaveButton
        isEnabled "Save" (within := 10)
        click "Save"
        see "Carol" (within := 20)
        -- rename Carol -> Caroline
        click "Rename"
        waitFor personNameField 10
        enter "Caroline" into "Name"
        scrolled personSaveButton
        click "Save"
        see "Caroline" (within := 20)
        -- open Caroline's card sheet and close it
        click "Make Caroline’s address and card"
        waitFor closeShareCardButton 20
        scrolled ownNameField
        enter "Alice" into "Your name on the card (optional)"
        click "Done"
        see "Caroline" (within := 20)
        -- choose Caroline, clear, then choose Caroline again
        click "Caroline"
        waitFor (.button "Change") 10
        click "Change"
        waitFor destinationField 10
        click "Saved recipients"
        waitFor (.button "Caroline") 10
        click "Caroline"
        waitFor (.button "Change") 10
        -- change fee priority to High
        Send.openFee
        choose "High" from "Priority"
        see "Fee · High" (within := 10)
        scrolled amountField
        enter (toString payment) into (Find.id amountField)
        scrolled reviewButton
        click "Review payment"
        waitFor sendButton 30
        see "Caroline"
        let tx ← Send.send h
        waitFor newPaymentButton 30
        -- New payment resets Send to an empty form
        click "New payment"
        waitFor amountField 10
        -- remove Caroline from Saved recipients
        click "Saved recipients"
        waitFor (.button "Caroline") 10
        click "Remove"
        seeNo (Find.button "Caroline") (within := 20)
        click "Done"
        click (Find.id closeSendButton)
        pure tx

      step "Save sent payment recipient 'Dave' via 'Save recipient' and remove" do
        h.mine 1
        waitFor (historyPayment sentTx) 60
        scrolled (historyPayment sentTx)
        click (Find.id (historyPayment sentTx))
        scrolled (.button "Save recipient")
        click "Save recipient"
        waitFor personNameField 10
        enter "Dave" into "Name"
        scrolled personSaveButton
        click "Save"
        see "Dave" (within := 20)
        scrolled (.button "Remove from saved recipients")
        click "Remove from saved recipients"
        see "Save recipient" (within := 20)
        click Find.back
        waitFor balanceText 10

      step "Edit label to 'Monthly salary', save sender 'Employer', attach destination, and remove sender" do
        scrolled (historyPayment fundTx)
        click (Find.id (historyPayment fundTx))
        scrolled (.button "Edit address label")
        click "Edit address label"
        waitFor receiveAddressLabelField 10
        enter "Monthly salary" into (Find.id receiveAddressLabelField)
        click "Save label"
        see "Monthly salary" (within := 20)
        scrolled (.button "Save sender as person")
        click "Save sender as person"
        waitFor personNameField 10
        enter "Employer" into "Name"
        scrolled personSaveButton
        click "Save"
        see "Employer" (within := 20)
        -- attach a destination to Employer
        let empAddr ← h.bankAddress
        scrolled (.button "Add destination for Employer")
        click "Add destination for Employer"
        waitFor personPasteButton 10
        r.paste empAddr "Paste from clipboard"
        scrolled personSaveButton
        isEnabled "Save" (within := 10)
        click "Save"
        waitFor (.button "Send to Employer") 20
        click "Send to Employer"
        waitFor closeSendButton 10
        see "Employer"
        click (Find.id closeSendButton)
        waitFor (.button "Remove sender label") 10
        scrolled (.button "Remove sender label")
        click "Remove sender label"
        see "Save sender as person" (within := 20)
        click Find.back
        waitFor balanceText 10
    finally
      h.unload [bob]

/-- Skip-Bluetooth onboarding, Builder multi-key/threshold/recovery-key controls, nested account & removal,
New receive address, and reopening/discarding an account spend draft. -/
def multisigLifecycleAndNestedBuilder : Journey :=
  journey "Multisig builder steppers, recovery key, nested accounts, new address, and draft discard"
    "Skips Bluetooth onboarding, exercises multi-key members, threshold and recovery steppers, recovery key paste and removal, nested account creation and removal, address advancement, and multisig spend draft reopening and discard."
    (slug := "multisigLifecycleAndNestedBuilder")
  where
    let r ← Run.new "controls-multisig"
    let h := r.host
    let run ← randomHex 4
    let bob ← h.coreSigner s!"ui-ms-bob-{run}"
    let carol ← h.coreSigner s!"ui-ms-carol-{run}"
    let recovery ← h.coreSigner s!"ui-ms-rec-{run}"
    try
      r.launch "controls-multisig" [("WINNOW_E2E_LEDGER", ← randomHex 16)]

      step "Dismiss Bluetooth onboarding with 'Not now' and sync to 'Up to date'" do
        createWallet (bluetooth := true)
        click "Not now"
        waitFor receiveButton 20
        waitSynced

      let descVault ← stepResult "Configure 'Vault' builder steppers, 'A recovery key', and create with 'Members · 3'" do
        openMultisigAccounts
        Builder.start
        Builder.name "Vault"
        -- add a second key to member 0 (this phone), then remove it
        r.clipboard carol.keyExpression
        click (Find.id (multisigBuildMemberAddKey 0))
        click "Paste keys from the clipboard"
        seeNo (Find.id signerPickerPasteButton) (within := 10)
        waitFor (.inside (multisigBuildMember 0) (.button "−")) 10
        click (Find.inside (multisigBuildMember 0) (.button "−"))
        seeNo (Find.inside (multisigBuildMember 0) (.button "−")) (within := 10)
        -- add Bob and Carol as members 1 and 2
        Builder.addPastedMember r bob.keyExpression
        Builder.addPastedMember r carol.keyExpression
        see "Members · 3" (within := 10)
        -- bump threshold 2 -> 3
        scrolled multisigBuildThresholdStepper
        click (Find.id (multisigBuildThresholdStepper ++ "-Increment"))
        see "Any 3 of 3 members spend" (within := 10)
        -- turn on recovery, bump recovery threshold 1 -> 2, switch to recovery key, paste & remove it, turn recovery off
        turnOn "Recovery after a delay"
        waitFor multisigBuildRecoveryThresholdStepper 10
        scrolled multisigBuildRecoveryThresholdStepper
        click (Find.id (multisigBuildRecoveryThresholdStepper ++ "-Increment"))
        see "Any 2 of the 3 members" (within := 10)
        scrolled multisigRecoveryModePicker
        choose "A recovery key" from "After the delay"
        waitFor multisigBuildPasteRecoveryKeyButton 10
        r.paste recovery.keyExpression "Paste the recovery key"
        waitFor (.button "Remove the recovery key") 10
        click "Remove the recovery key"
        waitFor multisigBuildPasteRecoveryKeyButton 10
        scrolled multisigBuildRecoveryToggle
        turnOff "Recovery after a delay"
        -- step threshold back 3 -> 2 so Vault is a 2-of-3 threshold account (eligible as a threshold nested member)
        scrolled multisigBuildThresholdStepper
        click (Find.id (decrement multisigBuildThresholdStepper))
        see "Any 2 of 3 members spend" (within := 10)
        Builder.create
      let vaultID := accountID descVault

      let addr0 ← stepResult "Open the account and advance its receive address with 'New address'" do
        Builder.openAccount
        let first ← Account.receiveAddress
        scrolled multisigNewAddressButton
        click "New address"
        waitUntil 20 "New address did not advance" do return (← Account.receiveAddress) != first
        pure first

      step "Create 'Nested' using Vault as a member and remove it via 'Remove account'" do
        -- pop Vault -> Create an account -> Multisig accounts
        for _ in [0:4] do
          if ← exists? multisigBuildButton then break
          tap .back
        waitFor multisigBuildButton 10
        Builder.start
        Builder.name "Nested"
        click "Add a member"
        waitFor (signerPickAccount vaultID) 10
        click (Find.id (signerPickAccount vaultID))
        waitFor (multisigBuildMemberRemove 0) 10
        click (Find.id (multisigBuildMemberRemove 0))
        seeNo (Find.id (multisigBuildMemberRemove 0)) (within := 10)
        click "Add a member"
        waitFor (signerPickAccount vaultID) 10
        click (Find.id (signerPickAccount vaultID))
        waitFor (multisigBuildMemberRemove 0) 10
        Builder.addPastedMember r recovery.keyExpression
        see "Members · 2" (within := 10)
        discard <| Builder.create
        Builder.openAccount
        waitFor multisigReceiveAddress 20
        scrolled (.button "Remove account")
        click "Remove account"
        waitFor (.alert "Remove") 10
        click (Find.alert "Remove")
        seeNo (Find.id multisigReceiveAddress) (within := 20)

      step "Fund Vault to '5,000,000 sats', draft a '1 of 2' spend, reopen, and 'Discard draft'" do
        discard <| h.fund addr0 funding
        backToWalletList
        waitForBalance funding
        let dest ← h.bankAddress
        Send.fromAccount r vaultID dest payment "needs 2 of 3"
        Collect.countIs "Signatures" "1 of 2"
        backToWalletList
        openAccountRow vaultID
        waitFor multisigDraftButton 20
        click "Payment awaiting signatures"
        waitFor multisigDiscardDraftButton 20
        scrolled multisigDiscardDraftButton
        click "Discard draft"
        waitFor (.alert "Discard") 10
        click (Find.alert "Discard")
        see "This account has no payment awaiting signatures." (within := 20)
        click Find.back
        waitFor multisigSendButton 20
    finally
      h.unload [bob, carol, recovery]

end WinnowJourneys
