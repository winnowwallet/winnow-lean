import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Wallet.Wallet
import Winnow.Wallet.SpendReview
import WinnowApp.Ids
import Journeys.Screens

/-! # Protection/backup lifecycle, saved people & sender lookup, cross-device multisig sync, and spend controls

Four simulator-safe, real-UI journeys covering:
- `protectionBackupAndRestore`: home protection cards (`hardwareWalletCard`, `multipartyCard`), 2-of-3 Ledger
  setup with recovery key (`Protect.lean`), iCloud backup toggle and Home link, Profiles cancel-add, backup
  file export with recovery phrase, wallet deletion, iCloud restore re-check, and seeded backup file import;
- `savedPeopleAndSenderLookup`: revealed local funding-address selection (`chooseFunding`) with unverified
  funding + reuse review warnings, Taproot key-path sender-lookup consent UI (`askInfer` cancel & confirm
  against a local loopback explorer), `chooseSaved`, destinationless person in Saved recipients, direct
  typing into `personPastedField` / `destinationField`, and sent-payment save & rename (`editRecipient`);
- `crossDeviceMultisigChanges`: two devices sharing `WINNOW_E2E_CLOUD` exercising `DeviceSync.applyAccountChange`
  (`.rename`, `.raise`, `.ledger`, `.draft (some)`, `.combine`, `.draft none`), `applyAccount .remove`, and
  `applySigner` (`.adopt`, `.rename`, `.remove`);
- `multisigSpendAndWatchOnlyControls`: watch-only Taproot 2-of-2 join (`multisigAddWarning`, `setDescriptor`),
  watch-only account and collection controls (`multisigWatchOnlyNote`, empty & malformed PSBT errors,
  `psbtPasteField` typing), finalizing & broadcasting from the watch-only device, and in-flight spend
  Rebroadcast and Give up (`abandonSpend`) with post-confirmation reappearance. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Waits until a backup in `cloud` is written after a fresh marker and one mined block. -/
private def waitForCloudBackup (h : Host) (cloud tag : String) : UI Unit := do
  let marker := s!"{cloud}/seen-{tag}"
  IO.FS.writeFile marker ""
  h.mine 1
  waitUntil 60 s!"iCloud backup was not saved ({tag})" (every := 0.5) do savedSince cloud marker

/-- Derives a regtest BIP86 wallet from fresh entropy and returns `(words, address0, importBundleJSON)`
dated at `heightBefore`. -/
private def makeSeededBundle (heightBefore : Nat) : IO (String × String × String) := do
  let entropyHex ← randomHex 16
  let some seed := Winnow.Wire.dataOfHex? entropyHex | failure "entropy hex failed"
  let .ok words := Winnow.Keys.BIP39.mnemonic seed | failure "mnemonic generation failed"
  let .ok master := Winnow.Keys.HDKey.ofSeed (Winnow.Keys.BIP39.seed words) | failure "master key failed"
  let .ok acct := Winnow.Keys.BIP86.accountKey master 1 0 | failure "account key failed"
  let origin : Winnow.Descriptor.KeyOrigin :=
    { fingerprint := master.fingerprint, path := #[86, 1, 0].map (· + Winnow.Keys.HDKey.hardenedOffset) }
  let desc := Winnow.Wallet.makeDescriptor acct origin .regtest
  let .ok outs := desc.derived 0 .regtest | failure "descriptor derivation failed"
  let some addr0 := outs[0]?.map (·.address) | failure "missing receive address 0"
  let bundle : Winnow.ImportBundle := {
    version := 2
    network := "regtest"
    descriptor := some desc.serialized
    mnemonic := some words
    lastKnownHeight := heightBefore.toUInt32
  }
  return (words, addr0, bundle.serialized)

/-- Derives the regtest BIP86 multipath key expression (`[fp/86'/1'/0']tpub…/<0;1>/*`) for `entropyHex`. -/
private def regtestKeyExpression (entropyHex : String) : IO String := do
  let some seed := Winnow.Wire.dataOfHex? entropyHex | failure "entropy hex failed"
  let .ok words := Winnow.Keys.BIP39.mnemonic seed | failure "mnemonic generation failed"
  let .ok master := Winnow.Keys.HDKey.ofSeed (Winnow.Keys.BIP39.seed words) | failure "master key failed"
  let .ok acct := Winnow.Keys.BIP86.accountKey master 1 0 | failure "account key failed"
  return s!"[{Winnow.Wallet.hex8 master.fingerprint}/86'/1'/0']{acct.neutered.serialized (Winnow.Wallet.hdNetwork .regtest)}/<0;1>/*"

/-- Starts a multisig spend from the currently open account page (`multisigSendButton`), signs here, and waits for
the signature-collection screen. -/
private def sendFromOpenAccount (r : Run) (destination : String) (sats : Nat) (needs : String) : UI Unit := do
  scrolled multisigSendButton
  click "Send from this account"
  waitFor sendSourceNote 10
  Send.fill r destination sats
  seeContains "Signatures" needs
  scrolled sendButton
  see (Find.id sendButton) is "Sign and continue"
  click "Sign and continue"
  waitUntil 90 "the collection step did not open" do
    return (← exists? multisigSignatureCount) || (← exists? (.nav "Collect signatures"))
  scrolled multisigSignatureCount

/-- Balance protection cards, 2-of-3 Ledger setup with a recovery key, iCloud backup controls/status,
backup file with recovery phrase, wallet deletion, and seeded backup file restore. -/
def protectionBackupAndRestore : Journey :=
  journey "Balance protection cards, Ledger recovery setup, iCloud backup, export, delete, and file restore"
    "Exercises Home protection cards above half a bitcoin, two-of-three Ledger setup with a recovery key, Profiles cancel-add, Automatic iCloud backup toggle and Home link, backup file export with recovery phrase, wallet deletion, iCloud restore re-check, and seeded backup file restore."
    (slug := "protectionBackupAndRestore")
  where
    let r ← Run.new "protectbackup"
    let h := r.host
    let run ← randomHex 4
    let recovery ← h.coreSigner s!"ui-prot-rec-{run}"
    let cloud := s!"{h.fixture}/icloud-prot-{run}"
    IO.FS.createDirAll cloud
    let highBalance : Nat := 55_000_000
    try
      r.launch "protectbackup" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_LEDGER", ← randomHex 16),
                                ("WINNOW_E2E_SYNC_INTERVAL", "1")]
      createWallet (bluetooth := true)

      step "Allow Bluetooth and tap 'Not now' on the nearby Ledger card" do
        Ledger.notNow

      step "Fund to '55,000,000 sats' so 'Protect it with a Ledger' and multiparty cards appear" do
        let addr ← Receive.address
        Receive.close
        discard <| h.fund addr highBalance
        waitForBalance highBalance
        waitFor dismissHardwareCard 20
        see "Protect it with a Ledger"
        waitFor dismissMultipartyCard 20
        see "Build an account with other people's keys"

      step "Dismiss multiparty card and finish 'Protect it with a Ledger' with policy '2 of 3'" do
        scrolled (.button "Build an account with other people's keys")
        click "Build an account with other people's keys"
        waitFor multisigBuildNameField 20
        click Find.back
        waitFor dismissMultipartyCard 20
        scrolled dismissMultipartyCard
        click (Find.id dismissMultipartyCard)
        seeNo (Find.id dismissMultipartyCard) (within := 10)
        scrolled (.button "Protect it with a Ledger")
        click "Protect it with a Ledger"
        waitFor ledgerSetUpButton 10
        click "Set up"
        waitFor ledgerSetupRecoveryToggle 10
        turnOn "Add a recovery key (2-of-3)"
        waitFor (.button "Paste the recovery key") 10
        -- empty recovery key is rejected before pairing starts
        click "Continue"
        see "Paste the recovery key first." (within := 10)
        r.paste recovery.keyExpression "Paste the recovery key"
        seeNo (Find.button "Paste the recovery key") (within := 10)
        click "Continue"
        waitFor ledgerSetupDone 90
        let addr ← text ledgerSetupAddress
        expect (addr.startsWith "bcrt1p") s!"not a regtest Taproot address: {addr}"
        click "They match"
        see "Policy" is "2 of 3" (within := 20)
        click Find.back
        seeNo (Find.id multisigPolicy) (within := 20)
        waitFor settingsButton 20
        seeNo (Find.id dismissHardwareCard) (within := 10)

      step "Toggle 'Automatic iCloud backup' off and on, cancel 'Add a profile', and export with 'Include recovery phrase'" do
        -- Home -> Profiles -> Add a profile -> Cancel
        Profiles.openSheet
        click "Add a profile"
        waitFor cancelAddWalletButton 30
        click "Cancel"
        waitFor receiveButton 30

        openSettings
        scrolled (.button "iCloud backup")
        click "iCloud backup"
        waitFor automaticCloudBackupToggle 10
        seePrefix "Status" "Backed up" (within := 45)
        turnOff "Automatic iCloud backup"
        see "Status" is "Off" (within := 10)
        click "Close"
        seeNo (Find.id automaticCloudBackupToggle) (within := 10)
        backToWalletList
        waitFor homeCloudBackupButton 20
        scrolled homeCloudBackupButton
        click "iCloud backup"
        waitFor automaticCloudBackupToggle 10
        turnOn "Automatic iCloud backup"
        seePrefix "Status" "Backed up" (within := 45)
        click "Close"
        seeNo (Find.id automaticCloudBackupToggle) (within := 10)

        -- Export a backup file including the recovery phrase (stays in Settings for deletion below)
        openSettings
        scrolled exportBundleButton
        click "Save a backup file"
        waitFor exportExplanation 10
        turnOn "Include recovery phrase"
        see "This file includes your phone" (within := 10)
        scrolled (.button "Create backup file")
        click "Create backup file"
        waitFor (.alert "Export with phrase") 10
        click (Find.alert "Export with phrase")
        see "Includes your recovery words" (within := 30)
        click "Close"
        seeNo (Find.id exportExplanation) (within := 10)

      step "Delete the wallet, check iCloud restore, and restore '3,000,000 sats' from 'Restore from a file'" do
        scrolled (.button "Delete wallet from this device")
        click "Delete wallet from this device"
        waitFor (.alert "Delete wallet") 10
        click (Find.alert "Delete wallet")
        waitFor createWalletButton 60

        -- iCloud restore sheet offers the deleted wallet's backup and supports Check again
        waitFor restoreCloudBackupButton 30
        click "Restore your iCloud wallet"
        waitFor (.button "Check again") 20
        scrolled (.button "Check again")
        click "Check again"
        isEnabled "Check again" (within := 20)
        click "Close"
        seeNo (Find.button "Check again") (within := 10)

        -- Build a fresh seeded bundle dated before funding so verifyImport discovers the coin
        let heightBefore ← h.height
        let (words, importAddr, bundleJson) ← makeSeededBundle heightBefore
        discard <| h.fund importAddr smallCoin
        let firstWord := (words.splitOn " ").head!

        click "Restore from a file"
        waitFor importVerifyButton 20
        r.paste bundleJson "Paste from clipboard"
        scrolled importVerifyButton
        isEnabled "Import and verify" (within := 10)
        click "Import and verify"
        waitFor importReportSection 90
        scrolled importContinueButton
        click "Continue"
        waitFor receiveButton 60
        waitForBalance smallCoin

        -- Confirm the restored wallet holds the imported recovery phrase
        openSettings
        scrolled revealPhraseButton
        click "Show recovery phrase"
        waitFor (.nav "Recovery phrase") 20
        see s!"1. {firstWord}"
        click "Close"
        seeNo (Find.nav "Recovery phrase") (within := 10)
    finally
      h.unload [recovery]

/-- Saved people lifecycle and sender-lookup consent UI: local revealed funding address with review warnings,
Taproot key-path explorer-lookup consent alert (cancel + confirm against a local loopback URL), choosing an
already-saved person as sender, adding a destination to a destinationless person from Saved recipients, typing
into destination/paste fields, and saving + renaming a recipient from a sent payment. -/
def savedPeopleAndSenderLookup : Journey :=
  journey "Saved people, revealed funding addresses, and sender-lookup consent"
    "Configures a local loopback explorer, receives a P2WPKH payment revealing a funding address and a Taproot payment requiring explorer consent, verifies inferred-funding and address-reuse review warnings, exercises sender-lookup cancel and confirm, saves a destinationless sender, attaches a destination by typing, and saves and renames a sent recipient."
    (slug := "savedPeopleAndSenderLookup")
  where
    let r ← Run.new "peoplesender"
    let h := r.host
    let run ← randomHex 4
    let p2wpkhSender ← h.coreSigner s!"ui-p2wpkh-sender-{run}"
    let tapSender ← h.coreSigner s!"ui-tap-sender-{run}"
    try
      r.launch "peoplesender" [("WINNOW_E2E_SYNC_INTERVAL", "1")]
      createWallet

      step "Set 'Block explorer' to 'Custom' loopback URL 'http://127.0.0.1:1'" do
        openSettings
        scrolled networkExplorerButton
        click "Block explorer"
        see "blockstream.info" (within := 10)
        choose "Custom" from "Block explorer"
        waitFor esploraURLField 10
        enter "http://127.0.0.1:1" into "Esplora-compatible website URL"
        see "Selected: http://127.0.0.1:1" (within := 10)
        backToWalletList

      let (p2wpkhTx, frankAddr, tapTx) ← stepResult "Receive payments totaling '10,500,000 sats' and dismiss the hardware card" do
        let addr1 ← Receive.address
        Receive.close
        -- Explicit P2WPKH ("bech32") coin so spending it reveals frankAddr in the witness
        let frankAddr ← h.wallet #["getnewaddress", "", "bech32"] p2wpkhSender.wallet
        discard <| h.fund frankAddr (3 * funding)
        let tx1 ← h.wallet #["sendtoaddress", addr1, TestKit.Regtest.btc (2 * funding)] p2wpkhSender.wallet
        h.mine 1
        waitForBalance (2 * funding)
        waitFor (historyPayment tx1) 30
        -- 10,000,000 sats crosses the hardware-wallet card threshold; dismiss it
        waitFor dismissHardwareCard 20
        see "Protect it with a Ledger"
        scrolled dismissHardwareCard
        click (Find.id dismissHardwareCard)
        seeNo (Find.id dismissHardwareCard) (within := 10)

        -- Second receive address funded from a Taproot key-path coin (reveals no local funding address)
        let shown ← Receive.address
        click "New address"
        waitUntil 20 "fresh address did not change" do return (← text receiveAddress) != shown
        let addr2 ← text receiveAddress
        Receive.close
        let tapAddr ← h.wallet #["getnewaddress", "", "bech32m"] tapSender.wallet
        discard <| h.fund tapAddr (2 * funding)
        let tx2 ← h.wallet #["sendtoaddress", addr2, TestKit.Regtest.btc recoveryPayment] tapSender.wallet
        h.mine 1
        waitForBalance (2 * funding + recoveryPayment)
        waitFor (historyPayment tx2) 30
        pure (tx1, frankAddr, tx2)

      step "Save 'Bank' from its revealed funding address and see both warnings on 'Review payment'" do
        scrolled (historyPayment p2wpkhTx)
        click (Find.id (historyPayment p2wpkhTx))
        scrolled (.button "Save sender as person")
        click "Save sender as person"
        waitFor (.button frankAddr) 15
        scrolled (.button frankAddr)
        click frankAddr
        waitFor personPayToCaption 15
        scrolled personNameField
        enter "Bank" into "Name"
        scrolled personSaveButton
        isEnabled "Save" (within := 10)
        click "Save"
        seeNo (Find.id personSaveButton) (within := 20)
        waitFor (.button "Send to Bank") 20
        scrolled (.button "Send to Bank")
        click "Send to Bank"
        waitFor amountField 10
        enter (toString payment) into (Find.id amountField)
        scrolled reviewButton
        click "Review payment"
        waitFor sendButton 30
        scrolled (.beginning "This destination was inferred from transaction funding.")
        see "This destination was inferred from transaction funding."
        scrolled (.beginning "This address has been saved for reuse.")
        see "This address has been saved for reuse."
        click (Find.id closeSendButton)
        seeNo (Find.id closeSendButton) (within := 10)
        click Find.back
        waitFor balanceText 10

      step "Exercise 'Find funding addresses with 127.0.0.1' consent, choose 'Bank', then save destinationless 'N'" do
        scrolled (historyPayment tapTx)
        click (Find.id (historyPayment tapTx))
        scrolled (.button "Save sender as person")
        click "Save sender as person"
        waitFor (.button "Find funding addresses with 127.0.0.1") 15
        scrolled (.button "Find funding addresses with 127.0.0.1")
        click "Find funding addresses with 127.0.0.1"
        waitFor (.alert "Cancel") 10
        see "The explorer receives this transaction ID and your IP address"
        click (Find.alert "Cancel")
        waitFor (.button "Find funding addresses with 127.0.0.1") 10
        click "Find funding addresses with 127.0.0.1"
        waitFor (.alert "Look up with 127.0.0.1") 10
        click (Find.alert "Look up with 127.0.0.1")
        isEnabled "Find funding addresses with 127.0.0.1" (within := 20)

        -- Choose already-saved person ("Or choose someone saved" -> chooseSaved)
        scrolled (.button "Bank")
        click "Bank"
        seeNo (Find.id personNameField) (within := 20)
        see "Bank" (within := 20)

        -- Change sender to a new destinationless person so Saved recipients shows "— add destination"
        scrolled (.button "Change sender")
        click "Change sender"
        waitFor personNameField 10
        enter "N" into "Name"
        scrolled personSaveButton
        isEnabled "Save" (within := 10)
        click "Save"
        seeNo (Find.id personSaveButton) (within := 20)
        see "N" (within := 20)
        see "This label has no payment destination."
        backToWalletList

      step "Attach a destination to 'N — add destination', send, save 'Bob', and rename to 'Bob2'" do
        let dest1 ← h.bankAddress
        let dest2 ← h.bankAddress
        click "Send"
        waitFor savedRecipientsButton 10
        click "Saved recipients"
        waitFor (.button "N — add destination") 15
        click "N — add destination"
        waitFor personPastedField 10
        enter dest1 into "Paste an address or card"
        scrolled personSaveButton
        isEnabled "Save" (within := 15)
        click "Save"
        seeNo (Find.id personSaveButton) (within := 20)
        see "N" (within := 20)
        click "Done"
        seeNo (Find.id addPersonToolbarButton) (within := 10)

        -- Type a fresh unsaved address directly into destinationField and send
        waitFor destinationField 10
        enter dest2 into "Bitcoin address"
        enter (toString payment) into (Find.id amountField)
        scrolled reviewButton
        click "Review payment"
        waitFor sendButton 30
        let sentTx ← Send.send h
        h.mine 1
        see "Payment confirmed" (within := 90)
        click "Done"
        seeNo (Find.id closeSendButton) (within := 10)

        -- Open the sent payment (recipient not previously saved -> editRecipient none), save, then rename
        waitFor (historyPayment sentTx) 30
        scrolled (historyPayment sentTx)
        click (Find.id (historyPayment sentTx))
        scrolled (.button "Save recipient")
        click "Save recipient"
        waitFor personNameField 10
        enter "Bob" into "Name"
        scrolled personSaveButton
        click "Save"
        seeNo (Find.id personSaveButton) (within := 20)
        see "Bob" (within := 20)
        scrolled (.button "Rename recipient")
        click "Rename recipient"
        waitFor personNameField 10
        enter "Bob2" into "Name"
        scrolled personSaveButton
        click "Save"
        seeNo (Find.id personSaveButton) (within := 20)
        see "Bob2" (within := 20)
    finally
      h.unload [p2wpkhSender, tapSender]

/-- Cross-device multisig sync changes across two devices sharing `WINNOW_E2E_CLOUD`:
account rename, receive-index raise, Ledger registration sync, partial PSBT draft adoption and
cross-device signature combination, draft discard sync, account removal sync, and signer rename + removal sync. -/
def crossDeviceMultisigChanges : Journey :=
  journey "Cross-device multisig account, draft, and signer sync via iCloud"
    "Two devices share an iCloud directory and verify account rename, receive-index advancement, Ledger registration sync, partial PSBT draft adoption and cross-device signature combination, draft discard sync, account removal sync, and signer rename and removal sync."
    (slug := "crossDeviceMultisigChanges")
  where
    let r ← Run.new "devsync"
    let h := r.host
    let run ← randomHex 4
    let cloud := s!"{h.fixture}/icloud-devsync-{run}"
    IO.FS.createDirAll cloud
    let dev1Entropy ← randomHex 16
    let dev2Entropy ← randomHex 16
    let ledgerEntropy ← randomHex 16
    let peerKey ← h.coreSigner s!"ui-ds-peer-{run}"
    let dropKey ← h.coreSigner s!"ui-ds-drop-{run}"
    let dev2Key ← regtestKeyExpression dev2Entropy
    try
      let (sharedDesc, sharedID, tempID) ← stepResult "First device pairs 'Nano', saves 'Peer' and 'Drop', and creates 'Vault' and 'Temp'" do
        r.launch "devsync1" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_ENTROPY", dev1Entropy),
                             ("WINNOW_E2E_LEDGER", ledgerEntropy), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        createWallet (bluetooth := true)
        Ledger.notNow

        -- Pair Ledger and save two signers (Peer to rename later, Drop to remove later)
        Ledger.pair "Nano"
        for (name, keyExpr) in [("Peer", peerKey.keyExpression), ("Drop", dropKey.keyExpression)] do
          scrolled signersAddKeysButton
          click "Save keys someone sent"
          waitFor signerKeysNameField 10
          enter name into "Name"
          r.paste keyExpr "Paste keys"
          isEnabled "Save" (within := 10)
          click "Save"
          seeNo (Find.id signerKeysNameField) (within := 20)
          waitFor (.button name) 20
          see name (within := 20)
        -- Signers -> Settings -> Multisig accounts
        click Find.back
        waitFor multisigAccountsButton 10
        scrolled multisigAccountsButton
        click "Multisig accounts"
        waitFor multisigBuildButton 10

        -- Create 2-of-3 Vault (Device 1 + Device 2 + Ledger)
        Builder.start
        Builder.name "Vault"
        Builder.addPastedMember r dev2Key
        Builder.addLedgerMember "Nano"
        see "Members · 3" (within := 10)
        click "Create account"
        waitFor multisigBuildLedgerRegistered 60
        scrolled multisigCreatedDescriptor
        let sharedDesc ← text multisigCreatedDescriptor
        expect (sharedDesc.startsWith "tr(") s!"not a descriptor: {sharedDesc}"
        let sharedID := accountID sharedDesc
        -- Create -> Multisig accounts
        click Find.back
        waitFor multisigBuildButton 10

        -- Create empty 2-of-2 Temp (Device 1 + Peer)
        Builder.start
        Builder.name "Temp"
        click "Add a member"
        waitFor (.button "Peer") 10
        click "Peer"
        see "Members · 2" (within := 10)
        let tempDesc ← Builder.create
        let tempID := accountID tempDesc
        waitForCloudBackup h cloud "created"
        pure (sharedDesc, sharedID, tempID)

      step "Second device joins Vault as 'Local' before funding" do
        r.launch "devsync2" [("WINNOW_E2E_ENTROPY", dev2Entropy), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        createWallet
        openMultisigAccounts
        click "Join an account"
        waitFor multisigNameField 10
        enter "Local" into "Name"
        r.paste sharedDesc "Paste"
        waitFor multisigAddPolicy 20
        isEnabled "Save" (within := 10)
        click "Save"
        waitFor (multisigAccount sharedID) 20
        let addr0 ← h.deriveAddress sharedDesc 0
        discard <| h.fund addr0 funding

      let (addrAfterRaise, destination) ← stepResult "First device sees '5,000,000 sats', taps 'New address', and drafts a '1 of 2' spend" do
        r.launch "devsync1" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_CLOUD", cloud),
                             ("WINNOW_E2E_ENTROPY", dev1Entropy), ("WINNOW_E2E_LEDGER", ledgerEntropy),
                             ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        waitFor receiveButton 60
        waitSynced
        waitForBalance funding balanceText
        openAccountRow sharedID
        waitForBalance funding multisigBalance
        let beforeAddr ← Account.receiveAddress
        scrolled multisigNewAddressButton
        click "New address"
        waitUntil 20 "New address did not advance on Device 1" do return (← Account.receiveAddress) != beforeAddr
        let addrAfterRaise ← Account.receiveAddress
        let destination ← h.bankAddress
        sendFromOpenAccount r destination payment "needs 2 of 3"
        Collect.countIs "Signatures" "1 of 2"
        waitForCloudBackup h cloud "draft1"
        pure (addrAfterRaise, destination)

      step "Second device enables iCloud, syncs 'Vault', adopts the draft, and signs to '2 of 2'" do
        r.launch "devsync2" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_CLOUD", cloud),
                             ("WINNOW_E2E_ENTROPY", dev2Entropy), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        waitFor receiveButton 60
        -- Local renames to Vault via DeviceSync.applyAccountChange .rename
        see (Find.id (multisigAccount sharedID)) is "Vault" (within := 90)
        -- Temp arrives under Watching
        waitFor homeWatchingRow 60
        openAccountRow sharedID
        waitForBalance funding multisigBalance
        -- Receive index raised to match Device 1
        see (Find.id multisigReceiveAddress) is addrAfterRaise (within := 30)
        -- Ledger registration synced
        waitFor multisigLedgerFingerprint 20
        -- Draft adopted -> sign to 2 of 2
        waitFor multisigDraftButton 30
        click "Payment awaiting signatures"
        Collect.countIs "Signatures" "1 of 2"
        scrolled multisigSignButton
        isEnabled "Add this phone's signature" (within := 20)
        click "Add this phone's signature"
        Collect.countIs "Signatures" "2 of 2" 60
        waitForCloudBackup h cloud "draft2"

      step "First device combines to '2 of 2', taps 'Discard draft', removes Temp, renames 'Peer2', and removes 'Drop'" do
        r.launch "devsync1" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_CLOUD", cloud),
                             ("WINNOW_E2E_ENTROPY", dev1Entropy), ("WINNOW_E2E_LEDGER", ledgerEntropy),
                             ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        waitFor receiveButton 60
        waitSynced
        openAccountRow sharedID
        waitFor multisigDraftButton 20
        click "Payment awaiting signatures"
        -- DeviceSync.applyAccountChange .combine merges Device 2's signature into Device 1's 1-of-2 draft
        Collect.countIs "Signatures" "2 of 2" 90
        scrolled multisigDiscardDraftButton
        click "Discard draft"
        waitFor multisigConfirmDiscardButton 10
        click (Find.id multisigConfirmDiscardButton)
        see "This account has no payment awaiting signatures." (within := 20)
        backToWalletList

        -- Remove empty Temp
        openAccountRow tempID
        waitFor multisigReceiveAddress 20
        scrolled (.button "Remove account")
        click "Remove account"
        waitFor (.button "Remove") 10
        click "Remove"
        seeNo (Find.id multisigReceiveAddress) (within := 20)
        waitFor settingsButton 20

        -- Rename Peer -> Peer2 and remove Drop
        openSettings
        scrolled signersButton
        click "Hardware wallets and keys"
        waitFor (.button "Peer") 20
        click "Peer"
        waitFor signerNameField 10
        enter "Peer2" into "Name"
        click Find.back
        waitFor (.button "Peer2") 20
        click "Drop"
        waitFor signerRemoveButton 10
        scrolled signerRemoveButton
        click "Remove signer"
        seeNo (Find.button "Drop") (within := 20)
        waitForCloudBackup h cloud "cleanup"

      step "Second device syncs draft discard, Temp removal, and signer 'Peer2'" do
        let _ := destination
        r.launch "devsync2" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_CLOUD", cloud),
                             ("WINNOW_E2E_ENTROPY", dev2Entropy), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        waitFor receiveButton 60
        -- Temp removed -> Watching row disappears
        seeNo (Find.id homeWatchingRow) (within := 90)
        openAccountRow sharedID
        -- Draft discarded -> Send button is back and draft button is gone
        waitFor multisigSendButton 60
        seeNo (Find.id multisigDraftButton) (within := 1)
        backToWalletList
        -- Signer rename & removal synced
        openSettings
        scrolled signersButton
        click "Hardware wallets and keys"
        see "Peer2" (within := 30)
        seeNo (Find.button "Drop") (within := 1)
    finally
      h.unload [peerKey, dropKey]

/-- Watch-only Taproot 2-of-2 controls (recovery-only join warning & descriptor typing, watch-only account
and collection screen via `WINNOW_E2E_CLOUD`, empty & malformed PSBT error handling, typing into PSBT paste
field, combining co-signer PSBTs and broadcasting) plus in-flight multisig spend Rebroadcast and Give up
(`abandonSpend`) with post-mining confirmation. -/
def multisigSpendAndWatchOnlyControls : Journey :=
  journey "Watch-only multisig join warnings, PSBT paste validation, broadcast, and in-flight spend controls"
    "Exercises a recovery-only join warning with descriptor typing, watch-only account arrival via iCloud, empty and malformed PSBT paste errors, combining a co-signer signature to broadcast from a watch-only device, and in-flight Rebroadcast and Give up before on-chain confirmation."
    (slug := "multisigSpendAndWatchOnlyControls")
  where
    let r ← Run.new "mswatchspend"
    let h := r.host
    let run ← randomHex 4
    let coreA ← h.coreSigner s!"ui-wo-a-{run}"
    let coreB ← h.coreSigner s!"ui-wo-b-{run}"
    let cloud := s!"{h.fixture}/icloud-wo-{run}"
    IO.FS.createDirAll cloud
    try
      let (account, psbt1, destination, fee) ← stepResult "First device creates 'Watch', funds '5,000,000 sats', prepares a '1 of 2' PSBT, and taps 'Discard draft'" do
        r.launch "mswatchdev1" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        createWallet
        openMultisigAccounts
        Builder.start
        Builder.name "Watch"
        Builder.addPastedMember r coreA.keyExpression
        see "Members · 2" (within := 10)
        let desc ← Builder.create
        let account := accountID desc
        h.importAccount coreA desc
        Builder.openAccount
        let first ← h.deriveAddress desc 0
        see (Find.id multisigReceiveAddress) is first (within := 20)
        discard <| h.fund first funding
        waitForBalance funding multisigBalance
        -- Build a 1-of-2 PSBT signed by Device 1, capture it, then discard the draft before backing up
        let destination ← h.bankAddress
        sendFromOpenAccount r destination payment "needs 2 of 2"
        Collect.countIs "Signatures" "1 of 2"
        let fee := (← amount multisigFee).getD 0
        expect (fee > 0) "collection screen showed no fee"
        let psbt1 ← Collect.psbt
        scrolled multisigDiscardDraftButton
        click "Discard draft"
        waitFor multisigConfirmDiscardButton 10
        click (Find.id multisigConfirmDiscardButton)
        see "This account has no payment awaiting signatures." (within := 20)
        waitForCloudBackup h cloud "watch"
        pure (account, psbt1, destination, fee)

      step "Second device checks recovery-only join policy '2 of 2' and opens watch-only account" do
        r.launch "mswatchdev2" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_SYNC_INTERVAL", "1")]
        createWallet
        -- Test recovery-only join validation (multisig.setDescriptor + multisigAddRecovery + multisigAddWarning)
        openMultisigAccounts
        click "Join an account"
        waitFor multisigKeyText 10
        let dev2Key ← text multisigKeyText
        let recDesc ← match Winnow.MultisigAccount.makeDescriptor 2 #[coreA.keyExpression, coreB.keyExpression]
            (some (.separateKeys 1 #[dev2Key] 144)) .regtest with
          | .ok d => pure d.serialized
          | .error e => failure s!"could not build recovery-only descriptor: {reprStr e}"
        scrolled multisigDescriptorField
        enter "x" into "Paste the account (tr(…) or wsh(…))"
        r.paste recDesc "Paste"
        see "Policy" is "2 of 2" (within := 20)
        here multisigAddRecovery
        here multisigAddWarning
        see "This phone is not one of the signers."
        backToWalletList

        -- Watch Vault arrives from Device 1 under Watching
        waitFor homeWatchingRow 120
        scrolled homeWatchingRow
        click (Find.id homeWatchingRow)
        waitFor (multisigAccount account) 30
        waitFor (multisigWatchOnly account) 10
        openAccountRow account
        see "Watch-only on this device" (within := 20)
        waitForBalance funding multisigBalance

      let txid ← stepResult "Watch-only device handles PSBT paste errors, combines to '2 of 2', and broadcasts 'Payment sent'" do
        -- Empty clipboard error on account page
        r.clipboard ""
        scrolled multisigPastePSBTButton
        click "Paste a PSBT from a co-signer"
        waitFor multisigPasteError 15
        -- Malformed PSBT error on account page
        r.clipboard "not-a-psbt"
        click "Paste a PSBT from a co-signer"
        waitFor multisigPasteError 15
        -- Valid 1-of-2 PSBT opens the collection screen in watch-only mode
        r.clipboard psbt1
        click "Paste a PSBT from a co-signer"
        waitFor multisigSignatureCount 60
        Collect.countIs "Signatures" "1 of 2"
        scrolled multisigWatchOnlyNote
        see "This device holds none of this account's keys"
        -- Malformed PSBT typed directly into psbtPasteField shows multisigError
        scrolled psbtPasteField
        enter "bad" into "Paste a PSBT (Base64)"
        scrolled addPSBTButton
        click "Combine"
        waitFor multisigError 15
        -- Combine Core A's signature to reach 2 of 2 and broadcast
        let psbt2 ← h.sign coreA psbt1
        Collect.add r psbt2
        Collect.countIs "Signatures" "2 of 2" 30
        scrolled multisigBroadcastButton
        isEnabled "Finalize and broadcast"
        let before ← h.mempool
        click "Finalize and broadcast"
        see "Payment sent" (within := 30)
        let txid ← h.newMempoolTransaction before 30
        see (Find.id "multisigTxid") is txid
        h.expectPays txid destination payment
        pure txid

      step "Tap 'Rebroadcast' and 'Give up on this payment', then verify 'Confirmed' after mining" do
        backToWalletList
        waitFor (historyPayment txid) 30
        scrolled (historyPayment txid)
        see (Find.id (historyStatus txid)) is "Pending"
        click (Find.id (historyPayment txid))
        see (Find.id paymentAccountName) is "Watch" (within := 15)
        scrolled rebroadcastSpendButton
        click "Rebroadcast"
        waitFor abandonSpendButton 15
        scrolled abandonSpendButton
        click "Give up on this payment"
        waitFor abandonConfirmButton 10
        -- iOS 26 renders an anchored action sheet as a popover without a Cancel button (tapping outside dismisses it).
        if ← exists? (.button "Cancel") 1 then
          click "Cancel"
          seeNo (Find.id abandonConfirmButton) (within := 10)
          waitFor abandonSpendButton 10
          click "Give up on this payment"
          waitFor abandonConfirmButton 10
        click (Find.id abandonConfirmButton)
        see "This payment is no longer in the wallet’s history." (within := 20)
        backToWalletList
        -- Coins are free again on the watch-only account page before mining
        waitFor homeWatchingRow 20
        scrolled homeWatchingRow
        click (Find.id homeWatchingRow)
        openAccountRow account
        waitForBalance funding multisigBalance
        -- Mining confirms the broadcast spend anyway; the account picks it up on chain
        h.mine 1
        waitForBalance (funding - payment - fee) multisigBalance
        backToWalletList
        waitFor (historyPayment txid) 60
        scrolled (historyPayment txid)
        see (Find.id (historyStatus txid)) is "Confirmed" (within := 60)
    finally
      h.unload [coreA, coreB]

end WinnowJourneys
