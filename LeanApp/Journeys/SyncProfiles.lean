import LeanNative.Journey
import LeanNative.Journey.English
import WinnowApp.Ids
import WinnowApp.Format
import Journeys.Screens

/-! # Multi-device sync and multi-profile journeys -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- An account and a paired Ledger follow a person from one device to another. Two launches with two seeds are the two
devices, and a directory both are given stands in for their iCloud (`WINNOW_E2E_CLOUD`; test mode has no iCloud
otherwise). The first pairs a simulated Ledger, builds a 2-of-2 with a Core key, is paid, and saves its backup. The
second, a different wallet with no Ledger attached, is told nothing: it lists the account by itself under Watching, with
the balance its own scan confirms and the next address Core derives, says it only watches since its wallet holds none of
the account's keys, lists the paired Ledger as paired on another device, and confirms reading the other device's backup
under iCloud backup. -/
def accountFollowsDevices : Journey :=
  journey "Multisig account and paired Ledger sync across two devices via iCloud"
    "One device pairs a simulated Ledger, builds and funds a two-of-two multisig account with a Core key, and backs up to iCloud. A second device on the same iCloud automatically lists the account under Watching with its balance and next address, marks the Ledger as paired on another device, and reports reading the other device's backup."
    (slug := "accountFollowsDevices")
  where
    let r ← Run.new "devices"
    let h := r.host
    let run ← randomHex 4
    let core ← h.coreSigner s!"ui-core-devices-{run}"
    let cloud := s!"{h.fixture}/icloud-{run}"
    IO.FS.createDirAll cloud
    r.launch "devicesfirst" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_LEDGER", ← randomHex 16)]
    createWallet (bluetooth := true)

    step "Allow Bluetooth and tap 'Not now' on the nearby Ledger card" do
      Ledger.notNow

    step "Pair a Ledger named 'Nano X' in 'Hardware wallets and keys'" do
      Ledger.pair "Nano X"
      backToWalletList

    let descriptor ← stepResult "Create the 'Phone and Core' account with 'Members · 2'" do
      openMultisigAccounts
      Builder.start
      Builder.name "Phone and Core"
      Builder.addPastedMember r core.keyExpression
      see "Members · 2" (within := 10)
      Builder.create
    let account := accountID descriptor
    h.importAccount core descriptor

    step "Fund the account to '5,000,000 sats' and save the first device's iCloud backup" do
      Builder.openAccount
      let first ← h.deriveAddress descriptor 0
      see (Find.id multisigReceiveAddress) is first (within := 20)
      discard <| h.fund first funding
      waitForBalance funding multisigBalance
      let marker := s!"{cloud}/seen"
      IO.FS.writeFile marker ""
      -- if the scheduled backup already wrote the funded state just before `marker` was touched, one more block
      -- advances `lastKnownHeight` and guarantees a fresh backup digest after `marker` without moving index 1
      h.mine 1
      waitUntil 60 "the first device's backup was not saved after the payment" (every := 0.5) do savedSince cloud marker
      checkpoint "85-devices-first" "First device shows policy '2 of 2' and balance '5,000,000 sats'"

    step "Launch a second device on the same iCloud and see 'Phone and Core' under Watching" do
      r.launch "devicessecond" [("WINNOW_E2E_CLOUD", cloud)]
      createWallet
      waitFor homeWatchingRow 120
      scrolled homeWatchingRow
      click (Find.id homeWatchingRow)
      waitFor (multisigAccount account) 30
      waitFor (multisigWatchOnly account) 10
      see (Find.id (multisigAccount account)) is "Phone and Core"
      checkpoint "86-devices-second-watching" "Watching list shows 'Phone' with 'Watch-only on this device' and '5,000,000 sats'"

    step "Open the watched account showing 'Watch-only on this device' and '5,000,000 sats'" do
      openAccountRow account
      see "Watch-only on this device" (within := 20)
      waitForBalance funding multisigBalance
      see (Find.id multisigReceiveAddress) is (← h.deriveAddress descriptor 1) (within := 20)
      checkpoint "87-devices-watch-only" "Account page shows 'Watch-only on this device' and balance '5,000,000 sats'"

    step "Confirm 'Nano X' shows 'Paired on another device.' and 'iCloud backup' confirms reading it" do
      backToWalletList
      openSettings
      scrolled signersButton
      click "Hardware wallets and keys"
      waitFor (.button "Nano X") 30
      scrolled (.button "Nano X")
      see "Nano X" (within := 10)
      see "Paired on another device." (within := 10)
      scrolled (.beginning "Paired on another device.")
      checkpoint "88-devices-ledger-sync" "Hardware wallets and keys shows 'Nano X' with 'Paired on another device.'"
      click Find.back
      waitFor networkSyncButton 10
      scrolled (.button "iCloud backup")
      click "iCloud backup"
      waitFor cloudDevicesNote 10
      scrolled cloudDevicesNote
      seeContains (Find.id cloudDevicesNote) "in step with 1 backup" (within := 20)
      click "Close"
      h.unload [core]

/-- Two profiles on one device. Settings → Profiles adds a second beside the first, through the onboarding there already
is, and Home's profile pill renames it to Savings. Global sync scans for every profile on the device: a payment to the
inactive first profile arrives while Savings stays open and is already there when the first profile is opened. Savings
then builds a 2-of-2 of itself and the first; the node pays it; a payment from it is signed by the profile that is open
and then, with a button and a device check of its own, by the other profile kept on the device; and the node takes a
witness with both signatures. No other device takes part. -/
def twoWalletsOneDevice : Journey :=
  journey "Two profiles on one device sync globally and co-sign a shared account"
    "A person adds a second profile beside the first, renames it to Savings, verifies global sync discovers a payment to the inactive first profile, builds a two-of-two multisig account between both profiles, signs from Savings, switches to the first profile to add the second signature, and broadcasts the spend."
    (slug := "twoWalletsOneDevice")
  where
    let r ← Run.new "wallets"
    let h := r.host
    r.launch "wallets"
    createWallet

    let (firstLabel, firstID, firstReceive, firstKey) ← stepResult "Inspect the first profile's 'Receive' address and 'Join an account' key" do
      waitFor walletNameButton 10
      let firstLabel ← text walletNameButton
      expect (firstLabel.startsWith "Wallet ") s!"unexpected first profile label: {firstLabel}"
      let firstID := (firstLabel.drop 7).copy
      let firstReceive ← Receive.address
      Receive.close
      openMultisigAccounts
      click "Join an account"
      waitFor multisigKeyText 10
      let key ← text multisigKeyText
      backToWalletList
      pure (firstLabel, firstID, firstReceive, key)

    step "Add a second profile via 'Add a profile' and 'Create new wallet'" do
      openSettings
      scrolled addWalletButton
      checkpoint "90-profiles-one" "Settings displays 'Add a profile' and 'Rename this profile'"
      click "Add a profile"
      waitFor cancelAddWalletButton 60
      checkpoint "91-profiles-add" "Add profile onboarding offers 'Create new wallet' and 'Cancel'"
      click "Create new wallet"
      waitFor receiveButton 60
      waitFor balanceText 30

    step "Rename the second profile to 'Savings' and verify it shows 'Open'" do
      Profiles.openSheet
      Profiles.rename "Savings"
      see "Savings" (within := 10)
      see "Open" (within := 10)
      see (Find.id (walletRow firstID)) is firstLabel (within := 10)
      checkpoint "92-profiles-two-renamed" "Profiles sheet shows 'Savings' marked 'Open'"
      click "Done"
      seeNo (Find.id renameWalletButton) (within := 10)
      see (Find.id walletNameButton) is "Savings" (within := 10)

    step "Global sync credits '3,000,000 sats' to the inactive first profile while 'Savings' stays at '0 sats'" do
      let fundingTx ← h.fund firstReceive smallCoin
      let tip ← h.height
      openSettings
      click "Sync"
      let target := s!"block {WinnowApp.groupDigits tip} of {WinnowApp.groupDigits tip}"
      waitUntil 60 s!"Savings did not scan through {target}" (every := 0.5) do
        return (← exists? (.beginning target)) && (← text syncStatus 1) == "Up to date"
      -- back through Settings to Home (Sync shows balanceText too, so not backToWalletList)
      for _ in [0:4] do
        if ← exists? settingsButton then break
        tap .back
        pause 0.5
      waitFor settingsButton 10
      waitForBalance 0 balanceText (within := 10)
      Profiles.openSheet
      scrolled (walletRow firstID)
      click (Find.id (walletRow firstID))
      waitFor walletNameButton 30
      see (Find.id walletNameButton) is firstLabel (within := 20)
      waitForBalance smallCoin balanceText (within := 15)
      waitFor (historyPayment fundingTx) 20
      waitSynced
      checkpoint "93-profiles-inactive-funded" "First profile opens already synced with '3,000,000 sats' and 'Up to date'"
      Profiles.openSheet
      scrolled (.button "Savings")
      click "Savings"
      waitFor walletNameButton 30
      see (Find.id walletNameButton) is "Savings" (within := 20)
      waitFor balanceText 30

    let descriptor ← stepResult "Build the 'Both wallets' account with 'Members · 2'" do
      openMultisigAccounts
      Builder.start
      Builder.name "Both wallets"
      Builder.addPastedMember r firstKey
      see "Members · 2" (within := 10)
      Builder.create
    let account := accountID descriptor

    step "Open the shared account and fund it to '5,000,000 sats'" do
      Builder.openAccount
      discard <| h.fund (← Account.receiveAddress) funding
      waitForBalance funding multisigBalance

    let destination ← h.bankAddress
    step "Start a spend from the shared account and sign to '1 of 2'" do
      Send.fromAccount r account destination payment "needs 2 of 2"
      Collect.countIs "Signatures" "1 of 2"
      checkpoint "94-profiles-one-signature" "Collect signatures shows '1 of 2' signatures after the first profile signs"

    step "Switch profiles and add the second signature to reach '2 of 2'" do
      scrolled (.beginning "Switch to ")
      click (Find.beginning "Switch to ")
      waitFor (.nav "Awaiting signatures") 60
      waitFor multisigSignButton 60
      isEnabled "Add this phone's signature" (within := 30)
      Collect.countIs "Signatures" "1 of 2"
      checkpoint "95-profiles-switched" "Awaiting signatures shows '1 of 2' with \"Add this phone's signature\" ready"
      click "Add this phone's signature"
      Collect.countIs "Signatures" "2 of 2" 60
      checkpoint "96-profiles-two-signatures" "Awaiting signatures shows '2 of 2' ready to 'Finalize and broadcast'"

    step "Tap 'Finalize and broadcast' and verify the node receives the payment" do
      -- from the payment's own page (the Send sheet that began it was the other profile's)
      scrolled multisigBroadcastButton
      let before ← h.mempool
      click "Finalize and broadcast"
      let txid ← h.newMempoolTransaction before 30
      h.expectPays txid destination payment

end WinnowJourneys
