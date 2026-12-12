import LeanNative.Journey
import LeanNative.Journey.English
import WinnowApp.Ids
import WinnowApp.Format
import Journeys.Screens

/-! # Unified multi-profile and multi-device iCloud sync journey -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Two profiles on one device plus cross-device iCloud sync on a second device:
1. Device 1 creates Profile 1, adds Profile 2 via Settings → `Add a profile`, and renames it to `Savings`;
2. Global sync discovers a payment to the inactive Profile 1 while `Savings` stays open at `0 sats`;
3. `Savings` pairs simulated Ledger `Nano X`, builds a 2-of-2 account (`Both wallets`) with Profile 1, funds it,
   and backs up to stand-in iCloud (`WINNOW_E2E_CLOUD`);
4. `Savings` signs a spend (`1 of 2`), switches to Profile 1 to add the second signature (`2 of 2`), and broadcasts;
5. Device 2 launches on the same iCloud with its own fresh seed and automatically lists `Both wallets` under
   `Watching` (watch-only with its confirmed post-spend balance and next address), lists `Nano X` as
   `"Paired on another device."`, and reports reading the other device's backup under `iCloud backup`. -/
def profilesAndDeviceSync : Journey :=
  journey "Two profiles on one device sync globally, co-sign, and follow to a second device via iCloud"
    "A person adds a second profile renamed Savings, verifies global sync credits the inactive first profile, pairs a Ledger and builds a two-of-two account between both profiles, signs across both profiles to broadcast a spend, and launches a second device on the same iCloud to see the account under Watching and the Ledger paired on another device."
    (slug := "profilesAndDeviceSync")
  where
    let r ← Run.new "profiles"
    let h := r.host
    let run ← randomHex 4
    let cloud := s!"{h.fixture}/icloud-profiles-{run}"
    IO.FS.createDirAll cloud
    r.launch "profiles1" [("WINNOW_E2E_CLOUD", cloud), ("WINNOW_E2E_LEDGER", ← randomHex 16)]
    createWallet (bluetooth := true)

    let (firstLabel, firstID, firstReceive, firstKey) ← stepResult "Dismiss nearby Ledger card and inspect first profile's 'Receive' address and 'Join an account' key" do
      Ledger.notNow
      waitFor walletNameButton 10
      let firstLabel ← text walletNameButton
      expect (firstLabel.startsWith "Wallet ") s!"unexpected first profile label: {firstLabel}"
      let firstID := (firstLabel.drop 7).copy
      let firstReceive ← Receive.address
      Receive.close
      openMultisigAccounts
      click (btn "Join an account")
      waitFor multisigKeyText 10
      let key ← text multisigKeyText
      backToWalletList
      pure (firstLabel, firstID, firstReceive, key)

    step "Add a second profile via 'Add a profile', rename it to 'Savings', and verify global sync to the inactive profile" do
      openSettings
      click (btn "Add a profile")
      waitFor cancelAddWalletButton 60
      click (btn "Create new wallet")
      waitFor receiveButton 60
      Profiles.openSheet
      Profiles.rename "Savings"
      see "Savings" (within := 10)
      see "Open" (within := 10)
      see (Find.id (walletRow firstID)) is firstLabel (within := 10)
      checkpoint "50-profiles-renamed" "Profiles sheet shows 'Savings' marked 'Open'"
      click (btn "Done")
      seeNo (Find.id renameWalletButton) (within := 10)
      see (Find.id walletNameButton) is "Savings" (within := 10)

      -- fund inactive Profile 1 while Savings stays open
      let fundingTx ← h.fund firstReceive smallCoin
      let tip ← h.height
      openSettings
      click (btn "Sync")
      let target := s!"block {WinnowApp.groupDigits tip} of {WinnowApp.groupDigits tip}"
      waitUntil 60 s!"Savings did not scan through {target}" (every := 0.25) do
        return (← exists? (.beginning target)) && (← text syncStatus 1) == "Up to date"
      backToWalletList
      waitForBalance 0 balanceText (within := 10)
      Profiles.openSheet
      click (Find.id (walletRow firstID))
      waitFor walletNameButton 30
      see (Find.id walletNameButton) is firstLabel (within := 20)
      waitForBalance smallCoin balanceText (within := 15)
      waitFor (historyPayment fundingTx) 20
      waitSynced
      checkpoint "51-profiles-global-sync" "First profile opens already synced with '3,000,000 sats' and 'Up to date'"
      Profiles.openSheet
      click (btn "Savings")
      waitFor walletNameButton 30
      see (Find.id walletNameButton) is "Savings" (within := 20)

    let (descriptor, account) ← stepResult "Pair 'Nano X', build 'Both wallets' with 'Members · 2', and fund '5,000,000 sats'" do
      Ledger.pair "Nano X"
      backToWalletList
      openMultisigAccounts
      Builder.start
      Builder.name "Both wallets"
      Builder.addPastedMember r firstKey
      see "Members · 2" (within := 10)
      let descriptor ← Builder.create
      let account := accountID descriptor
      Builder.openAccount
      discard <| h.fund (← Account.receiveAddress) funding
      waitForBalance funding multisigBalance
      pure (descriptor, account)

    let postSpendBalance ← stepResult "Start a spend from 'Savings', switch profiles to sign '2 of 2', broadcast, and save iCloud backup" do
      let destination ← h.bankAddress
      Send.fromAccount r account destination payment "needs 2 of 2"
      Collect.countIs "Signatures" "1 of 2"
      let fee := (← amount multisigFee).getD 0
      expect (fee > 0) "the collection step shows no fee"
      click (Find.beginning "Switch to ")
      waitFor (.nav "Awaiting signatures") 60
      waitFor multisigSignButton 60
      isEnabled (btn "Add this phone's signature") (within := 30)
      Collect.countIs "Signatures" "1 of 2"
      click (btn "Add this phone's signature")
      Collect.countIs "Signatures" "2 of 2" 60
      scrolled multisigBroadcastButton
      isEnabled (btn "Finalize and broadcast")
      checkpoint "52-profiles-cosigned" "Awaiting signatures shows 'Signatures' at '2 of 2' after switching profiles to co-sign"
      let before ← h.mempool
      click (btn "Finalize and broadcast")
      let txid ← h.newMempoolTransaction before 30
      h.expectPays txid destination payment
      h.mine 1
      -- switch back to Savings so its iCloud backup captures the updated account state and paired Ledger
      backToWalletList
      Profiles.openSheet
      click (btn "Savings")
      waitFor walletNameButton 30
      see (Find.id walletNameButton) is "Savings" (within := 20)
      openAccountRow account
      let remaining := funding - payment - fee
      waitForBalance remaining multisigBalance
      let marker := s!"{cloud}/seen"
      IO.FS.writeFile marker ""
      h.mine 1
      waitUntil 60 "Savings' iCloud backup was not saved after the spend" (every := 0.25) do savedSince cloud marker
      pure remaining

    step "Launch a second device on the same iCloud and see 'Both wallets' under Watching and 'Nano X' synced" do
      r.launch "profiles2" [("WINNOW_E2E_CLOUD", cloud)]
      createWallet
      waitFor homeWatchingRow 120
      click (Find.id homeWatchingRow)
      waitFor (multisigAccount account) 30
      waitFor (multisigWatchOnly account) 10
      see (Find.id (multisigAccount account)) is "Both wallets"
      checkpoint "53-devices-watching" "Watching list shows 'Both wallets' with 'Watch-only on this device'"
      openAccountRow account
      see "Watch-only on this device" (within := 20)
      waitForBalance postSpendBalance multisigBalance
      see (Find.id multisigReceiveAddress) is (← h.deriveAddress descriptor 1) (within := 20)
      backToWalletList
      openSettings
      click (btn "Hardware wallets and keys")
      waitFor (btn "Nano X") 30
      scrolled (btn "Nano X")
      see "Nano X" (within := 10)
      see "Paired on another device." (within := 10)
      scrolled (.beginning "Paired on another device.")
      checkpoint "54-devices-ledger-sync" "Hardware wallets and keys shows 'Nano X' with 'Paired on another device.'"
      click Find.back
      waitFor networkSyncButton 10
      click (btn "iCloud backup")
      waitFor cloudDevicesNote 10
      scrolled cloudDevicesNote
      seeContains (Find.id cloudDevicesNote) "in step with" (within := 20)
      click (btn "Close")

end WinnowJourneys
