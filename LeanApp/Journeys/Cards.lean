import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Wallet.Wallet
import WinnowApp.Ids
import Journeys.Screens

/-! # Person-card journeys: receiving, paying, rotating, spending, and restoring a post-backup card -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- A card for one person (issue #94), end to end between two wallets. Bob makes Dana's address and card on
Receive (no account key, no tweak; shown again, the same card). Dana tests that Send refuses the bare
`twinnowcard1p…` code and directs her to Saved recipients, saves Bob from the card, and pays him twice at two
distinct derived addresses without any address-reuse warning. Bob reopens his persisted wallet, sees both
payments named `"Received from Dana"`, verifies Dana's ordinary address on Receive rotated past both paid
indices to index 2, and spends both card coins back to Core. -/
def cardForOnePerson : Journey :=
  journey "Person card receiving, rotation, spending, and bare-code guidance"
    "Bob creates a person card and ordinary address for Dana on Receive. Dana sees Send block a bare card code with Saved recipients guidance, saves Bob's card, and pays him twice at distinct derived addresses. Bob reopens his wallet, sees both payments labeled Received from Dana, verifies Dana's address rotated, and spends both card coins."
    (slug := "cardForOnePerson")
  where
    let r ← Run.new "card"
    let h := r.host
    let bobEntropy ← randomHex 16
    let secondPayment := payment / 2
    let totalReceived := payment + secondPayment
    r.launch "cardbob" [("WINNOW_E2E_ENTROPY", bobEntropy)]
    createWallet

    let card ← stepResult "Bob creates a card for 'Dana' on 'Receive' and sees the identical card again" do
      let own ← Receive.address
      makeCardFor "Dana"
      let card ← text personCardText
      expect ((card.splitOn "\"payTo\":\"twinnowcard1p").length == 2 && (card.splitOn "tweak").length == 1)
        s!"not a card with a test-network code and no tweak: {card}"
      expect ((card.splitOn "pub").length == 1) s!"the card carries an extended key: {card}"
      -- with it, an ordinary address for a payer that reads no card: the card's first payment, and not the
      -- wallet's own address above
      waitFor personAddressText 30
      let hers ← text personAddressText
      expectEq "Dana's address" hers (← h.cardAddress card 0)
      expect (hers != own) "Dana's address is the wallet's own"
      scrolled personAddressText
      see "An address for Dana"
      checkpoint "70-card-for-dana-address" "Receive shows 'An address for Dana' beside her derived address"
      scrolled personCardText
      scrolled ownNameField
      see "A card for Dana"
      checkpoint "71-card-for-dana-card" "Receive shows 'A card for Dana' with her reusable contact card"
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      -- asked for again, it is the same card
      discard Receive.address
      makeCardFor "Dana"
      see (Find.id personCardText) is card
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      pure card

    let code ← cardCodeOf card
    expect (code.startsWith "twinnowcard1p") s!"not a test-network card code: {code}"
    let address0 ← h.cardAddress card 0
    let address1 ← h.cardAddress card 1
    let address2 ← h.cardAddress card 2
    expect (address0.startsWith "bcrt1p" && address1.startsWith "bcrt1p" && address2.startsWith "bcrt1p" &&
            address0 != address1 && address1 != address2 && address0 != address2)
      s!"the card's derived addresses are not distinct Taproot addresses: {address0}, {address1}, {address2}"

    let (first, second) ← stepResult "Dana sees Send block a bare card code, saves 'Bob', and pays him twice via 'Saved recipients'" do
      r.launch "carddana"
      createWallet
      let danaAddress ← Receive.address
      Receive.close
      discard <| h.fund danaAddress (2 * funding)
      waitForBalance (2 * funding)

      -- pasting the bare twinnowcard1p… code into Send is refused with guidance to Saved recipients
      click "Send"
      r.paste code "Paste"
      enter (toString payment) into (Find.id amountField)
      scrolled reviewButton
      click "Review payment"
      let refusal := Find.beginning "That is a Winnow card. Add it under Saved recipients"
      waitUntil 20 "Send did not refuse the bare card code" do
        if ← exists? refusal 1 then return true
        scrollTo refusal
      see refusal is Winnow.Wallet.cardCodeInSendText
      seeNo (Find.id sendButton) (within := 1)

      -- save Bob from the full card JSON under Saved recipients and pay payment #1
      People.addFromCard r card (name := some "Bob")
      waitFor (.button "Bob") 10
      click "Bob"
      seeNo (Find.id addPersonToolbarButton) (within := 10)
      waitFor (.button "Change") 10
      seeNo refusal (within := 10)
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview address0 payment
      see "Bob"
      seeNo "This address has been saved for reuse" (within := 1)
      checkpoint "72-card-payer-review" "Send review shows recipient 'Bob' for '1,000,000 sats'"
      let first ← Send.send h
      h.expectPays first address0 payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      click "Done"
      seeNo (Find.id closeSendButton) (within := 10)
      waitFor openSendButton 20

      -- pay Bob a second time: derives index 1, distinct from payment #1
      click "Send"
      scrolled savedRecipientsButton
      click "Saved recipients"
      waitFor (.button "Bob") 10
      click "Bob"
      seeNo (Find.id addPersonToolbarButton) (within := 10)
      waitFor (.button "Change") 10
      enter (toString secondPayment) into (Find.id amountField)
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview address1 secondPayment
      seeNo "This address has been saved for reuse" (within := 1)
      let second ← Send.send h
      h.expectPays second address1 secondPayment
      h.mine 1
      see "Payment confirmed" (within := 90)
      click "Done"
      pure (first, second)

    step "Bob reopens his wallet, sees 'Received from Dana', verifies rotated 'Dana' address, and spends both coins" do
      r.launch "cardbob" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", bobEntropy)]
      waitFor receiveButton 60
      waitFor balanceText 30
      waitForBalance totalReceived
      for txid in [first, second] do
        waitFor (historyPayment txid) 30
        scrolled (historyPayment txid)
        see (Find.id (historyPayment txid)) is "Received from Dana" (within := 30)
      checkpoint "73-card-payments-from-dana" "Activity shows 'Received from Dana' with balance '1,500,000 sats'"

      -- Dana's ordinary address on Receive rotated past paid indices 0 and 1 to index 2
      discard Receive.address
      makeCardFor "Dana"
      waitFor personAddressText 30
      scrolled personAddressText
      see (Find.id personAddressText) is address2
      checkpoint "74-card-address-rotated" "Receive shows 'An address for Dana' rotated to her next unpaid address"
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      waitFor openSendButton 20

      -- Bob holds only card coins; sending `payment` (> 1,000,000 with fee) spends both card UTXOs
      let bank ← h.bankAddress
      click "Send"
      Send.fill r bank payment
      let fee ← Send.expectReview bank payment
      let spendTx ← Send.send h
      let spent := spends (← h.transaction spendTx)
      expect (spent.any (·.startsWith s!"{first}:") && spent.any (·.startsWith s!"{second}:"))
        s!"Bob's spend did not spend both card coins ({first}, {second}): {spent}"
      h.expectPays spendTx bank payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect (← h.confirmed spendTx) "the node's wallet has not confirmed Bob's spend of card coins"
      click "Done"
      seeNo (Find.id closeSendButton) (within := 10)
      waitForBalance (totalReceived - payment - fee) balanceText (within := 60)
      waitFor (historyPayment spendTx) 20
      checkpoint "75-card-coins-spent" "Home displays the confirmed spend of the card coins in 'Activity'"

/-- Restoring a pre-card backup from iCloud discovers payments made to a post-backup card and spends them.
Bob backs up to iCloud before issuing any card, freezes automatic backup, issues Dana's card, and receives
funding to it. A fresh device restores that pre-card iCloud backup, discovers the post-backup card payment
through `beginCardRestore` / `finishCardRestore`, and spends it back to Core. -/
def cardRestoreFromBackup : Journey :=
  journey "Restoring a pre-card iCloud backup discovers and spends post-backup card coins"
    "Bob creates a wallet, waits for its pre-card iCloud backup, switches Automatic iCloud backup off, issues Dana's card, and receives funding to it. A fresh device restores the pre-card iCloud backup, discovers the post-backup card coin, and spends it back to Core."
    (slug := "cardRestoreFromBackup")
  where
    let r ← Run.new "cardrestore"
    let h := r.host
    let cloud := s!"{h.fixture}/icloud-cardrestore-{← randomHex 4}"
    IO.FS.createDirAll cloud
    let cloudBackups : IO (List (String × ByteArray)) := do
      let mut out : Array (String × ByteArray) := #[]
      for entry in ← (System.FilePath.mk cloud).readDir do
        if entry.fileName.endsWith ".backup" then
          let id := (entry.fileName.dropEnd ".backup".length).copy
          out := out.push (id, ← IO.FS.readBinFile entry.path)
      return (out.qsort (·.1 < ·.1)).toList

    let (backupID, frozen) ← stepResult "Wait for 'iCloud backup' to report Backed up and turn 'Automatic iCloud backup' to 'Off'" do
      r.launch "cardrestore1" [("WINNOW_E2E_CLOUD", cloud)]
      createWallet
      waitSynced
      waitUntil 60 "the initial iCloud backup was not saved" (every := 0.5) do
        return !(← cloudBackups).isEmpty
      openSettings
      scrolled (.button "iCloud backup")
      click "iCloud backup"
      waitFor automaticCloudBackupToggle 10
      seePrefix "Status" "Backed up" (within := 30)
      turnOff "Automatic iCloud backup"
      see "Status" is "Off" (within := 10)
      click "Close"
      seeNo (Find.id automaticCloudBackupToggle) (within := 10)
      backToWalletList
      let frozen ← cloudBackups
      match frozen with
      | [(id, _)] => pure (id, frozen)
      | _ => failure s!"expected one frozen backup in {cloud}, found {frozen.length}"

    let fundTx ← stepResult "Issue a card for 'Dana' after freezing backup and fund it to '5,000,000 sats'" do
      discard Receive.address
      makeCardFor "Dana"
      let card ← text personCardText
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      let cardAddr ← h.cardAddress card 0
      expect (cardAddr.startsWith "bcrt1p") s!"not a regtest Taproot address: {cardAddr}"
      let fundTx ← h.fund cardAddr funding
      waitForBalance funding
      expect ((← cloudBackups) == frozen) "the frozen iCloud backup changed after automatic backup was turned off"
      pure fundTx

    step "Restore from 'Restore your iCloud wallet', discover '5,000,000 sats', and spend to 'Payment confirmed'" do
      r.launch "cardrestore2" [("WINNOW_E2E_CLOUD", cloud)]
      waitFor restoreCloudBackupButton 60
      click "Restore your iCloud wallet"
      let backupButton : Find := cloudRestoreBackupButton backupID
      waitFor backupButton 30
      seePrefix backupButton "Wallet " (within := 20)
      checkpoint "76-card-restore-icloud" "iCloud restore sheet lists the saved 'Wallet' backup"
      click backupButton
      waitFor (.button "Continue") 90
      click "Continue"
      seeNo (Find.button "Continue") (within := 10)
      waitFor receiveButton 60
      waitFor balanceText 30
      waitForBalance funding balanceText (within := 120)
      waitSynced
      waitFor (historyPayment fundTx) 30
      checkpoint "77-card-restore-found" "Restored wallet shows '5,000,000 sats' and 'Up to date'"

      let destination ← h.bankAddress
      click "Send"
      Send.fill r destination payment
      let fee ← Send.expectReview destination payment
      let spendTx ← Send.send h
      let spent := spends (← h.transaction spendTx)
      expect (spent.any (·.startsWith s!"{fundTx}:"))
        s!"the restored wallet's spend did not spend the post-backup card coin {fundTx}: {spent}"
      h.expectPays spendTx destination payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect (← h.confirmed spendTx) "the node's wallet has not confirmed the restored wallet's spend"
      click "Done"
      seeNo (Find.id closeSendButton) (within := 10)
      waitForBalance (funding - payment - fee) balanceText (within := 60)
      waitFor (historyPayment spendTx) 20
      checkpoint "78-card-restore-spent" "Restored wallet displays the spend in 'Activity' beside 'Receive' and 'Send'"

end WinnowJourneys
