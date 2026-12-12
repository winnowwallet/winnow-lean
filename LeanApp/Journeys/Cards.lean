import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Wallet.Wallet
import WinnowApp.Ids
import Journeys.Screens

/-! # Unified person-card journey: issue, pay twice, rotate, restore pre-card iCloud backup, and spend -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- End-to-end person card lifecycle across Bob, Dana, and a restored device:
1. Bob creates a wallet, waits for its pre-card iCloud backup, freezes `Automatic iCloud backup` off, and creates
   a reusable card and ordinary address for Dana on Receive (verifying determinism when reopened);
2. Dana sees Send refuse a bare `twinnowcard1p…` code with guidance to Saved recipients, saves Bob from the full
   card JSON, and pays him twice at two distinct derived addresses without any reuse warning;
3. Bob reopens his persisted wallet, sees both payments labeled `"Received from Dana"`, and confirms Dana's
   address rotated past indices 0 and 1 to index 2;
4. A fresh device restores Bob's frozen pre-card iCloud backup, discovers both post-backup card coins through
   card-restore scanning, and spends both card UTXOs back to Core. -/
def personCardsAndRestore : Journey :=
  journey "Person cards: create, pay twice, rotate, restore from pre-card iCloud backup, and spend"
    "Bob freezes a pre-card iCloud backup and creates a card for Dana. Dana sees Send block a bare card code, saves Bob, and pays him twice at distinct addresses. Bob confirms Received from Dana labels and rotation, and a fresh device restores the pre-card iCloud backup to recover and spend both card coins."
    (slug := "personCardsAndRestore")
  where
    let r ← Run.new "card"
    let h := r.host
    let bobEntropy ← randomHex 16
    let secondPayment := payment / 2
    let totalReceived := payment + secondPayment
    let cloud := s!"{h.fixture}/icloud-cards-{← randomHex 4}"
    IO.FS.createDirAll cloud
    let cloudBackups : IO (List (String × ByteArray)) := do
      let mut out : Array (String × ByteArray) := #[]
      for entry in ← (System.FilePath.mk cloud).readDir do
        if entry.fileName.endsWith ".backup" then
          let id := (entry.fileName.dropEnd ".backup".length).copy
          out := out.push (id, ← IO.FS.readBinFile entry.path)
      return (out.qsort (·.1 < ·.1)).toList

    let (backupID, frozen, card) ← stepResult "Bob freezes his pre-card 'iCloud backup' and creates a card for 'Dana'" do
      r.launch "cardbob" [("WINNOW_E2E_ENTROPY", bobEntropy), ("WINNOW_E2E_CLOUD", cloud)]
      createWallet
      waitSynced
      waitUntil 60 "Bob's pre-card iCloud backup was not saved" (every := 0.25) do
        return !(← cloudBackups).isEmpty
      openSettings
      click (btn "iCloud backup")
      waitFor automaticCloudBackupToggle 10
      seePrefix (lbl "Status") "Backed up" (within := 30)
      turnOff "Automatic iCloud backup"
      see (lbl "Status") is "Off" (within := 10)
      click (btn "Close")
      seeNo (Find.id automaticCloudBackupToggle) (within := 10)
      backToWalletList
      let frozen ← cloudBackups
      let backupID ← match frozen with
        | [(id, _)] => pure id
        | _ => failure s!"expected one frozen backup in {cloud}, found {frozen.length}"

      let own ← Receive.address
      makeCardFor "Dana"
      let card ← text personCardText
      expect ((card.splitOn "\"payTo\":\"twinnowcard1p").length == 2 && (card.splitOn "tweak").length == 1)
        s!"not a card with a test-network code and no tweak: {card}"
      expect ((card.splitOn "pub").length == 1) s!"the card carries an extended key: {card}"
      waitFor personAddressText 30
      let hers ← text personAddressText
      expectEq "Dana's address" hers (← h.cardAddress card 0)
      expect (hers != own) "Dana's address is the wallet's own"
      scrolled personCardText
      see "A card for Dana"
      checkpoint "40-card-for-dana" "Receive shows 'card for Dana' and 'If Dana uses Winnow'"
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      -- asked again, the exact same card is returned
      discard Receive.address
      makeCardFor "Dana"
      see (Find.id personCardText) is card
      Receive.close
      seeNo (Find.id closeReceiveButton) (within := 10)
      pure (backupID, frozen, card)

    let code ← cardCodeOf card
    expect (code.startsWith "twinnowcard1p") s!"not a test-network card code: {code}"
    let address0 ← h.cardAddress card 0
    let address1 ← h.cardAddress card 1
    let address2 ← h.cardAddress card 2
    expect (address0.startsWith "bcrt1p" && address1.startsWith "bcrt1p" && address2.startsWith "bcrt1p" &&
            address0 != address1 && address1 != address2 && address0 != address2)
      s!"the card's derived addresses are not distinct Taproot addresses: {address0}, {address1}, {address2}"

    let (first, second) ← stepResult "Dana sees Send refuse the bare card code, saves 'Bob', and pays him twice" do
      r.launch "carddana"
      createWallet
      let danaAddress ← Receive.address
      Receive.close
      discard <| h.fund danaAddress (2 * funding)
      waitForBalance (2 * funding)

      click (btn "Send")
      r.paste code (btn "Paste")
      enter (toString payment) into (Find.id amountField)
      click (btn "Review payment")
      let refusal := Find.beginning "That is a Winnow card. Add it under Saved recipients"
      waitUntil 20 "Send did not refuse the bare card code" do
        if ← exists? refusal 1 then return true
        scrollTo refusal
      see refusal is Winnow.Wallet.cardCodeInSendText
      seeNo (Find.id sendButton) (within := 1)

      People.addFromCard r card (name := some "Bob")
      waitFor (btn "Bob") 10
      click (btn "Bob")
      seeNo (Find.id addPersonToolbarButton) (within := 10)
      waitFor (btn "Change") 10
      seeNo refusal (within := 10)
      click (btn "Review payment")
      waitFor sendButton 30
      discard <| Send.expectReview address0 payment
      see "Bob"
      seeNo "This address has been saved for reuse" (within := 1)
      checkpoint "41-card-payer-review" "Send review shows recipient 'Bob' for '1,000,000 sats'"
      let first ← Send.send h
      h.expectPays first address0 payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      click (btn "Done")
      seeNo (Find.id closeSendButton) (within := 10)

      -- second payment derives index 1, distinct from payment #1
      click (btn "Send")
      click (btn "Saved recipients")
      waitFor (btn "Bob") 10
      click (btn "Bob")
      seeNo (Find.id addPersonToolbarButton) (within := 10)
      waitFor (btn "Change") 10
      enter (toString secondPayment) into (Find.id amountField)
      click (btn "Review payment")
      waitFor sendButton 30
      discard <| Send.expectReview address1 secondPayment
      seeNo "This address has been saved for reuse" (within := 1)
      let second ← Send.send h
      h.expectPays second address1 secondPayment
      h.mine 1
      see "Payment confirmed" (within := 90)
      click (btn "Done")
      pure (first, second)

    step "Bob reopens his wallet, sees 'Received from Dana' for both payments, and sees Dana's rotated address" do
      r.launch "cardbob" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", bobEntropy), ("WINNOW_E2E_CLOUD", cloud)]
      waitFor receiveButton 60
      waitForBalance totalReceived
      for txid in [first, second] do
        waitFor (historyPayment txid) 30
        scrolled (historyPayment txid)
        see (Find.id (historyPayment txid)) is "Received from Dana" (within := 30)
      checkpoint "42-card-received" "Activity shows 'Received' and 'from Dana' with balance '1,500,000 sats'"
      discard Receive.address
      makeCardFor "Dana"
      waitFor personAddressText 30
      scrolled personAddressText
      see (Find.id personAddressText) is address2
      Receive.close
      expect ((← cloudBackups) == frozen) "Bob's frozen pre-card iCloud backup changed while automatic backup was off"

    step "Fresh device restores Bob's pre-card iCloud backup, discovers '1,500,000 sats', and spends both card coins" do
      r.launch "cardrestore" [("WINNOW_E2E_CLOUD", cloud)]
      waitFor restoreCloudBackupButton 60
      click (btn "Restore your iCloud wallet")
      let backupButton : Find := cloudRestoreBackupButton backupID
      waitFor backupButton 30
      seePrefix backupButton "Wallet " (within := 20)
      checkpoint "43-card-restore-icloud" "iCloud restore sheet lists the saved 'Wallet' backup"
      click backupButton
      waitFor (btn "Continue") 90
      click (btn "Continue")
      seeNo (btn "Continue") (within := 10)
      waitFor receiveButton 60
      waitForBalance totalReceived balanceText (within := 120)
      waitSynced
      waitFor (historyPayment first) 30
      waitFor (historyPayment second) 30
      checkpoint "44-card-restore-found" "Restored wallet shows '1,500,000 sats' and 'Up to date'"

      -- sending `payment` (1,000,000 sats + fee > 1,000,000) spends both recovered card coins
      let destination ← h.bankAddress
      click (btn "Send")
      Send.fill r destination payment
      let fee ← Send.expectReview destination payment
      let spendTx ← Send.send h
      let spent := spends (← h.transaction spendTx)
      expect (spent.any (·.startsWith s!"{first}:") && spent.any (·.startsWith s!"{second}:"))
        s!"restored wallet's spend did not spend both post-backup card coins ({first}, {second}): {spent}"
      h.expectPays spendTx destination payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect (← h.confirmed spendTx) "the node has not confirmed the restored wallet's spend"
      click (btn "Done")
      seeNo (Find.id closeSendButton) (within := 10)
      waitForBalance (totalReceived - payment - fee) balanceText (within := 60)
      waitFor (historyPayment spendTx) 20
      checkpoint "45-card-coins-spent" "Restored wallet displays the confirmed spend in 'Activity'"

end WinnowJourneys
