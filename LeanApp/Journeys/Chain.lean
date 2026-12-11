import LeanNative.Journey
import LeanNative.Journey.English
import Journeys.Screens

/-! # Journeys in which the chain changes under the wallet

The fixture's node can take a block back (`invalidateblock`) and mine a longer chain without it, as a reorganisation
does on mainnet: the wallet must follow the chain with the most work, and what the lost block confirmed is
unconfirmed again until a block of the new chain takes it. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- The node takes back its tip and mines `blocks` empty blocks on the block before it (the mempool's transactions
left out, the one the tip confirmed among them): a longer chain without that tip. -/
def Host.reorganise (h : Host) (blocks : Nat := 2) : IO Unit := do
  let tip ← h.cli #["getbestblockhash"]
  discard <| h.cli #["invalidateblock", tip]
  let address ← h.bankAddress
  for _ in [0:blocks] do discard <| h.cli #["generateblock", address, "[]"]
  h.waitFilterIndex

/-- A payment confirmed, then its block replaced by a longer chain without it: Activity shows it pending again,
the wallet keeps it (its coins stay spent, its change unconfirmed), and when a block of the new chain takes it,
it is confirmed in that block. -/
def reorgBackToPending : Journey :=
  journey "Chain reorganization returns a confirmed payment to pending and reconfirms it"
    "A confirmed payment loses its block to a longer regtest chain, returns to Pending in Activity while keeping its spend, and confirms again once mined on the new chain."
    (slug := "reorgBackToPending")
  where
    let r ← Run.new "reorg"
    let h := r.host
    r.launch "reorg"
    createWallet

    step "Fund the wallet to '5,000,000 sats' on regtest" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding

    let destination ← h.bankAddress
    let (txid, fee) ← stepResult "Send '1,000,000 sats' and verify the payment shows 'Confirmed'" do
      click "Send"
      Send.fill r destination payment
      let fee ← Send.expectReview destination payment
      let txid ← Send.send h
      h.mine 1
      see "Payment confirmed" (within := 90)
      click "Done"
      backToWalletList
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Confirmed" (within := 60)
      pure (txid, fee)

    step "Reorganize the chain so Activity shows 'Pending' and preserves the post-spend balance" do
      let before ← h.height
      h.reorganise 2
      expect (!(← h.confirmed txid)) "the node still has the payment confirmed"
      expectEq "the node's height after the reorganisation" (← h.height) (before + 1)
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Pending" (within := 90)
      checkpoint "80-reorg-pending" "Activity shows the reorganized payment as 'Pending'"
      -- while the wallet scans the new chain the home may show less: once it has, the payment is still spent
      let start ← IO.monoMsNow
      waitForBalance (funding - payment - fee)
      log s!"the balance was back {(← IO.monoMsNow) - start} ms after the payment showed pending"

    step "Mine a block on the new chain so the payment returns to 'Confirmed' with its updated 'Block'" do
      h.mine 1
      let height ← h.height
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Confirmed" (within := 90)
      click (Find.id (historyPayment txid))
      scrolled paymentBlock
      see "Block" is s!"{height}"
      checkpoint "81-reorg-confirmed-again" "Payment detail shows 'Confirmed' under 'Block'"

end WinnowJourneys
