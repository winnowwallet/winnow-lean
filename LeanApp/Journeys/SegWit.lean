import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Wallet.SegwitSpendReview
import WinnowApp.Ids
import Journeys.Screens
import TestKit.Fixtures

/-! # SegWit v0 multisig journey: `wsh(sortedmulti(2, FIXED, phoneKey, otherKey))` -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Joining a SegWit v0 2-of-3 multisig account (`wsh(sortedmulti(2, FIXED, phoneKey, otherKey))`), receiving
bitcoin, reviewing and co-signing Core's pre-signed PSBT (where Core's watch-only wallet builds the spend and
its service wallet signs with the fixed key), verifying the finalized P2WSH witness on the node, and
confirming on both Core and the phone. -/
def segwitMultisigJoinSign : Journey :=
  journey "Join, fund, co-sign, and confirm a SegWit multisig account"
    "A person joins a SegWit two-of-three multisig account from its descriptor, receives bitcoin, reviews and co-signs Core's pre-signed PSBT, finalizes and broadcasts the P2WSH spend, and sees it confirm in Activity."
    (slug := "segwitMultisigJoinSign")
  where
    let r ← Run.new "segwit"
    let h := r.host
    let run ← randomHex 4
    r.launch "segwit"
    createWallet

    let acct ← stepResult "Open 'Join an account' and construct the SegWit multisig descriptor on Core" do
      openMultisigAccounts
      scrolled multisigAddButton
      click "Join an account"
      waitFor multisigKeyText 10
      see "This phone's key"
      let phoneKey ← text multisigKeyText
      h.segwitAccount run phoneKey

    try
      let account := accountID acct.descriptor
      let expectedAddr ← stepResult "Join the 'Exchange' account with policy '2 of 3' and save it" do
        scrolled multisigNameField
        enter "Exchange" into "Name"
        scrolled multisigDescriptorPasteButton
        r.paste acct.descriptor "Paste"
        waitUntil 20 "the pasted account did not validate" do
          if ← exists? multisigAddPolicy 1 then return true
          scrollTo multisigAddPolicy
        scrolled multisigAddPolicy
        see "Policy" is "2 of 3"
        seeNo (Find.id multisigAddWarning) (within := 1)
        waitUntil 20 "the account's first address did not appear" do
          if ← exists? multisigFirstAddress 1 then return true
          scrollTo multisigFirstAddress
        scrolled multisigFirstAddress
        let expectedAddr ← h.deriveSegwitAddress acct.descriptor 0
        expect (expectedAddr.startsWith "bcrt1q") s!"not a regtest SegWit v0 address: {expectedAddr}"
        see (Find.id multisigFirstAddress) is expectedAddr
        checkpoint "80-segwit-join" "Join an account validates 'Exchange' with policy '2 of 3'"
        isEnabled "Save" (within := 10)
        click "Save"
        openAccountRow account
        pure expectedAddr

      let fundingTx ← stepResult "Verify the '2 of 3' account page and fund it to '5,000,000 sats'" do
        see "Policy" is "2 of 3" (within := 20)
        see (Find.id multisigReceiveAddress) is expectedAddr (within := 20)
        scrolled multisigPastePSBTButton
        see "Payments from this account are made by whoever holds its fixed key."
        seeNo (Find.id multisigSendButton) (within := 1)
        let fundingTx ← h.fund expectedAddr funding
        scrolled multisigBalance
        waitForBalance funding multisigBalance
        checkpoint "81-segwit-funded" "Account page shows policy '2 of 3' and balance '5,000,000 sats'"
        pure fundingTx

      let destination ← h.bankAddress
      let coreFee ← stepResult "Paste Core's pre-signed PSBT and review '1 of 2' signatures with broadcast disabled" do
        let (psbt, coreFee) ← h.segwitBuildAndSign acct destination payment
        expect (coreFee > 0) "Core returned a zero fee"
        r.clipboard psbt
        scrolled multisigPastePSBTButton
        click "Paste a PSBT from a co-signer"
        waitFor multisigSignatureCount 60
        Collect.countIs "Signatures" "1 of 2"
        scrolled multisigFee
        expectEq "the reviewed fee (Core's)" (← amount multisigFee) (some coreFee)
        scrolled multisigBroadcastButton
        isDisabled "Finalize and broadcast"
        checkpoint "82-segwit-review" "Awaiting signatures shows '1 of 2' and 'Finalize and broadcast'"
        pure coreFee

      let txid ← stepResult "Sign to reach '2 of 2' and broadcast 'Payment sent' with a SegWit witness" do
        scrolled multisigSignButton
        click "Add this phone's signature"
        Collect.countIs "Signatures" "2 of 2" 60
        scrolled multisigBroadcastButton
        isEnabled "Finalize and broadcast"
        checkpoint "83-segwit-signed" "Awaiting signatures shows '2 of 2' ready to 'Finalize and broadcast'"
        -- from the account's own PSBT collection page (not the Send sheet): shows multisigPaymentSent
        let before ← h.mempool
        click "Finalize and broadcast"
        see "Payment sent" (within := 30)
        let txid ← h.newMempoolTransaction before 30
        see (Find.id "multisigTxid") is txid
        h.expectPays txid destination payment
        expectEq "the mempool fee" (← h.mempoolFee txid) coreFee
        let input ← h.spendingInput txid
        expectEq "what the spend spends (the funding)" input.txid fundingTx
        expectEq "witness items (dummy, two ECDSA signatures, witnessScript)" input.witness.length 4
        expectEq "OP_CHECKMULTISIG dummy" input.witness[0]! ""
        for (label, sig) in [("first ECDSA signature", input.witness[1]!), ("second ECDSA signature", input.witness[2]!)] do
          expect (sig.startsWith "30" && sig.endsWith "01" && sig.length ≥ 136 && sig.length ≤ 148)
            s!"not a DER ECDSA SIGHASH_ALL signature ({label}): {sig}"
        let script := input.witness[3]!
        expect (script.startsWith "5221" && script.endsWith "53ae")
          s!"not a 2-of-3 sortedmulti witnessScript: {script}"
        let acc ← match Winnow.SegwitMultisigAccount.parse acct.descriptor .regtest with
          | .ok a => pure a
          | .error e => failure s!"could not parse SegWit descriptor: {e.name}"
        let resolved ← match acc.resolved 0 0 with
          | .ok res => pure res
          | .error e => failure s!"could not resolve SegWit address 0: {e.name}"
        expectEq "the derived first address" resolved.output.address expectedAddr
        expectEq "the sortedmulti witnessScript bytes" script (Winnow.hex resolved.witnessScript)
        expectEq "the P2WSH scriptPubKey" (← h.scriptPubKey expectedAddr)
          ("0020" ++ Winnow.hex (Winnow.sha256 resolved.witnessScript))
        pure txid

      step "Confirm the 'Exchange' spend in Activity as 'Confirmed'" do
        h.mine 1
        expect (← h.confirmed txid) "the node's wallet has not confirmed the payment"
        expect ((← h.tipTransactions).contains txid) "the spend was not mined in the tip block"
        backToWalletList
        waitFor (historyPayment txid) 60
        scrolled (historyPayment txid)
        see (Find.id (historyStatus txid)) is "Confirmed" (within := 60)
        see (Find.id (paymentAccount txid)) is "Exchange"
        checkpoint "84-segwit-confirmed" "Home shows 'Exchange' under 'Accounts' and the 'Sent' spend in 'Activity'"
        openAccountRow account
        waitForBalance (funding - payment - coreFee) multisigBalance
    finally
      h.unloadSegwit acct

end WinnowJourneys
