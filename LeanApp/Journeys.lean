import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Wallet.SegwitSpendReview
import Journeys.Screens
import Journeys.Ledger
import Journeys.Cards
import Journeys.SyncProfiles

/-! # The unified UI journeys

Five end-to-end English journeys covering the full user-facing Winnow app — running in the iOS Simulator
(one unsharded CI job via `scripts/journeys`):

1. `walletPaymentsAndPrivacy` — create wallet, receive, send & confirm, relay fee floor + RBF fee bump,
   BIP352 silent payment, Offline + Retry reconnect, Tor-only manual routing via SOCKS5, and mainnet shipped
   census + backup sheets;
2. `multisigAccountsAndRecovery` — 2-of-3 Taproot multisig with timed 1-day recovery spend, followed by
   joining and co-signing a 2-of-3 SegWit v0 multisig account on the same wallet;
3. `ledgerOnboardingSpendAndFirmware` (`Journeys/Ledger.lean`) — nearby Nano X setup, address check, transfer
   and 2-of-2 co-signed spend, plus outdated/unjudged/legacy firmware floor and the six-step Don't panic guide;
4. `personCardsAndRestore` (`Journeys/Cards.lean`) — person card creation, bare-code refusal, two derived
   payments, rotation, and restoring a frozen pre-card iCloud backup to discover and spend both card coins;
5. `profilesAndDeviceSync` (`Journeys/SyncProfiles.lean`) — two profiles with global sync and cross-profile
   co-signing, plus a second device syncing the watched account and paired Ledger via iCloud. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Core wallet, payments, fee floor & RBF bump, silent payment, offline Retry, Tor routing, and mainnet census. -/
def walletPaymentsAndPrivacy : Journey :=
  journey "Create a wallet, send bitcoin, bump fees, pay privately, go offline, and route via Tor"
    "A person creates a wallet, receives 10,000,000 sats, sends and confirms a payment, checks the relay fee floor and RBF-bumps a low-rate send, sends a BIP352 silent payment, recovers from losing peers via Retry, switches to Tor-only manual peer routing, and inspects the bundled mainnet census and backup sheets."
    (slug := "walletPaymentsAndPrivacy")
  where
    let r ← Run.new "wallet"
    let h := r.host
    expect (h.socksGateway != 0) "the fixture has no SOCKS gateway (scripts/ui-fixture start)"
    r.launch "wallet"

    let initialBalance := 2 * funding
    let address ← stepResult "Create wallet via 'Create new wallet', open 'Receive', and fund '10,000,000 sats'" do
      createWallet
      waitSynced
      let address ← Receive.address
      checkpoint "01-receive" "Receive sheet displays 'Receive' and 'New address'"
      Receive.close
      let fundingTx ← h.fund address initialBalance
      waitForBalance initialBalance
      waitFor (historyPayment fundingTx) 20
      waitSynced
      checkpoint "02-home-funded" "Home displays balance '10,000,000 sats' and 'Up to date'"
      pure address

    let destination ← h.bankAddress
    let afterFirstSend ← stepResult "Review and send '1,000,000 sats', confirm 'Payment confirmed', and check Activity" do
      click (btn "Send")
      Send.fill r destination payment
      let fee ← Send.expectReview destination payment
      checkpoint "03-send-review" "Send review displays 'Amount' of '1,000,000 sats' and 'Send payment'"
      let txid ← Send.send h
      h.expectPays txid destination payment
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect (← h.confirmed txid) "the node's wallet has not confirmed the payment"
      checkpoint "04-send-confirmed" "Send receipt displays 'Payment confirmed'"
      click (btn "Done")
      let remaining := initialBalance - payment - fee
      waitForBalance remaining balanceText (within := 60)
      waitFor (historyPayment txid) 20
      checkpoint "05-home-after-send" "Home displays the confirmed spend in 'Activity' beside 'Receive' and 'Send'"
      pure remaining

    let afterBump ← stepResult "Check 'Network floor', send at a low rate, 'Bump fee' via 'Sign & replace', and confirm 'Replaced'" do
      click (btn "Send")
      r.paste destination (btn "Paste")
      enter (toString payment) into (Find.id amountField)
      let floor ← Send.floorMilli
      let shown ← text feeFloorText
      see (lbl "Network floor") is shown
      let under ← Send.override (Send.rateText (floor / 2))
      expectEq "an override under the floor, resolved" under shown
      see (lbl "Resolved rate") is shown
      let low := max 1 ((floor + 999) / 1000)
      let lowResolved ← Send.override (toString low)
      expectEq "the low override, resolved" lowResolved s!"{low} sat/vB"
      see (lbl "Resolved rate") is s!"{low} sat/vB"
      click (btn "Review payment")
      waitFor sendButton 30
      let fee ← Send.expectReview destination payment
      let txid ← Send.send h
      h.expectPays txid destination payment
      expectEq "the fee the node computes" (← h.mempoolFee txid) fee
      let coins := spends (← h.transaction txid)
      expect (!coins.isEmpty) "the payment spends nothing"
      see "Waiting for confirmation" (within := 30)

      backToWalletList
      waitFor (historyPayment txid) 30
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Pending"
      openPayment txid
      Bump.start
      let newFee ← Bump.review (toString (low + 4))
      expect (newFee > fee) s!"replacement fee {newFee} is not above original {fee}"
      checkpoint "06-fee-bump-review" "Bump fee review shows 'Replacement fee' and 'Sign & replace'"
      let replacement ← Bump.replace h
      see "Original marked replaced" (within := 10)
      expectEq "coins the replacement spends" (spends (← h.transaction replacement)) coins
      h.expectPays replacement destination payment
      expectEq "replacement fee as computed by node" (← h.mempoolFee replacement) newFee
      expect (!(← h.mempool).contains txid) "the original is still in the node's mempool"
      click (btn "Done")
      h.mine 1
      let tip ← h.tipTransactions
      expect (tip.contains replacement && !tip.contains txid) "block does not hold replacement alone"
      let height ← h.height
      backToWalletList
      let remaining := afterFirstSend - payment - newFee
      waitForBalance remaining
      scrolled (historyPayment replacement)
      see (Find.id (historyStatus replacement)) is "Confirmed" (within := 60)
      see (Find.id (historyStatus txid)) is "Replaced"
      checkpoint "07-fee-bump-confirmed" "Activity displays the replacement as 'Confirmed' and the original as 'Replaced'"
      openPayment replacement
      scrolled paymentBlock
      see (lbl "Block") is s!"{height}"
      expectEq "replacement fee" (← amount paymentFee) (some newFee)
      backToWalletList
      scrolled (historyPayment txid)
      openPayment txid
      scrolled paymentReplacedBy
      see (lbl "Replaced by") is s!"{String.ofList (replacement.toList.take 8)}…"
      expectEq "original fee" (← amount paymentFee) (some fee)
      backToWalletList
      pure remaining

    let afterSilent ← stepResult "Pay silent payment code '150,000 sats' and confirm 'Paid on chain to'" do
      let code ← h.silentPaymentCode
      expect (code.startsWith "tsp1") s!"not a test-network code: {code}"
      click (btn "Send")
      Send.fill r code silentPayment
      see (Find.id reviewDestination) is code
      see "Silent payment:"
      see (lbl "Amount") is (WinnowApp.satsText silentPayment)
      let fee := (← amount reviewFee).getD 0
      expect (fee > 0) "silent payment review shows no fee"
      let txid ← Send.send h
      let expected ← h.silentPaymentExpectedScript txid
      let some paid := (outputs (← h.transaction txid)).find? (fun o => o.script == expected && o.sats == silentPayment)
        | failure s!"silent payment transaction pays no expected output ({expected})"
      waitFor derivedOutputAddress 20
      scrolled derivedOutputAddress
      see "Paid on chain to"
      see (Find.id derivedOutputAddress) is paid.address
      h.mine 1
      see "Payment confirmed" (within := 90)
      checkpoint "08-silent-confirmed" "Send receipt displays 'Payment confirmed' and 'Paid on chain to'"
      click (btn "Done")
      let remaining := afterBump - silentPayment - fee
      waitForBalance remaining
      pure remaining

    try
      step "Drop networking while backgrounded, see 'Offline', and reconnect via 'Retry' before pool redial" do
        home
        discard <| h.cli #["setnetworkactive", "false"]
        activate
        waitFor homeNetworkWarning 30
        see (Find.id homeNetworkWarning) is "Offline" (within := 12)
        seeNo (Find.id retryPeersButton) (within := 1)
        checkpoint "09-home-offline" "Home displays the 'Offline' network warning"
        discard <| h.cli #["setnetworkactive", "true"]
        click (btn "Offline")
        waitFor (.alert "Network settings") 10
        see "Couldn't reach the Bitcoin network"
        click (Find.alert "Network settings")
        waitFor retryPeersButton 10
        click (btn "Retry")
        see (lbl "Status") is "Up to date" (within := 30)
        -- The pool redials by itself 30 s after the app becomes active, so a connection before then can only come
        -- from Retry. Both times are the app's: a hosted runner has taken 13 s to activate it and 16 s to reach Retry.
        let (after, before) := (← h.journal "wallet").reverse.span fun e =>
          !(e.name == "app.scenePhase" && (e.fields.getObjValAs? String "phase").toOption == some "active")
        let some active := before.head? | failure "the app journaled no return to the foreground"
        let some connected := after.reverse.find? fun e => e.name == "peers.status"
              && (e.fields.getObjValAs? String "connected").toOption.any (· != "0")
          | failure "the app journaled no connection after it returned to the foreground"
        let took := connected.second - active.second
        expect (took < 30) s!"the peer connected {took} s after foreground, too late to distinguish from pool redial"
        seeNo (Find.id retryPeersButton) (within := 1)
        backToWalletList
        see (Find.id syncSummaryText) is "Up to date" (within := 10)
        seeNo (Find.id homeNetworkWarning) (within := 1)
    finally
      discard <| h.cli #["setnetworkactive", "true"]

    step "Switch 'Gateway routing' to 'Manual' with 'Tor peers' only and receive over Tor" do
      let onion := h.onionPeer
      openSettings
      click (btn "Peers and routing")
      -- The rows above the manual peers arrive after the page does (the census line; gateway discovery, which the
      -- reconnect before this step starts again), and each one moves "Remove" after the driver has scrolled to it.
      waitFor censusCatalogText 20
      seeNo "Checking Tailscale gateways…" (within := 30)
      scrolled (btn "Remove")
      click (btn "Remove")
      enter onion into "host:port"
      -- on iOS, pressing Return on manualPeerField already submits addManualPeer and clears the field
      if (← state (btn "Add")).enabled then click (btn "Add")
      choose "Manual" from "Gateway routing"
      turnOn "Tor peers"
      turnOff "Clearnet peers"
      enter s!"127.0.0.1:{h.socksGateway}" into "Tor SOCKS gateway — host:port"
      click (btn "Apply routing")
      checkpoint "10-tor-routing" "Peers and routing shows 'Manual' routing with 'Tor peers' enabled"
      waitUntil 60 "the gateway was never asked for the node's onion name" (every := 0.25) do h.gatewayGave onion
      waitUntil 60 "the peers page shows no Tor peer" (every := 0.5) do
        tap (btn "Refresh")
        if !(← exists? peerNetwork) then return false
        return (← text peerNetwork).startsWith "Tor"
      seePrefix (Find.id peerNetwork) "Tor" (within := 5)
      see (Find.id peerEndpoint) is onion
      backToWalletList
      let tx ← h.fund address recoveryPayment
      waitForBalance (afterSilent + recoveryPayment)
      waitFor (historyPayment tx) 30
      let refused := ((← IO.FS.readFile h.socksLog).splitOn "\n").filter (·.endsWith "refused")
      expect refused.isEmpty s!"the app asked the gateway for clearnet: {refused}"

    step "Verify bundled mainnet census 'Observed' count, app 'Version', and Backup / Multisig entry points" do
      r.launch "census" [("WINNOW_E2E_NETWORK", "mainnet")]
      createWallet
      openSettings
      click (btn "Peers and routing")
      waitFor censusCatalogText 20
      scrolled censusCatalogText
      let line ← text censusCatalogText
      here (.text "^Observed \\d{4}-\\d{2}-\\d{2}: \\d+ candidates\\.$")
      see "Observed"
      let count := ((line.splitOn ": ")[1]?).bind digits
      expect (count.getD 0 > 100) s!"census line: {line}"
      checkpoint "11-settings-census" "Peers and routing shows 'Mainnet peer list' with 'candidates.'"
      click Find.back
      scrolled appVersion
      let shown ← text appVersion
      expect (shown != "Unknown" && (digits shown).isSome && shown.endsWith ")") s!"bundle version: {shown}"
      see (lbl "Version") is shown
      click (btn "Save a backup file")
      waitFor exportExplanation 10
      here (.nav "Backup file")
      checkpoint "12-backup-file-sheet" "Backup file sheet displays 'Backup file' and 'Include recovery phrase'"
      click (btn "Close")
      click (btn "iCloud backup")
      waitFor automaticCloudBackupToggle 10
      checkpoint "13-icloud-sheet" "iCloud backup sheet displays 'Automatic iCloud backup'"
      click (btn "Close")
      click (btn "Multisig accounts")
      waitFor multisigAddButton 10
      see (Find.id multisigAddButton) is "Join an account"
      see (Find.id multisigBuildButton) is "Create an account"
      click (btn "Join an account")
      waitFor (.nav "Join an account") 10

/-- Taproot 2-of-3 multisig with timed 1-day recovery path, followed by joining and co-signing a SegWit v0
2-of-3 multisig account on the same wallet. -/
def multisigAccountsAndRecovery : Journey :=
  journey "Taproot 2-of-3 multisig with timed recovery and SegWit 2-of-3 co-signing"
    "On one wallet, a person builds a two-of-three Taproot multisig account with two Bitcoin Core keys and a one-day recovery path, collects both Core signatures to broadcast a two-signature witness, spends the change alone on the CSV-locked recovery path, and then joins, funds, co-signs, and confirms a SegWit v0 two-of-three account."
    (slug := "multisigAccountsAndRecovery")
  where
    let r ← Run.new "multisig"
    let h := r.host
    let run ← randomHex 4
    let core ← h.coreSigner s!"ui-core-{run}"
    let second ← h.coreSigner s!"ui-core-second-{run}"
    r.launch "multisig"
    createWallet

    let descriptor ← stepResult "Build 'Phone and two Cores' with 'Members · 3' and 'Recovery after a delay'" do
      openMultisigAccounts
      Builder.start
      Builder.name "Phone and two Cores"
      for signer in [core, second] do Builder.addPastedMember r signer.keyExpression
      see "Members · 3" (within := 10)
      see "Any 2 of 3 members spend"
      let proposed ← Builder.turnOnRecovery
      expect (proposed.startsWith "After about 181 days (26,000 blocks)") s!"default delay: {proposed}"
      Builder.setRecoveryDays 1
      checkpoint "20-multisig-build" "Builder shows 'Recovery after a delay' and 'After about 1 days'"
      Builder.create
    let account := accountID descriptor
    h.importAccount core descriptor
    h.importAccount second descriptor

    let fundingTx ← stepResult "Open the account, verify Core's first address, and fund '5,000,000 sats'" do
      Builder.openAccount
      let first ← h.deriveAddress descriptor 0
      see (Find.id multisigReceiveAddress) is first (within := 20)
      let fundingTx ← h.fund first funding
      waitForBalance funding multisigBalance
      checkpoint "21-multisig-funded" "Account page shows policy '2 of 3' and balance '5,000,000 sats'"
      pure fundingTx

    let destination ← h.bankAddress
    let (phoneSigned, fee) ← stepResult "Start a spend from the account and sign to '1 of 2' with broadcast disabled" do
      Send.fromAccount r account destination payment "needs 2 of 3"
      Collect.countIs "Signatures" "1 of 2"
      let fee := (← amount multisigFee).getD 0
      expect (fee > 0) "the collection step shows no fee"
      scrolled multisigBroadcastButton
      isDisabled (btn "Finalize and broadcast")
      let psbt ← Collect.psbt
      checkpoint "22-multisig-collect" "Collect signatures displays 'Finalize and broadcast' and 'PSBT to share'"
      pure (psbt, fee)

    let (txid, spentAt) ← stepResult "Combine both Core PSBTs ('2 of 2', '3 of 2'), broadcast, and confirm in Activity" do
      for (signer, expected) in [(core, "2 of 2"), (second, "3 of 2")] do
        Collect.add r (← h.sign signer phoneSigned)
        Collect.countIs "Signatures" expected 30
      let txid ← Collect.broadcast h
      let input ← h.spendingInput txid
      expectEq "what the spend spends (the funding)" input.txid fundingTx
      expectEq "witness items (three key slots, leaf script, control block)" input.witness.length 5
      expectEq "witness signatures (two 64-byte signatures)" (witnessSizes input.witness 3) [0, 128, 128]
      expectEq "control block hex length" (input.witness.getLast!.length) 130
      h.expectPays txid destination payment
      h.mine 1
      let spentAt ← h.height
      see "Payment confirmed" (within := 90)
      backToWalletList
      waitFor (historyPayment txid) 30
      scrolled (historyPayment txid)
      see (Find.id (paymentAccount txid)) is "Phone and two Cores"
      openAccountRow account
      waitForBalance (funding - payment - fee) multisigBalance
      pure (txid, spentAt)

    step "Background, mine past recovery delay, choose 'Recovery path', and confirm CSV-locked spend" do
      h.unload [core, second]
      let height ← h.height
      if height < spentAt + recoveryBlocks - 1 then
        home
        h.mineElsewhere (spentAt + recoveryBlocks - 1 - height)
        activate
      -- wait for the foregrounded account page to finish restoring before scrolling
      waitFor multisigBalance 20
      scrolled multisigPastePSBTButton
      see "Send from this account"
      see "Paste a PSBT from a co-signer"
      seeNo (Find.id amountField) (within := 1)
      let recoveryDestination ← h.bankAddress
      click (btn "Send from this account")
      waitFor sendSourceNote 10
      choose "Recovery path" from "Spend with"
      waitFor sendRecoveryNote 10
      r.paste recoveryDestination (btn "Paste")
      enter (toString recoveryPayment) into (Find.id amountField)
      waitUntil 120 "the recovery spend was not reviewed" (every := 0.5) do
        if ← exists? sendButton then return true
        let review ← state reviewButton
        if review.present && review.enabled && (← scrollTo reviewButton) then tap reviewButton
        exists? sendButton 0.25
      see (lbl "Spend with") is "Recovery path"
      see (Find.id sendButton) is "Sign and continue"
      click (btn "Sign and continue")
      waitFor multisigRecoverySignatureCount 90
      Collect.countIs "Recovery signatures" "1 of 1" 30
      let recovered ← Collect.broadcast h
      let input ← h.spendingInput recovered
      expectEq "recovery spend input (change)" input.txid txid
      expectEq "recovery input sequence" input.sequence recoveryBlocks
      expectEq "recovery witness items" input.witness.length 5
      expectEq "recovery witness signatures" (witnessSizes input.witness 3) [0, 0, 128]
      expectEq "recovery control block hex length" (input.witness.getLast!.length) 130
      checkpoint "23-multisig-recovered" "Recovery spend receipt displays 'Waiting for confirmation'"
      h.mine 1
      expect ((← h.tipTransactions).contains recovered) "the recovery spend was not mined"
      backToWalletList

    -- SegWit v0 2-of-3 join and co-sign on the same wallet
    let acct ← stepResult "Open 'Join an account' and read \"This phone's key\" for the SegWit descriptor" do
      openMultisigAccounts
      click (btn "Join an account")
      waitFor multisigKeyText 10
      see "This phone's key"
      let phoneKey ← text multisigKeyText
      h.segwitAccount run phoneKey

    try
      let segwitAccount := accountID acct.descriptor
      let (segwitFundTx, coreFee) ← stepResult "Join 'Exchange' with policy '2 of 3', fund '5,000,000 sats', and review Core's PSBT" do
        enter "Exchange" into "Name"
        r.paste acct.descriptor (btn "Paste")
        waitUntil 20 "the pasted account did not validate" do
          if ← exists? multisigAddPolicy 1 then return true
          scrollTo multisigAddPolicy
        scrolled multisigAddPolicy
        see (lbl "Policy") is "2 of 3"
        seeNo (Find.id multisigAddWarning) (within := 1)
        waitUntil 20 "the account's first address did not appear" do
          if ← exists? multisigFirstAddress 1 then return true
          scrollTo multisigFirstAddress
        let expectedAddr ← h.deriveSegwitAddress acct.descriptor 0
        expect (expectedAddr.startsWith "bcrt1q") s!"not a regtest SegWit v0 address: {expectedAddr}"
        see (Find.id multisigFirstAddress) is expectedAddr
        checkpoint "24-segwit-join" "Join an account validates 'Exchange' with policy '2 of 3'"
        isEnabled (btn "Save") (within := 10)
        click (btn "Save")
        openAccountRow segwitAccount
        see (lbl "Policy") is "2 of 3" (within := 20)
        see (Find.id multisigReceiveAddress) is expectedAddr (within := 20)
        scrolled multisigPastePSBTButton
        see "Payments from this account are made by whoever holds its fixed key."
        seeNo (Find.id multisigSendButton) (within := 1)
        let segwitFundTx ← h.fund expectedAddr funding
        scrolled multisigBalance
        waitForBalance funding multisigBalance
        let (psbt, coreFee) ← h.segwitBuildAndSign acct destination payment
        expect (coreFee > 0) "Core returned a zero fee"
        r.clipboard psbt
        click (btn "Paste a PSBT from a co-signer")
        waitFor multisigSignatureCount 60
        Collect.countIs "Signatures" "1 of 2"
        scrolled multisigFee
        expectEq "the reviewed fee (Core's)" (← amount multisigFee) (some coreFee)
        scrolled multisigBroadcastButton
        isDisabled (btn "Finalize and broadcast")
        pure (segwitFundTx, coreFee)

      step "Sign SegWit spend to '2 of 2', broadcast 'Payment sent', and confirm 'Exchange'" do
        click (btn "Add this phone's signature")
        Collect.countIs "Signatures" "2 of 2" 60
        scrolled multisigBroadcastButton
        isEnabled (btn "Finalize and broadcast")
        checkpoint "25-segwit-signed" "Awaiting signatures shows '2 of 2' ready to 'Finalize and broadcast'"
        let before ← h.mempool
        click (btn "Finalize and broadcast")
        see "Payment sent" (within := 30)
        let segwitTx ← h.newMempoolTransaction before 30
        see (Find.id "multisigTxid") is segwitTx
        h.expectPays segwitTx destination payment
        expectEq "the mempool fee" (← h.mempoolFee segwitTx) coreFee
        let input ← h.spendingInput segwitTx
        expectEq "what the spend spends (the funding)" input.txid segwitFundTx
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
        expectEq "the sortedmulti witnessScript bytes" script (Winnow.hex resolved.witnessScript)
        h.mine 1
        expect (← h.confirmed segwitTx) "the node has not confirmed the SegWit spend"
        backToWalletList
        waitFor (historyPayment segwitTx) 60
        scrolled (historyPayment segwitTx)
        see (Find.id (historyStatus segwitTx)) is "Confirmed" (within := 60)
        see (Find.id (paymentAccount segwitTx)) is "Exchange"
    finally
      h.unloadSegwit acct

def all : List Journey :=
  [walletPaymentsAndPrivacy, multisigAccountsAndRecovery, ledgerOnboardingSpendAndFirmware,
   personCardsAndRestore, profilesAndDeviceSync]

end WinnowJourneys

/-- The UI journeys, run against the iOS Simulator via `scripts/journeys`. -/
def main (args : List String) : IO UInt32 :=
  LeanNative.Journey.main WinnowJourneys.all args
