import LeanNative.Journey
import LeanNative.Journey.Wire
import LeanNative.Journey.English
import WinnowApp.Main
import Journeys.Screens
import Journeys.Cards
import Journeys.SegWit
import Journeys.SyncProfiles
import Journeys.Tags
import Journeys.Failures
import Journeys.Routing
import Journeys.Chain
import Journeys.Controls
import Journeys.Lifecycle

/-! # The UI journeys

Twenty-eight journeys of the app in the simulator (or headless, against the app itself) against the regtest node
`backend-test --fixture` left running (scripts/ui-fixture). Each journey is written in `LeanNative.Journey.English`
as a story with named English steps (`Journeys/Screens.lean`), visible-English UI actions, visual QA checkpoints,
and Bitcoin Core host assertions (`Journeys/Host.lean`). Each journey launches the app in test mode with a fresh
random seed, so a reused node never shows an earlier run's coins. `scripts/journeys` runs them in the simulator and
`scripts/journeys --wire` runs all 28 headlessly with `--spec` and `journey-qa --backend heuristic`. The
screenshots' names are the website's (ci.yml's journey-media). -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Create a wallet, receive from the node, send to it and see the payment confirm. -/
def createReceiveSendConfirm : Journey :=
  journey "Create a wallet, receive bitcoin, send back, and confirm"
    "A person creates a new wallet, receives 5,000,000 sats from the regtest node, sends 1,000,000 sats back after reviewing the payment, and watches the payment confirm on both sides."
    (slug := "createReceiveSendConfirm")
  where
    let r ← Run.new "journey"
    let h := r.host
    let destination ← h.bankAddress
    r.clipboard destination
    r.launch "journey"

    let address ← stepResult "Create a wallet via 'Create new wallet', sync to 'Up to date', and open 'Receive'" do
      createWallet
      -- Initial sync removes the status banner and moves Receive; let that layout settle before tapping.
      waitSynced
      let address ← Receive.address
      checkpoint "03-receive" "Receive sheet displays 'Receive' and 'New address'"
      Receive.close
      pure address

    step "Receive funding from the node to reach '5,000,000 sats' and 'Up to date'" do
      let fundingTx ← h.fund address funding
      waitForBalance funding
      waitFor (historyPayment fundingTx) 20
      waitSynced
      themedCheckpoint "04-home-funded" "Home displays balance '5,000,000 sats' and 'Up to date'"

    let (txid, fee) ← stepResult "Review and send '1,000,000 sats' via 'Send payment'" do
      click "Send"
      Send.fill r destination payment
      let fee ← Send.expectReview destination payment
      themedCheckpoint "05-send-review" "Send review displays 'Amount' of '1,000,000 sats' and 'Send payment'"
      let txid ← Send.send h
      h.expectPays txid destination payment
      pure (txid, fee)

    step "Mine a block and see 'Payment confirmed' and the updated balance on Home" do
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect (← h.confirmed txid) "the node's wallet has not confirmed the payment"
      checkpoint "06-send-confirmed" "Send receipt displays 'Payment confirmed'"
      click "Done"
      waitForBalance (funding - payment - fee) balanceText (within := 60)
      waitFor (historyPayment txid) 20
      checkpoint "07-home-after-send" "Home displays the confirmed spend in 'Activity' beside 'Receive' and 'Send'"

/-- A 2-of-3 Taproot multisig account between the phone and two Bitcoin Core wallets, with a recovery path
letting any one of them spend a coin after a day, built in the app's own builder from members: its first
address must be Core's; the payment starts from Send with the account as its source, "Sign and continue" signs
it here, each Core wallet signs its copy with its own libsecp256k1, the phone combines both (three signatures
where two are needed), finalizes and broadcasts, and Core must accept a witness carrying exactly two; the
Transactions list shows the spend once, named with the account. Then, past the delay, the phone alone spends
the change on the recovery path (Send from this account, "Spend with" the recovery path), and Core accepts the
CSV-locked witness. -/
def multisigTwoOfThreeWithRecovery : Journey :=
  journey "Two-of-three Taproot multisig with timed recovery path"
    "A person builds a two-of-three Taproot multisig account with two Bitcoin Core keys and a one-day recovery path, funds it, collects signatures from both Core wallets to broadcast a two-signature witness, waits past the recovery delay with Core unloaded, and spends the change alone on the recovery path."
    (slug := "multisigTwoOfThreeWithRecovery")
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
      see "2 of 3: any 2 of the 3 keys sign a spend." (within := 10)
      let proposed ← Builder.turnOnRecovery
      expect (proposed.startsWith "After about 181 days (26,000 blocks)") s!"the default delay: {proposed}"
      Builder.setRecoveryDays 1
      checkpoint "10-multisig-build" "Builder shows 'Any 2 of 3 members', 'Recovery after a delay', and 'After about 1 days'"
      Builder.create
    let account := accountID descriptor
    h.importAccount core descriptor
    h.importAccount second descriptor

    let fundingTx ← stepResult "Open the account, verify its first address, and fund to '5,000,000 sats'" do
      Builder.openAccount
      let first ← h.deriveAddress descriptor 0
      see (Find.id multisigReceiveAddress) is first (within := 20)
      let fundingTx ← h.fund first funding
      waitForBalance funding multisigBalance
      checkpoint "11-multisig-funded" "Account page shows policy '2 of 3' and balance '5,000,000 sats'"
      pure fundingTx

    let destination ← h.bankAddress
    let (phoneSigned, fee) ← stepResult "Start a spend from the account and sign to '1 of 2' with broadcast disabled" do
      Send.fromAccount r account destination payment "needs 2 of 3"
      Collect.countIs "Signatures" "1 of 2"
      let fee := (← amount multisigFee).getD 0
      expect (fee > 0) "the collection step shows no fee"
      scrolled multisigBroadcastButton
      isDisabled "Finalize and broadcast"
      let psbt ← Collect.psbt
      scrolled (.text "^Check this payment$")
      themedCheckpoint "12-multisig-one-signature" "Collect signatures shows 'Signatures', '1,000,000 sats', and 'Finalize and broadcast'"
      pure (psbt, fee)

    step "Combine both Core PSBTs to reach '2 of 2' and '3 of 2'" do
      for (signer, expected) in [(core, "2 of 2"), (second, "3 of 2")] do
        Collect.add r (← h.sign signer phoneSigned)
        Collect.countIs "Signatures" expected 30

    let (txid, spentAt) ← stepResult "Broadcast via 'Finalize and broadcast' and confirm 'Payment confirmed'" do
      let txid ← Collect.broadcast h
      let input ← h.spendingInput txid
      expectEq "what the spend spends (the funding)" input.txid fundingTx
      expectEq "witness items (three key slots, the leaf script and the control block)" input.witness.length 5
      expectEq "the witness's signatures (exactly two of 64 bytes)" (witnessSizes input.witness 3) [0, 128, 128]
      expectEq "the control block's hex length" (input.witness.getLast!.length) 130
      h.expectPays txid destination payment
      checkpoint "13-multisig-sent" "Send receipt shows 'Waiting for confirmation' after broadcast"
      h.mine 1
      let spentAt ← h.height
      see "Payment confirmed" (within := 90)
      pure (txid, spentAt)

    step "Verify Activity names 'Phone and two Cores' and check the post-spend balance" do
      backToWalletList
      waitFor (historyPayment txid) 30
      scrolled (historyPayment txid)
      see (Find.id (paymentAccount txid)) is "Phone and two Cores"
      checkpoint "13b-multisig-transactions" "Activity displays the spend labeled 'Phone and two Cores'"
      openAccountRow account
      waitForBalance (funding - payment - fee) multisigBalance

    step "Background via 'home', mine past the recovery delay, and foreground via 'activate'" do
      -- the app is in the background while the node mines
      h.unload [core, second]
      let height ← h.height
      if height < spentAt + recoveryBlocks - 1 then
        home
        h.mineElsewhere (spentAt + recoveryBlocks - 1 - height)
        activate

    step "Inspect the account page offering 'Send from this account' and 'Paste a PSBT from a co-signer'" do
      scrolled multisigPastePSBTButton
      see "Send from this account"
      see "Paste a PSBT from a co-signer"
      seeNo (Find.id amountField) (within := 1)
      themedCheckpoint "13a-account-page" "Account page offers 'Send from this account' and 'Paste a PSBT from a co-signer'"
        (scrolled multisigBalance)
      scrolled (.button "Remove account")
      checkpoint "13a-account-page-share" "Account page displays 'Share with co-signers'"

    let recoveryDestination ← h.bankAddress
    step "Choose 'Recovery path' from 'Spend with' and sign to '1 of 1'" do
      click "Send from this account"
      waitFor sendSourceNote 10
      choose "Recovery path" from "Spend with"
      waitFor sendRecoveryNote 10
      checkpoint "13c-send-recovery-path" "Send form shows 'Recovery path' selected under 'Spend with'"
      r.paste recoveryDestination "Paste"
      enter (toString recoveryPayment) into (Find.id amountField)
      -- the phone may not have seen the last blocks yet: review until the coin unlocks
      waitUntil 120 "the recovery spend was not reviewed" (every := 1) do
        if ← exists? sendButton then return true
        let review ← state reviewButton
        if review.present && review.enabled && (← scrollTo reviewButton) then tap reviewButton
        exists? sendButton 0.5
      see "Spend with" is "Recovery path"
      scrolled sendButton
      see (Find.id sendButton) is "Sign and continue"
      click "Sign and continue"
      -- Sign and continue signed every leaf this phone is on: the recovery leaf's one signature is in
      waitFor multisigRecoverySignatureCount 90
      Collect.countIs "Recovery signatures" "1 of 1" 30

    step "Tap 'Finalize and broadcast' for the CSV-locked recovery spend and mine it" do
      let recovered ← Collect.broadcast h
      let input ← h.spendingInput recovered
      expectEq "what the recovery spend spends (the change)" input.txid txid
      expectEq "the recovery input's sequence" input.sequence recoveryBlocks
      expectEq "witness items (one signature, two empty slots, the leaf and its control block)" input.witness.length 5
      expectEq "the witness's signatures" (witnessSizes input.witness 3) [0, 0, 128]
      expectEq "the control block's hex length" (input.witness.getLast!.length) 130
      themedCheckpoint "14-multisig-recovered" "Recovery spend receipt displays 'Waiting for confirmation'"
      h.mine 1
      expect ((← h.tipTransactions).contains recovered) "the recovery spend was not mined"

/-- A 2-of-2 between the phone and a Ledger, with test mode's simulated Ledger (`WINNOW_E2E_LEDGER`, the Lean
device behind the app's real APDU program): pair it under Settings → Security → Hardware wallets and keys
(its key filed, nothing registered), build the account with it as a member (the Ledger registers it), have it derive the receive
address, which must also be Core's, fund the account from the wallet (one Transactions row, a transfer), pay
from it in Send (Sign and continue, then the Ledger in the collection step), and Core must accept a
witness carrying both signatures; the receipt sees it confirm and Activity shows it once, named with the
account. The nearby card the simulated Ledger brings is answered Not now: this journey pairs by hand. -/
def ledgerPairVerifySpend : Journey :=
  journey "Pair a Ledger, verify address, transfer funds, and co-sign a two-of-two spend"
    "A person dismisses the nearby Ledger card to pair manually under Hardware wallets and keys, creates a two-of-two account registered on the Ledger, verifies the first receive address on the Ledger, transfers funds from the wallet, signs with both the phone and Ledger, and confirms the spend."
    (slug := "ledgerPairVerifySpend")
  where
    let r ← Run.new "ledger"
    let h := r.host
    r.launch "ledger" [("WINNOW_E2E_LEDGER", ← randomHex 16)]
    createWallet (bluetooth := true)

    step "Allow Bluetooth and tap 'Not now' on the nearby Ledger card" do
      Ledger.notNow

    step "Fund the wallet to '10,000,000 sats' on regtest" do
      let walletAddress ← Receive.address
      Receive.close
      discard <| h.fund walletAddress (2 * funding)
      waitForBalance (2 * funding)

    step "Pair a Ledger named 'Nano X' in 'Hardware wallets and keys'" do
      Ledger.pair "Nano X"
      checkpoint "19-signers-paired" "Hardware wallets and keys lists paired Ledger 'Nano X'"

    let descriptor ← stepResult "Create 'Ledger savings' with 'Members · 2' and verify 'Approved on Nano X.'" do
      backToWalletList
      openMultisigAccounts
      Builder.start
      Builder.name "Ledger savings"
      Builder.addLedgerMember "Nano X"
      see "Members · 2" (within := 10)
      click "Create account"
      see "Approved on Nano X." (within := 60)
      scrolled multisigCreatedDescriptor
      text multisigCreatedDescriptor
    let account := accountID descriptor

    let address ← stepResult "Verify 'Policy' is '2 of 2' and confirm address via 'Verify on Ledger'" do
      Builder.openAccount
      see "Policy" is "2 of 2" (within := 20)
      let address ← Account.receiveAddress
      let verified ← Ledger.verifyAddress
      expect (verified.startsWith "The Ledger derived this same address.") verified
      see "The Ledger derived this same address."
      -- the page shares its descriptor rather than printing it; the builder showed the same one
      scrolled multisigShareButton
      expectEq "the account's first address (Core's)" (← h.deriveAddress descriptor 0) address
      checkpoint "20-ledger-verified" "Account page shows 'Verify on Ledger' and 'The Ledger derived this same address.'"
      pure address

    let fundingTx ← stepResult "Transfer '5,000,000 sats' to the account and see 'Moved to Ledger savings'" do
      backToWalletList
      click "Send"
      click (Find.id sendFromWallet)
      Send.fill r address funding
      let fundingTx ← Send.send h
      h.mine 1
      see "Payment confirmed" (within := 90)
      backToWalletList
      waitFor (historyPayment fundingTx) 30
      scrolled (historyPayment fundingTx)
      see (Find.id (historyPayment fundingTx)) is "Moved to Ledger savings" (within := 30)
      checkpoint "20b-ledger-transfer-row" "Activity displays the transfer row 'Moved to' and '5,000,000 sats'"
      openAccountRow account
      waitForBalance funding multisigBalance
      pure fundingTx

    let destination ← h.bankAddress
    step "Sign from the phone to '1 of 2', then tap 'Sign with Ledger' to reach '2 of 2'" do
      Send.fromAccount r account destination payment "needs 2 of 2"
      Collect.countIs "Signatures" "1 of 2"
      click "Sign with Ledger"
      Collect.countIs "Signatures" "2 of 2"
      checkpoint "21-ledger-signed" "Collect signatures shows '2 of 2' after signing with the Ledger"

    let txid ← stepResult "Tap 'Finalize and broadcast' and confirm 'Payment confirmed' on both sides" do
      let txid ← Collect.broadcast h
      let input ← h.spendingInput txid
      expectEq "what the spend spends (the transfer)" input.txid fundingTx
      expectEq "witness items (two signatures, the leaf script and the control block)" input.witness.length 4
      expectEq "the phone's and the Ledger's signatures" (witnessSizes input.witness 2) [128, 128]
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect ((← h.tipTransactions).contains txid) "the payment was not mined"
      checkpoint "22-ledger-confirmed" "Send receipt displays 'Payment confirmed'"
      pure txid

    step "Verify confirmed Activity row names 'Ledger savings'" do
      backToWalletList
      waitFor (historyPayment txid) 60
      scrolled (historyPayment txid)
      see (Find.id (paymentAccount txid)) is "Ledger savings"
      checkpoint "23-ledger-transactions" "Home displays 'Ledger' under 'Accounts' and the confirmed 'Sent' spend in 'Activity'"

/-- From the Ledger nearby card to a verified 2-of-2 (#97): onboarding ends with the Bluetooth card, and test
mode's simulated Ledger (`WINNOW_E2E_LEDGER`) advertising brings the card over the home. Set up pairs it,
creates the 2-of-2 of this phone and the Ledger, registers it on the Ledger and has the Ledger show the
account's first receive address, which the phone shows to compare; They match opens the account, whose receive
address it is: the node pays it and the account sees the coin. With a Ledger paired, no card comes again. -/
def ledgerCardTwoOfTwo : Journey :=
  journey "Set up a verified two-of-two Ledger account from the nearby card"
    "After enabling Bluetooth on onboarding, a nearby simulated Ledger presents a setup card over Home. Set up pairs the Ledger, builds and registers a two-of-two account, compares the first receive address on both screens, opens the funded account, and keeps the nearby card dismissed afterward."
    (slug := "ledgerCardTwoOfTwo")
  where
    let r ← Run.new "ledgercard"
    let h := r.host
    r.launch "ledgercard" [("WINNOW_E2E_LEDGER", ← randomHex 16)]
    createWallet (bluetooth := true)

    step "Tap 'Continue' on Bluetooth onboarding and see 'Ledger Nano X nearby.' over Home" do
      checkpoint "24-bluetooth-card" "Bluetooth card displays 'Find your Ledger nearby' and 'Continue'"
      click "Continue"
      waitFor ledgerNearbyCard 30
      see "Ledger Nano X nearby."
      see "Not now"
      themedCheckpoint "25-ledger-nearby" "Nearby card displays 'Ledger Nano X nearby.' with 'Set up' and 'Not now'"

    let address ← stepResult "Tap 'Set up' and 'Continue' until 'Compare the addresses' shows the Taproot address" do
      click "Set up"
      waitFor ledgerSetupStartButton 10
      click "Continue"
      see "Compare the addresses" (within := 90)
      let address ← text ledgerSetupAddress
      expect (address.startsWith "bcrt1p") s!"not a regtest Taproot address: {address}"
      checkpoint "26-ledger-compare" "Ledger setup displays 'Compare the addresses' and 'They match'"
      pure address

    step "Tap 'They match', verify 'Policy' is '2 of 2', and fund to '5,000,000 sats'" do
      click "They match"
      see "Policy" is "2 of 2" (within := 20)
      see (Find.id multisigReceiveAddress) is address (within := 20)
      discard <| h.fund address funding
      waitForBalance funding multisigBalance
      checkpoint "27-ledger-account" "Account page displays policy '2 of 2' and balance '5,000,000 sats'"

    step "Return to Home and confirm 'ledgerNearbyCard' stays dismissed once paired" do
      backToWalletList
      pause 3
      seeNo (Find.id ledgerNearbyCard) (within := 1)

/-- The census list the build ships (the app's manifest bundles build/census/peers.json): Settings → Network →
Peers and routing on mainnet shows its date and count, not the sentence for a build without one; About shows
the version on the build's own bundle (in a simulator; headless there is no bundle, and it says Unknown); then
the plain texts (PORT.md, deliberate departures): Settings' Backup section, the backup file sheet, the iCloud sheet,
Settings → Security → Multisig accounts and Join. -/
def shippedCensus : Journey :=
  journey "Shipped mainnet census, app version, backup sheets, and multisig entry points"
    "Launched on mainnet, Winnow displays the bundled peer census date and candidate count, the bundle version under About, the Save a backup file and iCloud backup sheets under Backup, and Create an account and Join an account under Multisig accounts."
    (slug := "shippedCensus")
  where
    let r ← Run.new "census"
    r.launch "census" [("WINNOW_E2E_NETWORK", "mainnet")]
    createWallet

    step "Open 'Peers and routing' on mainnet and verify the shipped census 'Observed' count" do
      openSettings
      scrolled networkPeersButton
      click "Peers and routing"
      waitFor censusCatalogText 20
      scrolled censusCatalogText
      let line ← text censusCatalogText
      here (.text "^Observed \\d{4}-\\d{2}-\\d{2}: \\d+ candidates\\.$")
      see "Observed"
      let count := ((line.splitOn ": ")[1]?).bind digits
      expect (count.getD 0 > 100) s!"census line: {line}"
      themedCheckpoint "30-settings-census" "Peers and routing shows 'Mainnet peer list' with 'candidates.'"
      click Find.back

    step "Inspect 'Version' under About in Settings" do
      scrolled appVersion
      let shown ← text appVersion
      -- headless, the app is the journeys' own executable, with no Info.plist beside it: nothing to read
      if (← IO.getEnv "LEANNATIVE_DRIVER") == some "wire" then see "Version" is "Unknown"
      else
        expect (shown != "Unknown" && (digits shown).isSome && shown.endsWith ")") s!"the version in a bundle: {shown}"
        see "Version" is shown

    step "Open 'Save a backup file' and 'iCloud backup' sheets from Settings" do
      waitFor exportBundleButton 10
      scrolled exportBundleButton
      see (Find.id exportBundleButton) is "Save a backup file"
      here cloudBackupRowStatus
      checkpoint "31-settings-backup" "Settings Backup section shows 'Save a backup file' and 'iCloud backup'"
      click "Save a backup file"
      waitFor exportExplanation 10
      here (.nav "Backup file")
      checkpoint "32-backup-file-sheet" "Backup file sheet displays 'Backup file' and 'Include recovery phrase'"
      click "Close"
      waitFor exportBundleButton 10
      scrolled (.button "iCloud backup")
      click "iCloud backup"
      waitFor automaticCloudBackupToggle 10
      themedCheckpoint "33-icloud-sheet" "iCloud backup sheet displays 'Automatic iCloud backup'"
      click "Close"

    step "Open 'Multisig accounts' and verify 'Join an account' and 'Create an account'" do
      scrolled multisigAccountsButton
      click "Multisig accounts"
      waitFor multisigAddButton 10
      scrolled multisigAddButton
      see (Find.id multisigAddButton) is "Join an account"
      see (Find.id multisigBuildButton) is "Create an account"
      checkpoint "34-wallet-multisig" "Multisig accounts displays 'Create an account' and 'Join an account'"
      click "Join an account"
      waitFor (.nav "Join an account") 10
      checkpoint "35-join" "Join an account displays 'Join an account' and \"This phone's key\""

/-- Pays a BIP352 silent payment code. Core has no BIP352, so the receiver is backend-test's, written from the
BIP's receiving side: the transaction the node accepts must pay the one output that receiver finds, the review
must say the address is derived, and the receipt must show that output's address. -/
def silentPaymentSend : Journey :=
  journey "Send a silent payment and verify the derived on-chain output"
    "A person funds a wallet and pays a test-network silent payment code. The review displays the silent-payment derivation note, the transaction pays the exact output script the receiver computes, and the receipt displays the derived output address and confirms."
    (slug := "silentPaymentSend")
  where
    let r ← Run.new "silent"
    let h := r.host
    let code ← h.silentPaymentCode
    expect (code.startsWith "tsp1") s!"not a test-network code: {code}"
    r.launch "silent"
    createWallet

    step "Fund the wallet to '5,000,000 sats' on regtest" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding

    let txid ← stepResult "Review '150,000 sats' to the silent payment code with the 'Silent payment:' note and send" do
      click "Send"
      Send.fill r code silentPayment
      see (Find.id reviewDestination) is code
      see "Silent payment:"
      see "Amount" is (WinnowApp.satsText silentPayment)
      checkpoint "40-silent-review" "Send review shows '150,000 sats' with 'Silent payment:' note"
      Send.send h

    step "Verify 'Paid on chain to' shows the derived address and reaches 'Payment confirmed'" do
      let expected ← h.silentPaymentExpectedScript txid
      let some paid := (outputs (← h.transaction txid)).find? (fun o => o.script == expected && o.sats == silentPayment)
        | failure s!"the transaction pays no output the code's holder would find ({expected})"
      waitFor derivedOutputAddress 20
      scrolled derivedOutputAddress
      see "Paid on chain to"
      see (Find.id derivedOutputAddress) is paid.address
      h.mine 1
      see "Payment confirmed" (within := 90)
      checkpoint "41-silent-confirmed" "Send receipt displays 'Payment confirmed' and 'Paid on chain to'"

/-- A payment sent at a low rate, then replaced with a higher fee from its payment screen (Bump fee). Before it,
Send's folded Fee against the node: the Network floor is the node's BIP133 feefilter, and an override under it
resolves to the floor. Core checks the replacement: it spends exactly the original's coins, pays the same amount
to the same address with a higher fee, takes the original's place in the mempool, and is the one that confirms.
Activity then shows the replacement confirmed and the original replaced, and their payment screens the block,
each one's fee and what replaced the original. -/
def feeBumpReplaceConfirm : Journey :=
  journey "Relay fee floor, low-rate send, RBF fee bump, and replacement confirmation"
    "A person inspects Send's relay fee floor, sends at a low feerate, bumps the unconfirmed payment from its detail screen at a higher rate, and verifies Core and Activity confirm the replacement while marking the original Replaced."
    (slug := "feeBumpReplaceConfirm")
  where
    let r ← Run.new "feebump"
    let h := r.host
    -- headless, this run's wallet secret is behind the person's presence, as the app's is outside test mode, and
    -- its device check is on: creating, sending and bumping each read the secret under the authentication they ask
    -- for, and the fake shell refuses a read without one as a device does. Not in a simulator: there the device
    -- check is a system sheet that no driver answers, and the Keychain does not enforce an access control anyway
    let headless := (← IO.getEnv "LEANNATIVE_DRIVER") == some "wire"
    r.launch "feebump" (if headless then [("WINNOW_E2E_DEVICE_AUTH", "1"), ("WINNOW_E2E_KEYCHAIN_PROTECTION", "1")] else [])
    createWallet

    step "Fund the wallet to '5,000,000 sats' on regtest" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding

    let destination ← h.bankAddress
    let low ← stepResult "Check 'Network floor' and verify fee overrides resolve in 'Resolved rate'" do
      click "Send"
      r.paste destination "Paste"
      enter (toString payment) into (Find.id amountField)
      let floor ← Send.floorMilli
      let shown ← text feeFloorText
      see "Network floor" is shown
      let under ← Send.override (Send.rateText (floor / 2))
      expectEq "an override under the floor, resolved" under shown
      see "Resolved rate" is shown
      -- a whole rate at or above the floor: the lowest Winnow would send at that the node relays
      let low := max 1 ((floor + 999) / 1000)
      let lowResolved ← Send.override (toString low)
      expectEq "the low override, resolved" lowResolved s!"{low} sat/vB"
      see "Resolved rate" is s!"{low} sat/vB"
      pure low

    let (txid, fee, coins) ← stepResult "Send '1,000,000 sats' at the low rate and wait for 'Waiting for confirmation'" do
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      let fee ← Send.expectReview destination payment
      let txid ← Send.send h
      h.expectPays txid destination payment
      expectEq "the fee the node computes" (← h.mempoolFee txid) fee
      let coins := spends (← h.transaction txid)
      expect (!coins.isEmpty) "the payment spends nothing"
      see "Waiting for confirmation" (within := 30)
      pure (txid, fee, coins)

    let (replacement, newFee) ← stepResult "Open the 'Pending' payment, tap 'Bump fee', review replacement, and 'Sign & replace'" do
      backToWalletList
      waitFor (historyPayment txid) 30
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Pending"
      click (Find.id (historyPayment txid))
      Bump.start
      let newFee ← Bump.review (toString (low + 4))
      expect (newFee > fee) s!"the replacement's fee {newFee} is not above the original's {fee}"
      checkpoint "50-fee-bump-review" "Bump fee review shows 'Replacement fee' and 'Sign & replace'"
      let replacement ← Bump.replace h
      pure (replacement, newFee)

    step "Verify Core's mempool holds the replacement with 'Original marked replaced' on screen" do
      see "Original marked replaced" (within := 10)
      expectEq "the coins the replacement spends" (spends (← h.transaction replacement)) coins
      h.expectPays replacement destination payment
      expectEq "the replacement's fee, as the node computes it" (← h.mempoolFee replacement) newFee
      expect (!(← h.mempool).contains txid) "the original is still in the node's mempool"

    step "Mine the replacement and confirm 'Confirmed' and 'Replaced' rows with 'Block' and 'Replaced by'" do
      click "Done"
      h.mine 1
      let tip ← h.tipTransactions
      expect (tip.contains replacement) "the block does not have the replacement"
      expect (!tip.contains txid) "the block has the original"
      let height ← h.height
      backToWalletList
      waitForBalance (funding - payment - newFee)
      scrolled (historyPayment replacement)
      see (Find.id (historyStatus replacement)) is "Confirmed" (within := 60)
      see (Find.id (historyStatus txid)) is "Replaced"
      checkpoint "51-fee-bump-confirmed" "Activity displays the replacement as 'Confirmed' and the original as 'Replaced'"
      click (Find.id (historyPayment replacement))
      scrolled paymentBlock
      see "Block" is s!"{height}"
      expectEq "the replacement's fee" (← amount paymentFee) (some newFee)
      backToWalletList
      scrolled (historyPayment txid)
      click (Find.id (historyPayment txid))
      scrolled paymentReplacedBy
      see "Replaced by" is s!"{String.ofList (replacement.toList.take 8)}…"
      expectEq "the original's fee" (← amount paymentFee) (some fee)

/-- The same recovery phrase on another device spends the phone's coins, twice. A review whose coin has gone
fails when the owner signs, on the Send screen, which can then be used again. A payment whose coin the node has
already seen spent goes out and the node refuses it, which it never tells a peer: the phone finds out from the
block that confirms the other spend. When that spend took only one of the payment's two coins, the other comes
back and can be spent. -/
def spentElsewhere : Journey :=
  journey "Coins spent elsewhere fail stale reviews, mark conflicts replaced, and free unspent coins"
    "Another wallet holding the same recovery phrase spends coins before signing and before confirmation. Winnow stops signing a stale review, detects an unconfirmed conflict once mined and marks it Replaced, and restores an unspent second coin so the phone can still spend it."
    (slug := "spentElsewhere")
  where
    let r ← Run.new "elsewhere"
    let h := r.host
    let entropy ← randomHex 16
    let other := s!"elsewhere-{← randomHex 4}"
    let some seed := Winnow.Wire.dataOfHex? entropy | failure "the entropy is not hex"
    h.samePhrase other seed
    r.launch "elsewhere" [("WINNOW_E2E_ENTROPY", entropy)]
    createWallet

    let address ← stepResult "Fund the wallet to '5,000,000 sats' on regtest" do
      let address ← Receive.address
      Receive.close
      discard <| h.fund address funding
      waitForBalance funding
      pure address

    let destination ← h.bankAddress
    step "Spend the reviewed coin elsewhere and verify 'Send payment' reports changed coins" do
      click "Send"
      r.paste destination "Paste"
      enter (toString payment) into (Find.id amountField)
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview destination payment
      -- a low rate: the phone's next fee comes from this block
      discard <| h.sweep other destination 2
      h.mine 1
      discard <| h.fund address (2 * funding)
      Send.waitForReviewBalance (2 * funding)
      scrolled sendButton
      click "Send payment"
      see "The available coins, fee, or change changed" (within := 30)

    let refused ← stepResult "Tap 'Edit payment', send against a higher-fee conflict, and observe 'Waiting for confirmation'" do
      scrolled (.button "Edit payment")
      click "Edit payment"
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview destination payment
      -- well over the rate the phone reviewed: a lower one its payment would replace
      let winner ← h.sweep other destination 100
      scrolled sendButton
      click "Send payment"
      see "Waiting for confirmation" (within := 30)
      scrolled (.text "^Transaction details")
      click (Find.text "^Transaction details")
      let txid ← Send.relayedTxid
      let mempool ← h.mempool
      expect (!mempool.contains txid) "the node took the payment"
      expect (mempool.contains winner) "the node dropped the other spend"
      pure (txid, winner)

    step "Mine the conflict so the receipt shows 'Replaced' and Activity marks the payment 'Replaced'" do
      let (txid, winner) := refused
      h.mine 1
      let tip ← h.tipTransactions
      expect (tip.contains winner) "the block does not have the other spend"
      expect (!tip.contains txid) "the block has the refused payment"
      see (Find.id broadcastReplaced) is "Replaced" (within := 60)
      seeNo (Find.id broadcastPending) (within := 1)
      backToWalletList
      waitForBalance 0
      scrolled (historyPayment txid)
      see (Find.id (historyStatus txid)) is "Replaced" (within := 60)
      click (Find.id (historyPayment txid))
      scrolled paymentReplacedBy
      see "Replaced by" is s!"{String.ofList (winner.toList.take 8)}…"
      pause 1
      seeNo (Find.id bumpFeeButton) (within := 1)

    let (twoCoins, other3) ← stepResult "Fund two coins totaling '6,000,000 sats' and send a conflicting spend to 'Waiting for confirmation'" do
      backToWalletList
      discard <| h.fund address smallCoin
      discard <| h.fund address smallCoin
      waitForBalance (2 * smallCoin)
      click "Send"
      r.paste destination "Paste"
      enter (toString (smallCoin + payment)) into (Find.id amountField)
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      discard <| Send.expectReview destination (smallCoin + payment)
      let winner ← h.sweepOneCoin other destination 1000
      scrolled sendButton
      click "Send payment"
      see "Waiting for confirmation" (within := 30)
      scrolled (.text "^Transaction details")
      click (Find.text "^Transaction details")
      let txid ← Send.relayedTxid
      expect (!(← h.mempool).contains txid) "the node took the payment"
      pure (txid, winner)

    step "Mine the single-coin conflict so '3,000,000 sats' returns and spends via 'Send payment'" do
      h.mine 1
      expect ((← h.tipTransactions).contains other3) "the block does not have the other spend"
      see (Find.id broadcastReplaced) is "Replaced" (within := 60)
      backToWalletList
      waitForBalance smallCoin
      scrolled (historyPayment twoCoins)
      see (Find.id (historyStatus twoCoins)) is "Replaced" (within := 60)
      click (Find.id (historyPayment twoCoins))
      scrolled paymentReplacedBy
      see "Replaced by" is s!"{String.ofList (other3.toList.take 8)}…"
      backToWalletList
      click "Send"
      r.paste destination "Paste"
      enter (toString payment) into (Find.id amountField)
      scrolled reviewButton
      click "Review payment"
      waitFor sendButton 30
      let fee ← Send.expectReview destination payment
      scrolled sendButton
      let txid ← Send.send h
      h.expectPays txid destination payment
      h.mine 1
      backToWalletList
      waitForBalance (smallCoin - payment - fee)
      discard <| h.cli #["unloadwallet", other]

/-- The phone cannot reach the Bitcoin network. The fixture's node goes off the network (`setnetworkactive
false`) while Winnow is in the background; back in the foreground, Home says Offline in one short line, which
explains itself in an alert and leads to Settings → Network → Sync. With the node back, that page's Retry
reconnects at once, well before the pool would try again by itself (30 seconds after it started), and the
wallet finds a payment the node sends it. The node serves every journey
of the run, so it goes back on the network however this one ends. -/
def retryAfterNoPeers : Journey :=
  journey "Home shows Offline when the peer drops and Retry reconnects ahead of the pool timer"
    "With the node taken off the network while Winnow is backgrounded, returning to the foreground displays Offline on Home, opens the alert leading to Network settings, and Retry immediately reconnects ahead of the automatic redial interval to discover a new payment."
    (slug := "retryAfterNoPeers")
  where
    let r ← Run.new "retry"
    let h := r.host
    r.launch "retry"
    createWallet
    let address ← stepResult "Create the receive address on 'Receive' and verify 'Up to date'" do
      let address ← Receive.address
      Receive.close
      waitSynced
      pure address
    try
      let start ← stepResult "Background via 'home', disable node networking, foreground via 'activate', and see 'Offline'" do
        home
        discard <| h.cli #["setnetworkactive", "false"]
        let start ← IO.monoMsNow
        activate
        waitFor homeNetworkWarning 30
        -- the warning may say "Sync problem" first, while a sync is still failing against the peer that went
        -- quiet; it is Offline once the pool has given that peer up
        see (Find.id homeNetworkWarning) is "Offline" (within := 12)
        seeNo (Find.id retryPeersButton) (within := 1)
        checkpoint "60-home-offline" "Home displays the 'Offline' network warning"
        pure start
      step "Re-enable networking, tap 'Offline', press 'Retry', reach 'Up to date', and receive '5,000,000 sats'" do
        discard <| h.cli #["setnetworkactive", "true"]
        click "Offline"
        waitFor (.alert "Network settings") 10
        see "Couldn't reach the Bitcoin network"
        click (Find.alert "Network settings")
        waitFor retryPeersButton 10
        click "Retry"
        -- the pool's own redial comes 30 s after the foreground started it; Retry must beat it
        let elapsed := (← IO.monoMsNow) - start
        let within := 25 - Float.ofNat elapsed / 1000
        expect (within ≥ 10) s!"Retry came {elapsed} ms after the foreground, too late to tell it from the pool's redial"
        see "Status" is "Up to date" (within := within)
        seeNo (Find.id retryPeersButton) (within := 1)
        -- back through Settings to the home (the Sync page shows the balance too, so not backToWalletList)
        for _ in [0:4] do
          if ← exists? settingsButton then break
          tap .back
          pause 0.5
        waitFor settingsButton 10
        see (Find.id syncSummaryText) is "Up to date" (within := 10)
        seeNo (Find.id homeNetworkWarning) (within := 1)
        discard <| h.fund address funding
        waitForBalance funding
    finally
      discard <| h.cli #["setnetworkactive", "true"]

def all : List Journey :=
  [createReceiveSendConfirm, multisigTwoOfThreeWithRecovery, ledgerPairVerifySpend, ledgerCardTwoOfTwo,
   ledgerFirmwareFloorAndMove, shippedCensus,
   silentPaymentSend, feeBumpReplaceConfirm, spentElsewhere, retryAfterNoPeers, cardForOnePerson,
   cardRestoreFromBackup, segwitMultisigJoinSign, accountFollowsDevices, twoWalletsOneDevice, capabilityFailures, backendFailures, paymentFailures, torOnly, peerFailures, reorgBackToPending,
   settingsAndSyncControls, signersPeopleAndSendControls, multisigLifecycleAndNestedBuilder,
   protectionBackupAndRestore, savedPeopleAndSenderLookup, crossDeviceMultisigChanges,
   multisigSpendAndWatchOnlyControls]

end WinnowJourneys

/-- The journeys, and the app itself for the headless driver (`LEANNATIVE_DRIVER=wire`: `scripts/journeys --wire`). -/
def main (args : List String) : IO UInt32 :=
  LeanNative.Journey.main WinnowJourneys.all args (wire := some (LeanNative.Journey.Wire.app WinnowApp.taggedApp))
