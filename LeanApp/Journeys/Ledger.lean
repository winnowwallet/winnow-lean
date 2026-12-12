import LeanNative.Journey
import LeanNative.Journey.English
import Winnow.Ledger.Simulator
import Winnow.Ledger.Multisig
import WinnowApp.Ids
import Journeys.Screens

/-! # Unified Ledger journey: nearby onboarding, address verification, co-signed spend, and firmware floor -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey LeanNative.Journey.English WinnowApp.Ids

/-- Builds a pre-firmware Winnow backup JSON carrying a 2-of-2 Taproot multisig account registered on a Ledger
whose `SignerRecord` has `firmware := none` (as backups written before firmware checking did). -/
private def makePreFirmwareLedgerBundle (heightBefore : Nat) : IO (String × String) := do
  let phoneHex ← randomHex 16
  let ledgerHex ← randomHex 16
  let some phoneSeed := Winnow.Wire.dataOfHex? phoneHex | failure "phone entropy hex failed"
  let some ledgerSeed := Winnow.Wire.dataOfHex? ledgerHex | failure "ledger entropy hex failed"
  let .ok phoneWords := Winnow.Keys.BIP39.mnemonic phoneSeed | failure "phone mnemonic failed"
  let .ok ledgerWords := Winnow.Keys.BIP39.mnemonic ledgerSeed | failure "ledger mnemonic failed"
  let .ok phoneMaster := Winnow.Keys.HDKey.ofSeed (Winnow.Keys.BIP39.seed phoneWords) | failure "phone master failed"
  let .ok ledgerMaster := Winnow.Keys.HDKey.ofSeed (Winnow.Keys.BIP39.seed ledgerWords) | failure "ledger master failed"
  let .ok phoneAcct := Winnow.Keys.BIP86.accountKey phoneMaster 1 0 | failure "phone account key failed"
  let phoneOrigin : Winnow.Descriptor.KeyOrigin :=
    { fingerprint := phoneMaster.fingerprint, path := #[86, 1, 0].map (· + Winnow.Keys.HDKey.hardenedOffset) }
  let phoneDesc := Winnow.Wallet.makeDescriptor phoneAcct phoneOrigin .regtest
  let phoneKeyExpr :=
    s!"[{Winnow.Wallet.hex8 phoneMaster.fingerprint}/86'/1'/0']{phoneAcct.neutered.serialized (Winnow.Wallet.hdNetwork .regtest)}/<0;1>/*"
  let simRef ← IO.mkRef (Winnow.Ledger.Simulator.new ledgerMaster .regtest)
  let (ledgerExpr, ledgerFP) ← match ← (Winnow.Ledger.Program.runIO (Winnow.Ledger.Simulator.transport simRef)
      (Winnow.Ledger.Multisig.signerExpression .regtest)).run with
    | .ok r => pure r
    | .error e => failure s!"simulated ledger signerExpression failed: {e.description}"
  let .ok acctDesc := Winnow.MultisigAccount.makeDescriptor 2 #[phoneKeyExpr, ledgerExpr] none .regtest
    | failure "legacy multisig descriptor failed"
  let .ok acct := Winnow.MultisigAccount.make acctDesc .regtest | failure "legacy multisig account failed"
  let registration ← match ← (Winnow.Ledger.Program.runIO (Winnow.Ledger.Simulator.transport simRef)
      (Winnow.Ledger.Multisig.register acct "Legacy Vault" ledgerFP)).run with
    | .ok reg => pure reg
    | .error e => failure s!"simulated ledger register failed: {e.description}"
  let legacySigner : Winnow.SignerRecord := {
    id := "legacy-nano-x"
    kind := .ledger
    name := "Legacy Nano X"
    keys := #[ledgerExpr]
    masterFingerprint := some ledgerFP
    addedAt := 0
    firmware := none
  }
  let legacyVault : Winnow.MultisigAccountRecord := {
    id := acct.id
    name := "Legacy Vault"
    descriptor := acct.descriptor.serialized
    createdAtHeight := heightBefore.toUInt32
    ledger := some registration
  }
  let bundle : Winnow.ImportBundle := {
    version := 2
    network := "regtest"
    descriptor := some phoneDesc.serialized
    mnemonic := some phoneWords
    lastKnownHeight := heightBefore.toUInt32
    vaults := some #[legacyVault]
    signers := some #[legacySigner]
  }
  return (acct.id, bundle.serialized)

/-- Complete Ledger product flow:
1. Nearby Nano X (OS 2.8.2, Bitcoin app 2.6.0) setup card pairs the device, builds and registers `Ledger vault`
   (2-of-2), verifies its receive address on the Ledger, transfers funds from the wallet (`Moved to Ledger vault`),
   co-signs a spend with both phone and Ledger, confirms on Core, and shows the checked OS 2.8.2 and Bitcoin app
   2.6.0 record on signer detail;
2. An outdated Nano X OS (`2.8.0 < 2.8.2`) and an outdated Bitcoin app (`2.5.1 < 2.6.0` on current OS `2.8.2`)
   are both refused on `Pair a Ledger` without saving a signer;
3. An unlisted future model (`other`, OS `1.0.0`, Bitcoin app `2.6.0`) pairs cleanly with the unjudged OS note;
4. Restoring a pre-firmware backup surfaces the unchecked Ledger caution on both Signers and the multisig account
   and opens the six-step `"Don't panic: Move to a new Ledger key"` guide. -/
def ledgerOnboardingSpendAndFirmware : Journey :=
  journey "Ledger nearby setup, address verification, co-signed spend, and firmware/app floors"
    "A person sets up a nearby Nano X (OS 2.8.2, Bitcoin app 2.6.0) from the home card, verifies the derived receive address on the Ledger, transfers funds from the wallet and co-signs a two-of-two spend, then confirms an outdated Nano X OS (2.8.0) and an outdated Bitcoin app (2.5.1) are refused, an unlisted model pairs as unjudged on OS, and a pre-firmware backup opens the six-step Don't panic move guide."
    (slug := "ledgerOnboardingSpendAndFirmware")
  where
    let r ← Run.new "ledger"
    let h := r.host
    let walletEntropy ← randomHex 16
    let ledgerEntropy ← randomHex 16

    let address ← stepResult "Set up nearby 'Ledger Nano X nearby.' to create '2 of 2' account and verify on Ledger" do
      r.launch "ledger-main" [("WINNOW_E2E_ENTROPY", walletEntropy),
                              ("WINNOW_E2E_LEDGER", ledgerEntropy),
                              ("WINNOW_E2E_LEDGER_OS", "2.8.2"), ("WINNOW_E2E_LEDGER_APP", "2.6.0")]
      createWallet (bluetooth := true)
      click (btn "Continue")
      waitFor ledgerNearbyCard 30
      see "Ledger Nano X nearby."
      waitFor (btn "Not now") 10
      if !(← headless) then pause 0.35
      themedCheckpoint "30-ledger-nearby" "Nearby card displays 'Ledger Nano X nearby.' with 'Set up' and 'Not now'"
      click (btn "Set up")
      waitFor ledgerSetupStartButton 10
      click (btn "Continue")
      see "Compare the addresses" (within := 90)
      let address ← text ledgerSetupAddress
      expect (address.startsWith "bcrt1p") s!"not a regtest Taproot address: {address}"
      checkpoint "31-ledger-compare" "Ledger setup displays 'Compare the addresses' and 'They match'"
      click (btn "They match")
      see (lbl "Policy") is "2 of 2" (within := 20)
      see (Find.id multisigReceiveAddress) is address (within := 20)
      let verified ← Ledger.verifyAddress
      expect (verified.startsWith "The Ledger derived this same address.") verified
      see "The Ledger derived this same address."
      checkpoint "32-ledger-verified" "Account page shows 'Verify on Ledger' and 'The Ledger derived this same address.'"
      pure address

    let fundingTx ← stepResult "Fund wallet to '10,000,000 sats', transfer to Ledger, and confirm 'Moved to Ledger vault'" do
      backToWalletList
      seeNo (Find.id ledgerNearbyCard) (within := 1)
      let walletAddress ← Receive.address
      Receive.close
      discard <| h.fund walletAddress (2 * funding)
      waitForBalance (2 * funding)
      click (btn "Send")
      click (Find.id sendFromWallet)
      Send.fill r address funding
      let fundingTx ← Send.send h
      h.mine 1
      see "Payment confirmed" (within := 90)
      backToWalletList
      waitFor (historyPayment fundingTx) 30
      scrolled (historyPayment fundingTx)
      see (Find.id (historyPayment fundingTx)) is "Moved to Ledger vault" (within := 30)
      pure fundingTx

    step "Co-sign with 'Sign with Ledger', broadcast, confirm, and inspect checked 'OS 2.8.2' and 'Bitcoin app 2.6.0'" do
      click (btn "Ledger vault")
      waitForBalance funding multisigBalance
      let destination ← h.bankAddress
      click (btn "Send from this account")
      waitFor sendSourceNote 10
      Send.fill r destination payment
      seeContains (lbl "Signatures") "needs 2 of 2"
      see (Find.id sendButton) is "Sign and continue"
      click (btn "Sign and continue")
      waitUntil 90 "the collection step did not open" do
        return (← exists? multisigSignatureCount) || (← exists? (.nav "Collect signatures"))
      scrolled multisigSignatureCount
      Collect.countIs "Signatures" "1 of 2"
      click (btn "Sign with Ledger")
      Collect.countIs "Signatures" "2 of 2"
      checkpoint "33-ledger-signed" "Collect signatures shows '2 of 2' after signing with the Ledger"
      let txid ← Collect.broadcast h
      let input ← h.spendingInput txid
      expectEq "what the spend spends (the transfer)" input.txid fundingTx
      expectEq "witness items (two signatures, leaf script, control block)" input.witness.length 4
      expectEq "phone and Ledger signatures" (witnessSizes input.witness 2) [128, 128]
      h.mine 1
      see "Payment confirmed" (within := 90)
      expect ((← h.tipTransactions).contains txid) "the Ledger spend was not mined"
      checkpoint "34-ledger-confirmed" "Send receipt displays 'Payment confirmed'"
      backToWalletList
      waitFor (historyPayment txid) 60
      scrolled (historyPayment txid)
      see (Find.id (paymentAccount txid)) is "Ledger vault"
      openSettings
      click (btn "Hardware wallets and keys")
      see "Nano X, OS 2.8.2, Bitcoin app 2.6.0: checked when this key was paired." (within := 10)
      click (btn "Nano X E2E0")
      waitFor signerNameField 10
      scrolled (.beginning "Nano X, OS 2.8.2, Bitcoin app 2.6.0")
      see "Nano X, OS 2.8.2, Bitcoin app 2.6.0: checked when this key was paired."
      seeNo (Find.id ledgerMoveButton) (within := 1)

    step "Block outdated 'Nano X, OS 2.8.0: too old.' and outdated 'Bitcoin Test app 2.5.1: too old.' on pairing and signing" do
      r.launch "ledger-main" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", walletEntropy),
                              ("WINNOW_E2E_LEDGER", ← randomHex 16), ("WINNOW_E2E_LEDGER_OS", "2.8.0")]
      waitFor receiveButton 60
      openSettings
      click (btn "Hardware wallets and keys")
      click (btn "Pair a Ledger")
      enter "Old Nano X" into "Name"
      click (btn "Pair")
      waitFor ledgerPairError 30
      scrolled ledgerPairError
      seeContains (Find.id ledgerPairError) "Nano X, OS 2.8.0: too old."
      seeContains (Find.id ledgerPairError) "older than 2.8.2"
      checkpoint "35-ledger-outdated" "Pair a Ledger displays 'Nano X, OS 2.8.0: too old.' and '2.8.2'"
      click Find.back
      waitFor signersPairLedgerButton 10
      seeNo (btn "Old Nano X") (within := 1)
      r.launch "ledger-main" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", walletEntropy),
                              ("WINNOW_E2E_LEDGER", ← randomHex 16),
                              ("WINNOW_E2E_LEDGER_OS", "2.8.2"), ("WINNOW_E2E_LEDGER_APP", "2.5.1")]
      waitFor receiveButton 60
      openSettings
      click (btn "Hardware wallets and keys")
      click (btn "Pair a Ledger")
      enter "Old App Nano X" into "Name"
      click (btn "Pair")
      waitFor ledgerPairError 30
      scrolled ledgerPairError
      seeContains (Find.id ledgerPairError) "Bitcoin Test app 2.5.1: too old."
      seeContains (Find.id ledgerPairError) "older than 2.6.0"
      checkpoint "35b-ledger-app-outdated" "Pair a Ledger displays 'Bitcoin Test app 2.5.1: too old.' and '2.6.0'"
      click Find.back
      waitFor signersPairLedgerButton 10
      seeNo (btn "Old App Nano X") (within := 1)
      -- Signing on an already-paired account also refuses Bitcoin app < 2.6.0
      r.launch "ledger-main" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", walletEntropy),
                              ("WINNOW_E2E_LEDGER", ledgerEntropy),
                              ("WINNOW_E2E_LEDGER_OS", "2.8.2"), ("WINNOW_E2E_LEDGER_APP", "2.5.1"),
                              ("WINNOW_E2E_LEDGER_IN_APP", "1")]
      waitFor receiveButton 60
      click (btn "Ledger vault")
      waitFor multisigBalance 30
      let destination ← h.bankAddress
      click (btn "Send from this account")
      waitFor sendSourceNote 10
      Send.fill r destination payment
      click (btn "Sign and continue")
      waitUntil 90 "the collection step did not open" do
        return (← exists? multisigSignatureCount) || (← exists? (.nav "Collect signatures"))
      scrolled multisigSignatureCount
      Collect.countIs "Signatures" "1 of 2"
      click (btn "Sign with Ledger")
      waitFor multisigError 30
      scrolled multisigError
      seeContains (Find.id multisigError) "Bitcoin Test app 2.5.1: too old."
      seeContains (Find.id multisigError) "older than 2.6.0"
      checkpoint "35c-ledger-sign-outdated" "Collect signatures displays 'Bitcoin Test app 2.5.1: too old.' and '2.6.0'"

    step "Pair unlisted 'Future Ledger' showing 'no minimum OS version is listed for this model'" do
      r.launch "ledger-main" [("WINNOW_E2E_RESET", "0"), ("WINNOW_E2E_ENTROPY", walletEntropy),
                              ("WINNOW_E2E_LEDGER", ← randomHex 16),
                              ("WINNOW_E2E_LEDGER_MODEL", "other"), ("WINNOW_E2E_LEDGER_OS", "1.0.0"),
                              ("WINNOW_E2E_LEDGER_APP", "2.6.0")]
      waitFor receiveButton 60
      Ledger.pair "Future Ledger"
      see "Ledger, OS 1.0.0, Bitcoin app 2.6.0: no minimum OS version is listed for this model" (within := 10)
      click (btn "Future Ledger")
      waitFor signerNameField 10
      scrolled (.beginning "Ledger, OS 1.0.0, Bitcoin app 2.6.0")
      see "no minimum OS version is listed for this model"
      seeNo (Find.id ledgerMoveButton) (within := 1)
      checkpoint "36-ledger-unlisted" "Signer detail shows 'Ledger, OS 1.0.0, Bitcoin app 2.6.0' with 'no minimum OS'"

    step "Restore pre-firmware backup, inspect unchecked cautions, and verify the six-step \"Don't panic\" guide" do
      let heightBefore ← h.height
      let (legacyAccountID, bundleJson) ← makePreFirmwareLedgerBundle heightBefore
      r.launch "ledgerfw-legacy"
      waitFor importWalletButton 60
      click (btn "Restore from a file")
      waitFor importVerifyButton 20
      r.paste bundleJson (btn "Paste from clipboard")
      isEnabled (btn "Import and verify") (within := 10)
      click (btn "Import and verify")
      waitFor importReportSection 90
      click (btn "Continue")
      waitFor receiveButton 60
      openSettings
      click (btn "Hardware wallets and keys")
      waitFor (btn "Legacy Nano X") 20
      scrolled (signerFirmware "legacy-nano-x")
      see "Firmware never checked. Pair this Ledger again from its home screen."
      click (btn "Legacy Nano X")
      waitFor signerNameField 10
      scrolled ledgerMoveButton
      see "Don't panic: Move to a new Ledger key"
      backToWalletList
      openAccountRow legacyAccountID
      waitFor multisigPolicy 20
      see (lbl "Policy") is "2 of 2"
      scrolled multisigLedgerCaution
      see "Firmware never checked. Pair this Ledger again from its home screen."
      scrolled (.beginning "The Ledger's key alone spends nothing")
      see "The Ledger's key alone spends nothing from this account, so there is no rush."
      scrolled ledgerMoveButton
      checkpoint "37-ledger-unchecked" "Account page shows 'Firmware never checked.' and \"Don't panic: Move to a new Ledger key\""
      click (btn "Don't panic: Move to a new Ledger key")
      waitFor ledgerDontPanic 10
      see "Don't panic"
      see "Your coins are not behind the Ledger's key alone."
      for stepPrefix in [
        "1. Update both the Ledger OS and the Bitcoin app",
        "2. Send the account's whole balance to this wallet",
        "3. Check that nothing else is held under the Ledger's recovery phrase",
        "4. Pair it here again, from its home screen",
        "5. Build a new account with the new key",
        "6. Send the coins from this wallet to the new account"
      ] do
        scrolled (.beginning stepPrefix)
        see stepPrefix
      checkpoint "38-ledger-move-guide" "Move guide lists step '6. Send the coins'"

end WinnowJourneys
