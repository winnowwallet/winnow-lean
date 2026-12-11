# Living Specification

## 1. Create a wallet, receive bitcoin, send back, and confirm

A person creates a new wallet, receives 5,000,000 sats from the regtest node, sends 1,000,000 sats back after reviewing the payment, and watches the payment confirm on both sides.

### Steps

- ✓ Create a wallet via 'Create new wallet', sync to 'Up to date', and open 'Receive'
- ✓ Receive funding from the node to reach '5,000,000 sats' and 'Up to date'
- ✓ Review and send '1,000,000 sats' via 'Send payment'
- ✓ Mine a block and see 'Payment confirmed' and the updated balance on Home

### Visual Checkpoints

- `03-receive` — Receive sheet displays 'Receive' and 'New address'
- `04-home-funded` — Home displays balance '5,000,000 sats' and 'Up to date'
- `05-send-review` — Send review displays 'Amount' of '1,000,000 sats' and 'Send payment'
- `06-send-confirmed` — Send receipt displays 'Payment confirmed'
- `07-home-after-send` — Home displays the confirmed spend in 'Activity' beside 'Receive' and 'Send'

## 2. Two-of-three Taproot multisig with timed recovery path

A person builds a two-of-three Taproot multisig account with two Bitcoin Core keys and a one-day recovery path, funds it, collects signatures from both Core wallets to broadcast a two-signature witness, waits past the recovery delay with Core unloaded, and spends the change alone on the recovery path.

### Steps

- ✓ Build 'Phone and two Cores' with 'Members · 3' and 'Recovery after a delay'
- ✓ Open the account, verify its first address, and fund to '5,000,000 sats'
- ✓ Start a spend from the account and sign to '1 of 2' with broadcast disabled
- ✓ Combine both Core PSBTs to reach '2 of 2' and '3 of 2'
- ✓ Broadcast via 'Finalize and broadcast' and confirm 'Payment confirmed'
- ✓ Verify Activity names 'Phone and two Cores' and check the post-spend balance
- ✓ Background via 'home', mine past the recovery delay, and foreground via 'activate'
- ✓ Inspect the account page offering 'Send from this account' and 'Paste a PSBT from a co-signer'
- ✓ Choose 'Recovery path' from 'Spend with' and sign to '1 of 1'
- ✓ Tap 'Finalize and broadcast' for the CSV-locked recovery spend and mine it

### Visual Checkpoints

- `10-multisig-build` — Builder shows 'Any 2 of 3 members', 'Recovery after a delay', and 'After about 1 days'
- `11-multisig-funded` — Account page shows policy '2 of 3' and balance '5,000,000 sats'
- `12-multisig-one-signature` — Collect signatures shows 'Signatures', '1,000,000 sats', and 'Finalize and broadcast'
- `13-multisig-sent` — Send receipt shows 'Waiting for confirmation' after broadcast
- `13b-multisig-transactions` — Activity displays the spend labeled 'Phone and two Cores'
- `13a-account-page` — Account page offers 'Send from this account' and 'Paste a PSBT from a co-signer'
- `13a-account-page-share` — Account page displays 'Share with co-signers'
- `13c-send-recovery-path` — Send form shows 'Recovery path' selected under 'Spend with'
- `14-multisig-recovered` — Recovery spend receipt displays 'Waiting for confirmation'

## 3. Pair a Ledger, verify address, transfer funds, and co-sign a two-of-two spend

A person dismisses the nearby Ledger card to pair manually under Hardware wallets and keys, creates a two-of-two account registered on the Ledger, verifies the first receive address on the Ledger, transfers funds from the wallet, signs with both the phone and Ledger, and confirms the spend.

### Steps

- ✓ Allow Bluetooth and tap 'Not now' on the nearby Ledger card
- ✓ Fund the wallet to '10,000,000 sats' on regtest
- ✓ Pair a Ledger named 'Nano X' in 'Hardware wallets and keys'
- ✓ Create 'Ledger savings' with 'Members · 2' and verify 'Approved on Nano X.'
- ✓ Verify 'Policy' is '2 of 2' and confirm address via 'Verify on Ledger'
- ✓ Transfer '5,000,000 sats' to the account and see 'Moved to Ledger savings'
- ✓ Sign from the phone to '1 of 2', then tap 'Sign with Ledger' to reach '2 of 2'
- ✓ Tap 'Finalize and broadcast' and confirm 'Payment confirmed' on both sides
- ✓ Verify confirmed Activity row names 'Ledger savings'

### Visual Checkpoints

- `19-signers-paired` — Hardware wallets and keys lists paired Ledger 'Nano X'
- `20-ledger-verified` — Account page shows 'Verify on Ledger' and 'The Ledger derived this same address.'
- `20b-ledger-transfer-row` — Activity displays the transfer row 'Moved to' and '5,000,000 sats'
- `21-ledger-signed` — Collect signatures shows '2 of 2' after signing with the Ledger
- `22-ledger-confirmed` — Send receipt displays 'Payment confirmed'
- `23-ledger-transactions` — Home displays 'Ledger' under 'Accounts' and the confirmed 'Sent' spend in 'Activity'

## 4. Set up a verified two-of-two Ledger account from the nearby card

After enabling Bluetooth on onboarding, a nearby simulated Ledger presents a setup card over Home. Set up pairs the Ledger, builds and registers a two-of-two account, compares the first receive address on both screens, opens the funded account, and keeps the nearby card dismissed afterward.

### Steps

- ✓ Tap 'Continue' on Bluetooth onboarding and see 'Ledger Nano X nearby.' over Home
- ✓ Tap 'Set up' and 'Continue' until 'Compare the addresses' shows the Taproot address
- ✓ Tap 'They match', verify 'Policy' is '2 of 2', and fund to '5,000,000 sats'
- ✓ Return to Home and confirm 'ledgerNearbyCard' stays dismissed once paired

### Visual Checkpoints

- `24-bluetooth-card` — Bluetooth card displays 'Find your Ledger nearby' and 'Continue'
- `25-ledger-nearby` — Nearby card displays 'Ledger Nano X nearby.' with 'Set up' and 'Not now'
- `26-ledger-compare` — Ledger setup displays 'Compare the addresses' and 'They match'
- `27-ledger-account` — Account page displays policy '2 of 2' and balance '5,000,000 sats'

## 5. Ledger firmware floor, unjudged model, and Don't panic move guide

An outdated Nano X on OS 2.5.0 is blocked during pairing without saving a signer, a current Nano X on OS 2.6.0 pairs as checked without a move link, an unlisted Stax pairs as unjudged, and a pre-firmware backup surfaces the unchecked Ledger caution on both Signers and the multisig account leading into the six-step Don't panic move guide.

### Steps

- ✓ Block pairing outdated 'Nano X, OS 2.5.0: too old.' with 'older than OS 2.6.0' on 'Pair a Ledger'
- ✓ Pair current 'Nano X' and verify 'Nano X, OS 2.6.0: checked when this key was paired.'
- ✓ Pair unlisted 'Stax' and verify 'no affected version is published for this model'
- ✓ Restore a pre-firmware backup via 'Restore from a file' and 'Import and verify'
- ✓ Inspect 'Legacy Nano X' showing 'Firmware never checked.' and "Don't panic: Move to a new Ledger key"
- ✓ Open 'Legacy Vault' caution, open "Don't panic", and verify all six numbered move steps

### Visual Checkpoints

- `28a-ledger-outdated` — Pair a Ledger displays 'Nano X, OS 2.5.0: too old.' and 'older than OS 2.6.0'
- `28b-ledger-checked` — Signer detail shows 'Nano X, OS 2.6.0: checked'
- `28c-ledger-stax-unjudged` — Signer detail shows 'Stax, OS 1.8.0' with 'no affected version'
- `28d-ledger-unchecked-signer` — Signer detail shows 'Firmware never checked.' and "Don't panic: Move to a new Ledger key"
- `28e-ledger-unchecked-account` — Account page shows 'Firmware never checked.' and "Don't panic: Move to a new Ledger key"
- `28f-ledger-dont-panic` — Move guide displays "Don't panic" and 'Your coins are not behind'
- `28g-ledger-move-steps` — Move guide lists step '6. Send the coins'

## 6. Shipped mainnet census, app version, backup sheets, and multisig entry points

Launched on mainnet, Winnow displays the bundled peer census date and candidate count, the bundle version under About, the Save a backup file and iCloud backup sheets under Backup, and Create an account and Join an account under Multisig accounts.

### Steps

- ✓ Open 'Peers and routing' on mainnet and verify the shipped census 'Observed' count
- ✓ Inspect 'Version' under About in Settings
- ✓ Open 'Save a backup file' and 'iCloud backup' sheets from Settings
- ✓ Open 'Multisig accounts' and verify 'Join an account' and 'Create an account'

### Visual Checkpoints

- `30-settings-census` — Peers and routing shows 'Mainnet peer list' with 'candidates.'
- `31-settings-backup` — Settings Backup section shows 'Save a backup file' and 'iCloud backup'
- `32-backup-file-sheet` — Backup file sheet displays 'Backup file' and 'Include recovery phrase'
- `33-icloud-sheet` — iCloud backup sheet displays 'Automatic iCloud backup'
- `34-wallet-multisig` — Multisig accounts displays 'Create an account' and 'Join an account'
- `35-join` — Join an account displays 'Join an account' and "This phone's key"

## 7. Send a silent payment and verify the derived on-chain output

A person funds a wallet and pays a test-network silent payment code. The review displays the silent-payment derivation note, the transaction pays the exact output script the receiver computes, and the receipt displays the derived output address and confirms.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' on regtest
- ✓ Review '150,000 sats' to the silent payment code with the 'Silent payment:' note and send
- ✓ Verify 'Paid on chain to' shows the derived address and reaches 'Payment confirmed'

### Visual Checkpoints

- `40-silent-review` — Send review shows '150,000 sats' with 'Silent payment:' note
- `41-silent-confirmed` — Send receipt displays 'Payment confirmed' and 'Paid on chain to'

## 8. Relay fee floor, low-rate send, RBF fee bump, and replacement confirmation

A person inspects Send's relay fee floor, sends at a low feerate, bumps the unconfirmed payment from its detail screen at a higher rate, and verifies Core and Activity confirm the replacement while marking the original Replaced.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' on regtest
- ✓ Check 'Network floor' and verify fee overrides resolve in 'Resolved rate'
- ✓ Send '1,000,000 sats' at the low rate and wait for 'Waiting for confirmation'
- ✓ Open the 'Pending' payment, tap 'Bump fee', review replacement, and 'Sign & replace'
- ✓ Verify Core's mempool holds the replacement with 'Original marked replaced' on screen
- ✓ Mine the replacement and confirm 'Confirmed' and 'Replaced' rows with 'Block' and 'Replaced by'

### Visual Checkpoints

- `50-fee-bump-review` — Bump fee review shows 'Replacement fee' and 'Sign & replace'
- `51-fee-bump-confirmed` — Activity displays the replacement as 'Confirmed' and the original as 'Replaced'

## 9. Coins spent elsewhere fail stale reviews, mark conflicts replaced, and free unspent coins

Another wallet holding the same recovery phrase spends coins before signing and before confirmation. Winnow stops signing a stale review, detects an unconfirmed conflict once mined and marks it Replaced, and restores an unspent second coin so the phone can still spend it.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' on regtest
- ✓ Spend the reviewed coin elsewhere and verify 'Send payment' reports changed coins
- ✓ Tap 'Edit payment', send against a higher-fee conflict, and observe 'Waiting for confirmation'
- ✓ Mine the conflict so the receipt shows 'Replaced' and Activity marks the payment 'Replaced'
- ✓ Fund two coins totaling '6,000,000 sats' and send a conflicting spend to 'Waiting for confirmation'
- ✓ Mine the single-coin conflict so '3,000,000 sats' returns and spends via 'Send payment'

## 10. Home shows Offline when the peer drops and Retry reconnects ahead of the pool timer

With the node taken off the network while Winnow is backgrounded, returning to the foreground displays Offline on Home, opens the alert leading to Network settings, and Retry immediately reconnects ahead of the automatic redial interval to discover a new payment.

### Steps

- ✓ Create the receive address on 'Receive' and verify 'Up to date'
- ✓ Background via 'home', disable node networking, foreground via 'activate', and see 'Offline'
- ✓ Re-enable networking, tap 'Offline', press 'Retry', reach 'Up to date', and receive '5,000,000 sats'

### Visual Checkpoints

- `60-home-offline` — Home displays the 'Offline' network warning

## 11. Person card receiving, rotation, spending, and bare-code guidance

Bob creates a person card and ordinary address for Dana on Receive. Dana sees Send block a bare card code with Saved recipients guidance, saves Bob's card, and pays him twice at distinct derived addresses. Bob reopens his wallet, sees both payments labeled Received from Dana, verifies Dana's address rotated, and spends both card coins.

### Steps

- ✓ Bob creates a card for 'Dana' on 'Receive' and sees the identical card again
- ✓ Dana sees Send block a bare card code, saves 'Bob', and pays him twice via 'Saved recipients'
- ✓ Bob reopens his wallet, sees 'Received from Dana', verifies rotated 'Dana' address, and spends both coins

### Visual Checkpoints

- `70-card-for-dana-address` — Receive shows 'An address for Dana' beside her derived address
- `71-card-for-dana-card` — Receive shows Dana's reusable contact card with 'Copy', 'Share', and 'Your name on the card (optional)'
- `72-card-payer-review` — Send review shows recipient 'Bob' for '1,000,000 sats'
- `73-card-payments-from-dana` — Activity shows 'Received' 'from Dana' with balance '1,500,000 sats'
- `74-card-address-rotated` — Receive shows 'An address for Dana' rotated to her next unpaid address
- `75-card-coins-spent` — Home displays the confirmed spend of the card coins in 'Activity'

## 12. Restoring a pre-card iCloud backup discovers and spends post-backup card coins

Bob creates a wallet, waits for its pre-card iCloud backup, switches Automatic iCloud backup off, issues Dana's card, and receives funding to it. A fresh device restores the pre-card iCloud backup, discovers the post-backup card coin, and spends it back to Core.

### Steps

- ✓ Wait for 'iCloud backup' to report Backed up and turn 'Automatic iCloud backup' to 'Off'
- ✓ Issue a card for 'Dana' after freezing backup and fund it to '5,000,000 sats'
- ✓ Restore from 'Restore your iCloud wallet', discover '5,000,000 sats', and spend to 'Payment confirmed'

### Visual Checkpoints

- `76-card-restore-icloud` — iCloud restore sheet lists the saved 'Wallet' backup
- `77-card-restore-found` — Restored wallet shows '5,000,000 sats' and 'Up to date'
- `78-card-restore-spent` — Restored wallet displays the spend in 'Activity' beside 'Receive' and 'Send'

## 13. Join, fund, co-sign, and confirm a SegWit multisig account

A person joins a SegWit two-of-three multisig account from its descriptor, receives bitcoin, reviews and co-signs Core's pre-signed PSBT, finalizes and broadcasts the P2WSH spend, and sees it confirm in Activity.

### Steps

- ✓ Open 'Join an account' and construct the SegWit multisig descriptor on Core
- ✓ Join the 'Exchange' account with policy '2 of 3' and save it
- ✓ Verify the '2 of 3' account page and fund it to '5,000,000 sats'
- ✓ Paste Core's pre-signed PSBT and review '1 of 2' signatures with broadcast disabled
- ✓ Sign to reach '2 of 2' and broadcast 'Payment sent' with a SegWit witness
- ✓ Confirm the 'Exchange' spend in Activity as 'Confirmed'

### Visual Checkpoints

- `80-segwit-join` — Join an account validates 'Exchange' with policy '2 of 3'
- `81-segwit-funded` — Account page shows policy '2 of 3' and balance '5,000,000 sats'
- `82-segwit-review` — Awaiting signatures shows '1 of 2' and 'Finalize and broadcast'
- `83-segwit-signed` — Awaiting signatures shows '2 of 2' ready to 'Finalize and broadcast'
- `84-segwit-confirmed` — Home shows 'Exchange' under 'Accounts' and the 'Sent' spend in 'Activity'

## 14. Multisig account and paired Ledger sync across two devices via iCloud

One device pairs a simulated Ledger, builds and funds a two-of-two multisig account with a Core key, and backs up to iCloud. A second device on the same iCloud automatically lists the account under Watching with its balance and next address, marks the Ledger as paired on another device, and reports reading the other device's backup.

### Steps

- ✓ Allow Bluetooth and tap 'Not now' on the nearby Ledger card
- ✓ Pair a Ledger named 'Nano X' in 'Hardware wallets and keys'
- ✓ Create the 'Phone and Core' account with 'Members · 2'
- ✓ Fund the account to '5,000,000 sats' and save the first device's iCloud backup
- ✓ Launch a second device on the same iCloud and see 'Phone and Core' under Watching
- ✓ Open the watched account showing 'Watch-only on this device' and '5,000,000 sats'
- ✓ Confirm 'Nano X' shows 'Paired on another device.' and 'iCloud backup' confirms reading it

### Visual Checkpoints

- `85-devices-first` — First device shows policy '2 of 2' and balance '5,000,000 sats'
- `86-devices-second-watching` — Watching list shows 'Phone' with 'Watch-only on this device' and '5,000,000 sats'
- `87-devices-watch-only` — Account page shows 'Watch-only on this device' and balance '5,000,000 sats'
- `88-devices-ledger-sync` — Hardware wallets and keys shows 'Nano X' with 'Paired on another device.'

## 15. Two profiles on one device sync globally and co-sign a shared account

A person adds a second profile beside the first, renames it to Savings, verifies global sync discovers a payment to the inactive first profile, builds a two-of-two multisig account between both profiles, signs from Savings, switches to the first profile to add the second signature, and broadcasts the spend.

### Steps

- ✓ Inspect the first profile's 'Receive' address and 'Join an account' key
- ✓ Add a second profile via 'Add a profile' and 'Create new wallet'
- ✓ Rename the second profile to 'Savings' and verify it shows 'Open'
- ✓ Global sync credits '3,000,000 sats' to the inactive first profile while 'Savings' stays at '0 sats'
- ✓ Build the 'Both wallets' account with 'Members · 2'
- ✓ Open the shared account and fund it to '5,000,000 sats'
- ✓ Start a spend from the shared account and sign to '1 of 2'
- ✓ Switch profiles and add the second signature to reach '2 of 2'
- ✓ Tap 'Finalize and broadcast' and verify the node receives the payment

### Visual Checkpoints

- `90-profiles-one` — Settings displays 'Add a profile' and 'Rename this profile'
- `91-profiles-add` — Add profile onboarding offers 'Create new wallet' and 'Cancel'
- `92-profiles-two-renamed` — Profiles sheet shows 'Savings' marked 'Open'
- `93-profiles-inactive-funded` — First profile opens already synced with '3,000,000 sats' and 'Up to date'
- `94-profiles-one-signature` — Collect signatures shows '1 of 2' signatures after the first profile signs
- `95-profiles-switched` — Awaiting signatures shows '1 of 2' with "Add this phone's signature" ready
- `96-profiles-two-signatures` — Awaiting signatures shows '2 of 2' under 'Signatures'

## 16. Device authentication cancels and Keychain errors stay contained

Running headless with device authentication enabled, cancelling auth before wallet creation, recovery phrase reveal, or backup file export leaves state intact, while Keychain errors surface clear explanations where the person is.

### Steps

- ✓ Abort 'auth' before 'Create new wallet' and remain on onboarding
- ✓ Inject 'keychain.add' error on create, see the notice, then create via 'Create new wallet'
- ✓ Abort 'auth' before 'Show recovery phrase' and stay in Settings
- ✓ Inject 'keychain.get' error on 'Show recovery phrase' and display the Backup notice
- ✓ Abort 'auth' before exporting a backup file with 'Include recovery phrase'
- ✓ Inject 'keychain.delete' error on deletion and display 'Could not delete the wallet'

### Visual Checkpoints

- `fail-01-create` — Onboarding explains the Keychain error saying 'device is unlocked'
- `fail-02-reveal` — Backup section displays the Keychain error saying 'device is unlocked'
- `fail-03-delete` — Alert displays 'Could not delete the wallet'

## 17. App-level backend faults and malformed inputs explain themselves and recover on retry

Injected faults and malformed inputs across file import, Receive fresh address, label saving, Saved recipients, backup file export, peer reset, multisig descriptor join, and signer key entry each surface an inline message and complete on retry.

### Steps

- ✓ Paste malformed data on 'Restore from a file' and see the parse error
- ✓ Create the wallet via 'Create new wallet'
- ✓ Fault on 'New address' shows the fault notice and recovers on the next tap
- ✓ Fault on 'Save label' reports the error and saves 'Rent' on retry
- ✓ Saved recipients blocks malformed input, reports a save fault, and saves 'Alice' on retry
- ✓ Fault on 'Create backup file' reports the error and completes on retry
- ✓ Fault on 'Reset and shuffle peers' reports the error on Peers and routing
- ✓ Paste a malformed descriptor in 'Join an account' and malformed key in 'Save keys someone sent'

### Visual Checkpoints

- `fail-09-import` — Restore from a file shows "The data couldn’t be read"
- `fail-10-receive` — Receive displays 'A failure the journey asked for' while keeping the address
- `fail-11-label` — Label editor displays 'A failure the journey asked for'
- `fail-14-person-paste` — Add person displays "That isn't a valid Bitcoin address"
- `fail-15-person-save` — Add person displays 'A failure the journey asked for' on save
- `fail-12-export` — Backup file sheet displays 'A failure the journey asked for'
- `fail-13-peers` — Peers and routing displays 'A failure the journey asked for'
- `fail-16-multisig-descriptor` — Join an account displays "The operation couldn’t be completed"
- `fail-17-signer-keys` — Save keys screen displays 'Paste keys' and the validation error for 'Desk'

## 18. Broadcast faults on Send and Bump fee stay on screen and retry cleanly

When broadcasting a payment or its fee-bump replacement faults, Winnow shows the error in place, leaves the node's mempool untouched, and sends cleanly on retry.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' on regtest
- ✓ Fault on 'Send payment' keeps the mempool clean and retries to 'Waiting for confirmation'
- ✓ Fault on 'Sign & replace' keeps the original payment and retries the fee bump

### Visual Checkpoints

- `fail-20-send` — Send review displays 'A failure the journey asked for'
- `fail-22-bump` — Bump fee sheet displays 'A failure the journey asked for'

## 19. Tor-only manual peer routing through a SOCKS gateway

A person replaces the local clearnet peer with an onion address, switches Gateway routing to Manual with Tor peers alone through the fixture's SOCKS gateway, and receives a payment strictly over Tor.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' over the initial local peer
- ✓ Switch 'Gateway routing' to 'Manual' with 'Tor peers' enabled and connect to the onion peer
- ✓ Receive a payment through Tor to reach '5,500,000 sats' with zero clearnet traffic

### Visual Checkpoints

- `70-tor-routing` — Peers and routing shows 'Manual' routing with 'Tor peers' enabled
- `71-tor-funded` — Home displays the '5,500,000 sats' balance funded through Tor

## 20. Home warns when the peer drops or stalls and recovers automatically

Connected through the fixture's peer proxy, Home surfaces a network warning whenever the peer drops connections or stalls silently, then automatically reconnects and discovers new payments once the proxy resumes.

### Steps

- ✓ Sync through the peer proxy and reach '5,000,000 sats'
- ✓ Peer drops connections and Home displays 'homeNetworkWarning'
- ✓ Peer serves again and Home reaches '8,000,000 sats' with the warning cleared
- ✓ Peer stalls on an open connection and Home displays 'homeNetworkWarning'
- ✓ Peer answers again and Home discovers the payment to reach '8,500,000 sats'

### Visual Checkpoints

- `90-peer-dropped` — Home displays balance '5,000,000 sats' alongside the network warning
- `91-peer-stalled` — Home displays balance '8,000,000 sats' alongside the stalled-peer warning

## 21. Chain reorganization returns a confirmed payment to pending and reconfirms it

A confirmed payment loses its block to a longer regtest chain, returns to Pending in Activity while keeping its spend, and confirms again once mined on the new chain.

### Steps

- ✓ Fund the wallet to '5,000,000 sats' on regtest
- ✓ Send '1,000,000 sats' and verify the payment shows 'Confirmed'
- ✓ Reorganize the chain so Activity shows 'Pending' and preserves the post-spend balance
- ✓ Mine a block on the new chain so the payment returns to 'Confirmed' with its updated 'Block'

### Visual Checkpoints

- `80-reorg-pending` — Activity shows the reorganized payment as 'Pending'
- `81-reorg-confirmed-again` — Payment detail shows 'Confirmed' under 'Block'

## 22. Settings, sync diagnostics, explorer presets, chain verification, phrase copy, and design papers

Walks onboarding iCloud re-check, Appearance switching, Sync now and diagnostics copy, Block explorer presets and custom URL, Chain verification from genesis, gateway checks, recovery phrase copy, and Design papers.

### Steps

- ✓ Create the wallet via 'Create new wallet' and reach 'Up to date'
- ✓ Switch 'Appearance' to 'Dark' and back to 'System'
- ✓ Run 'Sync now' and copy diagnostics via 'Copy sync diagnostics'
- ✓ Configure 'Block explorer' presets, 'Custom' URL, and 'What this trades away'
- ✓ Toggle 'Verify the chain from genesis' on, sync to 'Up to date', and turn it off
- ✓ Run 'Check gateways and reconnect' on 'Peers and routing'
- ✓ Open 'Show recovery phrase' and tap 'Copy recovery phrase'
- ✓ Open 'Design papers' and read 'A phone wallet'

## 23. Receive labels, signer management, saved recipients, priority send, and payment detail actions

Exercises Receive copy and address labels, Hardware wallets and keys add/rename/remove, Saved recipients add/rename/card/choose/remove, High priority Send with New payment, and sent/received payment detail actions.

### Steps

- ✓ Copy address and save 'Salary' label on 'Receive'
- ✓ Save signer 'Bob', rename to 'Robert', and tap 'Remove signer'
- ✓ Fund the labeled receive address to '5,000,000 sats'
- ✓ Add 'Carol', rename to 'Caroline', pick 'High' fee, send, and remove
- ✓ Save sent payment recipient 'Dave' via 'Save recipient' and remove
- ✓ Edit label to 'Monthly salary', save sender 'Employer', attach destination, and remove sender

## 24. Multisig builder steppers, recovery key, nested accounts, new address, and draft discard

Skips Bluetooth onboarding, exercises multi-key members, threshold and recovery steppers, recovery key paste and removal, nested account creation and removal, address advancement, and multisig spend draft reopening and discard.

### Steps

- ✓ Dismiss Bluetooth onboarding with 'Not now' and sync to 'Up to date'
- ✓ Configure 'Vault' builder steppers, 'A recovery key', and create with 'Members · 3'
- ✓ Open the account and advance its receive address with 'New address'
- ✓ Create 'Nested' using Vault as a member and remove it via 'Remove account'
- ✓ Fund Vault to '5,000,000 sats', draft a '1 of 2' spend, reopen, and 'Discard draft'

## 25. Balance protection cards, Ledger recovery setup, iCloud backup, export, delete, and file restore

Exercises Home protection cards above half a bitcoin, two-of-three Ledger setup with a recovery key, Profiles cancel-add, Automatic iCloud backup toggle and Home link, backup file export with recovery phrase, wallet deletion, iCloud restore re-check, and seeded backup file restore.

### Steps

- ✓ Allow Bluetooth and tap 'Not now' on the nearby Ledger card
- ✓ Fund to '55,000,000 sats' so 'Protect it with a Ledger' and multiparty cards appear
- ✓ Dismiss multiparty card and finish 'Protect it with a Ledger' with policy '2 of 3'
- ✓ Toggle 'Automatic iCloud backup' off and on, cancel 'Add a profile', and export with 'Include recovery phrase'
- ✓ Delete the wallet, check iCloud restore, and restore '3,000,000 sats' from 'Restore from a file'

## 26. Saved people, revealed funding addresses, and sender-lookup consent

Configures a local loopback explorer, receives a P2WPKH payment revealing a funding address and a Taproot payment requiring explorer consent, verifies inferred-funding and address-reuse review warnings, exercises sender-lookup cancel and confirm, saves a destinationless sender, attaches a destination by typing, and saves and renames a sent recipient.

### Steps

- ✓ Set 'Block explorer' to 'Custom' loopback URL 'http://127.0.0.1:1'
- ✓ Receive payments totaling '10,500,000 sats' and dismiss the hardware card
- ✓ Save 'Bank' from its revealed funding address and see both warnings on 'Review payment'
- ✓ Exercise 'Find funding addresses with 127.0.0.1' consent, choose 'Bank', then save destinationless 'N'
- ✓ Attach a destination to 'N — add destination', send, save 'Bob', and rename to 'Bob2'

## 27. Cross-device multisig account, draft, and signer sync via iCloud

Two devices share an iCloud directory and verify account rename, receive-index advancement, Ledger registration sync, partial PSBT draft adoption and cross-device signature combination, draft discard sync, account removal sync, and signer rename and removal sync.

### Steps

- ✓ First device pairs 'Nano', saves 'Peer' and 'Drop', and creates 'Vault' and 'Temp'
- ✓ Second device joins Vault as 'Local' before funding
- ✓ First device sees '5,000,000 sats', taps 'New address', and drafts a '1 of 2' spend
- ✓ Second device enables iCloud, syncs 'Vault', adopts the draft, and signs to '2 of 2'
- ✓ First device combines to '2 of 2', taps 'Discard draft', removes Temp, renames 'Peer2', and removes 'Drop'
- ✓ Second device syncs draft discard, Temp removal, and signer 'Peer2'

## 28. Watch-only multisig join warnings, PSBT paste validation, broadcast, and in-flight spend controls

Exercises a recovery-only join warning with descriptor typing, watch-only account arrival via iCloud, empty and malformed PSBT paste errors, combining a co-signer signature to broadcast from a watch-only device, and in-flight Rebroadcast and Give up before on-chain confirmation.

### Steps

- ✓ First device creates 'Watch', funds '5,000,000 sats', prepares a '1 of 2' PSBT, and taps 'Discard draft'
- ✓ Second device checks recovery-only join policy '2 of 2' and opens watch-only account
- ✓ Watch-only device handles PSBT paste errors, combines to '2 of 2', and broadcasts 'Payment sent'
- ✓ Tap 'Rebroadcast' and 'Give up on this payment', then verify 'Confirmed' after mining
