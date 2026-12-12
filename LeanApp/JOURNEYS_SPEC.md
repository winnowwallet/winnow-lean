# Living Specification

## 1. Create a wallet, send bitcoin, bump fees, pay privately, go offline, and route via Tor

A person creates a wallet, receives 10,000,000 sats, sends and confirms a payment, checks the relay fee floor and RBF-bumps a low-rate send, sends a BIP352 silent payment, recovers from losing peers via Retry, switches to Tor-only manual peer routing, and inspects the bundled mainnet census and backup sheets.

### Steps

- ✓ Create wallet via 'Create new wallet', open 'Receive', and fund '10,000,000 sats'
- ✓ Review and send '1,000,000 sats', confirm 'Payment confirmed', and check Activity
- ✓ Check 'Network floor', send at a low rate, 'Bump fee' via 'Sign & replace', and confirm 'Replaced'
- ✓ Pay silent payment code '150,000 sats' and confirm 'Paid on chain to'
- ✓ Drop networking while backgrounded, see 'Offline', and reconnect via 'Retry' before pool redial
- ✓ Switch 'Gateway routing' to 'Manual' with 'Tor peers' only and receive over Tor
- ✓ Verify bundled mainnet census 'Observed' count, app 'Version', and Backup / Multisig entry points

### Visual Checkpoints

- `01-receive` — Receive sheet displays 'Receive' and 'New address'
- `02-home-funded` — Home displays balance '10,000,000 sats' and 'Up to date'
- `03-send-review` — Send review displays 'Amount' of '1,000,000 sats' and 'Send payment'
- `04-send-confirmed` — Send receipt displays 'Payment confirmed'
- `05-home-after-send` — Home displays the confirmed spend in 'Activity' beside 'Receive' and 'Send'
- `06-fee-bump-review` — Bump fee review shows 'Replacement fee' and 'Sign & replace'
- `07-fee-bump-confirmed` — Activity displays the replacement as 'Confirmed' and the original as 'Replaced'
- `08-silent-confirmed` — Send receipt displays 'Payment confirmed' and 'Paid on chain to'
- `09-home-offline` — Home displays the 'Offline' network warning
- `10-tor-routing` — Peers and routing shows 'Manual' routing with 'Tor peers' enabled
- `11-settings-census` — Peers and routing shows 'Mainnet peer list' with 'candidates.'
- `12-backup-file-sheet` — Backup file sheet displays 'Backup file' and 'Include recovery phrase'
- `13-icloud-sheet` — iCloud backup sheet displays 'Automatic iCloud backup'

## 2. Taproot 2-of-3 multisig with timed recovery and SegWit 2-of-3 co-signing

On one wallet, a person builds a two-of-three Taproot multisig account with two Bitcoin Core keys and a one-day recovery path, collects both Core signatures to broadcast a two-signature witness, spends the change alone on the CSV-locked recovery path, and then joins, funds, co-signs, and confirms a SegWit v0 two-of-three account.

### Steps

- ✓ Build 'Phone and two Cores' with 'Members · 3' and 'Recovery after a delay'
- ✓ Open the account, verify Core's first address, and fund '5,000,000 sats'
- ✓ Start a spend from the account and sign to '1 of 2' with broadcast disabled
- ✓ Combine both Core PSBTs ('2 of 2', '3 of 2'), broadcast, and confirm in Activity
- ✓ Background, mine past recovery delay, choose 'Recovery path', and confirm CSV-locked spend
- ✓ Open 'Join an account' and read "This phone's key" for the SegWit descriptor
- ✓ Join 'Exchange' with policy '2 of 3', fund '5,000,000 sats', and review Core's PSBT
- ✓ Sign SegWit spend to '2 of 2', broadcast 'Payment sent', and confirm 'Exchange'

### Visual Checkpoints

- `20-multisig-build` — Builder shows 'Recovery after a delay' and 'After about 1 days'
- `21-multisig-funded` — Account page shows policy '2 of 3' and balance '5,000,000 sats'
- `22-multisig-collect` — Collect signatures displays 'Finalize and broadcast' and 'PSBT to share'
- `23-multisig-recovered` — Recovery spend receipt displays 'Waiting for confirmation'
- `24-segwit-join` — Join an account validates 'Exchange' with policy '2 of 3'
- `25-segwit-signed` — Awaiting signatures shows '2 of 2' ready to 'Finalize and broadcast'

## 3. Ledger nearby setup, address verification, co-signed spend, and firmware/app floors

A person sets up a nearby Nano X (OS 2.8.2, Bitcoin app 2.6.0) from the home card, verifies the derived receive address on the Ledger, transfers funds from the wallet and co-signs a two-of-two spend, then confirms an outdated Nano X OS (2.8.0) and an outdated Bitcoin app (2.5.1) are refused, an unlisted model pairs as unjudged on OS, and a pre-firmware backup opens the six-step Don't panic move guide.

### Steps

- ✓ Set up nearby 'Ledger Nano X nearby.' to create '2 of 2' account and verify on Ledger
- ✓ Fund wallet to '10,000,000 sats', transfer to Ledger, and confirm 'Moved to Ledger vault'
- ✓ Co-sign with 'Sign with Ledger', broadcast, confirm, and inspect checked 'OS 2.8.2' and 'Bitcoin app 2.6.0'
- ✓ Block outdated 'Nano X, OS 2.8.0: too old.' and outdated 'Bitcoin Test app 2.5.1: too old.' on pairing and signing
- ✓ Pair unlisted 'Future Ledger' showing 'no minimum OS version is listed for this model'
- ✓ Restore pre-firmware backup, inspect unchecked cautions, and verify the six-step "Don't panic" guide

### Visual Checkpoints

- `30-ledger-nearby` — Nearby card displays 'Ledger Nano X nearby.' with 'Set up' and 'Not now'
- `31-ledger-compare` — Ledger setup displays 'Compare the addresses' and 'They match'
- `32-ledger-verified` — Account page shows 'Verify on Ledger' and 'The Ledger derived this same address.'
- `33-ledger-signed` — Collect signatures shows '2 of 2' after signing with the Ledger
- `34-ledger-confirmed` — Send receipt displays 'Payment confirmed'
- `35-ledger-outdated` — Pair a Ledger displays 'Nano X, OS 2.8.0: too old.' and '2.8.2'
- `35b-ledger-app-outdated` — Pair a Ledger displays 'Bitcoin Test app 2.5.1: too old.' and '2.6.0'
- `35c-ledger-sign-outdated` — Collect signatures displays 'Bitcoin Test app 2.5.1: too old.' and '2.6.0'
- `36-ledger-unlisted` — Signer detail shows 'Ledger, OS 1.0.0, Bitcoin app 2.6.0' with 'no minimum OS'
- `37-ledger-unchecked` — Account page shows 'Firmware never checked.' and "Don't panic: Move to a new Ledger key"
- `38-ledger-move-guide` — Move guide lists step '6. Send the coins'

## 4. Person cards: create, pay twice, rotate, restore from pre-card iCloud backup, and spend

Bob freezes a pre-card iCloud backup and creates a card for Dana. Dana sees Send block a bare card code, saves Bob, and pays him twice at distinct addresses. Bob confirms Received from Dana labels and rotation, and a fresh device restores the pre-card iCloud backup to recover and spend both card coins.

### Steps

- ✓ Bob freezes his pre-card 'iCloud backup' and creates a card for 'Dana'
- ✓ Dana sees Send refuse the bare card code, saves 'Bob', and pays him twice
- ✓ Bob reopens his wallet, sees 'Received from Dana' for both payments, and sees Dana's rotated address
- ✓ Fresh device restores Bob's pre-card iCloud backup, discovers '1,500,000 sats', and spends both card coins

### Visual Checkpoints

- `40-card-for-dana` — Receive shows 'card for Dana' and 'If Dana uses Winnow'
- `41-card-payer-review` — Send review shows recipient 'Bob' for '1,000,000 sats'
- `42-card-received` — Activity shows 'Received' and 'from Dana' with balance '1,500,000 sats'
- `43-card-restore-icloud` — iCloud restore sheet lists the saved 'Wallet' backup
- `44-card-restore-found` — Restored wallet shows '1,500,000 sats' and 'Up to date'
- `45-card-coins-spent` — Restored wallet displays the confirmed spend in 'Activity'

## 5. Two profiles on one device sync globally, co-sign, and follow to a second device via iCloud

A person adds a second profile renamed Savings, verifies global sync credits the inactive first profile, pairs a Ledger and builds a two-of-two account between both profiles, signs across both profiles to broadcast a spend, and launches a second device on the same iCloud to see the account under Watching and the Ledger paired on another device.

### Steps

- ✓ Dismiss nearby Ledger card and inspect first profile's 'Receive' address and 'Join an account' key
- ✓ Add a second profile via 'Add a profile', rename it to 'Savings', and verify global sync to the inactive profile
- ✓ Pair 'Nano X', build 'Both wallets' with 'Members · 2', and fund '5,000,000 sats'
- ✓ Start a spend from 'Savings', switch profiles to sign '2 of 2', broadcast, and save iCloud backup
- ✓ Launch a second device on the same iCloud and see 'Both wallets' under Watching and 'Nano X' synced

### Visual Checkpoints

- `50-profiles-renamed` — Profiles sheet shows 'Savings' marked 'Open'
- `51-profiles-global-sync` — First profile opens already synced with '3,000,000 sats' and 'Up to date'
- `52-profiles-cosigned` — Awaiting signatures shows 'Signatures' at '2 of 2' after switching profiles to co-sign
- `53-devices-watching` — Watching list shows 'Both wallets' with 'Watch-only on this device'
- `54-devices-ledger-sync` — Hardware wallets and keys shows 'Nano X' with 'Paired on another device.'
