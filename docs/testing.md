# Testing the Lean app

Winnow 0.9.x is written in Lean 4. This guide describes how this repository's
app is tested and what its journey media show. The Swift app's suites
(WalletCoreTests, AppTests, the single signet journey) ended with the Swift app,
whose main stopped at 0.8.13 and whose tags on branches ran to v0.8.21; their
history stays in [winnowwallet/winnow](https://github.com/winnowwallet/winnow).
[PORT.md](../PORT.md) lists how each ported part is verified, and the
[script index](../scripts/README.md) describes the helpers named below.

## CI

Every pull request that is ready for review and changes more than the docs (`*.md`,
`docs/`) runs LeanNative's reusable `ios-app` workflow
([`.github/workflows/ci.yml`](../.github/workflows/ci.yml)) on GitHub's hosted macOS runners,
and so does main: on every push, and by hand (after a push whose run failed, or
a force-push, which starts no run, before tagging). Every run is the same full run, and
`release.yml` looks for one on the tag's tree that is not a pull request's.
While the repository variable `MACOS_RUNNER` is set, this repository's own
branches run on that label (a self-hosted Mac) instead; a fork's pull request
always runs on GitHub's.
Three jobs start at once, and each builds the Lean from the cache.

| Job | What it runs |
| --- | --- |
| `lean` | Builds `Lean/` and `LeanApp/`, which checks every proof, and the test executables; imports the census peer list (`scripts/import-census`). Then, all at the same time: `scripts/check-core` (the core library's imports held to their list), `scripts/check-proofs` (nothing that runs imports a proof, modules that run state no theorem, no `sorry` or new axiom, no `!` indexing in the modules listed as bounds-clean), `scripts/check-shell-names` (the iOS project prepared without Xcode: no string in the app's C is a shell capability the manifest does not list), `census-check` on that list, the scripts' unit tests (`scripts/tests`), `multisig-test`, `ledger-test`, `silent-payment-test`, `card-keys-test`, `crypto-test`, `segwit-test`, `secpct-test` (2,000 keys), `pqsb-test` (quantum-safe locks: the script and its interpreter against the two mainnet spends of a lock, keys, searches and whole spends against an implementation of its own, the fast search against the plain one), `scripts/secp-vectors --check`, `fuzz`, `zcash-test` (`Zcash/`: the Zcash peer protocol's messages there and back, one `version` against bytes written out by hand from Zebra's writer, the limits Zebra enforces from both sides of each line, framing under Zcash's magic bytes, and 5,000 damaged bodies), `zcash-io-test` (one Zcash peer connection over real sockets on the loopback interface, against fake peers: the handshake and what it sends, each peer the wallet refuses, a question and its answer, blocks collected and collected short on a `notfound`, the byte bound on a burst, what arrives unasked, the keepalive, a closed connection), `zcash-bench --quick` (`Ironwood/`: the Pasta arithmetic the Zcash speed test times, each routine checked against a plainer one), `records-test`, `multisig-app-test`, `ledger-transport-test`, `cloud-backup-test`, `device-sync-test`, and `scripts/ci-regtest`'s six suites as six lines, each against its own disposable regtest Bitcoin Core (the pinned release `scripts/install-bitcoin` downloads): `io-test`, `backend-test`, `multisig-differential` (`MULTISIG_CASES`, 9, six of them nested), `card-regtest`, `segwit-regtest` (a `wsh(sortedmulti(2, …))` account with one fixed key: Core's wallets and this one sign together, and Core's chain confirms; `backend-test` has the app's side of the same: the account joined from its descriptor, a payment Core built and co-signed checked, signed and broadcast by the app) and `pqsb-regtest` (a quantum-safe lock of level 64 and one of level 72, paid by Core, searched for and signed here, taken by Core's mempool under its default policy and mined; `backend-test`'s `pqsbFlow` has the app's side: a lock made, paid once, moved out, with the failures and reorganisations on the way); and the fourteen journeys headless against the app itself (LeanNative's `wire-journey`). |
| `app` (three at once) | The same build and import; the Debug simulator build, checked for Swift; the UI journeys split across three runners, four or five each (`ui-journey-shards`: create-receive-send, the 2-of-3, the fee bump and Retry on the first; the two Ledger journeys, census, silent payments and spent-elsewhere on the second; the card for one person, post-backup card restore, SegWit v0 multisig, the account that follows devices and two wallets on one device on the third). |
| `media` | Once all three parts pass: their evidence joined into the `journey-media` artifact (one video, the journeys in order). |
| `release` | The same build and import; the Debug and Release simulator builds and the Release device build, each checked for Swift; the test-mode check. |

The test-mode check (LeanNative's `test-mode-check`, set by `ci.yml`'s
`test-mode-env`) launches both simulator builds with test mode's environment:
Debug must start the test run and journal it, Release must ignore it and boot
into its ordinary storage.

## The fourteen journeys

The UI journeys are Lean (`LeanApp/Journeys.lean` and `LeanApp/Journeys/`), run
on the Mac. Each step is one command to LeanNative's journey driver, the one
XCUITest in the app's UI test target; each check is Lean, against the node. Each
journey launches the app in test mode in a simulator against a regtest node,
finds controls by the identifiers the views give them, and checks the app's
results against the node. CI's simulator is an iPhone 17 Pro (`ci.yml`'s
`ui-device-type`).

- `createReceiveSendConfirm`: create a wallet, receive from the node,
  review and send a payment the node accepts, see it confirm.
- `ledgerPairVerifySpend`: pair test mode's simulated Ledger, have it
  verify the receive address, and spend with the phone's and the Ledger's
  signatures.
- `multisigTwoOfThreeWithRecovery`: a 2-of-3 with two Bitcoin Core
  wallets, built in the app. The first address is Core's; the phone and both
  Cores sign, and Core accepts a witness with exactly two signatures. After the
  one-day delay the phone alone spends on the recovery path.
- `shippedCensus`: the census peer list the build ships shows in Settings
  on mainnet.
- `silentPaymentSend`: pay a BIP352 code. The node's transaction pays the
  one output that backend-test's receiver, written from the BIP's receiving
  side, finds, and the receipt shows its address.
- `feeBumpReplaceConfirm`: send at a low rate (an override under the node's
  relay floor resolves to the floor first), then bump the fee from the
  unconfirmed payment's screen. Core checks the replacement: the same coins,
  the same payment, a higher fee, the original gone from the mempool, and
  the replacement is the one that confirms. The Transactions list shows it
  confirmed with its fee and the original's row marked replaced.
- `spentElsewhere`: the same recovery phrase, in a Core wallet, spends the
  phone's coins. A review whose coin has gone fails when signed, on the Send
  screen, which works again. Then the phone pays with a coin the node has
  already seen spent at a higher fee: the node requests the transaction and
  refuses it. Peers never say so, so the phone reports it as sent, and it
  finds out from the block: Send and the Transactions row say replaced, the
  balance drops and the fee bump goes. A payment of two coins, one of them
  spent the same way, gives the other coin back, and the phone spends it.
- `accountFollowsDevices`: two launches with two seeds are two devices of one
  person, and a directory both are given stands in for their iCloud
  (`WINNOW_E2E_CLOUD`; test mode has no iCloud otherwise). The first pairs test
  mode's simulated Ledger (`Nano X`), builds a 2-of-2 with a Core key, is paid
  and saves its backup. The second, a different wallet with no Ledger attached,
  is told nothing: it lists the account by itself under Watching with the
  balance its own scan confirms and the next address Core derives, says it only
  watches, lists the paired Ledger under Hardware wallets and keys as paired on
  another device, and confirms reading the other device's backup under iCloud
  backup (`cloudDevicesNote`).
- `twoWalletsOneDevice`: Settings → Profiles → Add a profile makes a second
  profile beside the first, through the onboarding there already is, and Home's
  profile pill renames it to `Savings`. While `Savings` stays open, the node
  pays the inactive first profile; global sync scans through the tip in the
  background, `Savings`'s balance stays `0`, and switching to the first profile
  shows the payment already there. `Savings` then builds a 2-of-2 of itself and
  the first profile and the node pays it. A payment from it is signed by the
  profile that is open, handed to the other with "Switch to … and sign", which
  opens and signs with its own key; the node takes the witness with both
  signatures.
- `retryAfterNoPeers`: the node goes off the network (`setnetworkactive
  false`) while the app is in the background. Back in the foreground, Home
  says it couldn't reach the network and offers Retry. With the node back,
  Retry reconnects before the pool's own redial would, and the wallet finds
  a payment. The node goes back on the network however the journey ends.
- `ledgerCardTwoOfTwo`: onboarding ends with the Bluetooth card and test
  mode's simulated Ledger brings the Ledger card over the home. Set up pairs
  it, creates the 2-of-2 of this phone and the Ledger, registers it on the
  Ledger and has the Ledger show the account's first address to compare. The
  node pays that address and the account sees the coin.
- `cardForOnePerson`: on Receive, Bob makes a card for one person, Dana
  (issue #94): a code under a card's prefix (`twinnowcard1p…`), with no tweak
  and neither of the wallet's keys in it, shown the same when asked again, and
  an ordinary address for her that is the card's first and distinct from his
  own. A second wallet (Dana) tests that pasting the bare `twinnowcard1p…` code
  into Send is refused with guidance to Saved recipients, saves Bob from the
  full card under Saved recipients, and pays him twice at two distinct derived
  addresses (`0` and `1`) without an address-reuse warning. Bob reopens his
  wallet, sees both payments named `"Received from Dana"` in Activity, verifies
  Dana's ordinary address on Receive rotated past both paid indices to index
  `2`, and spends both card coins back to Core. The headless run answers the
  device-authentication prompt itself; that making a card asks, and that
  declining makes none, is `records-test`'s.
- `cardRestoreFromBackup`: Bob creates a wallet, waits for its pre-card iCloud
  backup (over `WINNOW_E2E_CLOUD`) and turns automatic backup off so the cloud
  copy stays frozen before any card exists, then issues Dana's card on Receive
  and receives funding to it. A fresh device restores that pre-card backup from
  iCloud, discovers the post-backup card coin through card-restore scanning,
  shows it in Activity, and spends it back to Core.
- `segwitMultisigJoinSign`: reads this phone's key, builds a SegWit v0 2-of-3
  descriptor (`wsh(sortedmulti(2, …))`) with two Bitcoin Core wallets, and
  joins it from its pasted descriptor under Settings → Security → Multisig
  accounts (checking the `2 of 3` policy, Core's first `bcrt1q…` address, and
  that a join-only SegWit v0 account offers Paste a PSBT and no Send from this
  account). Core funds it, builds and pre-signs a PSBT (`1 of 2` at Core's fee,
  broadcast disabled); the phone adds its ECDSA signature (`2 of 2`), finalizes
  and broadcasts, Core accepts the 4-item P2WSH witness (empty dummy, two DER
  `SIGHASH_ALL` signatures and the `sortedmulti` witnessScript), and Activity
  shows the spend confirmed under the account.

Multisig accounts and signers that follow a person between devices have one
journey, `accountFollowsDevices`, over a directory standing in for iCloud, and
the rest headless. `device-sync-test` holds the rules
(`Lean/Winnow/Wallet/DeviceSync.lean`) case by case, then runs two and three
phones, each the real backend with its iCloud flows, over one in-memory iCloud
and Keychain: signers and Ledgers follow, are renamed and removed; an account
arrives, is caught up and shown watch-only; a removal travels, and does not
where coins are; nothing follows with backup off, under another Apple
Account or from a backup whose key has not arrived; and a backup in a form a
restore refuses (an account of another kind, a signer of another shape, a
context that no longer reads) still gives its accounts and signers, while one
that does not open is said so by its date and not fetched again. `backend-test`'s
`devicesFlow` runs two on regtest: the second device finds a coin paid after the
first one's backup by its own scan, and a payment started on one gathers its
signatures across both and confirms. Real iCloud between two real devices is
outside every test here: CloudKit's own transport, the wrapping key's arrival
through iCloud Keychain, and how long either takes.

What the journeys do not cover: a physical Ledger (CI's is simulated; the
owner's Nano X co-signed a mainnet 2-of-2 on 26 October 2026 with the Swift
app), receiving silent payments (Winnow does not), live Tor and I2P gateways,
real iCloud, background tasks scheduled by iOS, and iPad layouts. Two of those
paths run headless instead: `records-test` sends a background task's launch and
expiry through the app's `perform` with a fake shell, and `cloud-backup-test`
declines the device check before the iCloud backup's preparation and restore.
Neither has run against the shell on a phone (LeanNative/leannative#22).

## Run them locally

From the repository root, with the Lean toolchain `leanprover/lean4:v4.35.0`
(elan):

```sh
cd LeanApp
lake build backend-test records-test
./.lake/build/bin/backend-test               # end to end against a fresh regtest bitcoind
./.lake/build/bin/records-test
cd ..
scripts/build-ios Debug                      # the app for the simulator, from a clean checkout
scripts/journeys                             # the UI journeys against a regtest fixture
```

`scripts/journeys` runs the journeys as CI does, on a throwaway simulator
unless `UI_SIMULATOR` names one, and keeps the result bundle, a screen
recording, the screenshots, `journeys.json` (each journey's result and time)
and the app's test-mode journals in `LeanApp/ios/build/ui-journey`. Name
journeys to run only those, for example
`scripts/journeys createReceiveSendConfirm`; `scripts/journeys --wire` runs
them headless against the app itself, in under a minute, into
`LeanApp/build/wire-journeys`.
Tests find Bitcoin Core through `WINNOW_BITCOIND` and `WINNOW_BITCOIN_CLI`,
Homebrew or the PATH; `scripts/ci-regtest` uses the pinned release that
`scripts/install-bitcoin` downloads.

## Fuzzing

`fuzz` ([`Lean/Fuzz.lean`](../Lean/Fuzz.lean), harness in
[`Lean/TestKit/Fuzz.lean`](../Lean/TestKit/Fuzz.lean)) is the port of the Swift
app's `Tools/Fuzz`. It runs in the `lean` job on every run, with a seed taken from
the commit, so each commit tries new inputs and a failure replays from the line it
prints. There is no separate job and no schedule.

It mutates known-good inputs for 31 targets: the fifteen upstream had, the same
address and silent payment rules past their checksums, the files and Ledger
replies upstream's harness could not reach, seven for ECDSA and SegWit v0
multisig accounts (below), and `device-sync`, which reads the stamps another
device's backup carries and requires that they never make a device take back an
account removed there or remove one that was not. A check parses the input and holds what
parsed to what the wallet relies on, mostly that the canonical form parses back to
the same value. A refusal is not a finding. These are:

- **a broken invariant:** the run stops and prints the input and the replay line;
- **a crash:** the run happens in a child under `LEAN_ABORT_ON_PANIC=1`, because
  compiled Lean otherwise prints a panic and carries on with a default value. The
  parent prints the case the child was on;
- **a hang:** the parent kills a child that stays on one case for 30 seconds.

A round trip can't see a reader that takes too much, because the value survives
it. So the transaction, block, filter and control block targets, and every message
but `version`, also require the canonical form to be the input's own bytes, and the
binary targets splice in CompactSizes written wider than their value. A PSBT can't
be held to that: its canonical form is version 2, whatever arrived.

The seven for ECDSA and SegWit v0 multisig accounts are not all parsers:

- `ecdsa-der` reads a signature in DER strictly (BIP66) and requires what it took
  to be written back as the same bytes;
- `ecdsa-verify` takes a signature, a digest and a key. A signature the verifier
  accepts must be in range, must satisfy ECDSA's equation on plain numbers
  (`Lean/TestKit/CurveOracle.lean`, which shares no code with the verifier) and
  must be refused with `s` in the upper half; one refusal in eight is put to the
  same equation as well;
- `ecdsa-sign` and `schnorr-sign` take a key, a digest and randomness and are
  differential: the curve code (`SecpCt`) and the signing reference
  (`Lean/Secp/Signing.lean`, run over `k·G` on plain numbers) must return the same
  signature and the same public key, the signature must verify, and one flipped
  bit must stop it verifying;
- `secpct-arithmetic` holds `SecpCt`'s field and scalar operations to plain
  arithmetic on naturals;
- `segwit-descriptor` reads a `wsh(sortedmulti(…))` descriptor and holds the
  account to its own bounds, its canonical text and a P2WSH address at a random
  index;
- `segwit-spend` reads a PSBT and puts it to a fixed account's review, signature
  count, signing and finalizer: a reviewed spend's fee is what is left and at most
  a tenth, a finalized witness is an empty item, exactly the threshold of
  signatures that each verify under a later key of the script, and the script,
  and neither signing nor finalizing changes the transaction.

The proofs say the curve code equals the reference for every input
(`Lean/SecpCt/Gate.lean`); the differential targets say it of the compiled code on
the inputs tried, which the proofs do not reach.

An out-of-bounds `ByteArray` `[i]!` is not caught as a crash. It reads 0 without
panicking, so only a target's invariant can notice it.

```sh
cd Lean
.lake/build/bin/fuzz --iterations 2000 --seed 0x57494e4e4f575055
.lake/build/bin/fuzz --target psbt --seed 0xa1 --iterations 500 --save /tmp/fuzz
```

Keep the `--target` a failure printed when you replay it: every target draws from
one generator, so narrowing it changes the inputs. To keep an input as a regression,
copy it from `--save` to `Lean/Vectors/fuzz/<target>/` as a `.bin`. Those are replayed
at the start of every run.

Each target's line in the output says how many mutated inputs it took. A target
that takes none is only testing refusals, and the run refuses to start if none of a
target's seeds parses. `address` and `silent-payment-address` always take none,
because a mutation breaks the checksum: `address-program` and `silent-payment-keys`
cover the same rules past it.

`fuzz` reaches what `Lean/` holds. The stores in `LeanApp/` (people, labels, sealed
files) are not targets yet. It also can't see a wrong answer that is
self-consistent: for that the tests compare with Bitcoin Core or published vectors.

## The journey media

After the journeys, LeanNative's `journey-media` (`ci.yml`'s `journey-media`
input, with the website's names as its options) turns the run into the
`journey-media` artifact: the screenshots, a browser copy of the recording and
`journey-provenance.json` (the run, source commit, device, each test's result
and seconds, and each file's SHA-256).

The website ([winnowwallet/website](https://github.com/winnowwallet/website))
downloads that artifact from the newest successful `ci.yml` run on this
repository's main, checks every file against the provenance file, and builds
its homepage gallery and [recording page](https://winnowwallet.com/recording)
from it. When the fetch fails, the site publishes its committed reference media
from the Swift app instead.

The result bundle and logs are what establish a pass. The recording and
screenshots show the run; they do not replace its assertions, and they are
evidence only for the commit and device their provenance names.
