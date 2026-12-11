# iCloud wallet backup

Winnow automatically uploads an encrypted wallet backup when iCloud is
available. It is on by default. Settings → Backup shows **Backing up**,
**Backed up** or **Not backed up** (its Settings row also says **Off**, and
**Not available** in a build without the iCloud entitlement) and holds the backup switch, the backup file
and the recovery words; while nothing is backed up, the home offers a backup
file instead. The wallet remains usable without an Apple Account.

Keep a current manual file and recovery words. A successful save date confirms
that CloudKit accepted ciphertext. It does not establish that the wrapping key
has synchronized or that recovery has been verified on another device. See the
[manual backup guide](../docs/import.html) for the available file-import route
and its limits.

## Contents and ownership

The backup includes this phone's recovery phrase, wallet descriptor, tracked
funds, payment history and address counters. Its app context
also includes saved people and payment cards, sender names, receive-address
labels, display name and the Advanced switch (still written and read, no
longer applied: the app has one mode). Watch-only and xprv-only wallets use manual files because
this automatic format requires a mnemonic. Peer and explorer endpoints stay
device-local. Manual file export does not include the extra app context.

The implementation is in Lean:

- [CloudWalletBackup](../Lean/Winnow/Wallet/CloudWalletBackup.lean) encodes and
  authenticates the encrypted envelope.
- [CloudStateLog](../Lean/Winnow/Wallet/CloudStateLog.lean) defines the
  append-only hash-chained stateful log entries, AES-256-GCM AAD envelopes,
  chain verification, deterministic replay, multi-device merge, rollback and
  equivocation detection, and compacted checkpoints.
- [CloudBackup](../LeanApp/WinnowApp/Real/CloudBackup.lean) is the controller: it
  owns preferences, preparation, retries, account binding and successful-save
  state. The CloudKit store (private records) and the separate wrapping-key
  store come in as interfaces: on the phone LeanNative's shell capabilities
  `cloudkit.*` and `keychain.*`, in tests memory versions.
- [Real/CloudStateLog](../LeanApp/WinnowApp/Real/CloudStateLog.lean) is the
  stateful-log controller: it owns the per-wallet local state file
  (`cloud-state-log.json`), serializes appends, enforces store-then-sign before
  stateful SHRINCS signing, polls peer log streams and writes checkpoints.
- [CloudAppState](../LeanApp/WinnowApp/Real/CloudAppState.lean) is the app
  context inside the encrypted copy, and
  [CloudApp](../LeanApp/WinnowApp/Real/CloudApp.lean) the app's side: when a
  backup is prepared and updated.

The wallet library (`Lean/Winnow`) owns the wallet import format and the
contact-card rules; it has no CloudKit dependency.

## Encryption and update behavior

The phrase and wallet state are sealed separately with AES-256-GCM. App context
is inside the authenticated wallet ciphertext. The random wrapping key uses a
separate synchronizable iCloud Keychain service, accessible while unlocked.
CloudKit stores ciphertext with a backup ID, network and save date. The local
signing key retains its device-only, user-presence access controls.

Access to the cloud ciphertext and its wrapping key is sufficient to recover
the backed-up signing secret. This adds trust in Apple Account and iCloud
Keychain security and recovery. No phrase or plaintext wallet bundle is written
to the upload staging file.

Initial preparation uses device authentication. Existing wallets initialize at
a foreground opportunity, with at most one backup authentication per foreground
session; an unavailable Apple Account does not itself prompt. Automatic updates
reuse the encrypted phrase and export fresh public wallet state after refresh,
without rereading the signing key. Pending sends defer updates, so the displayed
save date can lag.

The opt-out is stored separately from upload configuration. Failures retry in
the foreground with backoff from 60 seconds up to five minutes. The first
available account is pinned before upload; later account changes cannot
overwrite that copy. Failure, cancellation, a wallet switch or an account
mismatch cannot advance the successful-save date. Backup records have independent
IDs, one per device; the wallet itself is not synchronized between devices. Its
multisig accounts and signers are: see [Your other devices](#your-other-devices).

Version 2 includes authenticated app context and, when a wallet has state-log
entries, optional authenticated state-log head and checkpoint metadata
(`stateLog`). Backups without `stateLog` omit the field and keep byte-for-byte
identical v2 digests. Version 1 remains readable and lacks both; an automatic
update can upgrade it without rereading the phrase. The envelope is bounded to
32 MiB and app context to 10 MiB, with tighter structural bounds in individual
stores. Validation precedes changes to wallet or Keychain state.

Disabling automatic updates keeps the existing cloud copy. Deleting the local
wallet also leaves that copy.

## Your other devices

Multisig accounts and signers (paired Ledgers, saved keys) follow a person
between their devices through these same records. Nothing else is stored for
it: no new record type, no new key, no schema change. Each device's wallet box
already lists its accounts and signers; a device keeps in step by opening the
wallet boxes of the other backups on its network, with their keys from iCloud
Keychain, and taking what it lacks. It never opens another backup's phrase box,
so no key or recovery phrase reaches a device this way. A device whose wallet
is a different one shows an account it took as watch-only; one restored from the
same backup holds the same key and signs.

The rules are [DeviceSync](../Lean/Winnow/Wallet/DeviceSync.lean) (what one
device does with what another's backup says, with no file or network in it);
the app's side is [Real/DeviceSync](../LeanApp/WinnowApp/Real/DeviceSync.lean).

- **What follows.** An account's descriptor, name, address counters, the
  Ledger's registration of it, and a payment awaiting signatures; a signer's
  keys and name. An account arrives with the other device's coins and history,
  current to the block that device had scanned; the receiving device scans the
  blocks between that one and its own itself before it watches the account, and
  shows it as catching up until then.
- **What does not.** The wallet's own key and coins, peer and explorer
  settings, and a payment already broadcast but not yet confirmed (the other
  device sees it when a block takes it).
- **Stamps.** The backup's app context carries, for each account and signer,
  when it was added, removed, renamed, registered or its draft changed, and on
  which device (`sync`). The later change wins; address counters take the
  highest; two copies of one payment are combined, so signatures made on two
  devices add up. A device never stamps behind a stamp it has seen, so two
  clocks that disagree do not reorder changes one device made after seeing the
  other's.
- **Removal.** Only the app's own Remove removes elsewhere; a deleted wallet or
  a file set aside removes nothing. A removal that reaches a device still
  seeing coins or a payment in the account is not followed there: that device
  keeps the account and the others take it back.
- **Older backups.** One written before this carries no stamps. Its accounts
  and signers are still taken, as added at the beginning of time, so a removal
  made since beats them, and its names never replace a device's own.
- **Read apart from a restore.** A restore refuses a whole backup for one thing
  this wallet does not keep (a MuSig2 account of the shared-account Winnow, a
  signer list of an older shape), so that it never loses an account in
  silence. A device keeping in step restores nothing, and reads each account
  and signer by itself (`CloudWalletBackup.shared`): the ones that read are
  taken and the rest are counted. The stamps are read from the app context by
  themselves, whether or not the rest of it still reads. 0.9.17 and 0.9.18
  used the restore's reading, and said of any such backup only that it "could
  not be read yet", every minute, on every device.
- **What Settings says.** Settings → Backup → iCloud backup gives when the
  other backups were checked and how many were read. For one that was not: when
  it was saved and why. Its key has not arrived from iCloud Keychain (looked
  for again each round, before anything is downloaded); it does not open, or is
  no backup this build reads (not fetched again while the app runs unless it is
  saved again); or iCloud did not hand it over this time.
- **When.** There is no push: the app's shell has CloudKit's records and no
  subscriptions. A device looks when it comes to the foreground and then about
  once a minute while open, and saves its own backup a few seconds after a
  change. A backup already read is not downloaded again until it is saved
  again.
- **Off.** With automatic backup off for a wallet, without an Apple Account, or
  under a different account than the one the backup is bound to, nothing is
  read and nothing follows; the wallet works as before.

## Several profiles on one device

A device can keep more than one profile (wallet) for a network (Settings → Profiles). Each
has its own backup record, made by this device for that wallet, and its own
"automatic backup off" switch; the list of wallets with automatic backup off is
the network's, kept by wallet id. Restoring from iCloud while a wallet is
already kept adds the restored one beside it, in a directory of its own
(`wallets/<number>/` under the network's), and never replaces one: the restore
list names the wallet each backup is of, read from the backup's wallet box with
its key from iCloud Keychain, and leaves out the backups of wallets the device
already keeps. A wallet already kept is refused if it is asked for anyway.

The automatic keeping in step still opens no recovery phrase. A second wallet
reaches a device only by the person's own Restore, with the device check a
restore has always asked for. Each wallet on a device reads the others' backups
as it reads another device's, so an account one of them joins is listed under
the others too; the home shows it only under the profile whose key is in it, and
a payment is handed to that profile ("Switch to … and sign"). Each profile's
backup also carries its name and when it was given; the latest name wins.

The backups of profiles that are not open are kept current as their scans move
(they are scanned in every pass), so another device can start from them: a
device that was off takes the newest state another device saved of the same
profile, once its own header chain has the block that backup names
(`lastKnownBlockHash`), and its scan begins there. A backup whose block this
chain does not have is not taken; a restore or an arriving account whose block
it does not have goes back a day, or below the payment in the block it lacks,
and is scanned again here.

Limits worth knowing. A device's backup waits while a payment from its own
wallet is unconfirmed, and so does what the others can take from it. Stale backups of installs that are gone stay in iCloud
(nothing here deletes a record) and are read once each. An account whose
arriving copy is older than the first header the receiving device holds waits
for the other device to save a newer one. Two devices that build payments from
the same account at the same moment each see the other's only after a look; the
later one wins and the earlier is replaced.

Validation: `device-sync-test` holds the rules case by case and runs two and
three phones over one in-memory iCloud; `backend-test`'s `devicesFlow` runs two
on regtest, where the second finds a coin paid after the first one's backup by
its own scan and a payment gathers its signatures across both. Real iCloud
between two real devices has not been tried by any test.

## Append-only stateful log

Beside the snapshot `WalletBackup` record, each device maintains an append-only,
hash-chained encrypted state log in CloudKit's private database
(`WalletStateLogEntry`), keyed by `(network, walletID, deviceID)`. Each device's
stream is strictly ordered by `seq : UInt64` starting at `0` without wraparound;
`prevHash` is 32 zero bytes at `seq = 0` and the 32-byte canonical SHA-256
`entryHash` of entry `seq - 1` thereafter.

Every `SealedLogEntry` is sealed with AES-256-GCM under the wallet's
synchronizable iCloud Keychain wrapping key. Canonical JSON additional
authenticated data binds `(version, network, walletID, deviceID, seq, prevHash)`
(`Winnow cloud state log v1|…`), so an attacker with CloudKit write access
cannot forge, reorder, splice or alter entry metadata without failing
authentication. Decoders enforce explicit bounds on entry size (1 MiB envelope,
512 KiB payload), batch length, tracked keys and identifiers before accepting
any record.

Events carried in the log (`StateLogEvent`) cover wallet receive/change address
advances, profile renames, multisig account and signer lifecycle updates
(bridged into `DeviceSync` via `Replica.ofStateLog` and `reconcileWithStateLog`),
compacted checkpoints, and BIP SHRINCS stateful signing state
(`shrincsKeyRegister`, `shrincsReserveCounter`, `shrincsMarkExhausted`). See
[docs/shrincs.md](../docs/shrincs.md) for the SHRINCS construction and state
management rules.

- **Store-then-sign.** `CloudStateLogController.reserveShrincsCounter` serializes
  reservations under a mutex and durably commits `shrincsReserveCounter`
  atomically to local storage (`cloud-state-log.json`) and, when automatic
  iCloud backup is enabled, to CloudKit *before* returning a counter to
  `Winnow.Shrincs.sign`. If either durable commit fails, stateful signing is
  refused. If an existing `cloud-state-log.json` fails to decode or mismatches
  its wallet identity, `loadOrCreate` fails closed (`.settingsUnreadable`)
  instead of resetting state.
- **Multi-device merge, rollback and equivocation.** `pollRemote` verifies both
  the device's own remote stream (catching truncation, missing middle entries or
  tampered links) and peer streams against locally observed `(deviceID, seq,
  entryHash)` heads. SHRINCS counters merge monotonically by `max`, and
  exhaustion dominates every counter. Any detected rollback (`seq < obs.seq`),
  truncation, broken link, or equivocation/fork (`seq = obs.seq` with a
  different `entryHash`, including behind a checkpoint) records an
  `IntegrityAlert` and permanently marks all tracked SHRINCS keys compromised,
  forcing the stateless SLH-DSA fallback rather than risking one-time key reuse.
  Backup snapshots (`BackupLogMeta`) may lag behind live streams, so their heads
  are merged forward without firing false rollbacks while still catching
  equivocation and anchoring live-stream rollback checks; peer backup metadata
  is filtered to the open wallet's ID.
- **Restore safety.** After restoring a wallet backup carrying `stateLog`,
  `CloudApp.restore` binds the account and polls the live remote state log. If
  polling fails or leaves peer entries unread while active SHRINCS keys exist,
  those keys are marked compromised so a static backup cannot reuse post-backup
  counters.
- **Checkpoints.** `createCheckpoint` appends a `StateLogCheckpoint` entry
  carrying `(compactedThroughSeq, compactedThroughHash)`, all known device heads,
  wallet/account/signer floors and every SHRINCS counter, exhaustion and
  compromise flag, allowing local history to be pruned without losing
  monotonicity or rollback detection.

## Apple setup

The app entitlement names `iCloud.com.btcswift.app`. Associate that container
with the `com.btcswift.app` App ID and refresh signing profiles through automatic
signing. Provisioning and production schema deployment are Apple account
operations; an unsigned build does not establish their completion.

[schema.ckdb](schema.ckdb) is authored schema source and defines both
`WalletBackup` and `WalletStateLogEntry`. Import it into development,
then deploy through [CloudKit Console](https://icloud.developer.apple.com/).
Listing backup records requires the `___recordID` query index, `network` query
index and `savedAt` sort index; the stateful log additionally requires query
indexes on `walletID`, `deviceID`, `seq`, `prevHash` and `entryHash` and a sort
index on `seq`. The app uses the private database; do not grant public
database access.

With an authorized management token stored securely in the local Keychain:

```sh
xcrun cktool import-schema --team-id 2858MX5336 \
  --container-id iCloud.com.btcswift.app --environment development \
  --file CloudKit/schema.ckdb
```

Keep management tokens, signing keys and user backup contents out of source,
command arguments and CI logs. Apple documents
[schema deployment](https://developer.apple.com/documentation/cloudkit/deploying-an-icloud-container-s-schema)
and [iCloud configuration](https://developer.apple.com/documentation/xcode/configuring-icloud-services).

## Validation

`cloud-backup-test` ([LeanApp/CloudBackupTest.lean](../LeanApp/CloudBackupTest.lean),
a line of CI's `lean` job) is the Swift app's CloudWalletBackupTests,
CloudAppStateTests, CloudBackupTests and AutomaticCloudBackupTests in Lean. It
checks encrypted round trips, updates that keep the phrase box, tampering, wrong
keys, bounded decoding and the upgrade from version 1, and it reads backups the
Swift app wrote (`Lean/Vectors/cloud-backup.json`). `cloud-state-log-test`
([LeanApp/CloudStateLogTest.lean](../LeanApp/CloudStateLogTest.lean), also in
CI's `lean` job) checks single- and multi-device hash chains, AAD tamper
rejection, SHRINCS store-then-sign counter advance and stateless fallback,
commit failures, crash-before-sign, corrupt-file fail-closed handling, replay
idempotence, rollback/truncation/equivocation detection, checkpoint compaction,
v1/v2 backup compatibility, online/offline restore safety and shell wire
encoding. The controllers' tests use in-memory cloud and key stores. See the
[testing guide](../docs/testing.md) for commands and CI evidence.

Actual CloudKit transport, provisioning, account behavior and wrapping-key
synchronization require physical-device validation. End-to-end two-device
restore evidence is still outstanding. Use disposable test wallets and signet
funds for that work, and retain the device configuration, revision and result
before expanding recovery guidance.
