# SHRINCS and the iCloud stateful log

> Status at this revision: pure Lean 4 implementation of draft BIP SHRINCS
> (`bitcoin/bips#2407`, version 0.2.0) under [`Lean/Winnow/Shrincs/`](../Lean/Winnow/Shrincs.lean)
> and an append-only encrypted iCloud stateful log under
> [`Lean/Winnow/Wallet/CloudStateLog.lean`](../Lean/Winnow/Wallet/CloudStateLog.lean) and
> [`LeanApp/WinnowApp/Real/CloudStateLog.lean`](../LeanApp/WinnowApp/Real/CloudStateLog.lean),
> checked by BIP vectors, fuzzing, and machine-checked Lean 4 proofs. SHRINCS is a
> draft BIP and is not part of Bitcoin consensus; this code does not create or spend
> on-chain SHRINCS outputs and adds no new screens to the app.

## The scheme

SHRINCS (*Shrunken SPHINCS*) is a post-quantum hash-based signature scheme built
entirely on SHA-256, targeting NIST security category 1 (128-bit classical,
64-bit quantum security). It relies on no lattice or elliptic-curve hardness
assumption.

Each key pair combines two hash-based components under one 48-byte public key,
`pk_seed ‖ sl_root ‖ sf_root` (three 16-byte values), and one 82-byte secret key,
`sk_seed ‖ sk_prf ‖ pk_seed ‖ sl_root ‖ sf_structure ‖ sf_root`:

1. **Stateful path (FXMSS with WOTS+C).** A flexible single-tree XMSS variant whose
   leaves are WOTS+C one-time signatures (`WOTS_C_CHAIN_BITS = 4`,
   `WOTS_C_CHAIN_COUNT = 32`, constant chain-index sum `240` found by 16-bit
   grinding via `H_grind`). The 2-byte `sf_structure` picks the tree shape and depth
   at key generation:
   - **UXMSS (unbalanced, shape `0`, depth `1..255`):** compact early signatures
     that grow by 16 bytes per use, giving `depth + 1` stateful leaves with fast
     key generation — suited to single-use wallet keys.
   - **BXMSS (balanced, shape `1`, depth `1..64`):** fixed-size signatures over
     `2^depth` leaves at higher key-generation cost — suited to keys expected to
     sign repeatedly.
   - The verifier is agnostic to the tree shape: the leading indicator byte
     (`0..254`) gives the signing leaf's height, and the verifier checks the WOTS+C
     signature and walks `255 - height` authentication nodes to `sf_root`.
2. **Stateless path (SLH-DSA, custom parameter set).** FIPS-205 SLH-DSA over
   SHA-256 with `n = 16`, `lg_w = 4`, `d = 5`, `h' = 9` (total hypertree height
   `45`), `a = 13`, `k = 10`. Lowering the signature budget from `2^64` to `2^40`
   shrinks stateless signatures from 7,856 bytes (SLH-DSA-SHA2-128s) to 5,777 bytes.
   Indicator byte `255` (`FXMSS_HEIGHT`) selects stateless verification against
   `sl_root`.

| Item | Size | Verify cost (SHA-256 compressions) |
| --- | --- | --- |
| Public key | 48 bytes | — |
| Secret key | 82 bytes | — |
| Stateful signature | 548 – 4,619 bytes | 255 – 509 (max 0.465 / byte) |
| Stateless signature | 5,777 bytes | 467 – 2,792 (max 0.483 / byte) |

Every signature binds a caller-supplied context (`0..255` bytes) and the *other*
component's root (`sl_root` on the stateful path, `sf_root` on the stateless path),
so a signature made for one key pair cannot replay under another key pair that
shares one root. When signing state is lost, uncertain, exhausted, or compromised,
the signer refuses the stateful path and signs with SLH-DSA instead, so a static
seed backup never loses the ability to spend.

## The Lean 4 implementation

`Winnow.Shrincs` lives in [`Lean/Winnow/Shrincs/`](../Lean/Winnow/Shrincs.lean)
and is imported by `Winnow` (not `WinnowCore`, so transaction-review builds stay
unchanged under [`scripts/check-core`](../scripts/check-core)). All 11 runtime
modules are theorem-free and bounds-clean (zero panicking `[...]!`, `.get!`,
`.set!`, `.eraseIdx!`, `.head!`, or `.last!` accessors), enforced by
[`scripts/check-proofs`](../scripts/check-proofs).

| Module | Holds |
| --- | --- |
| [`Params.lean`](../Lean/Winnow/Shrincs/Params.lean) | BIP constants, `base2b`, big-endian byte helpers, `ShrincsError`, `parseFxmssStructure`, `sfLeafSelect`, `statefulCapacity` |
| [`Address.lean`](../Lean/Winnow/Shrincs/Address.lean) | All 12 typed 22-byte `ADRS` structures (`SL_*` and `SF_*`) and unions for `F`, `H`, and `PRF` |
| [`Hash.lean`](../Lean/Winnow/Shrincs/Hash.lean) | `SeedMidstate` caching of the 64-byte `pk_seed ‖ zeros(48)` SHA-256 block, single-block fast paths for `F`/`H`/`PRF`/`H_grind`, bounds-clean `hmacSha256`, and all 11 tweaked hashes and PRFs |
| [`Wots.lean`](../Lean/Winnow/Shrincs/Wots.lean) | Composable chain iteration (`chainIterSteps`/`chainIterLoop`), WOTS-TW (stateless), and WOTS+C with lowest-valid 16-bit grinding (stateful) |
| [`Xmss.lean`](../Lean/Winnow/Shrincs/Xmss.lean) | Stateless XMSS trees and 5-layer SLH-DSA hypertree |
| [`Fors.lean`](../Lean/Winnow/Shrincs/Fors.lean) | 10-tree, height-13 FORS signing and public-key recovery |
| [`SlhDsa.lean`](../Lean/Winnow/Shrincs/SlhDsa.lean) | SLH-DSA message digest, deterministic/hedged signing, and verification |
| [`Fxmss.lean`](../Lean/Winnow/Shrincs/Fxmss.lean) | UXMSS and BXMSS node computation, signing, and verification (including depth-255 index handling) |
| [`State.lean`](../Lean/Winnow/Shrincs/State.lean) | Pure monotonic `CounterState` join-semilattice and `KeyState` store-then-sign state machine |
| [`Shrincs.lean`](../Lean/Winnow/Shrincs/Shrincs.lean) | Top-level `keygen`, `pubkeyFromSeckey`, `sign`, and `verify` |
| [`Shrincs.lean` (umbrella)](../Lean/Winnow/Shrincs.lean) | Imports the ten modules above |

Every tweaked hash prefixes its SHA-256 input with the 64-byte block
`pk_seed ‖ zeros(48)`. `SeedMidstate` compresses that block once per operation
over `Secp.Sha256.compress` and reuses the midstate across `F`, `H`, `PRF`,
`H_grind`, `T_sl`, `T_sf`, and `T_k`, halving SHA-256 compression work without
changing outputs.

## State management and the iCloud stateful log

Stateful FXMSS signing is unforgiving: signing two different `(message, ctx)` pairs
with the same key and state counter exposes WOTS+C chain values that allow forgery.
Winnow separates pure counter rules from durable storage and multi-device
replication:

1. **Pure signer state machine (`Winnow.Shrincs.State`).** Each registered key
   tracks `(pubkey, sfStructure, counter)` where `counter : CounterState` is either
   `.active next` or the absorbing top `.exhausted`. `KeyState.reserveNext`
   advances `counter` — or transitions to `.exhausted` on the final usable leaf,
   including `UInt64` max for BXMSS depth 64 — *before* returning the reserved
   counter to signing code. `merge` takes the maximum counter, lets `.exhausted`
   dominate all counters, and marks `.exhausted` if two replicas disagree on
   `sfStructure`.
2. **Append-only hash-chained log (`Winnow.Wallet.CloudStateLog`).** Each device
   writes an append-only stream of `StateLogEntry` records per
   `(network, walletID, deviceID)`:
   - Sequence numbers start at `0` and increment strictly by `+1` without
     `UInt64` wraparound. `prevHash` is 32 zero bytes at `seq = 0` and the
     32-byte domain-separated SHA-256 `entryHash` of entry `seq - 1` thereafter.
   - Each `SealedLogEntry` is stored in CloudKit's private database as a
     `WalletStateLogEntry` record ([`CloudKit/schema.ckdb`](../CloudKit/schema.ckdb)),
     encrypted with AES-256-GCM under the wallet's synchronizable iCloud Keychain
     wrapping key. Canonical JSON AAD binds
     `(version, network, walletID, deviceID, seq, prevHash)`, so CloudKit write
     access cannot forge, reorder, splice, or silently alter entry metadata.
   - Events cover both general wallet/device-sync state (address-index advances,
     profile renames, multisig account and signer updates bridged into
     `DeviceSync` via `Replica.ofStateLog` and `reconcileWithStateLog`) and
     SHRINCS stateful signing (`shrincsKeyRegister`, `shrincsReserveCounter`,
     `shrincsMarkExhausted`), plus compacted checkpoints (`checkpoint`).
   - Existing `WalletBackup` v1 and v2 snapshots stay backward compatible: v2
     wallet boxes carry optional authenticated `stateLog : Option BackupLogMeta`
     head/checkpoint metadata and omit the field when absent.
3. **Store-then-sign commit gate and fail-safe replay (`WinnowApp.Real.CloudStateLog`).**
   - `CloudStateLogController` serializes appends and SHRINCS reservations under a
     mutex and persists local state atomically to `cloud-state-log.json` before
     returning. If an existing local state file fails decoding or wallet-identity
     checks, `loadOrCreate` returns `.settingsUnreadable` rather than resetting
     state.
   - `reserveShrincsCounter` commits `shrincsReserveCounter` durably to local
     storage and, when automatic iCloud backup is enabled, to CloudKit *before*
     invoking `Winnow.Shrincs.sign`. Failure in either commit blocks stateful
     signing.
   - `pollRemote` verifies the device's own remote stream (catching truncation,
     middle-entry deletion, and broken links) and peer streams against locally
     observed `(deviceID, seq, entryHash)` heads (`LogHead`), replaying only unseen
     entries (`seq > obs.seq`) so repeated polls are idempotent. Any rollback
     (`seq < obs.seq`), truncation, broken chain, or equivocation/fork
     (`seq = obs.seq` with differing `entryHash`, including behind a checkpoint)
     records an `IntegrityAlert` and permanently marks all tracked SHRINCS keys
     compromised, forcing stateless SLH-DSA signing.
   - On restore from an iCloud backup carrying `stateLog`, `CloudApp.restore` binds
     the account and polls the live remote state log; if polling fails or leaves
     peer entries unread while active SHRINCS keys exist, those keys are marked
     compromised so a static backup cannot reuse post-backup counters.
   - `createCheckpoint` appends a `StateLogCheckpoint` preserving
     `(compactedThroughSeq, compactedThroughHash)`, all known device heads, and
     every SHRINCS counter, exhaustion, and compromise floor so local history can
     be pruned without losing monotonicity.

See [`CloudKit/README.md`](../CloudKit/README.md#append-only-stateful-log) for the
CloudKit schema, indexing, and Apple provisioning notes.

## What is established

- **BIP vectors and reference cross-check.** [`scripts/shrincs-vectors`](../scripts/shrincs-vectors)
  generates and checks [`Lean/Vectors/shrincs-vectors.json`](../Lean/Vectors/shrincs-vectors.json):
  8 keygen vectors (all 6 official BIP vectors matching `keygen.csv` SHA-256
  `bb95274a…`, plus 2 small-depth vectors), 14 valid signatures (all 6 official BIP
  vectors matching `signatures_valid.csv` SHA-256 `d63891b6…`, plus context,
  255-byte max context, hedged stateless, depth-255 final leaf, BXMSS boundary, and
  stateless fallback cases), 29 negative/tampered/edge cases, 18 `base_2b` vectors,
  and all 14 ADRS encodings. `--shrincs-bip <path> --check` cross-checks directly
  against the BIP's Python `impl/shrincs.py`.
- **Unit and integration suites.**
  - `shrincs-test` ([`Lean/ShrincsTest.lean`](../Lean/ShrincsTest.lean)): 249 checks,
    0 failed — runs every vector (keygen, full re-sign, verify, negative cases),
    UXMSS/BXMSS roundtrips, and `Winnow.Shrincs.State` tests.
  - `cloud-state-log-test` ([`LeanApp/CloudStateLogTest.lean`](../LeanApp/CloudStateLogTest.lean)):
    83 checks, 0 failed — exercises hash chains, AAD tampering, real SHRINCS UXMSS
    stateful and SLH-DSA stateless signing through `CloudStateLogController`, commit
    failures, crash-before-sign, corrupt local-file fail-closed handling, multi-device
    replay idempotence, rollback/truncation/middle-deletion/equivocation fail-safe,
    checkpoint compaction, v1/v2 backup compatibility, online/offline restore, and
    shell CloudKit wire encoding.
  - Existing iCloud suites (`cloud-backup-test`, `device-sync-test`, `records-test`)
    continue to pass unchanged.
- **Fuzzing.** [`Lean/Fuzz.lean`](../Lean/Fuzz.lean) adds two targets run in CI:
  - `shrincs-verify`: mutates valid stateful and malformed stateful/stateless
    inputs; verifies structural bounds on acceptance, context binding, and
    single-bit-flip rejection on public keys and signatures.
  - `cloud-state-log`: mutates `StateLogEntry`, `SealedLogEntry`, `StateLogEvent`,
    `StateLogProjection`, and `BackupLogMeta` JSON; checks canonical round trips,
    size bounds, AAD tamper rejection (`seq`, `prevHash`), and monotonic self-merge.
- **Machine-checked Lean 4 proofs.** Checked at `lake build WinnowProofs` time
  under `#assert_all_axioms` in [`Lean/Winnow/Proofs/Gate.lean`](../Lean/Winnow/Proofs/Gate.lean)
  (4,204 checked declarations across `Secp`, `SecpCt`, `Winnow`, `WinnowProofs`,
  depending only on `[propext, Quot.sound, Classical.choice]`, zero `sorry`,
  `native_decide`, `bv_decide`, or custom axioms):
  - [`Winnow.Proofs.Shrincs`](../Lean/Winnow/Proofs/Shrincs.lean):
    `pubkeyFromSeckey_keygen`, `sfLeafSelect_injective` (distinct counters never
    select the same WOTS+C leaf in UXMSS or BXMSS), `sfLeafSelect_valid` (all BIP
    FXMSS height, depth, index, and spine bounds), WOTS-TW and WOTS+C chain
    compositionality (`chainIterSteps_add`, `chainIterLoop_comp`,
    `wotsTwChainIter_comp`, `wotsCChainIter_comp`), `CounterState` and `KeyState`
    join-semilattice and no-reuse laws (`reserveNext_some`, `reserveNext_none`,
    `reserveNext_no_reuse`, `markExhausted_permanent`, `merge_comm`/`assoc`/`idem`,
    exhaustion absorption), and verifier rejections (`verify_rejects_bad_pubkey_len`,
    `verify_rejects_oversized_ctx`, `verify_rejects_empty_sig`).
  - [`Winnow.Proofs.CloudStateLog`](../Lean/Winnow/Proofs/CloudStateLog.lean):
    hash-chain construction and link preservation (`mkGenesisEntry_spec`,
    `mkNextEntry_spec`, `mkNextFromHead_spec`), rollback and equivocation detection
    (`checkHeadAgainstObserved_rollback`, `checkHeadAgainstObserved_equivocation`,
    `verifyChain_empty_observed`, `walkLinks_mono`,
    `verifyChain_prefix_and_head_preserved`), `ShrincsKeyState` and sorted map
    semilattice and monotonicity (`merge_{comm,assoc,idem,ge_left,ge_right}`,
    `applyReserve_monotone`, `applyReserve_reuse_compromises`,
    `planReserve_advances`), alert dominance (`applyIntegrityAlert_compromises_all`,
    `merge_alert_compromises_all_{left,right}`), replay monotonicity
    (`applyEvent_shrincs_monotone`, `replayEntries_shrincs_monotone`), and
    checkpoint floor preservation (`makeCheckpoint_preserves_shrincs`,
    `makeCheckpoint_replay_preserves_floors`).
- **Static invariants.** `scripts/check-core` (49 modules unchanged),
  `scripts/check-proofs` (173 runtime/spec modules theorem-free, 27 proof modules
  axiom-clean, 32 modules bounds-clean), and `scripts/check-shell-names` all pass.

## What is not established and what remains open

- **Draft BIP and consensus activation.** SHRINCS (`bitcoin/bips#2407`) is a Draft
  BIP (v0.2.0) whose security proof and full test-vector suite are still in
  progress. Parameters, script/witness encoding, sighash binding, address format,
  and any witness discount are not finalized in Bitcoin consensus; until a soft
  fork activates them, Winnow does not generate SHRINCS addresses or sign Bitcoin
  transactions with SHRINCS.
- **Hardware rollback resistance.** `docs/state.md` notes that standard filesystems
  and cloud servers alone are not hardware rollback-resistant media. Combining
  local atomic storage (`cloud-state-log.json`) with an authenticated append-only
  CloudKit log detects single-medium rollback and cross-device equivocation, and
  fails safe to stateless SLH-DSA whenever state is uncertain or corrupted, but a
  simultaneous rollback of both the device filesystem and CloudKit is not prevented
  without a hardware monotonic counter (Secure Enclave / TPM / hardware wallet
  commitment offloading).
- **Physical-device CloudKit validation.** All `cloud-state-log-test` runs use
  in-memory and directory stores. Importing the updated
  [`CloudKit/schema.ckdb`](../CloudKit/schema.ckdb) into Apple's CloudKit Console
  and validating real two-device `WalletStateLogEntry` replication and iCloud
  Keychain key delivery on physical devices remain outstanding.
- **Timing side channels and performance.** Neither `Secp.Sha256` nor
  `Winnow.Crypto.AESGCM` is constant-time in compiled Lean (see
  [`SECURITY.md`](../SECURITY.md#timing-side-channels)), and `Winnow.Shrincs` does
  not yet implement FXMSS subtree caching, hypertree pruning, SIMD/SHA-NI, or
  dual-computation fault countermeasures for stateless signing.
- **Proof scope.** The Lean proofs establish structural, state-machine, chain-step,
  and log-integrity invariants of the Lean source definitions. They do not prove
  cryptographic unforgeability of SHA-256 or AES-GCM, nor end-to-end equivalence
  of compiled machine code against the BIP specification (which is instead checked
  by `shrincs-test`, `scripts/shrincs-vectors --check`, and `fuzz`).

## References

- Draft BIP SHRINCS (`bitcoin/bips#2407`, v0.2.0) and its state management guide (`docs/state.md`)
- NIST FIPS 205 (SLH-DSA) and RFC 8391 (XMSS)
- [`CloudKit/README.md`](../CloudKit/README.md), [`CloudKit/schema.ckdb`](../CloudKit/schema.ckdb)
- [`SECURITY.md`](../SECURITY.md), [`docs/testing.md`](testing.md)
- [`Lean/Winnow/Shrincs.lean`](../Lean/Winnow/Shrincs.lean),
  [`Lean/Winnow/Wallet/CloudStateLog.lean`](../Lean/Winnow/Wallet/CloudStateLog.lean),
  [`Lean/Winnow/Proofs/Shrincs.lean`](../Lean/Winnow/Proofs/Shrincs.lean),
  [`Lean/Winnow/Proofs/CloudStateLog.lean`](../Lean/Winnow/Proofs/CloudStateLog.lean),
  [`Lean/Winnow/Proofs/Gate.lean`](../Lean/Winnow/Proofs/Gate.lean)
