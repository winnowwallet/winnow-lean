# Quantum-Safe Locks in Winnow

Draft — Alex Newman · December 6, 2026 (updated December 9 with the paper's faster lock and a first GPU test)

*Winnow 0.9.40 shipped Espresso Systems' PQSB-SegWit quantum-safe locks on Signet — written clean-room in Lean 4, compatible byte for byte with Espresso's mainnet spends, and running on an iPhone. On 0.9.41, an iPhone searched, signed, CPFP-bumped, and confirmed a full Level 80 PQSB-SegWit spend on Signet (`f8e4c538…`, Signet block `334,048`) in pure Lean 4 and funded our first live Level 80 lock on Bitcoin mainnet (`f8ef3422…`, `250,000` sats, mainnet block `979,064`), while `0.9.42` adds the locked-screen background-search Keychain fix.*

Bitcoin's signature schemes — ECDSA and Schnorr — rest on the hardness of finding a private key from a public key on `secp256k1`. A quantum computer large enough to run Shor's algorithm breaks that assumption, while changing Bitcoin's consensus rules to adopt a new post-quantum signature scheme takes years.

On December 4, 2026, Ben Fisch, Benedikt Bünz, and colleagues at Espresso Systems published [*Practical Quantum Safe Bitcoin* (PQSB)](https://github.com/EspressoSystems/PQSB) and demonstrated **PQSB-SegWit** on Bitcoin mainnet. Earlier script-level quantum-safe constructions — StarkWare's in August 2026 (reported at roughly 3,100 GPU hours) and Fireblocks' PQB on December 1, 2026 (roughly eight hours on an RTX 4090) — produced non-standard transactions that ordinary nodes do not relay and had to be handed directly to a miner. PQSB-SegWit instead spends an ordinary P2WSH output in roughly 1,060 vB, relays across standard nodes, and can be searched on a CPU or a phone in seconds to minutes.

Winnow 0.9.40 built PQSB-SegWit with pins clean-room in Lean 4 on Signet, and 0.9.41 enables it experimentally on mainnet as well so anyone can test small locks on either network from an iPhone today.

## Byte-for-byte compatible with Espresso's mainnet spends

Winnow implements the paper's **PQSB-SegWit with pins** layout — not a simplified toy variant. Each lock commits to 79 secret numbers `s_1 … s_79` plus one ordinary key. Let `r` be the x-coordinate of `G/2` (21 bytes). Each secret's 60-byte signature `(r, s_j)` is its *opening*, and `HASH160(opening)` is its commitment. Until the lock is spent, only hashes sit on the chain.

The resulting witnessScript is 1,985 bytes and 201 operations — right at Bitcoin's standard script limits — across 9 positions, the first 4 of which are pinned:

1. For each position, the witness picks a commitment from the 79-item pool and reveals its opening; for the 4 pinned positions, it also opens a second commitment a fixed number of slots below it using a `SHA256` *tag* (blocking an attacker from permuting openings across pinned positions, leaving at least `5! = 120` valid arrangements).
2. Unused commitments are dropped (`33 × OP_2DROP`).
3. Across the 9 positions, `OP_CODESEPARATOR` steps the sighash digest from `D_0` through `D_9`. At each position `i`, four `OP_CHECKSIGVERIFY` checks and one `OP_SIZE` length check test whether `2·(D_(i+1) - D_i) mod n` lies near a secret number or its negation — a DER signature reaches the required byte length `D` only when the resulting scalar `u` is small enough.
4. A trailing `<ordinary key> OP_CHECKSIG` ensures a lock is at least as strong as an ordinary address against anyone without a quantum computer.

The security level sets the signature byte length required at the first position (`58` through `55` bytes, then `59` for the remaining eight):

| Level | Length of `T` (first, then eight) | Forger's bound per try | Signer's tries (average) | Exposed in Winnow |
|---|---|---|---|---|
| 64 | 58, 59 | 2^-64.09 | 2^15.79 | Signet & mainnet (experimental) |
| 72 | 57, 59 | 2^-72.09 | 2^23.79 | Signet & mainnet (experimental) |
| 80 | 56, 59 | 2^-80.09 | 2^31.79 | Signet & mainnet (experimental) |
| 88 | 55, 59 | 2^-88.09 | 2^39.79 | Script validation |

Winnow generates the exact same script format as Espresso's own mainnet demonstrations, and Winnow's Lean script interpreter executes both of Espresso's mainnet spends to `true` while rejecting mutated witnesses, altered amounts, swapped tags, or moved pins:

- Level 80 mainnet spend: [`3a237ee5...d390bc9`](https://mempool.space/tx/3a237ee5f8c07b72d1b38d5dc213833016e1eb6d13da2702f80dd3b96d390bc9)
- Level 88 mainnet spend: [`fa160ab0...78cd57b4`](https://mempool.space/tx/fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4)

## Walking through our live Signet lock

In Winnow 0.9.40 on Signet, we created a fresh lock and funded it in transaction [`9ec5fd5d...ecaa988e`](https://mempool.space/signet/tx/9ec5fd5d089ca0ecfcf205caff2f48f25b452f71330238091d1e6a6aecaa988e), confirmed in Signet block `334,017` (`locktime` `334,016`):

- **Inputs**: two 10,000-sat P2TR inputs from the Signet wallet
- **Output 0 (lock)**: `12,000` sats to P2WSH `tb1q0lxhqvyrq9z4fplr736qgrrrlc0r7x84dsh2pacqkl9fzymakrcs08qayp`
- **Output 1 (change)**: `6,940` sats to P2TR `tb1peplj773whxs63tp9xmakkege3xjlcz9w7ufqcwjn59skafxrjp0s20gxpx`
- **Fee**: `1,060` sats (`846` WU, ~`5.01` sat/vB)

On chain, that funding output looks identical to any standard P2WSH script hash until it is spent.

Winnow enforces **6 confirmations** on Signet before allowing the spend search to start (block `334,022` for this deposit). Because a lock may only ever be spent once, signing a spend for a deposit that a chain reorganization later removes would expose nine openings for nothing.

Once block `334,022` settled and we resumed **Search and move out** on `0.9.41` using the custom `2.00` sat/vB fee rate override, the iPhone found a valid Level 80 spend, verified it through Winnow's Lean script interpreter, and it mined and confirmed in Signet block `334,048`:

- **Spend tx**: [`f8e4c538...fbe10e6f`](https://mempool.space/signet/tx/f8e4c538c661c5ba5ebeb6c6752746e860e0a49ea2ad710fd82d957ffbe10e6f) (confirmed in Signet block `334,048`)
- **Input**: `9ec5fd5d…:0` (`12,000` sats from `tb1q0lxhqvyrq9z4fplr736qgrrrlc0r7x84dsh2pacqkl9fzymakrcs08qayp`)
- **Output**: `9,854` sats to P2TR `tb1phza0al2eemlshr2ds8rhrz5p58qykda5zxhj55g0z4zfc8qcckcquq7hnp`
- **Size & fee**: `4,006` bytes / `4,288` WU / `1,072` vB, fee `2,146` sats (`2.00` sat/vB)
- **Witness**: `51` items — `1,985`-byte witnessScript, `4` pinned 32-byte `SHA256` tags, `9` × `60`-byte `(r, s_j)` openings, `T` signature lengths `[56, 59, 59, 59, 59, 59, 59, 59, 59]` (matching Espresso's Level 80 mainnet spend `3a237ee5…`), plus the trailing `72`-byte ordinary ECDSA signature
- **Winning try & phone rate**: `nSequence = 0x80000007` (`job 7`), `nLockTime = 784,685,185` — try **`4,042,781,569`** (`2^31.91`, right on the Level 80 average of `2^31.79`), on an iPhone calibrated at ~`12` minutes average (~`5.1 M` tries/s in pure Lean 4)
- **CPFP child fee bump**: [`c33867d4...175c95b`](https://mempool.space/signet/tx/c33867d4373268c9d4d2e50617911fa83c1f5cdfe29b272725b570989175c95b) (`111` vB / `444` WU, `2,586`-sat fee spending `f8e4c538…:0` to `7,268` sats at P2TR `tb1plt9534gavlaf76sspcu7287gzn473m7mmcd9dl8gc3a0qlp9kllq5gts80`), raising the `1,183`-vB package from `2.00` to `4.00` sat/vB and confirming alongside `f8e4c538…` in Signet block `334,048` without modifying or re-signing the lock spend

### What live Signet testing caught

Testing the `12,000`-sat Level 80 lock end to end surfaced two lessons that went straight into `0.9.41` — plus one more during background search:

1. **A historical wallet fee median can trap a small lock.** A Level 80 spend is `1,067` vB (`maxVsize`), so `12,000` sats minus the `330`-sat dust floor leaves at most `11,670` sats for the fee (~`10.9` sat/vB). When reviewing **Move out**, even selecting **Low** priority failed with `"The lock holds 12000 sats, too little to move out at this fee."` Why? In [`FeePolicy.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/Lean/Winnow/Wallet/FeePolicy.lean), once a wallet has confirmed spends in `observedFeeRates`, `FeePolicy.resolution` uses the wallet's historical median fee rate instead of the Low/Normal/High presets — and unlike the normal **Send** sheet, lock **Move out** had no custom fee rate field (`overrideMilli` was wired in the backend but hardcoded to `none` in [`Main.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/LeanApp/WinnowApp/Main.lean)). In `0.9.41`, Move out adds an optional **Custom fee rate (sat/vB)** input so you can enter `1` or `2` sat/vB explicitly (around `1,067`–`2,134` sats on Level 80), and the refusal message now states the exact `sat/vB` rate and satoshi fee.
2. **A second deposit cannot rescue an underfunded lock.** When trying to top up the same Signet lock address with another `7,000` sats in [`7e78ca84...616a76c0`](https://mempool.space/signet/tx/7e78ca84c686ca6df970ac388b5f04e133c57e01709d4f79f600f686616a76c0) (block `334,025`), that second UTXO did not increase the `12,000`-sat lock balance — by design. A PQSB lock is strictly **one deposit, one spend**: spending a second UTXO from the same lock would require signing a second spend and revealing another nine openings. Winnow only ever counts and spends `deposits[0]` and displays a warning for any later deposit to the same script. Alongside that, `0.9.41` hardens `guardSend` in [`Real/Pqsb.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/LeanApp/WinnowApp/Real/Pqsb.lean) so paying via a saved recipient (`personID`) also enforces the one-payment-per-lock check.
3. **Locked-screen Keychain `-25308` (`errSecInteractionNotAllowed`) during background search.** Our first full Level 80 run completed inside an iOS 26 `BGContinuedProcessingTask`, found the winning spend around `4.04B` tries, and then failed to seal `locks.<wallet>.json` because `StoreSeal.write` re-reads the `WhenUnlockedThisDeviceOnly` Keychain seal key on every disk write while the phone screen was locked. The **kept-before-announced** safety invariant held — nothing was broadcast and no openings leaked — and resuming from the last unlocked checkpoint (`3,851,091,968` tries) while unlocked deterministically re-found the exact same spend in under a minute and relayed `f8e4c538…`. `0.9.42` caches the 32-byte store-seal key in memory inside `PqsbStore` for the active unlocked session (keeping Keychain accessibility at `WhenUnlockedThisDeviceOnly` at rest) so locked-screen background searches save checkpoints and finished spends without hitting `-25308`.

### First live mainnet Level 80 lock

On `0.9.41`, we created and funded our first live Level 80 PQSB-SegWit lock on Bitcoin mainnet in transaction [`f8ef3422...97e286ea`](https://mempool.space/tx/f8ef34223247a27ae5b8e913dd679532050d25be9490dbec93ed95e197e286ea), confirmed in **Bitcoin mainnet block `979,064`** (`00000000000000000000fac99914527b9beda3feb9c956e49febc7e32d53edc2`, `locktime` `979,063`):

- **Output 0 (Level 80 lock)**: `250,000` sats (`0.0025` BTC) to P2WSH `bc1qek7wwwc6dasq2kq33mnzm8e5mqh30zescay3769l2qt4nag3wauqkrzzzm`
- **Output 1 (change)**: `397,055` sats to P2TR `bc1p4msxqgjc3v9x3vs6jksjz7j5pksdvvkdzgmjdvrf8sk9npdkgh6s3uh6eg`
- **Size & fee**: `154` vB (`616` WU), `770` sats (`5.00` sat/vB)

At rest before spending, only the 32-byte `SHA256(witnessScript)` sits on chain — no public key is exposed to Shor's algorithm. Once `f8ef3422…` reaches 6 confirmations (mainnet block `979,069`), it will be ready for a live mainnet Level 80 move-out.

## Building it into a phone wallet in Lean 4

Espresso's repository carries no software licence, so nothing in Winnow is copied from it. The script builder, interpreter, key derivation, searcher, and wallet record logic were written clean-room from the paper in pure Lean 4 — and what ships in the iOS app is Lean 4 with no C or assembly search engine alongside it.

**Fast pure-Lean search.** Each try tests one `(nSequence, nLockTime)` pair. Because everything before the final 8 bytes of each digest preimage stays fixed within a `nSequence` run, the hot loop in [`Sha256Words.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/Lean/Winnow/Pqsb/Sha256Words.lean) and [`Search.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/Lean/Winnow/Pqsb/Search.lean) costs five SHA-256 compressions for the first position's two digests plus a 131,072-byte (128 KB) lookup filter before passing candidates to the full test. On an Apple M5 Max (18 hardware threads), `pqsb-bench` runs at **2.08 M tries/s** on 1 thread and **27.7 M tries/s** on 18 threads, finding a full level 80 solution (390,179,452 tries, `2^28.54`) in **16.3 seconds**. On an iPhone, Winnow runs a third-of-a-second real calibration when you open the levels screen so time estimates reflect your actual device — measuring roughly **5.1 M tries/s** (~12 minutes average for Level 80) in pure Lean 4. Crucially, the fast searcher is untrusted: it only proposes a candidate, and Winnow's full Lean script interpreter validates the witness and relay rules before anything is saved.

**Deterministic derivation and scanning.** Lock secrets derive from the wallet's account key via two hardened BIP32 steps (`0x50515342'` — `"PQSB"` — and the lock index) followed by tagged hashes, so the recovery phrase restores every lock's keys cleanly. No secrets are stored on disk: the 79 numbers exist only in memory during an active search behind device authentication. Before revealing a new lock's address, Winnow scans forward from `PqsbLock.firstBlock` (November 29, 2026) through the tip to verify the script has not already been used elsewhere.

**One spend, ever — and CPFP instead of RBF.** A lock's security bound holds for *one* revealed spend. Most normal wallet habits — replacing a stuck transaction with RBF, trying another fee, or re-signing after restoring a backup — are dangerous here because two different spends leak eighteen openings instead of nine. Winnow locks down the lifecycle:
- Threads search 65,536-locktime chunks and pick the lowest-index solution in fixed `(nSequence, nLockTime)` order with deterministic signatures, so the same inputs produce the exact same transaction bytes across devices and resumed runs.
- The signed spend is verified, written to disk (`PqsbLockRecord.signedWith` is proved set-once, and backup merges are proved monotonic in [`Winnow/Proofs/Pqsb.lean`](https://github.com/winnowwallet/winnow-lean/blob/main/Lean/Winnow/Proofs/Pqsb.lean)), and only then broadcast.
- If a broadcast spend gets stuck in the mempool, Winnow **never re-signs the lock**; instead, it builds a separate **CPFP child spend** (`dd4c1aa`) from the destination output to pull both transactions through without touching the lock script.

**Background search on iOS 26.** When you leave the screen during a long search on iOS 26, Winnow requests a `BGContinuedProcessingTask` (`com.btcswift.app.lock-search.*`) to keep searching in the background with live progress, and saves a search checkpoint cleanly if iOS pauses or expires the task so the search resumes without losing work.

Testing this flow end to end on live Signet also turned up two real-world Signet sync bugs along the way — stale peer state across networking restarts (`0.9.39`, `f77d282`) and slow initial peer dialing blocking filter sync and stack recovery (`0.9.40`, `5470746`). Fixing those is what got the wallet cleanly to block `334,017` on Signet.

## Update, December 9: the paper's faster lock, and a first GPU test

![Average time to find a spend at levels 80 and 88: the original lock with pins on the CPU (5.0 min, 21 hours), the new lock with tags on the CPU (11 s, 47 min), and the new lock with tags on the GPU (about 2 s, about 9 min)](pqsb-search-times.svg)

On December 7 the paper's authors [changed the SegWit construction](https://x.com/benediktbuenz/status/2130100692375535627). Each tag now covers a group of two or three positions and is checked with `OP_RIPEMD160`, so `HASH160 = RIPEMD160(SHA256(x))` does double duty as a small Winternitz signature. A published spend leaves a forger one arrangement of its openings where the lock with pins leaves 120, and the signer needs about twenty times fewer tries at the same level.

Winnow now has this lock as a second layout in the library, in pure Lean 4, beside the lock with pins. The lock with pins is unchanged: the mainnet lock above is found and spent exactly as before.

| | Lock with pins | Lock with tags |
|---|---|---|
| Positions, commitments | 9, 79 | 8, 113 |
| Arrangements a spend may leave a forger | 120 | 1 |
| witnessScript | 1,985 bytes | 2,686 bytes |
| A spend to a Taproot output, at most | 1,073 vB | 1,192 vB |
| Expected tries at level 80 | 2^31.79 | 2^27.46 |
| Expected tries at level 88 | 2^39.79 | 2^35.46 |
| SHA-256 compressions per try | 5 | 4 |

Measured with `pqsb-bench` on an Apple M5 Max, 18 threads, while the machine was busy with other work (so both rows are about half of a quiet run; read the ratio):

| | Tries per second | Level 80, average | Level 88, average |
|---|---|---|---|
| Lock with pins | 12.5 M | 5.0 min | 21 hours |
| Lock with tags | 16.6 M | 11 s | 47 min |

The new layout is held to upstream's implementation at commit `3580b12`: four scripts byte for byte, the tags chosen and the arrangement counts on 421 draws, and four whole spends upstream made, which Winnow's search finds on one, two and six threads and signs to the same transaction identifier.

What it is not yet: no spend of this layout is on any chain, Winnow has not run one through Bitcoin Core on regtest, and the app does not offer it. The wallet's lock record still knows only the lock with pins.

### The same try, written once in Lean, on the GPU

Winnow's rule is that everything is Lean. A graphics processor does not run Lean: a shader has no heap, no recursion and no closures. A PQSB try needs none of them. It is two double SHA-256s, a subtraction and a look in a table, all on 32-bit words.

So the experiment (`Lean/PqsbGpu.lean`) writes the try once, against ten operations on words, and gives those operations twice:

- **As numbers**, the try is an ordinary Lean function. It agrees with the search's own test on 200,000 locktimes.
- **As text**, each operation writes one line of Metal Shading Language. The result is a 14,115-line shader that nobody wrote by hand. It agrees with the CPU scan on six chunks of 65,536 locktimes, one of them wrapping past 2^32.

On the same busy M5 Max the shader made **435 million tries a second**, about 26 times the CPU search under similar load. A level 80 lock with tags was spent with the GPU proposing: it found try 9,125,717, the same transaction the CPU search finds, signed and checked by the interpreter.

The GPU is trusted for nothing. It answers with the locktimes whose table bit is set, in order; each is tested exactly by the function the CPU search uses, and the spend is the first that passes.

Three things keep this an experiment:

1. **The exact tests are now the bottleneck.** About one try in 579 passes the table and goes to the exact test on the CPU. In the level 80 run the GPU took 0.15 s and the 116,189 exact tests took 0.60 s on 18 threads, about 90 million tries a second end to end. A tighter filter in the kernel is the next step.
2. **The piece that talks to Metal is not Lean.** It is a 90-line Swift harness (`scripts/pqsb-gpu-host.swift`) that compiles the shader and passes two buffers. It knows nothing of SHA-256 or of locks.
3. **It has run on one Mac.** No phone GPU has been measured, level 88 has not been run end to end, and one level 80 spend that happened to be found early is not an average.

## What is established, and why it is still experimental

In tests and proofs, Winnow's implementation is held against Espresso's mainnet vectors, an independent clean-room Python reference, Bitcoin Core 31.1 regtest mempool and mining checks (`pqsb-regtest`, `backend-test --locks`, `backend-test --locks-tall`), fuzz targets, and 15 machine-checked invariants in `Winnow/Proofs/Gate.lean`.

Starting in `0.9.41`, locks are enabled experimentally on **mainnet** as well as Signet — so please treat mainnet locks as experimental and lock only small amounts you can afford to lose:
1. **The construction and code are new.** PQSB was published days ago and its authors label the reference code experimental and unaudited. Winnow's Lean implementation has not yet been reviewed outside the repository.
2. **Two-device hazard.** Two phones holding the same recovery phrase can each derive the same lock. Winnow marks externally funded locks as *inherited* and refuses to spend without explicit confirmation, and blocks wallet head-starts past blocks containing locks, but nothing on chain prevents two offline devices from signing different spends of the same UTXO simultaneously.

All technical details, test vectors, and proof inventories are documented in [`docs/quantum-safe-locks.md`](https://github.com/winnowwallet/winnow-lean/blob/main/docs/quantum-safe-locks.md).

## Try it on TestFlight

If you want to test PQSB-SegWit locks on an iPhone:

1. Install the latest TestFlight build (`0.9.42` or later) via [TestFlight](https://testflight.apple.com/join/83djpNE7).
2. Use **Signet** to experiment with test coins first, or fund a small **mainnet** lock you can afford to lose.
3. Open **Settings → Security → Quantum-safe locks** and create a level 64, 72, or 80 lock. If your wallet has a high historical median fee rate, enter a custom `sat/vB` rate before tapping **Review the move**.

If anything breaks or a spend behaves unexpectedly, please open an issue at [github.com/winnowwallet/winnow-lean/issues](https://github.com/winnowwallet/winnow-lean/issues).
