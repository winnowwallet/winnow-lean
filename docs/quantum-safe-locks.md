# Quantum-safe locks: PQSB in Winnow

Written 2026-12-04, the day Espresso Systems published *Practical Quantum Safe Bitcoin* (PQSB). Not from
upstream Winnow: this is the Lean app's own.

> Status at this revision: built end to end and **experimentally enabled on mainnet, Signet, and regtest**.
> The lock's script, an interpreter for it, the signer's search, the wallet's record of a lock and the
> app's two screens are in this repository; a lock made by Winnow has been paid, searched for, signed,
> relayed and mined by Bitcoin Core 31.1 on regtest at levels 64 and 72, a Level 80 lock was funded,
> searched, spent, and confirmed on Signet (`f8e4c538…`, Signet block `334,048`), a Level 80 lock
> (`250,000` sats) is now funded on Bitcoin mainnet (`f8ef3422…`, mainnet block `979,064`), and the two
> reference mainnet spends of this layout (levels 80 and 88) run to true through Winnow's interpreter.
> Nothing here has been reviewed by anyone outside this repository, and the construction itself is days old:
> "What is established and what is not" says what rests on what. Use small amounts only.

## The problem

A Bitcoin output is spent by a signature, and both of Bitcoin's signature schemes rest on the hardness of
finding a private key from a public key on secp256k1. A quantum computer large enough to run Shor's
algorithm finds it. A new signature scheme needs a change to Bitcoin's consensus rules, which takes years.

PQSB locks coins today, with no change to Bitcoin, so that spending them needs something a quantum computer
does not give: the preimages of hashes. Two earlier constructions did the same at a price. As Bitcoin
Magazine's report of 2026-12-04 has it, StarkWare's (August 2026) took about 3,100 GPU hours for its mainnet
demonstration and Fireblocks' (2026-12-01) an expected eight hours on an RTX 4090, and both make
transactions that nodes do not relay, so a miner has to be handed them. PQSB's SegWit form is an ordinary
P2WSH spend of about 1,060 vB that any node relays, found by a search that a laptop's processor finishes in
minutes at the level its authors use by default.

## The design

What follows is the paper's lock with pins, the one layout Winnow builds. The paper and its reference code
are at [github.com/EspressoSystems/PQSB](https://github.com/EspressoSystems/PQSB). That repository carries no
licence, so nothing in Winnow is copied from it: the code here is written from the paper and its documents,
and held to the chain (see "Results").

**Secrets and commitments.** A lock has 79 secret numbers `s_1 … s_79` and one ordinary key. Let `r` be the
x coordinate of G/2, which happens to be only 21 bytes long. For each number, the signature `(r, s_j)` with
its type byte is the number's *opening*, 60 bytes, and `HASH160(opening)` is its *commitment*, which goes in
the script. Nothing but hashes of the secrets is on the chain until the lock is spent.

**The script.** 1,985 bytes and 201 operations, the most a script may have:

```
<C_79> … <C_1>                       the pool: 79 commitments
for each of 9 positions, the first four pinned:
    take the commitment at an index the witness gives out of the pool; the opening shown must hash to it
    pinned: take the commitment now i places below as well; it must be opened by its tag
33 × OP_2DROP                        the 66 commitments nobody took
for each position, with its length D:
    OP_OVER 3 OP_PICK OP_CHECKSIGVERIFY          the opening under key A, digest z1
    3 OP_PICK OP_SIZE <D> OP_EQUALVERIFY         the signature T is exactly D bytes
    OP_OVER OP_CHECKSIGVERIFY                    T under key B, digest z1
    OP_CODESEPARATOR
    OP_CHECKSIGVERIFY                            the opening under key B, digest z0
    OP_CHECKSIGVERIFY                            T under key A, digest z0
<ordinary key> OP_CHECKSIG
```

**The test.** Each `OP_CODESEPARATOR` changes what a signature commits to, so one transaction has ten
digests `D_0 … D_9`, and position `i` reads the pair `z1 = D_i`, `z0 = D_(i+1)`. Put `d = 2·(z0 − z1)`
modulo the curve's order. The four signature checks of a position pass, for keys `A` and `B` that the signer
makes for the purpose, exactly when `T = (r, u)` with `u = ±(d ± s)`. And `T` must be exactly `D` bytes long,
which a DER signature is only when `u` is small: for 59 bytes, below 2^247. So a position passes when the
number made from the transaction's digests lies within a short distance of a secret number or its negation.
Script cannot read a digest or subtract; four `OP_CHECKSIG`s and one `OP_SIZE` do it instead.

**Spending** is trying transactions until all nine positions pass at once, each with a different commitment.
Whoever knows all 79 numbers has many chances at every position. Whoever has seen one spend knows nine
openings, and has to find a transaction for which those nine fit.

**Pins.** A forger may try the nine openings at the positions in any order, 9! of them. A pinned position
also takes a second commitment out of the pool, a fixed number of places below the first, and that one must
be opened by its *tag*, `SHA256(opening)`, whose RIPEMD-160 is the commitment. A tag opens nothing at a
position. The spend shows four tags, so a forger who moves another opening to a pinned position needs a tag
it does not have. A spend of this layout leaves at least 5! = 120 orders; the signer passes over the one
solution in twenty that would leave more.

**Levels.** A level is the bound on one forger's try, in bits. The four levels differ in one number, the
length the first position asks of `T`: a byte less is eight bits more for the forger and for the signer.

| level | length of T at the first position, then eight of | forger's bound a try | signer's tries, on average |
|---|---|---|---|
| 64 | 58, 59 | 2^-64.09 | 2^15.79 |
| 72 | 57, 59 | 2^-72.09 | 2^23.79 |
| 80 | 56, 59 | 2^-80.09 | 2^31.79 |
| 88 | 55, 59 | 2^-88.09 | 2^39.79 |

The figures are the paper's. Winnow's code knows all four levels, since level 88 is one of the two mainnet
spends it is held to. The app makes locks at 64, 72 and 80.

**The ordinary key.** The script ends with an ordinary `OP_CHECKSIG`. Against anyone without a quantum
computer, a lock is therefore at least as strong as an ordinary address: a forger needs that signature too.
The levels above are what is left against someone who can forge it.

## What Winnow builds

- **One layout in the app**: 9 positions, 79 commitments, 4 pins. (The library has a second, the lock with
  tags over groups of 2026-12-07: see its section below.) The paper's 8-position layouts (levels 87 and 95) are
  left out; its own documents call their bound unreviewed.
- **A lock is made** from the wallet's account key (`Lean/Winnow/Keys/PqsbKeys.lean`,
  `Lean/Winnow/Pqsb/KeyGen.lean`): two hardened BIP32 steps below it, `0x50515342'` ("PQSB") and the lock's
  index, then tagged hashes. So the recovery phrase gives every lock again, and a wallet that holds only
  its account key can make locks.
- **A lock is paid once**, from this wallet, and **moved out once, whole**, to an address of this wallet,
  with a fee fixed before the search. If an unconfirmed spend stalls, a separate CPFP child transaction
  spending the wallet's output can pay for both (`Real/Pqsb.lean`, `Locks.lean`) without touching or
  re-signing the lock's spend. Paying another wallet straight from a lock is not built.
- **Background search**: when a search is running and the app leaves the screen, Winnow asks iOS 26 for a
  continued-processing task (`com.btcswift.app.lock-search.*`, `Project.lean`) to keep searching in the
  background with progress updates. `PqsbStore` caches its 32-byte store-seal MAC key in memory for the open
  unlocked session (while Keychain items remain `WhenUnlockedThisDeviceOnly` at rest) so checkpoints and completed
  spends save cleanly even if the screen locks (`-25308`). On expiration or refusal (or if backgrounded
  without a task), the search pauses cleanly and saves its checkpoint before completing the system task.
- **Where**: Settings → Security → Quantum-safe locks (experimentally enabled on mainnet, Signet, and
  regtest via `Network.offersLocks`). Move out includes both a fee priority picker and an optional custom
  fee rate override (sat/vB). The home says what the locks hold on a line of its own: a lock's coin is not
  in the wallet's balance until it is moved out.

Not built, each under "Open": the paper's legacy form; paying someone else from a lock; a second payment to
a lock; locks following the iCloud device sync; any search engine but the Lean one.

## One spend, ever

A lock's level is stated for a forger who has seen **one** spend. A second, different spend of the same lock
shows other openings, and with enough of them a forger no longer needs luck. Everything the wallet usually
does to be helpful about a payment (raise its fee, give up on it and make another, sign again after a
restore) is therefore exactly wrong for a lock. The rules the code enforces:

1. **Kept before announced.** When the search finds the spend, it is signed, checked, and written to the
   lock's record on disk. Only then is it announced. If the write fails, nothing is announced and nothing
   was shown (backend-test and the UI journey both make the write fail). From the moment it is written, the
   only thing the app does with the lock is announce those same bytes again.
2. **Set once.** `PqsbLockRecord.signedWith` is the one function that sets a record's signed spend, and it
   does so once. No other change of a record touches it. Both are proved (`Winnow/Proofs/Pqsb.lean`).
3. **The same inputs give the same bytes.** The spend is the *first* solution in a fixed order of sequence
   number and locktime, and the ordinary signature's secret number is a function of the key and the digest.
   The same lock, coin, address and fee give the same transaction on any number of threads, on any device,
   and from wherever an interrupted search is taken up (pqsb-test holds this to an implementation of its
   own).
4. **Checked as a stranger would.** A spend is kept only after Winnow's own interpreter has run it against
   the coin, within what nodes relay, and found the lock it expected, signatures of exactly the level's
   lengths, and 120 arrangements left (`Pqsb.sign`, `checkSpend`); and after its output and fee are ones
   nodes relay. The fast search is trusted for nothing: it only proposes.
5. **A record never goes back.** The lock file is named for the wallet and is not among the files a deleted
   or re-imported wallet takes with it. A backup's records are merged into the phone's, and the merge never
   lowers a lock's phase or replaces a signed spend (proved). Importing a backup from before a lock was
   signed leaves it signed.
6. **One deposit, deep enough.** Send refuses a payment to a lock that was paid before, and one too small to
   move out again. A lock is moved out once its payment has 6 confirmations (1 on regtest): a spend signed
   for a coin that a reorganisation then removes has shown nine secrets for nothing.
7. **Another device's lock waits.** A lock found paid by a payment this device did not make is *inherited*,
   and is not moved out until the person says this is the only device that will. The payment this device
   made is known by its identifier, written down when it is sent; raising its fee writes down the
   replacement's.
8. **No secret on disk.** The record holds the script, what the chain showed and the signed spend. The 79
   numbers exist only inside a running search and are derived again from the wallet's key, behind device
   authentication, each time one starts.

## A lock's life

| phase | what it means | what can be done |
|---|---|---|
| checking | made, and being looked for on the chain | wait: its address is not shown; the page says how far the look has got, or what it waits for |
| fresh | looked for and never paid | pay it once, from this wallet |
| funded | paid, and this device's to spend | review the move, then search |
| inherited | paid by a payment this device did not make | take it over, after a warning |
| searching | a search is running | stop it; nothing has been shown |
| signed | the spend is kept and announced | announce it again, or raise its effective fee with a CPFP child spend |
| spent | a block has the spend | nothing: the lock is used up |
| spent elsewhere | a block spent the coin with another transaction | nothing |

A reorganisation takes back what its blocks showed: a spent lock is signed again, a paid one fresh again.
A signed lock stays signed whatever happens to the blocks.

**Looking before showing.** The same phrase gives the same lock on another device. So a new lock's address
is shown only after the chain has been looked through for its script, to its last block, and "Look for locks
made elsewhere" watches the scripts of the next five indexes at every level. The look begins at the wallet's
first block, or at the first block any lock of Winnow's could be in if that is later (`PqsbLock.firstBlock`:
a block of 29 November 2026 on each network, days before PQSB was published and before this code was
written). A lock's script is made of numbers this code derives under names of its own, so nothing paid one
before; an old wallet is not looked through from its beginning for a script that could not be there.

**Scanning.** Locks ride on the hooks the scan already has for multisig accounts
(`LeanApp/WinnowApp/Real/Pqsb.lean`): their scripts are watched with the accounts', and a matched block is
read for payments to a lock and for the spend of its coin. Each lock also keeps how far it has been looked
for, and a lock that is behind (new, restored, or of a wallet that was not the open one) is brought up by
range scans of its own, before a pass and again when the pass has scanned. A lock is fresh only once it has
been looked for through the chain's last block: while the wallet still has blocks to scan, one of them may
pay it. A head start from another device, which moves a wallet past blocks without scanning them, is refused
while the wallet has a lock.

A range scan checks what a peer tells it against a filter checkpoint, which the chain has at every thousandth
block, and refuses a range that holds none. Near the tip most ranges hold none: a new wallet's first block is
a few hundred below the tip. 0.9.34 asked for exactly that range and was refused at every pass, so a new lock
sat on "Looking through the chain" until the chain grew past the next thousand, up to a week; the tests did
not see it, because a chain under a thousand blocks, as every regtest chain here was, is exempt from the
rule. The scanner now begins such a range at the checkpoint below it and gives the caller only the blocks it
asked for (`RangeScan.run`; the scanner is the one multisig accounts arriving from another device and a
wallet joining the scan use, which were refused the same way), and takes a range wider than one scan may be
in pieces. `backend-test --locks-tall` is the case on a chain past block 1,000.

## The search

A try is one transaction: one locktime under one sequence number. The transactions of a sequence number
differ only in their last eight bytes before hashing, so everything before the last block of each digest's
preimage is hashed once, and a try is five SHA-256 compressions for the first position's two digests
(`Lean/Winnow/Pqsb/Sha256Words.lean`, `Search.lean`). A table of 131,072 bytes says from the first word of
each digest whether their difference can lie near a secret number; about one try in a thousand goes on to
the exact test, and what passes that is tested as a whole transaction by the same function the plain search
uses. Threads take chunks of 65,536 locktimes in order and the answer is the solution of the lowest chunk
that has one, so the number of threads does not change the spend.

The search is Lean, like everything else in the app: no C and no assembly. `pqsb-bench` measures it, and a
Debug build launched with `WINNOW_PQSB_BENCH=1` prints the same measurement from inside the app.

Measured 2026-12-04 on a MacBook Pro (Apple M5 Max, 18 hardware threads: 6 fast cores and 12 slower ones):

| | one thread | 6 threads | 18 threads | level 72 | level 80 | level 88 |
|---|---|---|---|---|---|---|
| `pqsb-bench`, native | 2.08 M tries/s | 11.7 M | 27.7 M | under a second | 2.2 min on average | 9.5 hours |
| the app in the iOS simulator, same Mac | 1.3 M | | 12 to 16 M | under a second | 4 to 5 min | |

A whole level 80 search, signed and checked, on the 18 threads: the spend was try 390,179,452 (2^28.54), found
in 16.3 s. The search is a run of independent tries, so the times are averages: half the searches end within
seven tenths of the average, and one in twenty takes three times as long.

**Measured on an iPhone.** On a recent iPhone running Winnow `0.9.41`, the device calibration measures
roughly **5.1 million tries a second** in pure Lean 4, putting level 80 at roughly **12 minutes on average**
(the list of levels shows what the current device measures from a third of a second of the real search on first
opening). Confirmed on Signet in live level 80 spend
`f8e4c538c661c5ba5ebeb6c6752746e860e0a49ea2ad710fd82d957ffbe10e6f` (Signet block `334,048`, try
`4,042,781,569`). When the app leaves the screen during a search, Winnow asks iOS 26 for a
`BGContinuedProcessingTask` (`com.btcswift.app.lock-search.*`) to keep searching in the background with
progress updates; `0.9.42` caches `PqsbStore`'s 32-byte seal key in memory for the open unlocked session so
checkpoints and completed spends save even when the screen locks, and when iOS expires or refuses the task,
the search pauses cleanly and saves its checkpoint before completing it.

## Backup and recovery

- **The phrase** gives every lock's secrets again. It does not say which locks were made: the record does.
- **The backup file and the iCloud backup** carry the lock records (`ImportBundle.locks`). A file that has
  any is written as version 5, which a Winnow from before locks refuses rather than restore without them.
  The records hold no secret.
- **Restored on another phone**, a signed lock arrives signed, with its spend, which that phone can only
  announce again; a paid lock arrives inherited.
- **A phone restored from a backup older than a lock** does not know the lock. "Look for locks made
  elsewhere" derives the scripts and the scan finds what was paid after that backup's last block. A lock
  paid before it is not found this way: a restored wallet does not scan blocks before its backup.
- **A lock file that cannot be read** (damaged, or not verified by its seal) is left where it is, and no lock
  is shown or spent until it reads again. The wallet's backup is still made, without the locks.
- **Deleting a wallet** leaves its lock file when a lock in it still holds a coin or has a spend no block
  has taken. The file holds no secret, and the wallet restored on the same phone finds its locks as they
  were.

## The lock with tags over groups (2026-12-07)

Three days after the paper, its authors changed the SegWit construction: the lock with pins above is "no
longer made" upstream, and SegWit PQSB is now a lock whose tags each cover a group of two or three positions.
The numbers of a group's positions are joined into one (`w7 − w2 + w1`, `|w6 − w3|`, `|w5 − w4|`), the
joined number takes a further commitment out of the pool, and that commitment has to be opened by its tag,
with `OP_RIPEMD160`. A forger who moves a group's openings changes its numbers and needs a tag it does not
have. Three tags bind seven of eight positions and the eighth is forced, so a published spend leaves a forger
**one** arrangement where the lock with pins leaves 120, and the pool grows from 79 to 113: the signer's
tries fall by a factor of twenty at the level of the same name.

Winnow has this lock as a second layout in the library, beside the lock with pins, which is unchanged: its
script bytes, its secrets' derivation, its records, its tests. A lock with pins that is funded is found and
spent exactly as before.

| | the lock with pins | the lock with tags |
|---|---|---|
| positions, commitments | 9, 79 | 8, 113 |
| tags | 4, one a pinned position | 3, one a group |
| arrangements a spend may leave | 120 | 1 |
| script, operations | 1,985 bytes, 201 | 2,686 bytes, 201 |
| witness items, the script among them | 51 | 45 |
| a spend to a Taproot output, at most | 1,073 vB | 1,192 vB |
| lengths of T | first 58, 57, 56, 55 by level, then eight of 59 | the same first, then seven of 59 |
| expected tries at 64, 72, 80, 88 | 2^15.79, 2^23.79, 2^31.79, 2^39.79 | 2^11.46, 2^19.46, 2^27.46, 2^35.46 |
| forger's bound a try | 2^-level.09 | 2^-level.00 |
| SHA-256 compressions a try | 5 | 4 |

- **Where it is**: `Lean/Winnow/Pqsb/TagScript.lean` (the script, the witness, the pool rule, the signer's
  choice of tags, the count of arrangements), `TagSpend.lean` (secrets from a seed, the verifier, `checkSpend`,
  `sign`), `TagSearch.lean` (the search: `Search.lean`'s, whose task now names the layout's test of a whole
  transaction). The interpreter learned four opcodes: `OP_2DUP`, `OP_3DUP`, `OP_SUB`, `OP_ABS`.
- **Which layout**: the paper's, `AllBlCllllf 422` in upstream's naming, at levels 64, 72, 80 and 88 with a cap
  of one arrangement. Upstream's documents list two more layouts (levels 79, 87, 95 with a cap of 2, and 77,
  85, 93 on 82 commitments with a cap of 4); they are not built here.
- **Secrets**: from the same 32-byte seed as a lock with pins, under hash names of their own
  (`Winnow/Pqsb/Tags/…`), so the two layouts of one seed share no number and no key.
- **The spend** is the first transaction in the same order of tries (sequence `0x80000000 + job`, then
  locktime from 500,000,000) that has an opening at every position, three tags that fit and one arrangement:
  about a third of the transactions with eight openings have both (the paper counts 32.74% of 60,000 draws;
  134 of 400 here). The same lock, coin and output give the same spend on any number of threads.
- **The licence**: upstream published a licence with the update. MIT covers its implementation, its documents
  under `pqai-btc-everything/` and its two Lean developments; the paper itself and the explorer are expressly
  left unlicensed. The Lean here is written from the paper's appendix (the script and its depths) and its
  section on the pool rule; the order in which the signer tries tags follows upstream's `solve_tags` so that
  both pick the same tags, and that file is credited where it is followed. No upstream code is in this
  repository. `scripts/pqsb-tags-vectors` runs upstream's implementation from a checkout to write the test
  vectors.

Established by test (`pqsb-test`, the six `tags:` suites), against upstream at commit `3580b12`:

- four scripts byte for byte, their 201 operations, and upstream's figure for the most a spend can weigh;
- the tags the signer takes, the positions' numbers and the count of arrangements for the 21 cross-check
  vectors of upstream's `MultiPins113.lean` and for 400 further draws; the count again against all 241,920
  orders and aims run through the pool rule;
- four whole spends upstream made (three of level 64, one of level 72): Winnow's plain search stops at the
  same transaction and nowhere before it, the fast search finds it on one, two and six threads, Winnow's
  interpreter and `checkSpend` accept upstream's transaction, and Winnow's own signed transaction has the
  same identifier and the same witness item for item but the ordinary signature, whose secret number is each
  implementation's own;
- each of those spends refused with one satoshi less, another locktime, any two tags exchanged, a tag of one
  of its own openings or of another entry, any one number moved by one, or any witness item changed.

Not established: no spend of this layout exists on mainnet or Signet (upstream reports six on regtest at level
80 and publishes none of them), so unlike the lock with pins nothing here is held to a chain, and Winnow's
`pqsb-regtest` does not yet spend one through Bitcoin Core; levels 80 and 88 are searched at their real
lengths only by the bench, not by a test; the part of solutions kept and the bounds are the paper's.

Measured with `pqsb-bench` on an Apple M5 Max (18 threads) while the machine was busy with other work (a load
average of about 20), so both rows are about half of what a quiet run gives (27.7 M tries/s was measured for
the lock with pins on this machine when idle); the ratio between the rows is what to read:

| | one thread | 18 threads | level 80, on average | level 88, on average |
|---|---|---|---|---|
| the lock with pins | 1.05 M tries/s | 12.5 M tries/s | 5.0 min | 21 hours |
| the lock with tags | 1.37 M tries/s | 16.6 M tries/s | 11 s | 47 min |

A try of the lock with tags runs at about 1.33 times the rate of one of the lock with pins: four
compressions for five, less a larger table.

**An experiment on the graphics processor** (`Lean/PqsbGpu.lean`, `pqsb-gpu`; not part of the wallet). A try is
written once in Lean against ten operations on 32-bit words. Run as numbers it is a Lean function, held to
`Job.passes` on 200,000 locktimes; run as text it writes a Metal shader of 14,115 lines, held to `scanChunk`
on six chunks. `scripts/pqsb-gpu-host.swift`, a test harness that knows nothing of a lock, hands the shader to
Metal. The graphics processor only proposes: `Task.solves` decides, so the spend is the same transaction.
Measured 2026-12-09 on the M5 Max, busy as above: 435 M tries a second through the table, and a level 80 spend
(try 9,125,717, the CPU search's own) in 0.74 s, of which 0.60 s was 116,189 exact tests on 18 threads: about
90 M tries a second end to end, so the exact tests are what to make cheaper next. Not measured: a phone, level
88 end to end, a quiet machine.

Not built yet, and needed before the app offers this lock: a record of the wallet that says which layout a
lock is (`PqsbLockRecord` recognises only the lock with pins), the app's screens, the backup, and a regtest
run through Bitcoin Core.

## Alternatives considered

| | what it is | why not here |
|---|---|---|
| StarkWare's construction (August 2026) | the first quantum-safe spend without a consensus change | thousands of GPU hours a spend, and not relayed, as reported |
| Fireblocks' PQB (2026-12-01) | a cheaper search | still hours of a high-end GPU, and not relayed, as reported |
| PQSB legacy | a bare script of nearly 10,000 bytes, levels 92 to 140 | nonstandard: it must be handed to a miner, and Winnow announces to peers only |
| PQSB SegWit without pins | 10 positions, 90 commitments | about 2^6 more tries than with pins at the same level; the paper no longer builds it |
| **PQSB SegWit with pins** | 9 positions, 79 commitments, 4 pins | chosen |
| the 8-position layouts (levels 87, 95) | fewer tries for nearly the same level | their bound is marked unreviewed by its authors |
| a native or GPU search | ten to a thousand times faster | the app is Lean and nothing else; the Lean search is fast enough for level 80 on a laptop and, by estimate, a phone |

## What is established and what is not

Established here, by test or by proof:

- Winnow's script for a lock is byte for byte the script of the two mainnet spends of this layout, and its
  interpreter runs both to true and refuses each with one satoshi less, another locktime, any witness item
  changed, two tags exchanged or a pinned index moved.
- Keys, locks, searches and whole signed transactions agree byte for byte with a second implementation
  written for the purpose in Python, which shares no code with the wallet.
- Bitcoin Core 31.1 takes a spend made by Winnow into its mempool under its default policy, mines it, and
  refuses the same witness on a transaction that pays one satoshi less.
- The fast search finds the transaction the plain search finds, on one, two and six threads and when
  stopped and resumed.
- No function of a lock's record changes a signed spend, and merging a backup never lowers a phase (Lean
  proofs, in the gate).

Not established:

- **The construction.** Its security argument is the paper's, published the day this was written. Its
  authors say the code is experimental and unaudited. Winnow has checked that its implementation does what
  the paper describes, not that the paper is right. The paper's own Lean development checks its mathematics,
  not the scripts, and is not used here.
- **The levels.** The bounds and the expected tries in the table are quoted, not derived here. The one piece
  checked independently is the share of solutions that leave 120 arrangements, counted here at 95 in 100,
  the paper's figure.
- **Timing.** The search compares, sorts and looks up the secret numbers as plain integers and is not
  constant-time; it cannot be, since which tries go on depends on them. The ordinary key and the keys `A`
  and `B` go through the same constant-time code as every other key in the wallet.
- **Two devices.** See "Open".

## Results

Updated on `pqsb/locks` (original baseline 2026-12-04):

- `pqsb-test`: 332 checks. The lock's numbers; script numbers; the interpreter on small scripts and its
  refusals; the two mainnet spends; the count of arrangements against all 362,880 orders tried one by one;
  key generation and its refusals; the distance test, the witness items and the script's four checks on 600
  cases; the independent vectors (five locks, six spends, one of level 72 found after 8,535,790 tries); the
  record's transitions, merge and JSON; the search's hashing against `Secp/Sha256.lean`; the table and the
  lookup against the plain test; the fast search against the plain one.
- `pqsb-regtest` (`scripts/ci-regtest pqsb`): 26 checks against Bitcoin Core 31.1, levels 64 and 72.
- `fuzz`: two targets, `pqsb-script` and `pqsb-spend` (the mainnet spends mutated), 10,000 cases each (baseline).
- `backend-test` (`pqsbFlow`, `backend-test --locks`): 72 checks through the app's backend against Bitcoin Core 31.1:
  made, looked for, paid, moved out; a payment too small and a second payment refused; the spend's
  block reorganised away and back; an older backup imported over a spent lock; the save of the spend failing;
  a search paused with its checkpoint (`locks.searchPaused`) and a level 72 search resumed and completed; a search
  cancelled; the deposit's block reorganised away and back; a lock paid by another wallet, taken over and
  moved out; a phone restored from an older backup finding the locks; a phone restored from a newer one
  receiving a signed lock; a lock file that no longer verifies; CPFP fee bumping of a low-fee signed spend
  (rate/balance/tamper refusals, package fee sizing, Core `getmempoolentry` `depends`/`ancestorsize`, RBF
  replacement of the child while the signed lock spend stays unchanged, parent and child confirming together);
  the lock file after the wallet is deleted.
- `backend-test` (`tallLocksFlow`, `backend-test --locks-tall`): 7 checks on a chain of 1,650 blocks, where a
  range scan needs a filter checkpoint: a new lock looked for and found unused with no checkpoint between the
  wallet's first block and the tip; the lock found paid by an app opened again a block later; a second lock
  looked for then; no look refused. Before the fix the first of these waited out its minute (baseline).
- `io-test`: where a range scan begins and ends (`RangeScan.anchoredFrom`, `RangeScan.run`), on fixed cases,
  each held to the rule it is there to satisfy, and a range that is refused as asked scanned to its end from
  the checkpoint below, against the node (baseline).
- `records-test`: 2,234 checks total, including `lockScreens` (what each phase shows and offers, the CPFP fee
  bump review/send UI, the command each tap asks for, what the answers do, failure routing),
  `continuedLockSearch` (12 checks covering `Model` transitions and `perform` shell ordering for pausing and
  saving checkpoints before `bgtask.complete` on expiration), and `pqsbStoreLockedKeychain` (verifying that
  `PqsbStore` seals checkpoints and signed spends while Keychain returns `-25308`).
- The journey `quantumSafeLock`: a level 64 lock made, a payment too small refused, the lock paid, its spend's
  save failed once, the search resumed, the spend announced and mined (`scripts/journeys --wire quantumSafeLock`
  passed headless against the app; the baseline also ran once in an XCTest simulator, iPhone 17 Pro, iOS 27.2, 58 s).
- Proofs and static checks: fifteen theorems restated in `Winnow/Proofs/Gate.lean`; `scripts/check-core`,
  `scripts/check-proofs`, and `scripts/check-shell-names` pass.
- On a physical iPhone (Signet, build `0.9.41`), a Level 80 PQSB-SegWit lock (`9ec5fd5d…`, `12,000` sats, Signet
  block `334,017`) was searched, spent, CPFP-bumped, and confirmed in Signet block `334,048` across parent
  transaction `f8e4c538c661c5ba5ebeb6c6752746e860e0a49ea2ad710fd82d957ffbe10e6f` (`1,072` vB, `2,146` sats at
  `2.00` sat/vB, try `4,042,781,569` at ~`5.1 M` tries/s calibrated on device) and CPFP child transaction
  `c33867d4373268c9d4d2e50617911fa83c1f5cdfe29b272725b570989175c95b` (`111` vB, `2,586` sats fee, raising the
  `1,183`-vB package to `4.00` sat/vB without touching the signed lock spend).
- On Bitcoin mainnet (`0.9.41`), a Level 80 PQSB-SegWit lock (`250,000` sats to
  `bc1qek7wwwc6dasq2kq33mnzm8e5mqh30zescay3769l2qt4nag3wauqkrzzzm`) was funded and confirmed in mainnet block
  `979,064` in transaction `f8ef34223247a27ae5b8e913dd679532050d25be9490dbec93ed95e197e286ea` (`154` vB, `770`
  sats at `5.00` sat/vB).
- Prior to `0.9.42`, finishing a background search while the screen was locked failed to save with Keychain
  `-25308`; `PqsbStore` now caches the seal key in memory for the active session (`records-test`'s
  `pqsbStoreLockedKeychain`).

## Open

1. **Mainnet review.** Locks are experimentally available on mainnet for small amounts; wide use waits on an
   outside review of this implementation and item 2.
2. **Two devices, one wallet.** Two phones with the same phrase can each make the same lock, and each can
   sign it. The rules above narrow this (looking before showing, inherited locks, the merge), and nothing on
   the chain or in a backup can close it: neither phone sees the other's spend before it is announced.
   Making the whole spend a function of the phrase and the coin alone, with no choice of address or fee,
   would close it, at the price of a fee chosen in advance.
3. **A second payment to a lock** is written down and shown, and is not spent by anything here.
4. **Device sync.** Lock records travel in backups, not in the device sync's stamps: a lock made on one
   phone reaches another when that phone restores, or when it looks for locks.
5. **The legacy form** needs a miner's cooperation, and Winnow has no way to hand a transaction to one.
6. **A lock paid before a restored wallet's backup** is not found by looking for locks.

## References

- Espresso Systems, *Practical Quantum Safe Bitcoin*, 2026-12-04, and its reference implementation and
  documents: [github.com/EspressoSystems/PQSB](https://github.com/EspressoSystems/PQSB).
- Bitcoin Magazine's report of the paper (2026-12-04), the source here for what is said of the two earlier
  constructions:
  [bitcoinmagazine.com/news/espresso-systems-quantum-safe-bitcoin-pqsb](https://bitcoinmagazine.com/news/espresso-systems-quantum-safe-bitcoin-pqsb).
- The two mainnet spends of this layout: `3a237ee5f8c07b72d1b38d5dc213833016e1eb6d13da2702f80dd3b96d390bc9`
  (level 80) and `fa160ab0659890d7d6945f63fd84448b074f1592d476b4fed931254778cd57b4` (level 88), in
  `Lean/Vectors/pqsb-mainnet-spends.json`.
- BIP141, BIP143 (what a SegWit v0 signature commits to, and `OP_CODESEPARATOR`), BIP66 (DER), BIP146 (low S).
