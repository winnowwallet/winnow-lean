import Secp.Proofs.Gate
import SecpCt.Gate
import Winnow
import Winnow.Proofs.DeviceSyncProofs
import Winnow.Proofs.Custody
import Winnow.Proofs.Spend
import Winnow.Proofs.Selection
import Winnow.Proofs.Shrincs
import Winnow.Proofs.CloudStateLog

/-! # `Winnow/Proofs/Gate.lean`: Single Auditable Verification Gate

Every top-level theorem in `WinnowProofs` (and the foundational curve/DER/signing theorems in `Secp` and
`SecpCt`) is restated here with its **exact full type signature** (`example : <type> := <thm>`), paired
with non-vacuity witnesses where partial/error-returning functions are involved, and checked by
`#assert_all_axioms` to depend only on `[propext, Quot.sound, Classical.choice]`. -/

namespace Winnow.Proofs.Gate

/-! ## Phase 1: Primality, Abelian Group Law, Generator Order `N`, Signing & BIP 66 DER -/

example : Secp.Primes.IsPrime Secp.P := Secp.Primes.P_prime
example : Secp.Primes.IsPrime Secp.Spec.N := Secp.Primes.N_prime

example : ∀ {a : Secp.Spec.F}, a ≠ 0 → a * Secp.Spec.inv a = 1 :=
  @Secp.Spec.mul_inv

example : ∀ (p q : Secp.Spec.Point), Secp.Spec.add p q = Secp.Spec.add q p :=
  Secp.Spec.add_comm

example : ∀ {p : Secp.Spec.Point}, Secp.Spec.OnCurve p → Secp.Spec.add p (Secp.Spec.neg p) = .inf :=
  @Secp.Spec.add_neg_self

example : ∀ {p q r : Secp.Spec.Point},
    Secp.Spec.OnCurve p → Secp.Spec.OnCurve q → Secp.Spec.OnCurve r →
    Secp.Spec.add (Secp.Spec.add p q) r = Secp.Spec.add p (Secp.Spec.add q r) :=
  @Secp.Spec.add_assoc

example : Secp.Spec.smul Secp.Spec.N Secp.Spec.G = .inf :=
  SecpCt.smul_N_G

example : ∀ {d : Nat}, 0 < d → d < Secp.Spec.N → Secp.Spec.smul d Secp.Spec.G ≠ .inf :=
  @SecpCt.smul_G_ne_inf

-- Non-vacuity witness for `smul_G_ne_inf`: `1 · G` satisfies `0 < 1 < N` and is on the curve, not `.inf`
example : 0 < 1 ∧ 1 < Secp.Spec.N ∧ Secp.Spec.smul 1 Secp.Spec.G ≠ .inf :=
  ⟨by decide, by decide, SecpCt.smul_G_ne_inf (by decide) (by decide)⟩

-- Strict BIP 66 DER round-trip completeness and byte canonicality
example : ∀ {sig : ByteArray}, sig.size = 64 → Secp.Ecdsa.parseDer (Secp.Ecdsa.der sig) = some sig :=
  @Secp.Ecdsa.parseDer_der

example : ∀ {b sig : ByteArray}, Secp.Ecdsa.parseDer b = some sig →
    sig.size = 64 ∧ Secp.Ecdsa.der sig = b ∧ 8 ≤ b.size ∧ b.size ≤ 72 :=
  @Secp.Ecdsa.der_parseDer

-- Non-vacuity witness for `parseDer`: concrete 64-byte `(r, s)` encodes to canonical DER and parses back
example : ∃ b sig, sig.size = 64 ∧ Secp.Ecdsa.parseDer b = some sig ∧ Secp.Ecdsa.der sig = b := by
  let sig := Secp.toBE32 1 ++ Secp.toBE32 1
  have hsz : sig.size = 64 := by simp [sig, ByteArray.size_append, SecpCt.toBE32_size]
  exact ⟨Secp.Ecdsa.der sig, sig, hsz, Secp.Ecdsa.parseDer_der hsz, rfl⟩

-- Unconditional BIP 340 & ECDSA signing completeness
example : ∀ {secret message aux sig : ByteArray},
    SecpCt.sign secret message aux = some sig →
    ∃ key, SecpCt.publicKey secret = some key ∧ SecpCt.verify sig message key.1 = true :=
  @SecpCt.verify_sign

example : ∀ (secret message aux : ByteArray),
    SecpCt.signVerified secret message aux = SecpCt.sign secret message aux :=
  SecpCt.signVerified_eq_sign

example : ∀ {secret digest aux sig : ByteArray},
    SecpCt.Ecdsa.sign secret digest aux = some sig →
    ∃ key, SecpCt.publicPoint (SecpCt.Sc.ofBytes secret) = some key ∧
      SecpCt.Ecdsa.verify sig digest key.compressed = true ∧
      Secp.Ecdsa.parseDer (Secp.Ecdsa.der sig) = some sig :=
  @SecpCt.Ecdsa.verify_sign

example : ∀ (secret digest aux : ByteArray),
    SecpCt.Ecdsa.signVerified secret digest aux = SecpCt.Ecdsa.sign secret digest aux :=
  SecpCt.Ecdsa.signVerified_eq_sign

-- Non-vacuity witness for key derivation: secret `1` produces a valid public key
example : ∃ pk parity, SecpCt.publicKey (Secp.toBE32 1) = some (pk, parity) := by
  have hsz : (Secp.toBE32 1).size = 32 := SecpCt.toBE32_size 1
  have hval : Secp.fromBE (Secp.toBE32 1) = 1 := SecpCt.fromBE_toBE32 (by decide)
  obtain ⟨x, y, _, hpk⟩ := SecpCt.publicKey_complete hsz (by omega) (by rw [hval]; decide)
  exact ⟨_, _, hpk⟩

/-! ## Phase 2: the key behind every address the wallet shows can sign for it

What "can sign for" means is `Winnow.Spec.Custody.KeyPathSpendable`: the script is `OP_1` and the x of the
key's point, every signature the wallet makes with the key verifies under it by the wallet's own BIP 340
check (`SecpCt.verify`, itself held to the curve by `SecpCt.verify_sound`), and signing succeeds for any
message short of BIP 340's zero nonce. It is not a statement about Bitcoin Core's verifier. -/

section custody
open Winnow.Keys Winnow.Spec.Custody Winnow.Proofs.Custody

-- Tweaking a public key is tweaking the secret key: the same point or the same refusal, for any bytes
example : ∀ {d : Secret} {p : Point}, d.Valid → pointOfSecret d = .ok p → ∀ (tw : ByteArray),
    publicAdd p tw = (privateAdd d tw >>= pointOfSecret) :=
  @publicAdd_eq_privateAdd

example : ∀ {d : Secret} {p : Point}, d.Valid → pointOfSecret d = .ok p → ∀ (tw : ByteArray),
    xonlyAdd (xonlyBytes p) tw =
      (do let d' ← keypairXonlyAdd d tw; return xonlyOf (← pointOfSecret d')) :=
  @xonlyAdd_eq_keypairXonlyAdd

-- The hypotheses hold of a key: the number 1 is one, and it has a point
example : ∃ (d : Secret) (p : Point), d.Valid ∧ pointOfSecret d = .ok p := by
  have hsz : (Secp.toBE32 1).size = 32 := SecpCt.toBE32_size 1
  have hval : Secp.fromBE (Secp.toBE32 1) = 1 := SecpCt.fromBE_toBE32 (by decide)
  have hvis : isValidSecret (Secp.toBE32 1) = true :=
    (isValidSecret_iff _).mpr ⟨hsz, by rw [hval]; decide, by rw [hval]; decide⟩
  obtain ⟨d, _, hd, _⟩ := secretOf_of_isValidSecret hvis
  obtain ⟨p, hp, _, _⟩ := pointOfSecret_complete hd
  exact ⟨d, p, hd, hp⟩

-- A key signs for the script locked to it
example : ∀ {secret : ByteArray} {d : Secret} {p : Point},
    secretOf secret = .ok d → pointOfSecret d = .ok p →
    KeyPathSpendable secret (p2trScript (xonlyBytes p)) :=
  @keyPathSpendable_of_secret

example : ∃ secret spk, KeyPathSpendable secret spk := by
  have hsz : (Secp.toBE32 1).size = 32 := SecpCt.toBE32_size 1
  have hval : Secp.fromBE (Secp.toBE32 1) = 1 := SecpCt.fromBE_toBE32 (by decide)
  have hvis : isValidSecret (Secp.toBE32 1) = true :=
    (isValidSecret_iff _).mpr ⟨hsz, by rw [hval]; decide, by rw [hval]; decide⟩
  obtain ⟨d, hsec, hd, _⟩ := secretOf_of_isValidSecret hvis
  obtain ⟨p, hp, _, _⟩ := pointOfSecret_complete hd
  exact ⟨_, _, keyPathSpendable_of_secret hsec hp⟩

-- BIP 32: a watch-only key derives what the signing key derives, at every index that is not hardened
example : ∀ {k : HDKey} {index : UInt32}, WellFormedPrivateHDKey k → index < HDKey.hardenedOffset →
    (k.child index).map HDKey.neutered = k.neutered.child index :=
  @HDKey.child_neutered_comm

example : ∀ {k : HDKey} {chain index : UInt32}, WellFormedPrivateHDKey k →
    chain < HDKey.hardenedOffset → index < HDKey.hardenedOffset →
    (k.child chain >>= fun c => c.child index).map HDKey.neutered =
      (k.neutered.child chain >>= fun c => c.child index) :=
  @HDKey.child2_neutered_comm

example : ∀ {k ck : HDKey} {index : UInt32}, WellFormedPrivateHDKey k → k.child index = .ok ck →
    WellFormedPrivateHDKey ck :=
  @HDKey.child_preserves_wellFormed

-- Taproot: the key behind an output spends it by its key path, with a script tree or without
example : ∀ {d : Secret} {p : Point} {merkleRoot : Option ByteArray} {spk : ByteArray},
    d.Valid → pointOfSecret d = .ok p →
    Taproot.scriptPubKey (xonlyBytes p) merkleRoot = .ok spk →
    ∃ d' p', keypairXonlyAdd d (Taproot.tweak (xonlyBytes p) merkleRoot) = .ok d' ∧ d'.Valid ∧
      pointOfSecret d' = .ok p' ∧
      xonlyAdd (xonlyBytes p) (Taproot.tweak (xonlyBytes p) merkleRoot) = .ok (xonlyOf p') ∧
      spk = p2trScript (xonlyBytes p') ∧
      KeyPathSpendable d'.bytes spk :=
  @Taproot.keyPath_spendable

-- BIP 86: an address the wallet shows from its public keys is one its private keys sign for
example : ∀ {account pubKey : HDKey} {chain index : UInt32} {spk : ByteArray},
    WellFormedPrivateHDKey account →
    chain < HDKey.hardenedOffset → index < HDKey.hardenedOffset →
    (account.neutered.child chain >>= fun c => c.child index) = .ok pubKey →
    Taproot.scriptPubKey (BIP86.xonlyPublicKey pubKey) none = .ok spk →
    ∃ privKey sk tweakedSk,
      (account.child chain >>= fun c => c.child index) = .ok privKey ∧
      privKey.neutered = pubKey ∧
      privKey.privateKey = some sk ∧
      BIP86.tweakedPrivateKey sk = .ok tweakedSk ∧
      BIP86.tweakedOutputKey (BIP86.xonlyPublicKey pubKey) = .ok (spk.extract 2 34) ∧
      KeyPathSpendable tweakedSk spk :=
  @BIP86.tweakedPrivateKey_spendable

-- Script trees: the branch hash does not depend on the order of its two children, and every control block
-- the wallet makes commits its leaf into the output
example : ∀ (a b : ByteArray), Taproot.branchHash a b = Taproot.branchHash b a :=
  Winnow.Proofs.Custody.Taproot.branchHash_comm

example : ∀ {internalKey : ByteArray} {tree : Taproot.Tree} {cbs : List Taproot.ControlBlock},
    Taproot.controlBlocks internalKey tree = .ok cbs →
    ∃ spk,
      Taproot.scriptPubKey internalKey (some (Taproot.merkleRoot tree)) = .ok spk ∧
      cbs.length = (Taproot.hashes tree).2.length ∧
      ∀ (j : Nat) (hj1 : j < cbs.length) (hj2 : j < (Taproot.hashes tree).2.length),
        ValidScriptPathCommitment (cbs[j]'hj1) ((Taproot.hashes tree).2[j]'hj2).1
          ((Taproot.hashes tree).2[j]'hj2).2.1 spk :=
  @Winnow.Proofs.Custody.Taproot.controlBlocks_valid

-- A card for one person: the secret the wallet derives for a payment signs for the script the payer derives
example : ∀ {spend : ByteArray} {label : Option ByteArray} {b d : Secret} {B : Point}
    {code : CardCode} {i : UInt32} {spk : ByteArray},
    secretOf spend = .ok b → CardKey b label d → pointOfSecret d = .ok B →
    serializeCompressed B = code.spendKey →
    SilentPaymentPairing.codeScript code i = .ok spk →
    ∃ sk, SilentPaymentPairing.codeSpendSecret spend label code i = .ok sk ∧ KeyPathSpendable sk spk :=
  @Winnow.Proofs.Custody.SilentPaymentPairing.codeSpendSecret_spendable

example : ∀ {scan spend : ByteArray} {hrp : String} {k i : UInt32} {code : CardCode} {spk : ByteArray},
    SilentPaymentPairing.codeFor scan spend hrp k = .ok code →
    SilentPaymentPairing.codeScript code i = .ok spk →
    ∃ label sk,
      SilentPaymentPairing.labelFor scan k = .ok label ∧
      SilentPaymentPairing.codeSpendSecret spend (some label) code i = .ok sk ∧
      KeyPathSpendable sk spk :=
  @Winnow.Proofs.Custody.SilentPaymentPairing.codeFor_spendable

example : ∀ {master : HDKey} {coinType k i : UInt32} {hrp : String}
    {scan spend : ByteArray} {card : PairingCard} {spk : ByteArray},
    SilentPaymentPairing.keys master coinType = .ok (scan, spend) →
    SilentPaymentPairing.issue master coinType hrp k = .ok card →
    SilentPaymentPairing.scriptPubKey card i = .ok spk →
    ∃ sk, SilentPaymentPairing.spendSecret spend card i = .ok sk ∧ KeyPathSpendable sk spk :=
  @Winnow.Proofs.Custody.SilentPaymentPairing.issue_spendable

end custody

/-! ## Phase 3: what a spend is held to -/

section spend
open Winnow.Proofs.Spend

-- A SegWit v0 account: an index where two keys collide never makes the account's addresses fail (SEC-061)
example : ∀ {a : SegwitMultisigAccount} {choice : Nat} {index : UInt32} {e : MultisigFailure},
    a.usable choice index = .error e → ∃ n, e = .named n :=
  @usable_error

-- An admitted SegWit v0 account is the threshold and keys given, with no key twice
example : ∀ {threshold : Int} {keys : Array Descriptor.SingleKey} {network : Tx.BitcoinNetwork}
    {a : SegwitMultisigAccount}, SegwitMultisigAccount.make threshold keys network = .ok a →
    a = { network, threshold := threshold.toNat, keys } ∧
      2 ≤ keys.size ∧ keys.size ≤ SegwitMultisigAccount.maxKeys ∧ 1 ≤ threshold ∧ threshold ≤ keys.size ∧
      (∀ {i j : Nat}, i < keys.size → j < i →
        SegwitMultisigAccount.identity keys[i]! ≠ SegwitMultisigAccount.identity keys[j]!) ∧
      (keys.any fun k => k.base.isExtended) = true :=
  @make_admits

-- The send that is signed is the send that was reviewed, exactly (SEC-007, SEC-018)
example : ∀ (r : ReviewedSend) (tx : Transaction) (fee : Int64) (changeAmount : Option Int64)
    (resolved : Array Payment),
    r.authorizesTransaction tx fee changeAmount resolved = true ↔
      fee = r.fee ∧ changeAmount = r.changeAmount ∧
      tx.inputs.toList.map (fun i => outpointKey i.previousOutput) = r.selected.toList.map outpointKey ∧
      resolved.map (·.amount) = r.silentAmounts ∧
      List.Perm (tx.outputs.toList.map outputKey) ((r.expected resolved).map paymentKey) ∧
      r.change.isNone = r.changeAmount.isNone :=
  authorizesTransaction_iff

-- Coin selection adds up (SEC-047)
example : ∀ {utxos : Array WalletUTXO} {payments : Array Payment} {changeScript : ByteArray}
    {rate : Float} {w : Int} {s : Selection},
    CoinSelection.select utxos payments changeScript rate w = .ok s →
    Winnow.Proofs.Selection.coinTotal s.selected.toList =
        Winnow.Proofs.Selection.paymentTotal payments.toList + s.fee.toInt +
          ((s.changeAmount.map (·.toInt)).getD 0) ∧
      0 ≤ s.fee.toInt ∧
      (∀ c, s.changeAmount = some c → CoinSelection.dustThreshold changeScript ≤ c.toInt ∧
        s.fee.toInt = CoinSelection.feeAt (TransactionBuilder.signedVSize s.selected.size
          ((Winnow.Proofs.Selection.paymentOutputs payments).push
            (Winnow.Proofs.Selection.changeOutput changeScript)) w) (CoinSelection.satPerKvB rate)) ∧
      (s.changeAmount = none →
        CoinSelection.feeAt (TransactionBuilder.signedVSize s.selected.size
          (Winnow.Proofs.Selection.paymentOutputs payments) w) (CoinSelection.satPerKvB rate) ≤ s.fee.toInt) ∧
      (∀ u, u ∈ s.selected → u ∈ utxos) :=
  @Winnow.Proofs.Selection.select_conserves

end spend

/-! ## `DeviceSync` Stamp Semilattice & Clock Monotonicity -/

example : ∀ (a : Winnow.DeviceSync.Stamp), Winnow.DeviceSync.Stamp.max a a = a :=
  Winnow.Proofs.DeviceSync.Stamp.max_idem

example : ∀ (a b : Winnow.DeviceSync.Stamp),
    Winnow.DeviceSync.Stamp.max a b = Winnow.DeviceSync.Stamp.max b a :=
  Winnow.Proofs.DeviceSync.Stamp.max_comm

example : ∀ (a b c : Winnow.DeviceSync.Stamp),
    Winnow.DeviceSync.Stamp.max (Winnow.DeviceSync.Stamp.max a b) c =
      Winnow.DeviceSync.Stamp.max a (Winnow.DeviceSync.Stamp.max b c) :=
  Winnow.Proofs.DeviceSync.Stamp.max_assoc

example : ∀ (clock now device : Nat) (s : Winnow.DeviceSync.Stamp),
    s.time ≤ clock → s < Winnow.DeviceSync.Stamp.after clock now device :=
  Winnow.Proofs.DeviceSync.Stamp.after_later

/-! ## Phase 4: accounts and signers that follow a person between devices -/

section deviceSync
open Winnow.DeviceSync Winnow.Proofs.DeviceSync

example : ∀ (fresh : Stamp) (txidOf : MultisigSpendDraft → Option ByteArray) (id : String)
    (known : Option AccountMeta) (replicas : Array Replica),
    knownRemoved id none known replicas →
    (decideAccount fresh txidOf id none known replicas).existence = .unchanged :=
  decideAccount_absent_removed

example : ∀ (fresh : Stamp) (txidOf : MultisigSpendDraft → Option ByteArray) (id : String) (l : LocalAccount)
    (known : Option AccountMeta) (replicas : Array Replica),
    knownRemoved id (some l) known replicas → l.removable = true →
    (decideAccount fresh txidOf id (some l) known replicas).existence = .remove :=
  decideAccount_removes

example : ∀ (fresh : Stamp) (txidOf : MultisigSpendDraft → Option ByteArray) (id : String) (l : LocalAccount)
    (known : Option AccountMeta) (replicas : Array Replica),
    knownRemoved id (some l) known replicas → l.removable = false →
    let d := decideAccount fresh txidOf id (some l) known replicas
    d.existence = .reassert ∧ d.added = fresh ∧
      (removedOf id (some l) known replicas < fresh → ¬ d.added < d.removed) :=
  decideAccount_reasserts

example : ∀ (fresh : Stamp) (txidOf : MultisigSpendDraft → Option ByteArray) (id : String) (l : LocalAccount)
    (known : Option AccountMeta) (replicas : Array Replica),
    ¬ knownRemoved id (some l) known replicas →
    (decideAccount fresh txidOf id (some l) known replicas).existence = .unchanged :=
  decideAccount_keeps

example : ∀ (fresh : Stamp) (txidOf : MultisigSpendDraft → Option ByteArray) (id : String)
    (here : Option LocalAccount) (known : Option AccountMeta) (replicas : Array Replica),
    (decideAccount fresh txidOf id here known replicas).removed = removedOf id here known replicas :=
  decideAccount_removed

example : ∀ (id : String) (here : Option LocalAccount) (known : Option AccountMeta)
    {replicas replicas' : Array Replica}, List.Perm replicas.toList replicas'.toList →
    removedOf id here known replicas = removedOf id here known replicas' :=
  removedOf_perm

example : ∀ (id : String) (here : Option LocalAccount) (known : Option AccountMeta)
    {replicas replicas' : Array Replica}, List.Perm replicas.toList replicas'.toList →
    addedOf id here known replicas = addedOf id here known replicas' :=
  addedOf_perm

example : ∀ (txidOf : MultisigSpendDraft → Option ByteArray) (l : LocalAccount) (mine : AccountMeta)
    (holders : Array Holder) (named registered : Option Holder) (receive change r c : UInt32),
    Change.raise r c ∈ accountChanges txidOf l mine holders named registered receive change →
    l.record.nextReceiveIndex ≤ r ∧ l.record.nextChangeIndex ≤ c :=
  accountChanges_raise

-- The hypotheses hold of something: an account one backup removed after it was added is removed
example : knownRemoved "a" none none
    #[{ id := "b", height := 0, sync := some { device := 1, accounts := #[{ id := "a", removed := { time := 1 } }] } }] := by
  unfold knownRemoved addedOf removedOf startOf latestOf
  decide

end deviceSync

/-! ## Phase 5: BIP SHRINCS (`Winnow.Shrincs`) -/

section shrincs
open Winnow.Shrincs Winnow.Shrincs.State Winnow.Proofs.Shrincs

-- `pubkeyFromSeckey` recovers the exact 48-byte public key produced by `keygen`
example : ∀ {seed sfStructure seckey pubkey : ByteArray},
    keygen seed sfStructure = .ok (seckey, pubkey) →
    pubkeyFromSeckey seckey = pubkey ∧
      seckey.size = SHRINCS_SECKEY_SIZE ∧ pubkey.size = SHRINCS_PUBKEY_SIZE :=
  @pubkeyFromSeckey_keygen

-- Non-vacuity witness for `keygen`: a 48-byte seed and valid UXMSS structure succeed without unfolding SHA-256
example : ∃ seckey pubkey,
    keygen (zeros SHRINCS_SEED_SIZE) ⟨#[FXMSS_SHAPE_UNBALANCED, 1]⟩ = .ok (seckey, pubkey) :=
  keygen_succeeds (by decide) (by decide)

-- `sfLeafSelect` injectivity: distinct counters never select the same WOTS+C leaf
example : ∀ {sfStructure : ByteArray} {c1 c2 : UInt64} {pos1 pos2 : UInt64 × UInt8},
    sfLeafSelect sfStructure (some c1) = some pos1 →
    sfLeafSelect sfStructure (some c2) = some pos2 →
    c1 ≠ c2 → pos1 ≠ pos2 :=
  @sfLeafSelect_injective

-- `sfLeafSelect` validity: every selected `(idx, height)` satisfies all BIP SHRINCS FXMSS invariants
example : ∀ {sfStructure : ByteArray} {ctr : UInt64} {idx : UInt64} {height : UInt8},
    sfLeafSelect sfStructure (some ctr) = some (idx, height) →
    ∃ shape depth,
      parseFxmssStructure sfStructure = .ok (shape, depth) ∧
      height.toNat < FXMSS_HEIGHT ∧
      FXMSS_HEIGHT - height.toNat ≤ depth.toNat ∧
      idx.toNat < 2 ^ (FXMSS_HEIGHT - height.toNat) ∧
      (shape = FXMSS_SHAPE_UNBALANCED → idx = 0 ∨ idx = 1) ∧
      (FXMSS_HEIGHT - height.toNat = depth.toNat ∨ (shape = FXMSS_SHAPE_UNBALANCED ∧ idx = 1)) :=
  @sfLeafSelect_valid

-- Non-vacuity witnesses for `sfLeafSelect` (UXMSS and BXMSS)
example : sfLeafSelect ⟨#[FXMSS_SHAPE_UNBALANCED, 3]⟩ (some 0) = some (1, 254) ∧
    sfLeafSelect ⟨#[FXMSS_SHAPE_UNBALANCED, 3]⟩ (some 3) = some (0, 252) ∧
    sfLeafSelect ⟨#[FXMSS_SHAPE_BALANCED, 2]⟩ (some 0) = some (0, 253) := by
  decide

-- WOTS-TW and WOTS+C hash chain iteration compositionality (`a → b → c = a → c`)
example : ∀ (node : ByteArray) {a b c : UInt32}, a ≤ b → b ≤ c →
    ∀ (pkSeed : ByteArray) (layer : UInt8) (treeAddress : UInt64) (keypairIndex chainIndex : UInt32),
    wotsTwChainIter
        (wotsTwChainIter node a b pkSeed layer treeAddress keypairIndex chainIndex)
        b c pkSeed layer treeAddress keypairIndex chainIndex =
      wotsTwChainIter node a c pkSeed layer treeAddress keypairIndex chainIndex :=
  @wotsTwChainIter_comp

example : ∀ (node : ByteArray) {a b c : UInt32}, a ≤ b → b ≤ c →
    ∀ (pkSeed : ByteArray) (nodeHeight : UInt8) (nodeIndex : UInt64) (chainIndex : UInt32),
    wotsCChainIter
        (wotsCChainIter node a b pkSeed nodeHeight nodeIndex chainIndex)
        b c pkSeed nodeHeight nodeIndex chainIndex =
      wotsCChainIter node a c pkSeed nodeHeight nodeIndex chainIndex :=
  @wotsCChainIter_comp

-- Stateful signer counter machine (`Winnow.Shrincs.State`)
example : ∀ {s s' : KeyState} {c : UInt64},
    s.reserveNext = (s', some c) →
    s.counter = .active c ∧ s.counter < s'.counter ∧
      (sfLeafSelect s.sfStructure (some c)).isSome = true ∧
      s'.pubkey = s.pubkey ∧ s'.sfStructure = s.sfStructure :=
  @KeyState.reserveNext_some

example : ∀ {s s' : KeyState},
    s.reserveNext = (s', none) →
    s'.counter = .exhausted ∧ s'.exhausted = true ∧
      s'.pubkey = s.pubkey ∧ s'.sfStructure = s.sfStructure :=
  @KeyState.reserveNext_none

example : ∀ {s s1 s2 s3 : KeyState} {c1 c2 : UInt64},
    s.reserveNext = (s1, some c1) → s1.counter ≤ s2.counter → s2.reserveNext = (s3, some c2) →
    c1 < c2 :=
  @KeyState.reserveNext_no_reuse

example : ∀ (s : KeyState),
    s.markExhausted.exhausted = true ∧
    s.markExhausted.reserveNext = (s.markExhausted, none) ∧
    (∀ t, (s.markExhausted.advanceTo t).exhausted = true) ∧
    (∀ other, (KeyState.merge s.markExhausted other).exhausted = true ∧
              (KeyState.merge other s.markExhausted).exhausted = true) :=
  KeyState.markExhausted_permanent

example : ∀ (a b : CounterState), CounterState.merge a b = CounterState.merge b a :=
  CounterState.merge_comm

example : ∀ (a : CounterState), CounterState.merge a a = a :=
  CounterState.merge_idem

example : ∀ (a b c : CounterState),
    CounterState.merge (CounterState.merge a b) c = CounterState.merge a (CounterState.merge b c) :=
  CounterState.merge_assoc

example : ∀ (a b : CounterState),
    a ≤ CounterState.merge a b ∧ b ≤ CounterState.merge a b :=
  fun a b => ⟨CounterState.le_merge_left a b, CounterState.le_merge_right a b⟩

example : ∀ (a : KeyState), KeyState.merge a a = a :=
  KeyState.merge_idem

example : ∀ {a b : KeyState}, a.pubkey = b.pubkey → KeyState.merge a b = KeyState.merge b a :=
  @KeyState.merge_comm

example : ∀ {a b c : KeyState}, a.pubkey = b.pubkey → b.pubkey = c.pubkey →
    KeyState.merge (KeyState.merge a b) c = KeyState.merge a (KeyState.merge b c) :=
  @KeyState.merge_assoc

example : ∀ (a b : KeyState),
    a.counter ≤ (KeyState.merge a b).counter ∧ b.counter ≤ (KeyState.merge a b).counter :=
  fun a b => ⟨KeyState.le_merge_left a b, KeyState.le_merge_right a b⟩

example : ∀ {a b : KeyState}, a.exhausted = true → (KeyState.merge a b).exhausted = true :=
  @KeyState.merge_exhausted_left

example : ∀ {a b : KeyState}, b.exhausted = true → (KeyState.merge a b).exhausted = true :=
  @KeyState.merge_exhausted_right

-- Verifier boundary rejections (`verify`)
example : ∀ (message signature ctx pubkey : ByteArray),
    pubkey.size ≠ SHRINCS_PUBKEY_SIZE → verify message signature ctx pubkey = false :=
  verify_rejects_bad_pubkey_len

example : ∀ (message signature ctx pubkey : ByteArray),
    ctx.size > SHRINCS_MAX_CTX_SIZE → verify message signature ctx pubkey = false :=
  verify_rejects_oversized_ctx

example : ∀ (message signature ctx pubkey : ByteArray),
    signature.size = 0 → verify message signature ctx pubkey = false :=
  verify_rejects_empty_sig

end shrincs

/-! ## Phase 6: iCloud Stateful Log (`Winnow.Wallet.CloudStateLog`) -/

section cloudStateLog
open Winnow.CloudStateLog Winnow.Proofs.CloudStateLog

-- Hash-chain append strictly increments `seq`, links `prevHash`, and passes `verifyLink`
example : ∀ {prev next : StateLogEntry} {timestampMs : UInt64} {event : StateLogEvent},
    mkNextEntry prev timestampMs event = some next →
    prev.seq < next.seq ∧
      next.seq = prev.seq + 1 ∧
      prev.seq.toNat + 1 < UInt64.size ∧
      next.prevHash = prev.entryHash ∧
      next.network = prev.network ∧
      next.walletID = prev.walletID ∧
      next.deviceID = prev.deviceID ∧
      recomputeEntryHash next = next.entryHash ∧
      verifyLink prev next = true :=
  @mkNextEntry_spec

-- Observed high-water mark detects rollback (`<`) and equivocation/fork (`= ∧ hash ≠`)
example : ∀ (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray),
    remoteSeq < obs.seq →
    checkHeadAgainstObserved obs remoteSeq remoteHash =
      some (.rollback obs.deviceID obs.seq remoteSeq) :=
  checkHeadAgainstObserved_rollback

example : ∀ (obs : LogHead) (remoteSeq : UInt64) (remoteHash : ByteArray),
    remoteSeq = obs.seq → remoteHash ≠ obs.entryHash →
    checkHeadAgainstObserved obs remoteSeq remoteHash =
      some (.equivocation obs.deviceID obs.seq obs.entryHash remoteHash) :=
  checkHeadAgainstObserved_equivocation

example : ∀ {network walletID deviceID : String} {entries : List StateLogEntry} {obs head : LogHead},
    verifyChain network walletID deviceID entries (some obs) = .ok (some head) →
    obs.seq ≤ head.seq ∧
      (head.seq = obs.seq → head.entryHash = obs.entryHash) ∧
      (∀ e ∈ entries, e.seq = obs.seq → e.entryHash = obs.entryHash) ∧
      (∀ first rest, entries = first :: rest →
        obs.seq.toNat + 1 < UInt64.size → first.seq = obs.seq + 1 → first.prevHash = obs.entryHash) :=
  @verifyChain_prefix_and_head_preserved

-- Non-vacuity witness for rollback and equivocation detection
example :
    checkHeadAgainstObserved { deviceID := "d", seq := 5, entryHash := ⟨#[1]⟩ } 4 ⟨#[1]⟩ =
      some (.rollback "d" 5 4) ∧
    checkHeadAgainstObserved { deviceID := "d", seq := 5, entryHash := ⟨#[1]⟩ } 5 ⟨#[2]⟩ =
      some (.equivocation "d" 5 ⟨#[1]⟩ ⟨#[2]⟩) := by
  decide

-- SHRINCS per-key & map join-semilattice: commutative, associative, idempotent, counter-monotone
example : ∀ (a b : ShrincsKeyState), ShrincsKeyState.merge a b = ShrincsKeyState.merge b a :=
  ShrincsKeyState.merge_comm

example : ∀ (a b c : ShrincsKeyState),
    ShrincsKeyState.merge (ShrincsKeyState.merge a b) c =
      ShrincsKeyState.merge a (ShrincsKeyState.merge b c) :=
  ShrincsKeyState.merge_assoc

example : ∀ (a : ShrincsKeyState), ShrincsKeyState.merge a a = a :=
  ShrincsKeyState.merge_idem

example : ∀ (a b : List ShrincsKeyState), mergeShrincsList a b = mergeShrincsList b a :=
  mergeShrincsList_comm

example : ∀ (a b c : List ShrincsKeyState),
    mergeShrincsList (mergeShrincsList a b) c = mergeShrincsList a (mergeShrincsList b c) :=
  mergeShrincsList_assoc

example : ∀ (a : List ShrincsKeyState), mergeShrincsList a a = normalizeShrincs a :=
  mergeShrincsList_idem

-- Projection merge never lowers any SHRINCS counter and preserves exhaustion/compromise flags
example : ∀ (a b : StateLogProjection) {pk : ByteArray} {k : ShrincsKeyState},
    a.shrincsKey? pk = some k →
    ∃ m, (a.merge b).shrincsKey? pk = some m ∧
      k.nextCounter ≤ m.nextCounter ∧
      (k.exhausted = true → m.exhausted = true) ∧
      (k.compromised = true → m.compromised = true) ∧
      (k.isForcedStateless = true → m.isForcedStateless = true) :=
  @StateLogProjection.merge_shrincs_ge_left

example : ∀ (a b : StateLogProjection) {pk : ByteArray} {k : ShrincsKeyState},
    b.shrincsKey? pk = some k →
    ∃ m, (a.merge b).shrincsKey? pk = some m ∧
      k.nextCounter ≤ m.nextCounter ∧
      (k.exhausted = true → m.exhausted = true) ∧
      (k.compromised = true → m.compromised = true) ∧
      (k.isForcedStateless = true → m.isForcedStateless = true) :=
  @StateLogProjection.merge_shrincs_ge_right

-- Authenticated rollback/fork alerts dominate all counters across every merge with stale state
example : ∀ {p : StateLogProjection}, p.alerts ≠ [] →
    ∀ (q : StateLogProjection) (pk : ByteArray) (m : ShrincsKeyState),
    (p.merge q).shrincsKey? pk = some m → m.compromised = true ∧ m.isForcedStateless = true :=
  @StateLogProjection.merge_alert_compromises_all_left

example : ∀ {p : StateLogProjection}, p.alerts ≠ [] →
    ∀ (q : StateLogProjection) (pk : ByteArray) (m : ShrincsKeyState),
    (q.merge p).shrincsKey? pk = some m → m.compromised = true ∧ m.isForcedStateless = true :=
  @StateLogProjection.merge_alert_compromises_all_right

-- Replay determinism, chunked replay composition, and SHRINCS floor monotonicity
example : ∀ (p : StateLogProjection) (xs ys : List StateLogEntry),
    p.replayEntries (xs ++ ys) = (p.replayEntries xs).replayEntries ys :=
  StateLogProjection.replayEntries_append

example : ∀ (p : StateLogProjection) (entries : List StateLogEntry)
    {pk : ByteArray} {k : ShrincsKeyState},
    p.shrincsKey? pk = some k →
    ∃ k', (p.replayEntries entries).shrincsKey? pk = some k' ∧ FloorLe k k' :=
  @StateLogProjection.replayEntries_shrincs_monotone

-- Checkpoint compaction preserves all SHRINCS counter floors, exhaustion/compromise flags, and address floors
example : ∀ (p : StateLogProjection) (seq : UInt64) (hash : ByteArray),
    let cp := p.makeCheckpoint seq hash
    cp.compactedThroughSeq = seq ∧
      cp.compactedThroughHash = hash ∧
      cp.walletReceiveIndex = p.walletReceiveIndex ∧
      cp.walletChangeIndex = p.walletChangeIndex ∧
      ∀ pk k, p.shrincsKey? pk = some k →
        ∃ ck, lookupShrincs cp.shrincsKeys pk = some ck ∧
          k.nextCounter ≤ ck.nextCounter ∧
          (k.exhausted = true → ck.exhausted = true) ∧
          (k.compromised = true → ck.compromised = true) :=
  StateLogProjection.makeCheckpoint_preserves_shrincs

example : ∀ (p : StateLogProjection) (seq : UInt64) (hash : ByteArray),
    let p' := StateLogProjection.empty.applyEvent (.checkpoint (p.makeCheckpoint seq hash))
    p.walletReceiveIndex ≤ p'.walletReceiveIndex ∧
      p.walletChangeIndex ≤ p'.walletChangeIndex ∧
      ∀ pk k, p.shrincsKey? pk = some k →
        ∃ k', p'.shrincsKey? pk = some k' ∧
          k.nextCounter ≤ k'.nextCounter ∧
          (k.exhausted = true → k'.exhausted = true) ∧
          (k.compromised = true → k'.compromised = true) ∧
          (k.isForcedStateless = true → k'.isForcedStateless = true) :=
  StateLogProjection.makeCheckpoint_replay_preserves_floors

-- Projection merge commutativity and idempotence on SHRINCS counter states
example : ∀ {a b : StateLogProjection},
    UniqueDeviceHeads a.knownHeads → UniqueDeviceHeads b.knownHeads →
    (a.merge b).shrincsKeys = (b.merge a).shrincsKeys :=
  @StateLogProjection.merge_shrincs_comm

example : ∀ {a : StateLogProjection},
    UniqueDeviceHeads a.knownHeads →
    (a.alerts ≠ [] → ∀ k ∈ normalizeShrincs a.shrincsKeys, k.compromised = true) →
    (a.merge a).shrincsKeys = normalizeShrincs a.shrincsKeys :=
  @StateLogProjection.merge_shrincs_idem

end cloudStateLog

end Winnow.Proofs.Gate

#assert_all_axioms Secp SecpCt Winnow WinnowProofs
