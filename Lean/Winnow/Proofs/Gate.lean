import Secp.Proofs.Gate
import SecpCt.Gate
import Winnow
import Winnow.Proofs.DeviceSyncProofs
import Winnow.Proofs.Custody
import Winnow.Proofs.Spend
import Winnow.Proofs.Selection
import Winnow.Proofs.LedgerSeamProofs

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
  @Winnow.Proofs.Custody.publicAdd_eq_privateAdd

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

/-! ## Ledger Seams (Findings #7 and #8): Firmware -> `SignerRecord` JSON & BLE Reassembly -/

section ledgerSeam
open Winnow Winnow.Ledger Winnow.SwiftJSON Winnow.Proofs.LedgerSeam

-- Finding #7: version parsing and pairing / Bitcoin-app gates enforce the ≤ 32 length invariant
example : ∀ {text : String} {v : Firmware.Version},
    Firmware.Version.parse? text = some v → text.length ≤ 32 :=
  @parse?_length_le_32

example : ∀ {targetID : UInt32} {os : String},
    (Firmware.verdictOf targetID os).allowsPairing = true → os.length ≤ 32 :=
  @allowsPairing_length_le_32

example : ∀ {ver : String},
    (Firmware.bitcoinAppVerdict ver).allowsBitcoinApp = true → ver.length ≤ 32 :=
  @allowsBitcoinApp_length_le_32

example : ∀ (id : UInt32),
    SwiftJSON.asUInt32 (SwiftJSON.ofInt id.toNat) = .ok id :=
  asUInt32_ofInt_uint32

example : ∀ (f : SignerFirmware),
    (Firmware.verdictOf f.targetID f.os).allowsPairing = true →
    f.bitcoinApp.all (fun a => (Firmware.bitcoinAppVerdict a).allowsBitcoinApp) = true →
    SwiftJSON.asDouble (SwiftJSON.ofDouble f.checkedAt) = .ok f.checkedAt →
    SignerFirmware.ofJV f.toJV = .ok f :=
  paired_signerFirmware_roundtrip

-- Non-vacuity witness for Finding #7: Nano X (0x3300_0004), OS "2.8.2", Bitcoin app "2.6.0"
example :
    (Firmware.verdictOf 0x3300_0004 "2.8.2").allowsPairing = true ∧
    "2.8.2".length ≤ 32 ∧
    (Firmware.bitcoinAppVerdict "2.6.0").allowsBitcoinApp = true ∧
    "2.6.0".length ≤ 32 ∧
    SwiftJSON.asUInt32 (SwiftJSON.ofInt (0x3300_0004 : UInt32).toNat) = .ok 0x3300_0004 :=
  ⟨verdictOf_nanoX_2_8_2, allowsPairing_length_le_32 verdictOf_nanoX_2_8_2,
    bitcoinAppVerdict_2_6_0, allowsBitcoinApp_length_le_32 bitcoinAppVerdict_2_6_0,
    asUInt32_ofInt_uint32 0x3300_0004⟩

example :
    let f : SignerFirmware := {
      targetID := 0x3300_0004, os := "2.8.2", bitcoinApp := some "2.6.0",
      checkedAt := 0.0, keyPredates := false
    }
    SignerFirmware.ofJV f.toJV = .ok f :=
  paired_signerFirmware_roundtrip _ verdictOf_nanoX_2_8_2 (by simpa using bitcoinAppVerdict_2_6_0)
    asDouble_ofDouble_zero

-- Finding #8: BLE reassembler reachable-state invariant, strict progress, and exact completion
example : ReassemblerInvariant {} :=
  reassemblerInvariant_init

example : ∀ {r next : BluetoothFraming.Reassembler} {frame : ByteArray} {out : Option ByteArray},
    BluetoothFraming.Reassembler.receive r frame = .ok (next, out) →
    ReassemblerInvariant next :=
  @receive_preserves_invariant

example : ∀ {r next : BluetoothFraming.Reassembler} {frame : ByteArray},
    ReassemblerInvariant r →
    BluetoothFraming.Reassembler.receive r frame = .ok (next, none) →
    r.buffer.size < next.buffer.size ∧
    r.nextSequence.toNat < 0xFFFF ∧
    next.nextSequence.toNat = r.nextSequence.toNat + 1 ∧
    (r.expected.isSome → next.expected = r.expected) :=
  @receive_incomplete_strict_progress

example : ∀ {r next : BluetoothFraming.Reassembler} {frame out : ByteArray},
    ReassemblerInvariant r →
    BluetoothFraming.Reassembler.receive r frame = .ok (next, some out) →
    next = {} ∧
    (∀ want, r.expected = some want → out.size = want) ∧
    (r.nextSequence = 0 → frame.size ≥ 5 ∧ out.size = ((frame[3]!.toNat <<< 8) ||| frame[4]!.toNat)) :=
  @receive_complete_resets_and_exact_size

example : ∀ {f0 : ByteArray} {rest : List ByteArray} {out : ByteArray},
    ReassembleTrace {} (f0 :: rest) out →
    f0.size ≥ 5 ∧
    let want := (f0[3]!.toNat <<< 8) ||| f0[4]!.toNat
    out = (tracePayloads 0 (f0 :: rest)).extract 0 want ∧
    out.size = want ∧
    rest.length ≤ 0xFFFF :=
  @reassembleTrace_exact_payload_from_empty

example : ∀ {apdu : ByteArray} {frameSize : Nat} {chunks : Array ByteArray},
    BluetoothFraming.frames apdu frameSize = .ok chunks →
    ReassembleTrace {} chunks.toList apdu :=
  @frames_receive_roundtrip

-- Non-vacuity witness for Finding #8: concrete 2-frame BLE APDU reply reassembles and resets cleanly
example :
    ∃ r1 out,
      ReassemblerInvariant {} ∧
      BluetoothFraming.Reassembler.receive {} (ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x04, 0xAA, 0xBB]) = .ok (r1, none) ∧
      ReassemblerInvariant r1 ∧
      0 < r1.buffer.size ∧ r1.nextSequence = 1 ∧ r1.expected = some 4 ∧
      BluetoothFraming.Reassembler.receive r1 (ByteArray.mk #[0x05, 0x00, 0x01, 0xCC, 0xDD]) = .ok ({}, some out) ∧
      out.size = 4 := by
  let f0 := ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x04, 0xAA, 0xBB]
  let f1 := ByteArray.mk #[0x05, 0x00, 0x01, 0xCC, 0xDD]
  let r1 : BluetoothFraming.Reassembler := {
    expected := some 4, buffer := ByteArray.mk #[0xAA, 0xBB], nextSequence := 1
  }
  let out := ByteArray.mk #[0xAA, 0xBB, 0xCC, 0xDD]
  have h0 : BluetoothFraming.Reassembler.receive {} f0 = .ok (r1, none) := by
    simp [f0, r1, BluetoothFraming.Reassembler.receive, BluetoothFraming.tag]
    rfl
  have h1 : BluetoothFraming.Reassembler.receive r1 f1 = .ok ({}, some out) := by
    simp [f1, r1, out, BluetoothFraming.Reassembler.receive, BluetoothFraming.tag]
    rfl
  exact ⟨r1, out, reassemblerInvariant_init, h0, receive_preserves_invariant h0,
    by decide, rfl, rfl, h1, by decide⟩

-- Non-vacuity witness for `frames_receive_roundtrip`: concrete 2-frame `frames` output reassembles
example :
    ∃ chunks,
      BluetoothFraming.frames (ByteArray.mk #[0x01, 0x02, 0x03, 0x04]) 7 = .ok chunks ∧
      chunks.size = 2 ∧
      ReassembleTrace {} chunks.toList (ByteArray.mk #[0x01, 0x02, 0x03, 0x04]) := by
  let apdu := ByteArray.mk #[0x01, 0x02, 0x03, 0x04]
  let chunks := #[
    ByteArray.mk #[0x05, 0x00, 0x00, 0x00, 0x04, 0x01, 0x02],
    ByteArray.mk #[0x05, 0x00, 0x01, 0x03, 0x04]
  ]
  have h : BluetoothFraming.frames apdu 7 = .ok chunks := by
    simp [apdu, chunks, BluetoothFraming.frames, BluetoothFraming.tag]
    rfl
  exact ⟨chunks, h, rfl, frames_receive_roundtrip h⟩

end ledgerSeam

end Winnow.Proofs.Gate

#assert_all_axioms Secp SecpCt Winnow WinnowProofs
