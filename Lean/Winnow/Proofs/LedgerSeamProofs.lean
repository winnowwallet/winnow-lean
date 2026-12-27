import Std.Data.String.ToNat
import Std.Data.String.ToInt
import Winnow.Ledger.Firmware
import Winnow.Ledger.Framing
import Winnow.Wallet.SignerRecord
import Winnow.Wallet.SwiftJSON

/-! # Ledger Seam Proofs (Findings #7 and #8)

Machine-checked seam-sealing theorems proved directly over the production definitions in
`Winnow.Ledger.Firmware`, `Winnow.Wallet.SignerRecord`, `Winnow.Wallet.SwiftJSON`, and
`Winnow.Ledger.BluetoothFraming`:

* **Finding #7 (Firmware -> `SignerRecord` JSON containment):**
  - `allowsPairing_length_le_32`: any OS version admitted by `Firmware.verdictOf` satisfies `os.length ≤ 32`.
  - `allowsBitcoinApp_length_le_32`: any Bitcoin app version admitted by `Firmware.bitcoinAppVerdict`
    satisfies `ver.length ≤ 32`.
  - `asUInt32_ofInt_uint32`: `SwiftJSON.asUInt32 (SwiftJSON.ofInt id.toNat) = .ok id` (pure Lean proof).
  - `paired_signerFirmware_roundtrip`: any `SignerFirmware` passing both pairing and Bitcoin-app gates
    (and whose `Float` timestamp round-trips through `SwiftJSON.ofDouble`/`asDouble`) round-trips
    through `SignerFirmware.toJV` / `SignerFirmware.ofJV`.

* **Finding #8 (BLE `BluetoothFraming.Reassembler.receive` progress, wraparound, and completion):**
  - `ReassemblerInvariant`: `r.expected.isSome → r.nextSequence ≠ 0`, holding of `{}`
    (`reassemblerInvariant_init`) and preserved unconditionally by every successful `receive`
    (`receive_preserves_invariant`).
  - `receive_incomplete_strict_progress`: every accepted incomplete notification strictly increases
    `buffer.size`, requires `nextSequence < 0xFFFF`, increments `nextSequence` by 1 without wraparound,
    preserves `expected` once set, and preserves `ReassemblerInvariant`.
  - `receive_complete_resets_and_exact_size`: every completing notification resets the reassembler to `{}`
    and emits a payload whose byte length matches the committed `expected` length (or frame 0's 16-bit
    header length on single-frame completion). -/

namespace Winnow.Proofs.LedgerSeam

open Winnow Winnow.Ledger Winnow.SwiftJSON

/-! ## Finding #7: Firmware version length bounds and `SignerFirmware` JSON round-trip -/

theorem parse?_length_le_32 {text : String} {v : Firmware.Version}
    (h : Firmware.Version.parse? text = some v) : text.length ≤ 32 := by
  unfold Firmware.Version.parse? Firmware.maximumVersionLength at h
  by_cases hlen : text.length ≤ 32
  · exact hlen
  · simp [hlen, failure, Option.bind] at h

theorem allowsPairing_length_le_32 {targetID : UInt32} {os : String}
    (h : (Firmware.verdictOf targetID os).allowsPairing = true) : os.length ≤ 32 := by
  unfold Firmware.verdictOf at h
  cases hp : Firmware.Version.parse? os with
  | none =>
    rw [hp] at h
    simp [Firmware.Verdict.allowsPairing] at h
  | some v =>
    exact parse?_length_le_32 hp

theorem allowsBitcoinApp_length_le_32 {ver : String}
    (h : (Firmware.bitcoinAppVerdict ver).allowsBitcoinApp = true) : ver.length ≤ 32 := by
  unfold Firmware.bitcoinAppVerdict at h
  cases hp : Firmware.Version.parse? ver with
  | none =>
    rw [hp] at h
    simp [Firmware.Verdict.allowsBitcoinApp] at h
  | some v =>
    exact parse?_length_le_32 hp

/-! ### Pure `SwiftJSON.asUInt32 (SwiftJSON.ofInt id.toNat) = .ok id` -/

private theorem utf8GetAux_ne_of_forall {cs : List Char} {i p : String.Pos.Raw} {target : Char}
    (hne : ∀ c ∈ cs, c ≠ target) (hdef : (default : Char) ≠ target) :
    String.Pos.Raw.utf8GetAux cs i p ≠ target := by
  induction cs generalizing i with
  | nil =>
    rw [String.Pos.Raw.utf8GetAux.eq_def]
    exact hdef
  | cons c cs ih =>
    rw [String.Pos.Raw.utf8GetAux.eq_def]
    dsimp only
    split
    · exact hne c List.mem_cons_self
    · exact ih (fun x hx => hne x (List.mem_cons_of_mem _ hx))

private theorem rawGet_ne_of_forall {s : String} {p : String.Pos.Raw} {target : Char}
    (hne : ∀ c ∈ s.toList, c ≠ target) (hdef : (default : Char) ≠ target) :
    String.Pos.Raw.get s p ≠ target :=
  utf8GetAux_ne_of_forall hne hdef

private theorem utf8ByteSize_ofList_eq_sum :
    ∀ (cs : List Char), (String.ofList cs).utf8ByteSize = (cs.map Char.utf8Size).sum
  | [] => by simp
  | c :: cs => by
    have hcons : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      rw [← String.ofList_toList (s := String.singleton c ++ String.ofList cs)]
      simp
    rw [hcons, String.utf8ByteSize_append, String.utf8ByteSize_singleton,
      utf8ByteSize_ofList_eq_sum cs, List.map_cons, List.sum_cons]

private theorem extract_go₂_all :
    ∀ (cs : List Char) (i e : String.Pos.Raw),
      i.byteIdx + (cs.map Char.utf8Size).sum ≤ e.byteIdx →
      String.Pos.Raw.extract.go₂ cs i e = cs
  | [], _, _, _ => by rw [String.Pos.Raw.extract.go₂.eq_def]
  | c :: cs, i, e, hle => by
    rw [String.Pos.Raw.extract.go₂.eq_def]
    have hpos : 0 < c.utf8Size := Char.utf8Size_pos c
    have hne : i ≠ e := by
      intro heq
      subst heq
      simp only [List.map_cons, List.sum_cons] at hle
      omega
    simp only [hne, ↓reduceIte]
    congr 1
    apply extract_go₂_all cs (i + c) e
    simp only [String.Pos.Raw.byteIdx_add_char, List.map_cons, List.sum_cons] at hle ⊢
    omega

private theorem extract_zero_of_atEnd {s : String} {i : String.Pos.Raw}
    (hne : s ≠ "") (hat : String.Pos.Raw.atEnd s i = true) :
    String.Pos.Raw.extract s 0 i = s := by
  have hat' : s.utf8ByteSize ≤ i.byteIdx := by
    simpa [String.Pos.Raw.atEnd] using hat
  have hpos : 0 < s.utf8ByteSize := by
    cases hzero : s.utf8ByteSize with
    | zero =>
      have : s = "" := String.utf8ByteSize_eq_zero_iff.mp hzero
      exact absurd this hne
    | succ n => omega
  have hnotge : ¬ ((0 : String.Pos.Raw).byteIdx ≥ i.byteIdx) := by
    simp only [String.Pos.Raw.byteIdx_zero]
    omega
  unfold String.Pos.Raw.extract
  simp only [hnotge, ↓reduceIte]
  have hlist_ne : s.toList ≠ [] := by
    intro hempty
    apply hne
    rw [← String.ofList_toList (s := s), hempty]
  cases hcs : s.toList with
  | nil => exact absurd hcs hlist_ne
  | cons c cs =>
    rw [String.Pos.Raw.extract.go₁.eq_def]
    dsimp only
    simp only [↓reduceIte]
    have hsum : (String.ofList (c :: cs)).utf8ByteSize = ((c :: cs).map Char.utf8Size).sum :=
      utf8ByteSize_ofList_eq_sum (c :: cs)
    have hsum' : ((c :: cs).map Char.utf8Size).sum = s.utf8ByteSize := by
      rw [← hsum, ← hcs, String.ofList_toList]
    have hgo := extract_go₂_all (c :: cs) 0 i (by
      simp only [String.Pos.Raw.byteIdx_zero, Nat.zero_add, hsum']
      exact hat')
    rw [hgo, ← hcs, String.ofList_toList]

private theorem splitOnAux_eq_singleton {s sep : String} {cSep : Char}
    (hs : s ≠ "")
    (hsep0 : String.Pos.Raw.get sep 0 = cSep)
    (hno : ∀ c ∈ s.toList, c ≠ cSep)
    (hdef : (default : Char) ≠ cSep) :
    ∀ (i : String.Pos.Raw), s.splitOnAux sep 0 i 0 [] = [s] := by
  intro i
  generalize hb : (0 : String.Pos.Raw) = b
  generalize hj : (0 : String.Pos.Raw) = j
  generalize hr : ([] : List String) = r
  induction b, i, j, r using String.splitOnAux.induct s sep with
  | case1 b i j r hat =>
    subst hb hj hr
    rw [String.splitOnAux.eq_def]
    simp only [hat, ↓reduceIte, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [extract_zero_of_atEnd hs hat]
  | case2 b i j r hnotat hmatch _ _ =>
    subst hb hj hr
    have hget : String.Pos.Raw.get s i = cSep := by
      rw [hsep0] at hmatch
      exact eq_of_beq hmatch
    exact absurd hget (rawGet_ne_of_forall hno hdef)
  | case3 b i j r hnotat hmatch _ _ =>
    subst hb hj hr
    have hget : String.Pos.Raw.get s i = cSep := by
      rw [hsep0] at hmatch
      exact eq_of_beq hmatch
    exact absurd hget (rawGet_ne_of_forall hno hdef)
  | case4 b i j r hnotat hnomatch ih =>
    subst hb hj hr
    rw [String.splitOnAux.eq_def]
    simp only [hnotat, hnomatch]
    exact ih rfl rfl rfl

private theorem splitOn_singleton_of_not_mem {s : String} {cSep : Char}
    (hs : s ≠ "")
    (hno : ∀ c ∈ s.toList, c ≠ cSep)
    (hdef : (default : Char) ≠ cSep) :
    s.splitOn (String.singleton cSep) = [s] := by
  unfold String.splitOn
  have hne : (String.singleton cSep == "") = false := by
    have : String.singleton cSep ≠ "" := by
      intro h
      have h1 := congrArg String.toList h
      simp at h1
    exact beq_false_of_ne this
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hget0 : String.Pos.Raw.get (String.singleton cSep) 0 = cSep := by
    unfold String.Pos.Raw.get
    simp [String.Pos.Raw.utf8GetAux.eq_def]
  exact splitOnAux_eq_singleton hs hget0 hno hdef 0

private theorem repr_digit_ne {n : Nat} {target : Char} (ht : target.isDigit = false) :
    ∀ c ∈ n.repr.toList, c ≠ target := by
  intro c hc heq
  rw [Nat.toList_repr] at hc
  have hdig : c.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  rw [heq] at hdig
  rw [ht] at hdig
  cases hdig

private theorem numParts_nat_repr (n : Nat) :
    SwiftJSON.numParts (toString (n : Int)) = some (false, n, 0) := by
  have hstr : toString (n : Int) = n.repr := rfl
  rw [hstr]
  have hne : n.repr ≠ "" := Nat.repr_ne_empty
  have hdash : n.repr.startsWith "-" = false := by
    rw [String.startsWith_string_eq_false_iff]
    intro hpref
    have hmem : '-' ∈ n.repr.toList := by
      have : '-' ∈ ("-").toList := by decide
      exact List.IsPrefix.subset hpref this
    exact repr_digit_ne (by decide) '-' hmem rfl
  have he : n.repr.splitOn "e" = [n.repr] :=
    splitOn_singleton_of_not_mem (cSep := 'e') hne (repr_digit_ne (by decide)) (by decide)
  have hdot : n.repr.splitOn "." = [n.repr] :=
    splitOn_singleton_of_not_mem (cSep := '.') hne (repr_digit_ne (by decide)) (by decide)
  unfold SwiftJSON.numParts
  simp only [Id.run, pure, hdash, Bool.false_eq_true, ↓reduceIte, he, hdot]
  have h0 : ("0").toInt? = some 0 := Nat.toInt?_repr 0
  rw [h0]
  simp only [String.append_empty, Nat.toNat?_repr, String.length_empty, Int.natCast_zero,
    Int.sub_zero]

theorem asUInt32_ofInt_uint32 (id : UInt32) :
    SwiftJSON.asUInt32 (SwiftJSON.ofInt id.toNat) = .ok id := by
  unfold SwiftJSON.asUInt32 SwiftJSON.ofInt SwiftJSON.intIn
  simp only [bind, Except.bind, pure, Except.pure, numParts_nat_repr]
  have hhi : (id.toNat : Int) ≤ 0xFFFF_FFFF := by
    have hlt : id.toNat < 2 ^ 32 := id.toBitVec.isLt
    omega
  have hlo : (0 : Int) ≤ (id.toNat : Int) := Int.natCast_nonneg id.toNat
  cases hzero : id.toNat == 0 with
  | true =>
    have hid0 : id.toNat = 0 := eq_of_beq hzero
    simp only [Bool.false_eq_true, ↓reduceIte, Int.natCast_zero]
    have h0le : (0 : Int) ≤ 0xFFFF_FFFF := by decide
    simp only [Int.le_refl, h0le, decide_true, Bool.and_self, ↓reduceIte, Int.toNat_zero]
    congr 1
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [hid0]
  | false =>
    have h40 : ¬ ((0 : Int) > 40) := by decide
    simp only [Bool.false_eq_true, ↓reduceIte, Int.le_refl, h40, Int.toNat_zero, Nat.pow_zero,
      Nat.mul_one, hlo, hhi, decide_true, Bool.and_self]
    congr 1
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp

private theorem lookup_toArray (kvs : List (String × JV)) (k : String) :
    SwiftJSON.lookup kvs.toArray k = (kvs.find? (·.1 == k)).map (·.2) := by
  unfold SwiftJSON.lookup
  rw [List.find?_toArray]

private theorem key_of_lookup_nonnull {α : Type} {kvs : Array (String × JV)} {k : String}
    {v : JV} {f : JV → D α} (hl : SwiftJSON.lookup kvs k = some v) (hne : v ≠ JV.null) :
    SwiftJSON.key kvs k f = f v := by
  unfold SwiftJSON.key
  rw [hl]
  cases v with
  | null => exact absurd rfl hne
  | bool _ | num _ | str _ | arr _ | obj _ => rfl

private theorem keyIfPresent_of_lookup_none {α : Type} {kvs : Array (String × JV)} {k : String}
    {f : JV → D α} (hl : SwiftJSON.lookup kvs k = none) :
    SwiftJSON.keyIfPresent kvs k f = .ok none := by
  unfold SwiftJSON.keyIfPresent
  rw [hl]
  rfl

private theorem keyIfPresent_of_lookup_nonnull {α : Type} {kvs : Array (String × JV)} {k : String}
    {v : JV} {f : JV → D α} (hl : SwiftJSON.lookup kvs k = some v) (hne : v ≠ JV.null) :
    SwiftJSON.keyIfPresent kvs k f = some <$> f v := by
  unfold SwiftJSON.keyIfPresent
  rw [hl]
  cases v with
  | null => exact absurd rfl hne
  | bool _ | num _ | str _ | arr _ | obj _ => rfl

theorem paired_signerFirmware_roundtrip (f : SignerFirmware)
    (hos : (Firmware.verdictOf f.targetID f.os).allowsPairing = true)
    (happ : f.bitcoinApp.all (fun a => (Firmware.bitcoinAppVerdict a).allowsBitcoinApp) = true)
    (htime : SwiftJSON.asDouble (SwiftJSON.ofDouble f.checkedAt) = .ok f.checkedAt) :
    SignerFirmware.ofJV f.toJV = .ok f := by
  have hosLen : f.os.length ≤ 32 := allowsPairing_length_le_32 hos
  rcases f with ⟨targetID, os, bitcoinApp, checkedAt, keyPredates⟩
  dsimp only at hosLen happ htime
  have htid : SwiftJSON.asUInt32 (SwiftJSON.ofInt targetID.toNat) = .ok targetID :=
    asUInt32_ofInt_uint32 targetID
  have hofInt : SwiftJSON.ofInt targetID.toNat ≠ JV.null := by simp [SwiftJSON.ofInt]
  have hofDbl : SwiftJSON.ofDouble checkedAt ≠ JV.null := by simp [SwiftJSON.ofDouble]
  unfold SignerFirmware.ofJV SignerFirmware.toJV Winnow.obj
  simp only [SwiftJSON.asObject, bind, Except.bind, pure, Except.pure]
  cases bitcoinApp with
  | none =>
    cases keyPredates with
    | false =>
      simp only [Option.map_none, Option.map_some, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, List.filterMap_nil]
      have hl1 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt)] "targetID" = some (ofInt targetID.toNat) := by
        rw [lookup_toArray]; rfl
      have hl2 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt)] "os" = some (.str os) := by
        rw [lookup_toArray]; rfl
      have hl3 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt)] "bitcoinApp" = none := by
        rw [lookup_toArray]; rfl
      have hl4 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt)] "checkedAt" = some (ofDouble checkedAt) := by
        rw [lookup_toArray]; rfl
      have hl5 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt)] "keyPredates" = none := by
        rw [lookup_toArray]; rfl
      rw [key_of_lookup_nonnull hl1 hofInt, htid, key_of_lookup_nonnull hl2 (by simp),
        keyIfPresent_of_lookup_none hl3, key_of_lookup_nonnull hl4 hofDbl, htime,
        keyIfPresent_of_lookup_none hl5]
      simp [SwiftJSON.asString, pure, Except.pure, hosLen]
    | true =>
      simp only [Option.map_none, Option.map_some, ↓reduceIte,
        List.filterMap_cons, List.filterMap_nil]
      have hl1 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)] "targetID" =
          some (ofInt targetID.toNat) := by rw [lookup_toArray]; rfl
      have hl2 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)] "os" =
          some (.str os) := by rw [lookup_toArray]; rfl
      have hl3 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)] "bitcoinApp" =
          none := by rw [lookup_toArray]; rfl
      have hl4 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)] "checkedAt" =
          some (ofDouble checkedAt) := by rw [lookup_toArray]; rfl
      have hl5 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)] "keyPredates" =
          some (.bool true) := by rw [lookup_toArray]; rfl
      rw [key_of_lookup_nonnull hl1 hofInt, htid, key_of_lookup_nonnull hl2 (by simp),
        keyIfPresent_of_lookup_none hl3, key_of_lookup_nonnull hl4 hofDbl, htime,
        keyIfPresent_of_lookup_nonnull hl5 (by simp)]
      simp [SwiftJSON.asString, SwiftJSON.asBool, pure, Except.pure, Functor.map, Except.map, hosLen]
  | some app =>
    have happLen : app.length ≤ 32 := allowsBitcoinApp_length_le_32 (by simpa using happ)
    cases keyPredates with
    | false =>
      simp only [Option.map_none, Option.map_some, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons, List.filterMap_nil]
      have hl1 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt)] "targetID" =
          some (ofInt targetID.toNat) := by rw [lookup_toArray]; rfl
      have hl2 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt)] "os" =
          some (.str os) := by rw [lookup_toArray]; rfl
      have hl3 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt)] "bitcoinApp" =
          some (.str app) := by rw [lookup_toArray]; rfl
      have hl4 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt)] "checkedAt" =
          some (ofDouble checkedAt) := by rw [lookup_toArray]; rfl
      have hl5 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt)] "keyPredates" =
          none := by rw [lookup_toArray]; rfl
      rw [key_of_lookup_nonnull hl1 hofInt, htid, key_of_lookup_nonnull hl2 (by simp),
        keyIfPresent_of_lookup_nonnull hl3 (by simp), key_of_lookup_nonnull hl4 hofDbl, htime,
        keyIfPresent_of_lookup_none hl5]
      simp [SwiftJSON.asString, pure, Except.pure, Functor.map, Except.map, hosLen, happLen]
    | true =>
      simp only [Option.map_some, ↓reduceIte,
        List.filterMap_cons, List.filterMap_nil]
      have hl1 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)]
          "targetID" = some (ofInt targetID.toNat) := by rw [lookup_toArray]; rfl
      have hl2 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)]
          "os" = some (.str os) := by rw [lookup_toArray]; rfl
      have hl3 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)]
          "bitcoinApp" = some (.str app) := by rw [lookup_toArray]; rfl
      have hl4 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)]
          "checkedAt" = some (ofDouble checkedAt) := by rw [lookup_toArray]; rfl
      have hl5 : SwiftJSON.lookup #[("targetID", ofInt targetID.toNat), ("os", .str os),
          ("bitcoinApp", .str app), ("checkedAt", ofDouble checkedAt), ("keyPredates", .bool true)]
          "keyPredates" = some (.bool true) := by rw [lookup_toArray]; rfl
      rw [key_of_lookup_nonnull hl1 hofInt, htid, key_of_lookup_nonnull hl2 (by simp),
        keyIfPresent_of_lookup_nonnull hl3 (by simp), key_of_lookup_nonnull hl4 hofDbl, htime,
        keyIfPresent_of_lookup_nonnull hl5 (by simp)]
      simp [SwiftJSON.asString, SwiftJSON.asBool, pure, Except.pure, Functor.map, Except.map,
        hosLen, happLen]

/-! ### Concrete kernel-checked Finding #7 witness lemmas -/

private theorem splitOn_2_8_2_dot : "2.8.2".splitOn "." = ["2", "8", "2"] := by
  unfold String.splitOn
  simp only [show ("." == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  repeat (rw [String.splitOnAux.eq_def]; simp (config := { decide := true }))

private theorem splitOn_2_8_2_dash : "2.8.2".splitOn "-" = ["2.8.2"] := by
  unfold String.splitOn
  simp only [show ("-" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  repeat (rw [String.splitOnAux.eq_def]; simp (config := { decide := true }))

private theorem splitOn_2_6_0_dot : "2.6.0".splitOn "." = ["2", "6", "0"] := by
  unfold String.splitOn
  simp only [show ("." == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  repeat (rw [String.splitOnAux.eq_def]; simp (config := { decide := true }))

private theorem splitOn_2_6_0_dash : "2.6.0".splitOn "-" = ["2.6.0"] := by
  unfold String.splitOn
  simp only [show ("-" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  repeat (rw [String.splitOnAux.eq_def]; simp (config := { decide := true }))

theorem asDouble_ofDouble_zero :
    SwiftJSON.asDouble (SwiftJSON.ofDouble 0.0) = .ok 0.0 := by
  have h1 : Float.isNaN 0.0 = false := by decide
  have h2 : Float.isInf 0.0 = false := by decide
  have h3 : (0.0 == (0 : Float)) = true := by decide
  have h4 : Float.toBits 0.0 = 0 := by decide
  have h5 : Float.ofBits 0 = (0.0 : Float) := by
    have : (Float.ofBits 0).toModel = (0.0 : Float).toModel := by
      cases h : (Float.ofBits 0).toModel
      cases h' : (0.0 : Float).toModel
      congr 1
      have : (Float.ofBits 0).toBits = (0.0 : Float).toBits := by decide
      simpa [Float.toBits, h, h'] using this
    cases a : Float.ofBits 0
    cases b : (0.0 : Float)
    rw [a, b] at this
    exact congrArg Float.ofModel this
  have htext : SwiftDouble.jsonText 0.0 = "0" := by
    simp only [SwiftDouble.jsonText, SwiftDouble.description, SwiftDouble.isNegative,
      h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
    have hshift : ((0 : UInt64) >>> 63 == 1) = false := by decide
    simp only [hshift, Bool.false_eq_true, ↓reduceIte, String.empty_append]
    have hends : "0.0".endsWith ".0" = true := by
      rw [String.endsWith, String.Slice.endsWith_string_iff]; decide
    rw [hends]; simp only [↓reduceIte]
    rw [← String.toList_inj]; simp
  have hnp : SwiftJSON.numParts "0" = some (false, 0, 0) := numParts_nat_repr 0
  have hdec : SwiftDouble.ofDecimal false 0 0 = 0.0 := by
    unfold SwiftDouble.ofDecimal
    simp [Id.run, pure, h5]
  unfold SwiftJSON.asDouble SwiftJSON.ofDouble
  rw [htext]
  dsimp only
  rw [hnp]
  simp only [hdec, h2, Bool.false_eq_true, Bool.false_and, ↓reduceIte, pure, Except.pure,
    bne_self_eq_false, Bool.false_or]

theorem verdictOf_nanoX_2_8_2 :
    (Firmware.verdictOf 0x3300_0004 "2.8.2").allowsPairing = true := by
  unfold Firmware.verdictOf Firmware.Version.parse? Firmware.maximumVersionLength
  rw [splitOn_2_8_2_dash]
  dsimp only
  rw [splitOn_2_8_2_dot]
  have h2 : Firmware.Version.component? "2" = some 2 := by
    unfold Firmware.Version.component?
    have hto : ("2").toNat? = some 2 := Nat.toNat?_repr 2
    simp [hto]; decide
  have h8 : Firmware.Version.component? "8" = some 8 := by
    unfold Firmware.Version.component?
    have hto : ("8").toNat? = some 8 := Nat.toNat?_repr 8
    simp [hto]; decide
  simp [h2, h8, Firmware.Model.ofTargetID, Firmware.floor?, Firmware.Version.older,
    Firmware.Verdict.allowsPairing, show "2.8.2".length ≤ 32 by decide]

theorem bitcoinAppVerdict_2_6_0 :
    (Firmware.bitcoinAppVerdict "2.6.0").allowsBitcoinApp = true := by
  unfold Firmware.bitcoinAppVerdict Firmware.Version.parse? Firmware.maximumVersionLength
  rw [splitOn_2_6_0_dash]
  dsimp only
  rw [splitOn_2_6_0_dot]
  have h2 : Firmware.Version.component? "2" = some 2 := by
    unfold Firmware.Version.component?
    have hto : ("2").toNat? = some 2 := Nat.toNat?_repr 2
    simp [hto]; decide
  have h6 : Firmware.Version.component? "6" = some 6 := by
    unfold Firmware.Version.component?
    have hto : ("6").toNat? = some 6 := Nat.toNat?_repr 6
    simp [hto]; decide
  have h0 : Firmware.Version.component? "0" = some 0 := by
    unfold Firmware.Version.component?
    have hto : ("0").toNat? = some 0 := Nat.toNat?_repr 0
    simp [hto]; decide
  simp [h2, h6, h0, Firmware.bitcoinAppFloor, Firmware.Version.older,
    Firmware.Verdict.allowsBitcoinApp, show "2.6.0".length ≤ 32 by decide]

/-! ## Finding #8: BLE `BluetoothFraming.Reassembler.receive` progress, wraparound, and completion -/

/-- Reachable-state invariant for `BluetoothFraming.Reassembler`: an `expected` length is only present
after frame 0 has been accepted (`nextSequence ≠ 0`). -/
def ReassemblerInvariant (r : BluetoothFraming.Reassembler) : Prop :=
  r.expected.isSome → r.nextSequence ≠ 0

private theorem uint16_add_one_ne_zero {x : UInt16} (hlt : x < 0xFFFF) :
    x + 1 ≠ 0 := by
  intro hzero
  have hltNat : x.toNat < 0xFFFF := by simpa [UInt16.lt_iff_toNat_lt] using hlt
  have hadd : (x + 1).toNat = x.toNat + 1 := by
    rw [UInt16.toNat_add]
    have hmod : x.toNat + 1 < 2 ^ 16 := by omega
    simpa using Nat.mod_eq_of_lt hmod
  have h0 : (x + 1).toNat = 0 := by simpa using congrArg UInt16.toNat hzero
  omega

theorem reassemblerInvariant_init : ReassemblerInvariant {} := by
  intro h
  simp at h

theorem receive_preserves_invariant
    {r next : BluetoothFraming.Reassembler} {frame : ByteArray} {out : Option ByteArray}
    (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, out)) :
    ReassemblerInvariant next := by
  unfold BluetoothFraming.Reassembler.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · cases hseq0 : (((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) == 0)
      · simp only [hseq0, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases hexp : r.expected with
          | none => simp [hexp] at h
          | some want =>
            simp only [hexp] at h
            split at h
            · split at h
              · rename_i _ hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                intro _
                exact uint16_add_one_ne_zero hltU
              · cases h
            · injection h with hpair
              injection hpair with hnext _
              subst hnext
              exact reassemblerInvariant_init
        · cases h
      · simp only [hseq0, ↓reduceIte] at h
        split at h
        · split at h
          · split at h
            · split at h
              · rename_i _ hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                intro _
                exact uint16_add_one_ne_zero hltU
              · cases h
            · injection h with hpair
              injection hpair with hnext _
              subst hnext
              exact reassemblerInvariant_init
          · cases h
        · cases h
    · cases h
  · cases h

theorem receive_incomplete_strict_progress
    {r next : BluetoothFraming.Reassembler} {frame : ByteArray}
    (hinv : ReassemblerInvariant r)
    (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, none)) :
    r.buffer.size < next.buffer.size ∧
    r.nextSequence.toNat < 0xFFFF ∧
    next.nextSequence.toNat = r.nextSequence.toNat + 1 ∧
    (r.expected.isSome → next.expected = r.expected) := by
  unfold BluetoothFraming.Reassembler.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i _ hseqEq
      have hseq : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = r.nextSequence :=
        eq_of_beq hseqEq
      cases hseq0 : (((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) == 0)
      · simp only [hseq0, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hnonempty
          cases hexp : r.expected with
          | none => simp [hexp] at h
          | some want =>
            simp only [hexp] at h
            split at h
            · split at h
              · rename_i _ hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                have hlt : r.nextSequence.toNat < 0xFFFF := by
                  rw [← hseq]
                  simpa [UInt16.lt_iff_toNat_lt] using hltU
                have hadd : (r.nextSequence + 1 : UInt16).toNat = r.nextSequence.toNat + 1 := by
                  rw [UInt16.toNat_add]
                  have : r.nextSequence.toNat + 1 < 2 ^ 16 := by omega
                  simp [Nat.mod_eq_of_lt this]
                have hpsz : 0 < (frame.extract 3 frame.size).size := by
                  have hne : (frame.extract 3 frame.size).isEmpty = false := by
                    simpa using hnonempty
                  unfold ByteArray.isEmpty at hne
                  have : (frame.extract 3 frame.size).size ≠ 0 := by
                    intro hz; simp [hz] at hne
                  omega
                refine ⟨?_, hlt, by rw [hseq]; exact hadd, fun _ => by simp⟩
                simp only [ByteArray.size_append]
                omega
              · cases h
            · injection h with hpair
              injection hpair with _ hnone
              cases hnone
        · cases h
      · simp only [hseq0, ↓reduceIte] at h
        split at h
        · split at h
          · rename_i _ hneOrZero
            split at h
            · split at h
              · rename_i hbufLt hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                have hlt : r.nextSequence.toNat < 0xFFFF := by
                  rw [← hseq]
                  simpa [UInt16.lt_iff_toNat_lt] using hltU
                have hadd : (r.nextSequence + 1 : UInt16).toNat = r.nextSequence.toNat + 1 := by
                  rw [UInt16.toNat_add]
                  have : r.nextSequence.toNat + 1 < 2 ^ 16 := by omega
                  simp [Nat.mod_eq_of_lt this]
                have hwantNe0 : ((frame[3]!.toNat <<< 8) ||| frame[4]!.toNat) ≠ 0 := by
                  omega
                have hnonempty : (frame.extract 5 frame.size).isEmpty = false := by
                  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hneOrZero
                  cases hneOrZero with
                  | inl hz => exact absurd hz hwantNe0
                  | inr hne => exact hne
                have hpsz : 0 < (frame.extract 5 frame.size).size := by
                  unfold ByteArray.isEmpty at hnonempty
                  have : (frame.extract 5 frame.size).size ≠ 0 := by
                    intro hz; simp [hz] at hnonempty
                  omega
                have hrseq0 : r.nextSequence = 0 := by
                  rw [← hseq]
                  exact eq_of_beq hseq0
                refine ⟨?_, hlt, by rw [hseq]; exact hadd, fun his => absurd hrseq0 (hinv his)⟩
                simp only [ByteArray.size_append]
                omega
              · cases h
            · injection h with hpair
              injection hpair with _ hnone
              cases hnone
          · cases h
        · cases h
    · cases h
  · cases h

theorem receive_complete_resets_and_exact_size
    {r next : BluetoothFraming.Reassembler} {frame out : ByteArray}
    (hinv : ReassemblerInvariant r)
    (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, some out)) :
    next = {} ∧
    (∀ want, r.expected = some want → out.size = want) ∧
    (r.nextSequence = 0 → frame.size ≥ 5 ∧ out.size = ((frame[3]!.toNat <<< 8) ||| frame[4]!.toNat)) := by
  unfold BluetoothFraming.Reassembler.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i _ hseqEq
      have hseq : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = r.nextSequence :=
        eq_of_beq hseqEq
      cases hseq0 : (((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) == 0)
      · simp only [hseq0, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases hexp : r.expected with
          | none => simp [hexp] at h
          | some want =>
            simp only [hexp] at h
            split at h
            · split at h
              · injection h with hpair
                injection hpair with _ hsome
                cases hsome
              · cases h
            · rename_i hnotLt
              injection h with hpair
              injection hpair with hnext hsome
              injection hsome with hout
              subst hnext hout
              have hne0 : r.nextSequence ≠ 0 := by
                intro hz
                rw [← hseq] at hz
                simp [hz] at hseq0
              refine ⟨rfl, ?_, fun hz => absurd hz hne0⟩
              intro w hw
              injection hw with hw
              subst hw
              rw [ByteArray.size_extract]
              omega
        · cases h
      · simp only [hseq0, ↓reduceIte] at h
        split at h
        · rename_i hlen5
          split at h
          · split at h
            · split at h
              · injection h with hpair
                injection hpair with _ hsome
                cases hsome
              · cases h
            · rename_i hnotLt
              injection h with hpair
              injection hpair with hnext hsome
              injection hsome with hout
              subst hnext hout
              have hrseq0 : r.nextSequence = 0 := by
                rw [← hseq]
                exact eq_of_beq hseq0
              refine ⟨rfl, ?_, fun _ => ⟨hlen5, ?_⟩⟩
              · intro w hw
                have his : r.expected.isSome = true := by simp [hw]
                exact absurd hrseq0 (hinv his)
              · rw [ByteArray.size_extract]
                omega
          · cases h
        · cases h
    · cases h
  · cases h

/-! ### Sequence-level BLE payload-concatenation and no-splicing theorem -/

/-- The payload slice contributed by `frame` at sequence number `seq`: past the 5-byte first-frame
header when `seq = 0`, and past the 3-byte continuation header otherwise. -/
def framePayloadOf (seq : UInt16) (frame : ByteArray) : ByteArray :=
  if seq == 0 then frame.extract 5 frame.size else frame.extract 3 frame.size

/-- Concatenation of all frame payloads in a trace starting at sequence number `seq`. -/
def tracePayloads : UInt16 → List ByteArray → ByteArray
  | _, [] => .empty
  | seq, f :: fs => framePayloadOf seq f ++ tracePayloads (seq + 1) fs

/-- Multi-frame execution of `BluetoothFraming.Reassembler.receive` ending in a completed reply `out`. -/
inductive ReassembleTrace : BluetoothFraming.Reassembler → List ByteArray → ByteArray → Prop where
  | done {r next : BluetoothFraming.Reassembler} {frame out : ByteArray}
      (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, some out)) :
      ReassembleTrace r [frame] out
  | step {r mid : BluetoothFraming.Reassembler} {frame : ByteArray} {rest : List ByteArray} {out : ByteArray}
      (h : BluetoothFraming.Reassembler.receive r frame = .ok (mid, none))
      (htail : ReassembleTrace mid rest out) :
      ReassembleTrace r (frame :: rest) out

private theorem byteArray_append_empty_right (a : ByteArray) : a ++ ByteArray.empty = a := by
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

private theorem byteArray_append_empty_left (a : ByteArray) : ByteArray.empty ++ a = a := by
  apply ByteArray.ext
  simp [ByteArray.data_append, ByteArray.empty, ByteArray.emptyWithCapacity]
  rfl

private theorem byteArray_append_assoc (a b c : ByteArray) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  simp [ByteArray.data_append, Array.append_assoc]

theorem receive_incomplete_buffer_eq
    {r next : BluetoothFraming.Reassembler} {frame : ByteArray}
    (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, none)) :
    next.buffer = r.buffer ++ framePayloadOf r.nextSequence frame ∧
    next.nextSequence = r.nextSequence + 1 ∧
    r.nextSequence.toNat < 0xFFFF ∧
    (r.nextSequence = 0 →
      frame.size ≥ 5 ∧ next.expected = some ((frame[3]!.toNat <<< 8) ||| frame[4]!.toNat)) ∧
    (r.nextSequence ≠ 0 → next.expected = r.expected) := by
  unfold BluetoothFraming.Reassembler.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i _ hseqEq
      have hseq : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = r.nextSequence :=
        eq_of_beq hseqEq
      cases hseq0 : (((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) == 0)
      · simp only [hseq0, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases hexp : r.expected with
          | none => simp [hexp] at h
          | some want =>
            simp only [hexp] at h
            split at h
            · split at h
              · rename_i _ hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                have hne0 : r.nextSequence ≠ 0 := by
                  intro hz; rw [← hseq] at hz; simp [hz] at hseq0
                have hlt : r.nextSequence.toNat < 0xFFFF := by
                  rw [← hseq]; simpa [UInt16.lt_iff_toNat_lt] using hltU
                refine ⟨?_, by rw [hseq], hlt, fun hz => absurd hz hne0, fun _ => by simp⟩
                unfold framePayloadOf
                have hbeq : (r.nextSequence == 0) = false := beq_false_of_ne hne0
                simp [hbeq]
              · cases h
            · injection h with hpair; injection hpair with _ hnone; cases hnone
        · cases h
      · simp only [hseq0, ↓reduceIte] at h
        split at h
        · rename_i hlen5
          split at h
          · split at h
            · split at h
              · rename_i _ hltU
                injection h with hpair
                injection hpair with hnext _
                subst hnext
                have hrseq0 : r.nextSequence = 0 := by rw [← hseq]; exact eq_of_beq hseq0
                have hlt : r.nextSequence.toNat < 0xFFFF := by
                  rw [← hseq]; simpa [UInt16.lt_iff_toNat_lt] using hltU
                refine ⟨?_, by rw [hseq], hlt, fun _ => ⟨hlen5, rfl⟩, fun hne => absurd hrseq0 hne⟩
                unfold framePayloadOf
                simp [hrseq0]
              · cases h
            · injection h with hpair; injection hpair with _ hnone; cases hnone
          · cases h
        · cases h
    · cases h
  · cases h

theorem receive_complete_exact_payload
    {r next : BluetoothFraming.Reassembler} {frame out : ByteArray}
    (hinv : ReassemblerInvariant r)
    (h : BluetoothFraming.Reassembler.receive r frame = .ok (next, some out)) :
    next = {} ∧
    (∀ want, r.expected = some want →
      out = (r.buffer ++ framePayloadOf r.nextSequence frame).extract 0 want ∧ out.size = want) ∧
    (r.nextSequence = 0 →
      frame.size ≥ 5 ∧
      let want := (frame[3]!.toNat <<< 8) ||| frame[4]!.toNat
      out = (r.buffer ++ framePayloadOf 0 frame).extract 0 want ∧ out.size = want) := by
  unfold BluetoothFraming.Reassembler.receive at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · split at h
    · rename_i _ hseqEq
      have hseq : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = r.nextSequence :=
        eq_of_beq hseqEq
      cases hseq0 : (((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) == 0)
      · simp only [hseq0, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases hexp : r.expected with
          | none => simp [hexp] at h
          | some want =>
            simp only [hexp] at h
            split at h
            · split at h
              · injection h with hpair; injection hpair with _ hsome; cases hsome
              · cases h
            · rename_i hnotLt
              injection h with hpair
              injection hpair with hnext hsome
              injection hsome with hout
              subst hnext hout
              have hne0 : r.nextSequence ≠ 0 := by
                intro hz; rw [← hseq] at hz; simp [hz] at hseq0
              have hbeq : (r.nextSequence == 0) = false := beq_false_of_ne hne0
              refine ⟨rfl, ?_, fun hz => absurd hz hne0⟩
              intro w hw
              injection hw with hw; subst hw
              refine ⟨by simp [framePayloadOf, hbeq], ?_⟩
              rw [ByteArray.size_extract]; omega
        · cases h
      · simp only [hseq0, ↓reduceIte] at h
        split at h
        · rename_i hlen5
          split at h
          · split at h
            · split at h
              · injection h with hpair; injection hpair with _ hsome; cases hsome
              · cases h
            · rename_i hnotLt
              injection h with hpair
              injection hpair with hnext hsome
              injection hsome with hout
              subst hnext hout
              have hrseq0 : r.nextSequence = 0 := by rw [← hseq]; exact eq_of_beq hseq0
              refine ⟨rfl, ?_, fun _ => ⟨hlen5, by simp [framePayloadOf], ?_⟩⟩
              · intro w hw
                have his : r.expected.isSome = true := by simp [hw]
                exact absurd hrseq0 (hinv his)
              · rw [ByteArray.size_extract]; omega
          · cases h
        · cases h
    · cases h
  · cases h

private theorem reassembleTrace_cont
    {r : BluetoothFraming.Reassembler} {frames : List ByteArray} {out : ByteArray} {want : Nat}
    (hinv : ReassemblerInvariant r)
    (hexp : r.expected = some want)
    (ht : ReassembleTrace r frames out) :
    out = (r.buffer ++ tracePayloads r.nextSequence frames).extract 0 want ∧
    out.size = want ∧
    r.nextSequence.toNat + frames.length ≤ 0x10000 := by
  induction ht with
  | done h =>
    rename_i r0 _ _ _
    have ⟨_, hcont, _⟩ := receive_complete_exact_payload hinv h
    have ⟨heq, hsz⟩ := hcont want hexp
    have hlt : r0.nextSequence.toNat < 2 ^ 16 := r0.nextSequence.toBitVec.isLt
    refine ⟨?_, hsz, by simp; omega⟩
    simpa [tracePayloads, byteArray_append_empty_right] using heq
  | step h htail ih =>
    rename_i r0 mid f rest out0
    have hinvMid : ReassemblerInvariant mid := receive_preserves_invariant h
    have ⟨hbuf, hseq, hlt, _, hneExp⟩ := receive_incomplete_buffer_eq h
    have hne0 : r0.nextSequence ≠ 0 := hinv (by simp [hexp])
    have hexpMid : mid.expected = some want := by rw [hneExp hne0, hexp]
    have ⟨heqTail, hszTail, hlenTail⟩ := ih hinvMid hexpMid
    have hseqNat : mid.nextSequence.toNat = r0.nextSequence.toNat + 1 := by
      rw [hseq, UInt16.toNat_add]
      have : r0.nextSequence.toNat + 1 < 2 ^ 16 := by omega
      simp [Nat.mod_eq_of_lt this]
    refine ⟨?_, hszTail, by simp only [List.length_cons]; omega⟩
    rw [heqTail, hbuf, hseq, byteArray_append_assoc]
    rfl

/-- Sequence-level no-splicing theorem: any accepted frame sequence `f0 :: rest` starting from a
fresh `{}` reassembler emits the exact prefix of concatenated frame payloads matching `f0`'s
declared 16-bit length, with at most `0xFFFF` continuations (no sequence wraparound). -/
theorem reassembleTrace_exact_payload_from_empty
    {f0 : ByteArray} {rest : List ByteArray} {out : ByteArray}
    (ht : ReassembleTrace {} (f0 :: rest) out) :
    f0.size ≥ 5 ∧
    let want := (f0[3]!.toNat <<< 8) ||| f0[4]!.toNat
    out = (tracePayloads 0 (f0 :: rest)).extract 0 want ∧
    out.size = want ∧
    rest.length ≤ 0xFFFF := by
  cases ht with
  | done h =>
    have ⟨_, _, h0⟩ := receive_complete_exact_payload reassemblerInvariant_init h
    have ⟨hlen5, heq, hsz⟩ := h0 rfl
    refine ⟨hlen5, ?_, hsz, by decide⟩
    simpa [tracePayloads, byteArray_append_empty_left, byteArray_append_empty_right] using heq
  | step h htail =>
    have hinvMid : ReassemblerInvariant _ := receive_preserves_invariant h
    have ⟨hbuf, hseq, _, h0, _⟩ := receive_incomplete_buffer_eq h
    have ⟨hlen5, hexpMid⟩ := h0 rfl
    have ⟨heqTail, hszTail, hlenTail⟩ := reassembleTrace_cont hinvMid hexpMid htail
    have hseq1 : (0 + 1 : UInt16).toNat = 1 := by decide
    refine ⟨hlen5, ?_, hszTail, ?_⟩
    · rw [heqTail, hbuf, hseq]
      simp [tracePayloads]
    · rw [hseq, hseq1] at hlenTail
      omega

/-! ### Writer-to-reader BLE framing round-trip (`BluetoothFraming.frames` → `Reassembler.receive`) -/

private theorem nat_be16_roundtrip (n : Nat) (hn : n < 65536) :
    (((n >>> 8).toUInt8.toNat <<< 8) ||| (n &&& 0xFF).toUInt8.toNat) = n := by
  have h1 : (n >>> 8).toUInt8.toNat = n / 256 := by
    rw [Nat.toUInt8, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
  have h2 : (n &&& 0xFF).toUInt8.toNat = n % 256 := by
    have ha : n &&& 0xFF = n % 256 := Nat.and_two_pow_sub_one_eq_mod n 8
    rw [ha, Nat.toUInt8, UInt8.toNat_ofNat']; omega
  rw [h1, h2]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  have hmod : (n % 256).testBit i = (decide (i < 8) && n.testBit i) := by
    change (n % 2 ^ 8).testBit i = _; exact Nat.testBit_mod_two_pow n 8 i
  rw [hmod]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp [hge, hi]
  · have hge : 8 ≤ i := by omega
    have hdiv : (n / 256).testBit (i - 8) = n.testBit i := by
      have : n / 256 = n >>> 8 := (Nat.shiftRight_eq_div_pow n 8).symm
      rw [this, Nat.testBit_shiftRight]
      congr 1; omega
    simp [hge, hi, hdiv]

private theorem uint16_be_roundtrip (n : Nat) (hn : n < 65536) :
    (((n >>> 8).toUInt8.toUInt16 <<< 8) ||| (n &&& 0xFF).toUInt8.toUInt16) = n.toUInt16 := by
  apply UInt16.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hnat := nat_be16_roundtrip n hn
  have h1 : (((n >>> 8).toUInt8.toUInt16 <<< 8) ||| (n &&& 0xFF).toUInt8.toUInt16).toNat =
      (((n >>> 8).toUInt8.toNat <<< 8) ||| (n &&& 0xFF).toUInt8.toNat) := by
    simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
    have hmod8 : (8 : UInt16).toNat % 16 = 8 := by decide
    rw [hmod8]
    have hhi : (n >>> 8).toUInt8.toNat < 256 := (n >>> 8).toUInt8.toBitVec.isLt
    have hlt : (n >>> 8).toUInt8.toNat <<< 8 < 65536 := by rw [Nat.shiftLeft_eq]; omega
    rw [Nat.mod_eq_of_lt hlt]
  have h2 : n.toUInt16.toNat = n := by
    rw [Nat.toUInt16, UInt16.toNat_ofNat']; omega
  change (((n >>> 8).toUInt8.toUInt16 <<< 8) ||| (n &&& 0xFF).toUInt8.toUInt16).toNat =
    n.toUInt16.toNat
  exact h1.trans (hnat.trans h2.symm)

private theorem byteArray_ext_get {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i (hi : i < a.size), a[i] = b[i]'(hsz ▸ hi)) : a = b := by
  apply ByteArray.ext
  apply Array.ext
  · exact hsz
  · intro i h1 _
    exact hget i h1

private theorem byteArray_getElem_bang_eq {a : ByteArray} {i : Nat} (hi : i < a.size) :
    a[i]! = a[i] := by
  simp [getElem!, decidableGetElem?, hi]

private theorem byteArray_getElem_append {a b : ByteArray} {i : Nat} (hi : i < (a ++ b).size) :
    (a ++ b)[i] = if h : i < a.size then a[i] else b[i - a.size]'(by
      simp only [ByteArray.size_append] at hi; omega) := by
  show (a ++ b).data[i] = _
  have hdata : (a ++ b).data = a.data ++ b.data := ByteArray.data_append
  have hi' : i < (a.data ++ b.data).size := by
    have h1 : (a ++ b).size = (a ++ b).data.size := rfl
    rw [hdata] at h1; omega
  have hba : (a ++ b).data[i] = (a.data ++ b.data)[i]'hi' := by grind
  rw [hba, Array.getElem_append]
  rfl

private theorem byteArray_extract_append_extract (a : ByteArray) {m k : Nat}
    (hmk : m ≤ k) (hk : k ≤ a.size) :
    a.extract 0 m ++ a.extract m k = a.extract 0 k := by
  have hsz : (a.extract 0 m ++ a.extract m k).size = (a.extract 0 k).size := by
    simp only [ByteArray.size_append, ByteArray.size_extract]; omega
  apply byteArray_ext_get hsz
  intro i hi
  rw [byteArray_getElem_append hi]
  split
  · simp [ByteArray.getElem_extract]
  · rename_i hge
    have hm : (a.extract 0 m).size = m := by rw [ByteArray.size_extract]; omega
    simp only [ByteArray.getElem_extract, Nat.zero_add]
    congr 1; omega

private theorem byteArray_extract_all (a : ByteArray) :
    a.extract 0 a.size = a := by
  have hsz : (a.extract 0 a.size).size = a.size := by
    simp only [ByteArray.size_extract]; omega
  apply byteArray_ext_get hsz
  intro i hi
  simp

private theorem byteArray_extract_append_right (a b : ByteArray) :
    (a ++ b).extract a.size (a ++ b).size = b := by
  have hsz : ((a ++ b).extract a.size (a ++ b).size).size = b.size := by
    simp only [ByteArray.size_extract, ByteArray.size_append]; omega
  apply byteArray_ext_get hsz
  intro i hi
  simp only [ByteArray.size_extract, ByteArray.size_append] at hi
  rw [ByteArray.getElem_extract, byteArray_getElem_append]
  split
  · omega
  · congr 1; omega

private theorem byteArray_get_mk_append {xs : Array UInt8} {b : ByteArray} {i : Nat}
    (hi : i < xs.size) :
    (ByteArray.mk xs ++ b)[i]'(by rw [ByteArray.size_append]; change i < xs.size + b.size; omega) = xs[i] := by
  rw [byteArray_getElem_append]
  have h : i < (ByteArray.mk xs).size := hi
  simp [h]; rfl

private inductive ReceiveMany : BluetoothFraming.Reassembler → List ByteArray → BluetoothFraming.Reassembler → Prop where
  | nil (r : BluetoothFraming.Reassembler) : ReceiveMany r [] r
  | step {r mid r' : BluetoothFraming.Reassembler} {f : ByteArray} {fs : List ByteArray} :
      BluetoothFraming.Reassembler.receive r f = .ok (mid, none) →
      ReceiveMany mid fs r' →
      ReceiveMany r (f :: fs) r'

private theorem ReceiveMany.snoc {r mid r' : BluetoothFraming.Reassembler} {fs : List ByteArray} {f : ByteArray}
    (hm : ReceiveMany r fs mid)
    (hstep : BluetoothFraming.Reassembler.receive mid f = .ok (r', none)) :
    ReceiveMany r (fs ++ [f]) r' := by
  induction hm with
  | nil _ => exact .step hstep (.nil _)
  | step h _ ih => exact .step h (ih hstep)

private theorem ReceiveMany.finish {r mid : BluetoothFraming.Reassembler} {fs : List ByteArray} {f out : ByteArray}
    (hm : ReceiveMany r fs mid)
    (hdone : BluetoothFraming.Reassembler.receive mid f = .ok ({}, some out)) :
    ReassembleTrace r (fs ++ [f]) out := by
  induction hm with
  | nil _ => exact .done hdone
  | step h _ ih => exact .step h (ih hdone)

private theorem receive_frame0 (apdu : ByteArray) (take : Nat)
    (hsize : apdu.size ≤ 0xFFFF) (htakeLe : take ≤ apdu.size)
    (hnonempty : apdu.size = 0 ∨ take > 0) :
    let hdr := ByteArray.mk #[BluetoothFraming.tag, 0, 0] ++
      ByteArray.mk #[(apdu.size >>> 8).toUInt8, (apdu.size &&& 0xFF).toUInt8]
    let frame := hdr ++ apdu.extract 0 take
    if take < apdu.size then
      BluetoothFraming.Reassembler.receive {} frame =
        .ok ({ expected := some apdu.size, buffer := apdu.extract 0 take, nextSequence := 1 }, none)
    else
      BluetoothFraming.Reassembler.receive {} frame = .ok ({}, some apdu) := by
  intro hdr frame
  have hhdrEq : hdr = ByteArray.mk #[BluetoothFraming.tag, 0, 0,
      (apdu.size >>> 8).toUInt8, (apdu.size &&& 0xFF).toUInt8] := by
    apply ByteArray.ext
    simp [hdr, ByteArray.data_append]
  have hhdrSize : hdr.size = 5 := by rw [hhdrEq]; rfl
  have hpaySize : (apdu.extract 0 take).size = take := by
    rw [ByteArray.size_extract]; omega
  have hfSize : frame.size = 5 + take := by
    rw [ByteArray.size_append, hhdrSize, hpaySize]
  have hf0 : frame[0]! = BluetoothFraming.tag := by
    rw [byteArray_getElem_bang_eq (by omega)]
    simp only [frame, hhdrEq]; exact byteArray_get_mk_append (by decide : 0 < 5)
  have hf1 : frame[1]! = 0 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    simp only [frame, hhdrEq]; exact byteArray_get_mk_append (by decide : 1 < 5)
  have hf2 : frame[2]! = 0 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    simp only [frame, hhdrEq]; exact byteArray_get_mk_append (by decide : 2 < 5)
  have hf3 : frame[3]! = (apdu.size >>> 8).toUInt8 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    simp only [frame, hhdrEq]; exact byteArray_get_mk_append (by decide : 3 < 5)
  have hf4 : frame[4]! = (apdu.size &&& 0xFF).toUInt8 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    simp only [frame, hhdrEq]; exact byteArray_get_mk_append (by decide : 4 < 5)
  have hwant : (frame[3]!.toNat <<< 8) ||| frame[4]!.toNat = apdu.size := by
    rw [hf3, hf4]; exact nat_be16_roundtrip apdu.size (by omega)
  have hextr : frame.extract 5 frame.size = apdu.extract 0 take := by
    have := byteArray_extract_append_right hdr (apdu.extract 0 take)
    simpa [frame, hhdrSize] using this
  have hbuf : (ByteArray.empty ++ apdu.extract 0 take) = apdu.extract 0 take := by
    have hsz : (ByteArray.empty ++ apdu.extract 0 take).size = (apdu.extract 0 take).size := by simp
    apply byteArray_ext_get hsz
    intro i hi; rw [byteArray_getElem_append hi]; simp
  have hguard : (apdu.size == 0 || !(apdu.extract 0 take).isEmpty) = true := by
    rcases hnonempty with h0 | hpos
    · simp [h0]
    · have : (apdu.extract 0 take).isEmpty = false := by
        simp [ByteArray.isEmpty, hpaySize]; omega
      simp [this]
  unfold BluetoothFraming.Reassembler.receive
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have h3 : frame.size ≥ 3 := by omega
  have h5 : frame.size ≥ 5 := by omega
  have hseq0 : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = (0 : UInt16) := by
    rw [hf1, hf2]; decide
  simp only [h3, hf0, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte,
    hseq0, h5, hwant, hextr, hguard, hbuf, hpaySize]
  split
  · have hlt0 : (0 : UInt16) < 0xFFFF := by decide
    simp [hlt0]
  · rename_i hge
    have htakeEq : take = apdu.size := by omega
    subst htakeEq
    rw [byteArray_extract_all, byteArray_extract_all]

private theorem receive_frame_cont (apdu : ByteArray) (offset take seq : Nat)
    (hsize : apdu.size ≤ 0xFFFF) (hoff : offset < apdu.size)
    (htakePos : take > 0) (htakeLe : offset + take ≤ apdu.size)
    (hseqPos : seq > 0) (hseqLt : seq < 0xFFFF) :
    let r : BluetoothFraming.Reassembler :=
      { expected := some apdu.size, buffer := apdu.extract 0 offset, nextSequence := seq.toUInt16 }
    let hdr := ByteArray.mk #[BluetoothFraming.tag, (seq >>> 8).toUInt8, (seq &&& 0xFF).toUInt8]
    let frame := hdr ++ apdu.extract offset (offset + take)
    if offset + take < apdu.size then
      BluetoothFraming.Reassembler.receive r frame =
        .ok ({ expected := some apdu.size, buffer := apdu.extract 0 (offset + take),
               nextSequence := (seq + 1).toUInt16 }, none)
    else
      BluetoothFraming.Reassembler.receive r frame = .ok ({}, some apdu) := by
  intro r hdr frame
  have hhdrSize : hdr.size = 3 := rfl
  have hpaySize : (apdu.extract offset (offset + take)).size = take := by
    rw [ByteArray.size_extract]; omega
  have hfSize : frame.size = 3 + take := by
    rw [ByteArray.size_append, hhdrSize, hpaySize]
  have hf0 : frame[0]! = BluetoothFraming.tag := by
    rw [byteArray_getElem_bang_eq (by omega)]
    exact byteArray_get_mk_append (by decide : 0 < 3)
  have hf1 : frame[1]! = (seq >>> 8).toUInt8 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    exact byteArray_get_mk_append (by decide : 1 < 3)
  have hf2 : frame[2]! = (seq &&& 0xFF).toUInt8 := by
    rw [byteArray_getElem_bang_eq (by omega)]
    exact byteArray_get_mk_append (by decide : 2 < 3)
  have hseq : ((frame[1]!.toUInt16 <<< 8) ||| frame[2]!.toUInt16) = seq.toUInt16 := by
    rw [hf1, hf2]; exact uint16_be_roundtrip seq (by omega)
  have hseqNe0 : (seq.toUInt16 == 0) = false := by
    apply beq_false_of_ne
    intro hz
    have : seq.toUInt16.toNat = 0 := by rw [hz]; rfl
    rw [Nat.toUInt16, UInt16.toNat_ofNat'] at this
    omega
  have hextr : frame.extract 3 frame.size = apdu.extract offset (offset + take) := by
    have := byteArray_extract_append_right hdr (apdu.extract offset (offset + take))
    simpa [frame, hhdrSize] using this
  have hneEmpty : (apdu.extract offset (offset + take)).isEmpty = false := by
    simp [ByteArray.isEmpty, hpaySize]; omega
  have hbuf : r.buffer ++ apdu.extract offset (offset + take) = apdu.extract 0 (offset + take) := by
    exact byteArray_extract_append_extract apdu (by omega) htakeLe
  have hbufSize : (apdu.extract 0 (offset + take)).size = offset + take := by
    rw [ByteArray.size_extract]; omega
  unfold BluetoothFraming.Reassembler.receive
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
  have h3 : frame.size ≥ 3 := by omega
  simp only [r, h3, hf0, beq_self_eq_true, Bool.and_self, decide_true, ↓reduceIte,
    hseq, hseqNe0, Bool.false_eq_true, hextr, hneEmpty, Bool.not_false, hbuf, hbufSize]
  split
  · have hltU : seq.toUInt16 < 0xFFFF := by
      show seq.toUInt16.toNat < (0xFFFF : UInt16).toNat
      rw [Nat.toUInt16, UInt16.toNat_ofNat']
      have : (0xFFFF : UInt16).toNat = 0xFFFF := by decide
      omega
    have hsucc : seq.toUInt16 + 1 = (seq + 1).toUInt16 := by
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (seq.toUInt16 + 1).toNat = (seq + 1).toUInt16.toNat
      rw [UInt16.toNat_add]
      have h1 : (1 : UInt16).toNat = 1 := by decide
      have ha : seq.toUInt16.toNat = seq := by rw [Nat.toUInt16, UInt16.toNat_ofNat']; omega
      have hb : (seq + 1).toUInt16.toNat = seq + 1 := by rw [Nat.toUInt16, UInt16.toNat_ofNat']; omega
      rw [h1, ha, hb, Nat.mod_eq_of_lt (by omega)]
    simp only [hltU, hsucc, ↓reduceIte]
  · rename_i hge
    have hEq : offset + take = apdu.size := by omega
    rw [hEq, byteArray_extract_all, byteArray_extract_all]

/-- Writer-to-reader containment for BLE APDU framing: every frame sequence emitted by
`BluetoothFraming.frames` is accepted by the hardened `Reassembler.receive` and reassembles
byte-for-byte back to `apdu`. -/
theorem frames_receive_roundtrip
    {apdu : ByteArray} {frameSize : Nat} {chunks : Array ByteArray}
    (h : BluetoothFraming.frames apdu frameSize = .ok chunks) :
    ReassembleTrace {} chunks.toList apdu := by
  unfold BluetoothFraming.frames at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · rename_i hcond
    have hfs : frameSize > 5 := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
    have hsize : apdu.size ≤ 0xFFFF := of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).2
    let step (s : Array ByteArray × Nat × Nat) :
        Except LedgerError (ForInStep (Array ByteArray × Nat × Nat)) :=
      let out := s.1; let offset := s.2.1; let sequence := s.2.2
      let frame := ByteArray.mk #[BluetoothFraming.tag, (sequence >>> 8).toUInt8, (sequence &&& 0xFF).toUInt8]
      let frame := if sequence == 0 then
        frame ++ ByteArray.mk #[(apdu.size >>> 8).toUInt8, (apdu.size &&& 0xFF).toUInt8]
      else frame
      let room := frameSize - frame.size
      let take := min room (apdu.size - offset)
      let frame := frame ++ apdu.extract offset (offset + take)
      let offset := offset + take
      let out := out.push frame
      if sequence < 0xFFFF then
        let sequence := sequence + 1
        if offset ≥ apdu.size then .ok (.done (out, offset, sequence))
        else .ok (.yield (out, offset, sequence))
      else .error (.transport "an APDU too long to frame")
    have hstep_inv : ∀ (out : Array ByteArray) (offset sequence : Nat),
        (sequence = 0 → out = #[] ∧ offset = 0) →
        (sequence > 0 → offset < apdu.size ∧ sequence ≤ offset ∧
          ReceiveMany {} out.toList
            { expected := some apdu.size, buffer := apdu.extract 0 offset, nextSequence := sequence.toUInt16 }) →
        match step (out, offset, sequence) with
        | .error _ => False
        | .ok (.done (out', _, _)) => ReassembleTrace {} out'.toList apdu
        | .ok (.yield (out', offset', sequence')) =>
          sequence' = sequence + 1 ∧ offset' < apdu.size ∧ sequence' ≤ offset' ∧
          ReceiveMany {} out'.toList
            { expected := some apdu.size, buffer := apdu.extract 0 offset', nextSequence := sequence'.toUInt16 } := by
      intro out offset sequence h0 hpos
      dsimp only [step]
      cases sequence with
      | zero =>
        obtain ⟨hout, hoff⟩ := h0 rfl
        subst hout hoff
        have hhdrSz : (ByteArray.mk #[BluetoothFraming.tag, (0 >>> 8).toUInt8, (0 &&& 0xFF).toUInt8] ++
            ByteArray.mk #[(apdu.size >>> 8).toUInt8, (apdu.size &&& 0xFF).toUInt8]).size = 5 := by
          rw [ByteArray.size_append]; rfl
        have hltF : (0 : Nat) < 0xFFFF := by decide
        simp only [beq_self_eq_true, ↓reduceIte, hhdrSz, Nat.sub_zero, Nat.zero_add, hltF]
        let take := min (frameSize - 5) apdu.size
        have htakeLe : take ≤ apdu.size := Nat.min_le_right _ _
        have hnonempty : apdu.size = 0 ∨ take > 0 := by omega
        have hrec := receive_frame0 apdu take hsize htakeLe hnonempty
        by_cases hge : take ≥ apdu.size
        · have hge' : min (frameSize - 5) apdu.size ≥ apdu.size := hge
          simp only [hge', ↓reduceIte]
          have hnotlt : ¬ (take < apdu.size) := by omega
          simp only [hnotlt, ↓reduceIte] at hrec
          simpa [take] using ReassembleTrace.done hrec
        · have hge' : ¬ (min (frameSize - 5) apdu.size ≥ apdu.size) := hge
          have hlt : take < apdu.size := by omega
          simp only [hge', ↓reduceIte]
          simp only [hlt, ↓reduceIte] at hrec
          refine ⟨trivial, hlt, by omega, ?_⟩
          simpa [take] using ReceiveMany.step hrec (.nil _)
      | succ s =>
        obtain ⟨hoff, hseqLe, hmany⟩ := hpos (Nat.succ_pos s)
        have hhdrSz : (ByteArray.mk #[BluetoothFraming.tag, ((s + 1) >>> 8).toUInt8, ((s + 1) &&& 0xFF).toUInt8]).size = 3 := rfl
        have hne0 : (s + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero s)
        have hltF : s + 1 < 0xFFFF := by omega
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, hhdrSz, hltF]
        let take := min (frameSize - 3) (apdu.size - offset)
        have htakePos : take > 0 := by omega
        have htakeLe : offset + take ≤ apdu.size := by omega
        have hrec := receive_frame_cont apdu offset take (s + 1) hsize hoff htakePos htakeLe (Nat.succ_pos s) hltF
        by_cases hge : offset + take ≥ apdu.size
        · have hge' : offset + min (frameSize - 3) (apdu.size - offset) ≥ apdu.size := hge
          simp only [hge', ↓reduceIte]
          have hnotlt : ¬ (offset + take < apdu.size) := by omega
          simp only [hnotlt, ↓reduceIte] at hrec
          simpa [take, Array.toList_push] using hmany.finish hrec
        · have hge' : ¬ (offset + min (frameSize - 3) (apdu.size - offset) ≥ apdu.size) := hge
          have hlt : offset + take < apdu.size := by omega
          simp only [hge', ↓reduceIte]
          simp only [hlt, ↓reduceIte] at hrec
          refine ⟨trivial, hlt, by omega, ?_⟩
          simpa [take, Array.toList_push] using hmany.snoc hrec
    have hbody_congr : ∀ (f : Nat → Array ByteArray × Nat × Nat → Except LedgerError (ForInStep (Array ByteArray × Nat × Nat))),
        (∀ x s, f x s = step s) →
        forIn [:apdu.size + 1] (#[], 0, 0) f =
        forIn (List.range' 0 (apdu.size + 1) 1) (#[], 0, 0) (fun _ s => step s) := by
      intro f hf
      have : f = (fun _ s => step s) := funext fun x => funext fun s => hf x s
      subst this
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      simp [Std.Legacy.Range.size]
    rw [hbody_congr _ (fun _ s => by dsimp only [step]; split <;> rfl)] at h
    have hloop : ∀ (xs : List Nat) (out : Array ByteArray) (offset sequence : Nat),
        sequence + xs.length = apdu.size + 1 →
        (sequence = 0 → out = #[] ∧ offset = 0) →
        (sequence > 0 → offset < apdu.size ∧ sequence ≤ offset ∧
          ReceiveMany {} out.toList
            { expected := some apdu.size, buffer := apdu.extract 0 offset, nextSequence := sequence.toUInt16 }) →
        ∀ res, forIn xs (out, offset, sequence) (fun _ s => step s) = .ok res →
        ReassembleTrace {} res.1.toList apdu := by
      intro xs
      induction xs with
      | nil =>
        intro out offset sequence hlen h0 hpos res _
        simp only [List.length_nil, Nat.add_zero] at hlen
        have hseqPos : sequence > 0 := by omega
        obtain ⟨hoff, hle, _⟩ := hpos hseqPos
        omega
      | cons _ rest ih =>
        intro out offset sequence hlen h0 hpos res hres
        simp only [List.forIn_cons, bind, Except.bind] at hres
        have hst := hstep_inv out offset sequence h0 hpos
        cases hs : step (out, offset, sequence) with
        | error e => rw [hs] at hst; cases hst
        | ok st =>
          rw [hs] at hres hst
          cases st with
          | done val =>
            simp only [pure, Except.pure, Except.ok.injEq] at hres
            subst hres
            exact hst
          | yield val =>
            rcases val with ⟨out', offset', sequence'⟩
            obtain ⟨hseq', hoff', hle', hmany'⟩ := hst
            simp only [List.length_cons] at hlen
            exact ih out' offset' sequence' (by omega)
              (fun hz => by omega) (fun _ => ⟨hoff', hle', hmany'⟩) res hres
    cases hrun : forIn (List.range' 0 (apdu.size + 1) 1) (#[], 0, 0) (fun _ s => step s) with
    | error e => rw [hrun] at h; cases h
    | ok res =>
      rw [hrun] at h
      injection h with hchunks
      subst hchunks
      exact hloop (List.range' 0 (apdu.size + 1) 1) #[] 0 0
        (by simp [List.length_range']) (fun _ => ⟨rfl, rfl⟩) (fun hz => by omega) res hrun
  · cases h

end Winnow.Proofs.LedgerSeam
