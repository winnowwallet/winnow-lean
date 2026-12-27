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

end Winnow.Proofs.LedgerSeam
