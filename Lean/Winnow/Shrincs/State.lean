import Winnow.Shrincs.Params

/-! # Pure SHRINCS stateful signer counter & store-then-sign state machine

Implements the state management discipline from BIP SHRINCS (`docs/state.md` and
`SHRINCS.md#on-managing-state`):

- Every registered SHRINCS key carries `(pubkey, sfStructure)` and a monotonic counter state
  (`CounterState`: either `.active next` or `.exhausted`).
- `reserveNext` advances the state *before* returning the counter to sign with (store-then-sign).
  When the last usable leaf is reserved — including at `UInt64` max for BXMSS depth 64 — the
  returned next state is already `.exhausted`, so durable storage records exhaustion before any
  signature is computed with that final leaf.
- `markExhausted` permanently forces the stateless SLH-DSA path.
- `merge` forms a join-semilattice: it takes the maximum counter, and exhaustion dominates
  every counter so stale backups or lagging devices can never roll back state. -/

namespace Winnow.Shrincs.State

/-- Monotonic stateful counter for a single SHRINCS key, with `.exhausted` as the absorbing top (`⊤`). -/
inductive CounterState where
  | active (next : UInt64)
  | exhausted
  deriving DecidableEq, Repr, BEq, Inhabited

namespace CounterState

/-- Converts to `Option UInt64` (`some next` while active, `none` when exhausted). -/
def nextCounter : CounterState → Option UInt64
  | .active c => some c
  | .exhausted => none

/-- `true` iff this key is permanently exhausted and must sign statelessly. -/
def isExhausted : CounterState → Bool
  | .active _ => false
  | .exhausted => true

/-- Inverse of `nextCounter`: `some c ↦ .active c`, `none ↦ .exhausted`. -/
def ofOption : Option UInt64 → CounterState
  | some c => .active c
  | none => .exhausted

/-- Partial order on `CounterState`: `active a ≤ active b ↔ a ≤ b`, and `exhausted` is top (`⊤`). -/
def le : CounterState → CounterState → Prop
  | _, .exhausted => True
  | .exhausted, .active _ => False
  | .active a, .active b => a ≤ b

/-- Strict order on `CounterState`: `active a < active b ↔ a < b`, `active _ < exhausted`. -/
def lt : CounterState → CounterState → Prop
  | .active _, .exhausted => True
  | .exhausted, _ => False
  | .active a, .active b => a < b

instance : LE CounterState := ⟨CounterState.le⟩
instance : LT CounterState := ⟨CounterState.lt⟩

instance (a b : CounterState) : Decidable (a ≤ b) :=
  match a, b with
  | _, .exhausted => isTrue trivial
  | .exhausted, .active _ => isFalse (fun h => h)
  | .active x, .active y => inferInstanceAs (Decidable (x ≤ y))

instance (a b : CounterState) : Decidable (a < b) :=
  match a, b with
  | .active _, .exhausted => isTrue trivial
  | .exhausted, _ => isFalse (fun h => h)
  | .active x, .active y => inferInstanceAs (Decidable (x < y))

/-- Least upper bound: takes the maximum active counter; `.exhausted` dominates all counters. -/
def merge : CounterState → CounterState → CounterState
  | .exhausted, _ => .exhausted
  | _, .exhausted => .exhausted
  | .active a, .active b => .active (max a b)

/-- Permanently marks this counter state exhausted. -/
def markExhausted (_ : CounterState) : CounterState := .exhausted

/-- Converts a `(next, exhausted)` pair to `CounterState` (exhaustion dominates). -/
def ofCounterFlags (next : UInt64) (exhausted : Bool) : CounterState :=
  if exhausted then .exhausted else .active next

end CounterState

/-- Per-key SHRINCS signer state: registered key identity and monotonic counter state. -/
structure KeyState where
  /-- 48-byte SHRINCS public key (`pk_seed || sl_root || sf_root`). -/
  pubkey : ByteArray
  /-- 2-byte FXMSS tree structure (`shape || depth`). -/
  sfStructure : ByteArray
  /-- Monotonic counter state (`.active 0` initially, `.exhausted` permanently once spent/compromised). -/
  counter : CounterState := .active 0
  deriving DecidableEq, BEq, Inhabited

namespace KeyState

/-- Next unused stateful counter (`some c`), or `none` when exhausted (use stateless path). -/
def nextCounter (s : KeyState) : Option UInt64 := s.counter.nextCounter

/-- `true` iff this key is permanently exhausted (dominates all counters on merge). -/
def exhausted (s : KeyState) : Bool := s.counter.isExhausted

/-- Registers a new SHRINCS key at counter `0`, validating public key length (48) and FXMSS structure. -/
def register (pubkey sfStructure : ByteArray) : Except ShrincsError KeyState :=
  if pubkey.size != SHRINCS_PUBKEY_SIZE then
    .error (.invalidPubkeyLength pubkey.size)
  else
    match parseFxmssStructure sfStructure with
    | .error e => .error e
    | .ok _ => .ok { pubkey, sfStructure, counter := .active 0 }

/-- Permanently marks a key exhausted so all future signing uses the stateless path. -/
def markExhausted (s : KeyState) : KeyState :=
  { s with counter := .exhausted }

/-- Monotonically advances the counter state to at least `target` (never decrements; exhaustion dominates). -/
def advanceTo (s : KeyState) (target : CounterState) : KeyState :=
  { s with counter := CounterState.merge s.counter target }

/-- Store-then-sign reservation: returns `(persistedNextState, counterToSignWith)`.

The caller MUST durably commit `persistedNextState` to all required state storage media
*before* invoking `Winnow.Shrincs.sign` with `counterToSignWith`.
- Returns `(nextState, some c)` when counter `c` selects a valid FXMSS leaf; `nextState` is
  strictly advanced (`active (c + 1)` if `c + 1` is also a valid leaf without `UInt64` overflow,
  or `.exhausted` if `c` is the last usable stateful leaf).
- Returns `(exhaustedState, none)` when exhausted or when `sfStructure` has no remaining leaves;
  the caller signs on the stateless SLH-DSA path (`stateCtr := none`). -/
def reserveNext (s : KeyState) : KeyState × Option UInt64 :=
  match s.counter with
  | .exhausted => (s, none)
  | .active c =>
    match sfLeafSelect s.sfStructure (some c) with
    | none => (s.markExhausted, none)
    | some _ =>
      if c.toNat + 1 < UInt64.size then
        let nextCtr : UInt64 := c + 1
        match sfLeafSelect s.sfStructure (some nextCtr) with
        | some _ => ({ s with counter := .active nextCtr }, some c)
        | none => (s.markExhausted, some c)
      else
        -- Incrementing `c = 2^64 - 1` would overflow `UInt64`: record exhaustion before signing.
        (s.markExhausted, some c)

/-- Merges two replicas of a key's state. Takes the maximum counter and lets exhaustion dominate.
If `pubkey` or `sfStructure` disagrees across replicas, fails safe by marking exhausted
(selecting the lexicographically smaller `sfStructure` so `merge` stays commutative/associative
on matching `pubkey`). -/
def merge (a b : KeyState) : KeyState :=
  if a.pubkey == b.pubkey && a.sfStructure == b.sfStructure then
    { a with counter := CounterState.merge a.counter b.counter }
  else if a.pubkey == b.pubkey then
    let sf := if Winnow.ByteArray.lexLt a.sfStructure b.sfStructure then a.sfStructure else b.sfStructure
    { pubkey := a.pubkey, sfStructure := sf, counter := .exhausted }
  else
    { a with counter := .exhausted }

end KeyState

end Winnow.Shrincs.State
