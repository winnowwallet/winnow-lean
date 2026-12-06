import WinnowApp.Multisig
import WinnowApp.Send
import WinnowApp.Ids

/-! Quantum-safe locks (Settings → Security → Quantum-safe locks; not from upstream, `docs/quantum-safe-locks.md`).

Two screens. The list: the wallet's locks, a new lock at one of three levels with what its search takes on this
device, and a look for locks made on another device. One lock: where it is, and the one thing that can be done
with it there: wait while the chain is looked through, pay it once, take it over, review and start its move,
watch the search, or announce a signed spend again.

A search shows the tries made and what a search takes on average, not a bar: each try is as likely to be the
last as any other, so there is nothing to fill. A move's review says twice what cannot be undone: the fee is
fixed before the search, and the lock is moved out whole, once. -/

namespace WinnowApp
open LeanNative

/-! ## Update -/

def Model.lock? (m : Model) (id : String) : Option LockInfo := m.locks.locks.find? (·.id == id)

/-- The lock whose screen is on top. -/
def Model.currentLock? (m : Model) : Option String :=
  match m.routes.getLast? with
  | some (.lock id) => some id
  | _ => none

def stepLock (msg : LockMsg) (m : Model) : Model × List Cmd :=
  let g := m.generation
  let f := m.lockForm
  -- a screen opened or left starts clean, but for the level last chosen
  let clean : LockForm := { level := f.level }
  match msg with
  | .openLocks => ({ m with routes := m.routes ++ [.locks], lockForm := clean }, [.locksOverview g])
  | .openLock id => ({ m with routes := m.routes ++ [.lock id], lockForm := clean }, [.locksOverview g])
  | .pop => ({ m with routes := m.routes.dropLast, lockForm := clean }, [])
  | .setLevel bits => ({ m with lockForm := { f with level := bits } }, [])
  | .create =>
    if f.creating then (m, []) else ({ m with lockForm := { f with creating := true, error := none } }, [.createLock g f.level])
  | .find =>
    if f.finding then (m, []) else ({ m with lockForm := { f with finding := true, found := none, error := none } }, [.findLocks g])
  | .pay =>
    match m.currentLock?.bind m.lock? with
    | some l =>
      if l.phase != .fresh then (m, []) else
      let m := { m with send := { inputs := { network := m.settings.network, destination := l.address } } }.present .send
      (m, [.resolveRate g m.send.inputs m.status.feeFloorMilli])
    | none => (m, [])
  | .askTakeOver id => ({ m with confirm := some (.takeOverLock id) }, [])
  | .takeOver =>
    match m.confirm with
    | some (.takeOverLock id) => ({ m with confirm := none, lockForm := { f with error := none } }, [.takeOverLock g id])
    | _ => (m, [])
  | .setPriority i => ({ m with lockForm := { f with priority := i, move := none } }, [])
  | .setMoveRate s => ({ m with lockForm := { f with moveRateText := s, move := none, error := none } }, [])
  | .review =>
    match m.currentLock? with
    | some id =>
      if f.moveRateText.trimAscii.isEmpty then
        ({ m with lockForm := { f with reviewing := true, move := none, error := none } }, [.previewLockMove g id f.priority none])
      else match parseRateMilli f.moveRateText (trimNewlines := true) with
        | some milli =>
          ({ m with lockForm := { f with reviewing := true, move := none, error := none } }, [.previewLockMove g id f.priority (some milli)])
        | none =>
          ({ m with lockForm := { f with move := none, error := some "Enter a valid fee rate in sat/vB." } }, [])
    | none => (m, [])
  | .dropReview => ({ m with lockForm := { f with move := none } }, [])
  | .start =>
    match f.move with
    | some move =>
      if f.starting then (m, []) else ({ m with lockForm := { f with starting := true, error := none } }, [.startLockMove g move])
    | none => (m, [])
  | .cancel =>
    match m.currentLock? with
    | some id =>
      let (m', endCs) := ({ m with lockForm := { f with move := none, error := none } }).endContinuedLockSearch false .none
      (m', [.cancelLockMove g id] ++ endCs)
    | none => (m, [])
  | .announce =>
    match m.currentLock? with
    | some id => ({ m with lockForm := { f with error := none } }, [.announceLock g id])
    | none => (m, [])
  | .setBumpRate s =>
    ({ m with lockForm := { f with bumpRateText := s, bump := none, error := none } }, [])
  | .reviewBump =>
    match m.currentLock?, parseRateMilli f.bumpRateText (trimNewlines := true) with
    | some id, some milli =>
      ({ m with lockForm := { f with bumpReviewing := true, bump := none, error := none } },
       [.previewLockBump g id f.bumpRateText milli])
    | _, _ => (m, [])
  | .bump =>
    match f.bump with
    | some b =>
      if f.bumping then (m, [])
      else ({ m with lockForm := { f with bumping := true, error := none } }, [.bumpLockFee g b])
    | none => (m, [])

/-- The backend's answers about locks (`onHost` hands them here). -/
def Model.onLockHost (m : Model) (h : Host) : Model × List Cmd :=
  let f := m.lockForm
  match h with
  | .locks g o =>
    if !m.sameWallet g then (m, []) else
    let f' := match m.currentLock?.bind fun id => o.locks.find? (·.id == id) with
      | some l =>
        if l.phase == .signed && l.effectiveRateMilli > 0 && f.bumpRateText.isEmpty then
          { f with bumpRateText := suggestedBumpText (l.effectiveRateMilli.toFloat / 1000) }
        else f
      | none => f
    let m1 := { m with locks := o, lockForm := f' }
    m1.advanceContinuedLockSearch o
  | .lockCreated g id =>
    if !m.sameWallet g then (m, []) else
    -- the new lock's page, where the chain is seen being looked through for it; a pass begins that now
    ({ m with lockForm := { f with creating := false }, routes := m.routes ++ [.lock id] },
     [.locksOverview m.generation, .syncNow m.generation])
  | .locksFound g added =>
    if !m.sameWallet g then (m, []) else
    ({ m with lockForm := { f with finding := false, found := some added } }, [.locksOverview m.generation, .syncNow m.generation])
  | .lockMoveReviewed g move =>
    if !m.sameWallet g || m.currentLock? != some move.id then (m, []) else
    ({ m with lockForm := { f with reviewing := false, move := some move } }, [])
  | .lockChanged g _ =>
    if !m.sameWallet g then (m, []) else
    ({ m with lockForm := { f with starting := false, move := none } }, [.locksOverview m.generation])
  | .lockBumpReviewed g bump =>
    if !m.sameWallet g || m.currentLock? != some bump.id then (m, []) else
    ({ m with lockForm := { f with bumpReviewing := false, bump := some bump, error := none } }, [])
  | .lockBumped g id _ =>
    if !m.sameWallet g then (m, []) else
    let nextRate := match f.bump with
      | some b => if b.id == id && b.packageRateMilli > 0 then suggestedBumpText (b.packageRateMilli.toFloat / 1000) else ""
      | none => ""
    ({ m with lockForm := { f with bumping := false, bump := none, bumpRateText := nextRate, error := none } },
     [.locksOverview m.generation])
  | _ => (m, [])

/-! ## View -/

/-- About how long, in the unit that suits it: what a search takes on average. -/
def durationText (seconds : Nat) : String :=
  if seconds < 2 then "about a second"
  else if seconds < 90 then s!"about {seconds} seconds"
  else if seconds < 5400 then s!"about {(seconds + 30) / 60} minutes"
  else if seconds < 172800 then s!"about {(seconds + 1800) / 3600} hours"
  else s!"about {(seconds + 43200) / 86400} days"

def typicalText : Option Nat → String
  | some seconds => durationText seconds
  | none => "being measured"

/-- Where a lock is, in a few words. -/
def lockPhaseText (l : LockInfo) : String :=
  match l.phase with
  | .checking => "Looking for it on the chain"
  | .fresh => "Ready to be paid"
  | .funded =>
    if l.confirmations < l.neededConfirmations then s!"Paid · {l.confirmations} of {l.neededConfirmations} confirmations"
    else if l.interrupted then "Paid · search interrupted" else "Paid"
  | .inherited => "Paid by another device or wallet"
  | .searching => "Searching for its spend"
  | .signed => "Moving out"
  | .spent => "Moved out"
  | .spentElsewhere => "Spent by another device"

/-- Settings → Security's "Quantum-safe locks" row: how much the locks hold, or how many there are. -/
def locksSummary (o : LocksOverview) : String :=
  if o.locks.isEmpty then "" else if o.locked > 0 then satsText o.locked else s!"{o.locks.length}"

def lockRow (l : LockInfo) : H :=
  .col [ .identified (Ids.lockRow l.id)
           (navLink (s!"Level {l.level}" ++ (if l.amount > 0 then s!" · {satsText l.amount}" else "")) (some (.lock (.openLock l.id)))),
         caption (lockPhaseText l) ]

def locksIntroText : String :=
  "A quantum-safe lock holds coins at an address that a quantum computer cannot open by working a key out from the chain: it is opened by showing secrets that only hashes commit to, found by a search this device does. This feature is experimental and has not been reviewed outside this project; use only small amounts you can afford to lose."

def locksLevelText : String :=
  "A level is how many bits of work a forger is short of with what one spend shows. Each step up multiplies the search this device does to move the lock out by 256."

/-- Settings → Security → Quantum-safe locks. -/
def locksSections (m : Model) : List H :=
  let o := m.locks
  let f := m.lockForm
  if !o.available then
    [.section "" "" [.identified Ids.locksUnavailable (body "Quantum-safe locks are unavailable right now.")]]
  else
  let levels := o.levels
  let chosen := (levels.find? (·.bits == f.level)).orElse fun _ => levels.getLast?
  (match o.notice with
   | some n => [.section "" "" [.identified Ids.locksNotice (warningRow n)]]
   | none => []) ++
  [ .section "" "" [body locksIntroText]
  , .section "Locks" "A lock is paid once and moved out once, whole, to this wallet."
      (if o.locks.isEmpty then [.identified Ids.locksEmpty (caption "None yet.")] else o.locks.map lockRow)
  , .section "New lock" locksLevelText
      ([ .identified Ids.lockLevelPicker
           (.picker "Level" (levels.map fun l => toString l.bits) ((levels.findIdx? (·.bits == f.level)).getD (levels.length - 1))
             fun i => .lock (.setLevel ((levels[i]?.map (·.bits)).getD f.level)))
       , .identified Ids.lockLevelTime (.labeled "Its search, on this device" (typicalText (chosen.bind (·.typicalSeconds))))
       , .identified Ids.createLockButton
           (.button (if f.creating then "Making…" else "Make a lock") .primary (if f.creating || o.notice.isSome then none else some (.lock .create))) ] ++
       (if f.creating then [.progress ""] else []))
  , .section "" "If this wallet is also on another device, a lock made there is found by looking for it. One found paid is listed here; this device does not move it out until you say it is the only one that will."
      ([ .identified Ids.findLocksButton
           (.button (if f.finding then "Looking…" else "Look for locks made elsewhere") .plain (if f.finding || o.notice.isSome then none else some (.lock .find))) ] ++
       (match f.found with
        | some 0 => [.identified Ids.findLocksResult (caption "Every lock this wallet's key gives is already being watched.")]
        | some _ => [.identified Ids.findLocksResult (caption "Looking through the chain. A lock that was paid appears above when it is found.")]
        | none => [])) ] ++
  errorSection f.error

/-- One-line continued background lock search status for a searching lock. -/
def continuedLockSearchStatusText (m : Model) : String :=
  match m.continuedLockSearch with
  | some (.running ..) => "Active"
  | some (.requested ..) => "Starting…"
  | none =>
    match m.continuedLockSearchOutcome with
    | .none => "Idle"
    | .completed => "Last run finished"
    | .expired => "Paused or cancelled"
    | .refused "unavailable" _ => "Unavailable"
    | .refused err "" => s!"Refused ({err})"
    | .refused err detail => s!"Refused ({err}: {detail})"

/-- What a search shows while it runs. -/
def searchRows (m : Model) (l : LockInfo) : List H :=
  let level := m.locks.levels.find? (·.bits == l.level)
  [ .progress "Searching…"
  , .identified Ids.lockTried (.labeled "Transactions tried" (groupDigits l.tried))
  , .labeled "A search takes" (typicalText (level.bind (·.typicalSeconds))) ] ++
  (if m.continuedLockSearch.isSome || m.continuedLockSearchOutcome != .none then
    [.identified Ids.lockContinuedStatus (.labeled "Background search" (continuedLockSearchStatusText m))]
   else [])

def searchFooter : String :=
  "A search has no finish line: each try is as likely to be the last as any other, so it may end much sooner or take several times as long. On iOS 26 it continues in the background while allowed; if stopped or paused, the search is taken up where it was the next time you start it."

/-- The review of a move, and its start. -/
def moveRows (m : Model) (move : LockMove) : List H :=
  let f := m.lockForm
  [ .identified Ids.lockMoveAmount (.labeled "The lock holds" (satsText move.amount))
  , .identified Ids.lockMoveFee (.labeled "Network fee" (satsText move.fee))
  , .labeled "Fee rate" (feeRateText move.feeRateMilli)
  , .identified Ids.lockMoveReceives (.labeled "This wallet receives" (satsText move.receives))
  , .col [caption "To this wallet's address", literal move.destination]
  , .labeled "The search" (typicalText move.typicalSeconds)
  , warningRow (if move.resumes then "This goes on with the search that was interrupted, for the fee chosen then."
      else "The fee cannot be raised afterwards. If it is too low for the spend to confirm, the coins wait until fees fall: there is no second spend of a lock.")
  , .identified Ids.startLockMoveButton
      (.button (if f.starting then "Starting…" else if move.resumes then "Continue the search" else "Search and move out") .primary
        (if f.starting then none else some (.lock .start))) ]

/-- One lock. -/
def lockSections (m : Model) (id : String) : List H :=
  let f := m.lockForm
  match m.lock? id with
  | none => [.section "" "" [caption "This lock is not listed any more."]] ++ errorSection f.error
  | some l =>
    let head : H := .section "" ""
      ([ .labeled "Level" (toString l.level), .identified Ids.lockPhase (.labeled "State" (lockPhaseText l)) ] ++
       (if l.amount > 0 then [.identified Ids.lockAmount (.labeled "Holds" (satsText l.amount))] else []))
    let later : List H := if l.laterPayments == 0 then [] else
      [.section "" "" [warningRow s!"This lock was paid {l.laterPayments} more time{if l.laterPayments == 1 then "" else "s"} after the first. Winnow moves out the first payment only: a lock is paid once."]]
    let failure : List H := match l.failure with
      | some text => [.section "" "" [.identified Ids.lockFailure (warningRow text)]]
      | none => []
    let spendRows : List H :=
      if l.spendTxid.isEmpty then [] else
        [ .col [caption "Transaction", literalRow m s!"lock.txid.{l.id}" l.spendTxid Ids.lockSpendTxid]
        , .labeled "This wallet receives" (satsText l.receives) ]
    let state : List H := match l.phase with
      | .checking =>
        [.section "" "Winnow looks through the chain for this lock, in case the same lock was made and used on another device. Its address is shown when that is done."
           [.identified Ids.lockChecking (.progress (if l.checkNote.isEmpty then "Looking through the chain…" else l.checkNote))]]
      | .fresh =>
        [.section "Pay this lock" s!"Pay it once, at least {satsText l.minimumAmount}, from this wallet: Winnow then knows the payment as its own. Nothing else should ever pay this address."
           [ .qr l.address, literalRow m s!"lock.address.{l.id}" l.address Ids.lockAddress
           , .identified Ids.payLockButton (.button "Pay from this wallet" .primary (some (.lock .pay))) ]]
      | .inherited =>
        [.section "" "A lock's secrets are good for one spend. If two devices each move the same lock out, the second spend shows more of them, and coins could be lost."
           [ warningRow "This lock was paid by a payment this device did not make: by another device with this wallet, from a backup, or from another wallet."
           , .identified Ids.takeOverLockButton (.button "Move it out from this device" .plain (some (.lock (.askTakeOver l.id)))) ]]
      | .funded =>
        if l.confirmations < l.neededConfirmations then
          [.section "" s!"A lock is moved out once its payment has {l.neededConfirmations} confirmations: a spend signed for a payment that a reorganisation then takes away would show the lock's secrets for nothing."
             [.progress s!"{l.confirmations} of {l.neededConfirmations} confirmations"]]
        else
          [.section "Move out" "The whole lock moves to this wallet in one transaction."
             ((if l.interrupted then [caption s!"A search for this lock's spend was interrupted after {groupDigits l.tried} tries."]
               else [.identified Ids.lockPriorityPicker (.picker "Fee priority" feePriorityLabels f.priority (fun n => .lock (.setPriority n)))
                    , .identified Ids.lockMoveRateField (.input .decimal "" "Custom fee rate (sat/vB, optional)" f.moveRateText (fun s => .lock (.setMoveRate s)) none)]) ++
              [.identified Ids.reviewLockMoveButton
                 (.button (if f.reviewing then "Reviewing…" else if l.interrupted then "Review and continue" else "Review the move") .plain
                   (if f.reviewing then none else some (.lock .review)))] ++
              (if l.interrupted then
                 [.identified Ids.cancelLockMoveButton (.button "Forget the search and choose another fee" .destructive (some (.lock .cancel)))]
               else []))] ++
          (match f.move with
           | some move => if move.id == l.id then [.section "Review" "" (moveRows m move)] else []
           | none => [])
      | .searching =>
        [.section "" searchFooter
           (searchRows m l ++
            [.identified Ids.cancelLockMoveButton (.button "Stop the search" .destructive (some (.lock .cancel)))])]
      | .signed =>
        let childInfo : List H := match l.childTxid with
          | some cid =>
            [ .col [caption "Child transaction", literalRow m s!"lock.child.{l.id}" cid Ids.lockBumpChildTxid]
            , .labeled "After child fee" (satsText (l.childReceives.getD l.receives)) ]
          | none => []
        let bumpReview : List H := match f.bump with
          | some b =>
            if b.id == l.id then
              [.section "Child transaction review" ""
                 [ .identified Ids.lockBumpPackageRate (.labeled "Combined package rate" (feeRateText b.packageRateMilli))
                 , .identified Ids.lockBumpChildFee (.labeled "Child fee" (satsText b.childFee))
                 , .identified Ids.lockBumpReceives (.labeled "This wallet receives" (satsText b.receives))
                 , .col [caption "To this wallet's address", literal b.destination]
                 , caption "The signed lock spend is never changed or re-signed. This child transaction spends its output to pay a higher combined fee."
                 , .identified Ids.lockBumpSendButton
                     (.button (if f.bumping then "Signing & broadcasting…" else "Sign & broadcast child") .primary
                       (if f.bumping then none else some (.lock .bump))) ]]
            else []
          | none => []
        [.section "" "The spend is signed and has been announced. It is the only spend this lock will ever have: its fee cannot be changed. If it has not confirmed, it can be announced again as it is, or sped up with a child transaction."
           (spendRows ++ childInfo ++ [.identified Ids.announceLockButton (.button "Announce again" .plain (some (.lock .announce)))])
        , .section "Speed up with child transaction (CPFP)" "Spend the unconfirmed output back to this wallet at a higher fee rate so miners include both transactions together. The signed lock spend itself is never modified."
            [ .identified Ids.lockBumpCurrentRate
                (.labeled (if l.childTxid.isSome then "Current package rate" else "Current rate")
                  (if l.effectiveRateMilli > 0 then feeRateText l.effectiveRateMilli else "—"))
            , .identified Ids.lockBumpRateField
                (.input .decimal "" "Target package rate (sat/vB)" f.bumpRateText (fun s => .lock (.setBumpRate s)) none)
            , .identified Ids.lockBumpReviewButton
                (.button (if f.bumpReviewing then "Reviewing…" else "Review child transaction") .plain
                  (if !f.bumpReviewing && (parseRateMilli f.bumpRateText (trimNewlines := true)).isSome then some (.lock .reviewBump) else none)) ]] ++ bumpReview
      | .spent => [.section "" "The lock's coins are in this wallet. The lock is used up." spendRows]
      | .spentElsewhere =>
        [.section "" "" ([warningRow "The lock's coin was spent by a transaction this device did not sign: another device with this wallet moved it out."] ++ spendRows)]
    [head] ++ state ++ failure ++ later ++ errorSection f.error

end WinnowApp
