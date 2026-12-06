import WinnowApp.Home
import WinnowApp.Send
import WinnowApp.Receive
import WinnowApp.Settings
import WinnowApp.People

/-! `step msg m = (m', cmds)`; `update` and `cmds` of the app are its two halves (same pre-state).
User messages go to their area's `step`; host answers are checked here — a network answer only
for the current generation, a sensitive one only for the current epoch while active. The answer that ends
something the person started (a payment, a fee bump, a saved label or person, the wallet created or
restored) counts for the same wallet (`Model.sameWallet`): the phone may lock before it arrives, and the
payment went out anyway. -/

namespace WinnowApp

/-- Records changed. -/
def Model.onRecords (m : Model) (r : Records) : Model × List Cmd := ({ m with records := r }, [])

/-- Background: networking stops (unless an iOS 26 continued sync is keeping a manual sync alive), answers in
flight are dropped, sensitive presentations close and forget (the receive window closes; Receive itself stays). -/
def Model.background (m : Model) : Model × List Cmd :=
  let m0 := m.nextGeneration
  let m1 := { m0 with
    active := false
    onboarding := { m.onboarding with importText := "", busy := false, restoring := false }
    reveal := {}
    exportState := {}
    settingsDraft := { m.settingsDraft with peers := [], peerIssues := [] }
    -- the collection step's answers in flight no longer count
    collect := m.collect.cleared }
  let (m2, cs) := match m1.sheets.findIdx? Sheet.isSensitive with
    | some i => m1.closeFrom i
    | none => (m1, [])
  let stopNet : List Cmd := if m.continuedSync.isSome then [] else [.stopNetworking]
  -- if a lock search is running without an active/requested continued task, pause it cleanly now so its checkpoint is saved
  let pauseLock : List Cmd :=
    if m.continuedLockSearch.isSome then []
    else match m.locks.locks.find? (·.phase == .searching) with
      | some l => [.pauseLockMove m2.generation l.id]
      | none => []
  -- `BackgroundSyncScheduler.shared.schedule()` on every trip to the background
  (m2, stopNet ++ pauseLock ++ [.stopWatchingAddress, .scheduleBackgroundTasks, .cloudScene false] ++ m.discardExport ++ cs)

/-- An answer for the current generation of the wallet's tasks. -/
def Model.current (m : Model) (g : Nat) : Bool := g == m.generation

/-- A sensitive answer: the current generation and epoch, while the scene is active. -/
def Model.sensitive (m : Model) (g e : Nat) : Bool := g == m.generation && e == m.epoch && m.active

/-- The wallet opened, created, imported, restored or deleted, and the settings it opened with. -/
def Model.onWalletHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .launched forced => ({ m with forcedNetwork := forced }, [])
  | .versionRead text => ({ m with appVersion := some text }, [])
  | .zcashBenchLine line => ({ m with zcashBench := { m.zcashBench with lines := m.zcashBench.lines.push line } }, [])
  | .zcashBenchDone ok => ({ m with zcashBench := { m.zcashBench with running := false, finished := some ok } }, [])
  | .settingsLoaded s =>
    let m := { m with settings := s }.loadGatewayDraft
    (m, [.setAppearance s.appearance, .openWallet m.generation s.network true])
  | .booted g r =>
    -- the wallet opens whether or not the scene left the front meanwhile: its answer counts for this wallet
    -- (`sameWallet`), or the app would show "Opening wallet…" for good
    if !m.sameWallet g then (m, []) else
    let g := m.generation
    -- networking runs only while the scene is active (a cold background launch has no scene); a background
    -- task iOS launched during boot runs now
    let start : List Cmd := if m.active then [.startNetworking g m.settings] else []
    let pending : List Cmd := m.pendingBackgroundTasks.map fun (id, kind, tag) => .runBackgroundTask id kind tag m.settings
    let m := { m with pendingBackgroundTasks := [] }
    match r with
    | .opened id =>
      let (m, scan) := { m with stage := .ready, walletID := some id }.startLedgerScan
      -- switched to sign a payment: the payment's page, under its account's, where this wallet adds its signature
      let (m, account) := match m.pendingAccount with
        | some a => ({ m with pendingAccount := none, routes := [.multisigAccount a, .multisigPSBT a],
                              collect := { epoch := m.collect.epoch + 1, loadingDraft := true } }, [Cmd.multisigOverview g])
        | none => (m, [])
      (m, [.refresh g] ++ start ++ pending ++ scan ++ account)
    -- activation builds the stack whatever the stage, so a new wallet is dated at a synced tip; onboarding
    -- looks for this network's iCloud backups (`.task(id: model.network)`)
    | .missing => ({ m with stage := .onboarding, walletID := none }, start ++ [.discoverCloud] ++ pending)
    | .damaged msg => ({ m with stage := .storageDamaged msg }, pending)
  | .renamed g error =>
    if !m.sameWallet g then (m, []) else
    match error with
    | some e => ({ m with renameBusy := false, renameError := some e }, [])
    | none => ({ m with renameBusy := false, sheets := m.sheets.filter (· != .renameWallet) }, [])
  | .walletPlace g slot wallets =>
    if !m.sameWallet g then (m, []) else ({ m with slot, wallets }, [])
  | .created g id =>
    -- creation finishes onboarding by itself: no phrase checklist, and neither iCloud nor a manual backup
    -- decides whether the wallet can be used
    if !m.sameWallet g then (m, []) else
    let g := m.generation
    let (m, intro) := { m with stage := .ready, walletID := some id, sheets := [], onboarding := ({} : Onboarding) }.endOnboarding
    (m, [.refresh g] ++ (if m.active then [.startNetworking g m.settings] else []) ++ intro)
  | .imported g id report =>
    if !m.sameWallet g then (m, []) else
    ({ m with walletID := some id, onboarding := { m.onboarding with busy := false, importReport := some report, error := none } }, [])
  | .cloud st => ({ m with cloud := st }, [])
  | .cloudRestored g id verified context =>
    if !m.sameWallet g then (m, []) else
    let note := match verified with
      | some true => none
      | some false => some "Some payments changed since this backup. Winnow updated the wallet from the network; review the restored balances."
      | none => some "Restored. Network verification will resume when peers are reachable."
    let m := { m with walletID := some id,
                      onboarding := { m.onboarding with restoring := false, restored := true, restoreError := note } }
    match context with
    | some (name, _) =>
      -- `setOwnDisplayName`: the restored display name; the backup's Advanced switch names a mode this app no
      -- longer has, and changes nothing
      let s := { m.settings with ownDisplayName := name }
      ({ m with settings := s }, [.saveSettings s])
    | none => (m, [])
  | .deleted g =>
    -- the wallet is gone whether or not the scene left the front meanwhile
    if !m.sameWallet g then (m, []) else
    let (m, endCont) := m.endAllContinued
    let m' := m.nextWallet
    let m' := { m' with stage := Stage.loading, walletID := none, status := ({} : Status), records := ({} : Records),
                        multisig := ({} : MultisigOverview), collect := m'.collect.cleared }
    let m' := { m' with phase := SyncPhase.idle, confirm := none, sheets := [], routes := [], nearbyLedger := none, ledgerSetup := none }
    -- what is kept now is asked of the backend: another of this network's wallets opens, or with none left
    -- the empty place onboarding begins in
    (m', endCont ++ [.stopNetworking, .openWallet m'.generation m'.settings.network false])
  | _ => (m, [])

/-- What the sync and the records report: a snapshot, records, the receive window, a failure. -/
def Model.onSyncHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .snapshot g s p settled =>
    if !(m.current g || m.continuedSyncGen == some g) then (m, []) else
    let wasSyncing := m.status.syncing
    let s := { s with history := historyForDisplay s.history }
    -- in a wallet that has made someone a card, the sync names a payment to that card as the person's as it
    -- finds it: the people and labels are read again when a payment appears that was not here before, and
    -- when the pass that found it ends (the name is written just after the payment is, so the first read can
    -- come too early)
    let arrived := s.history.any fun e => e.net > 0 && !(m.status.history.any (·.txid == e.txid))
    let named : List Cmd :=
      if (arrived || (wasSyncing && !s.syncing)) && m.records.people.any (·.hasCard) then [.records g] else []
    let draft := if s.peerCount == 0 && !m.settingsDraft.peers.isEmpty
      then { m.settingsDraft with peers := [] } else m.settingsDraft
    let m := { m with status := s, phase := p, settingsDraft := draft }
    -- the mempool window owns only the temporary rows: a payment seen in a block drops its row
    let m := { m with receive := { m.receive with unconfirmed := m.receive.unconfirmed.filter fun (t, _) =>
                 !(s.history.any fun e => e.txid == t && e.height > 0) } }
    let m := match m.send.sentTxid with
      | some t => if m.send.confirmedHeight.isNone then
          -- an account's broadcast confirms in the merged list
          match m.historyItem? t with
          | some e => if e.height > 0 then { m with send := { m.send with confirmedHeight := some e.height } } else m
          | none => m
        else m
      | none => m
    let (m, cont) := m.advanceContinuedSync s p settled
    if !m.active then (m, cont) else
    let (m, cs) := if wasSyncing && !s.syncing then m.loadPayment else (m, [])
    (m, cs ++ named ++ cont)
  | .records g r => if m.current g then m.onRecords r else (m, [])
  | .updated g d r =>
    if !m.sameWallet g then (m, []) else
    let (m, cs) := m.onRecords r
    let (m, cs2) := match d with
      | .none => (m, [])
      | .personSaved | .senderLabeled => m.closeSheet .addPerson
      | .labelSaved => m.finishLabel
    (m, cs ++ cs2)
  | .receiveAddress g a =>
    if m.sameWallet g && m.hasSheet .receive then m.onReceiveAddress a else (m, [])
  | .unconfirmed g address txid amount =>
    if m.current g && m.receive.address == address && !(m.receive.unconfirmed.any (·.1 == txid)) then
      ({ m with receive := { m.receive with unconfirmed := m.receive.unconfirmed ++ [(txid, amount)] } }, [])
    else (m, [])
  | .failed g target cancelled msg =>
    if !m.sameWallet g then (m, []) else
    (m.fail target cancelled msg).onContinuedSyncFailure target
  | _ => (m, [])

/-- The Send sheet, its payment and a fee bump. -/
def Model.onSendHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .resolvedRate g forInputs milli =>
    let i := m.sendInputs
    if m.current g && forInputs.priority == i.priority && forInputs.override == i.override then
      ({ m with send := { m.send with resolvedRateMilli := some milli } }, [])
    else (m, [])
  | .previewed g forInputs p =>
    -- a preview counts only for the inputs it was made for (SendReviewInputs)
    if m.current g && forInputs == m.sendInputs then
      ({ m with send := { m.send with preview := some p, reviewing := false, error := none } }, [])
    else ({ m with send := { m.send with reviewing := false } }, [])
  | .sent g txid derived =>
    if !m.sameWallet g then (m, []) else
    let g := m.generation
    ({ m with send := { m.send with sending := false, sentTxid := some txid, derivedAddresses := derived },
              spendingInFlight := false },
     [.refresh g, .rawTransaction g txid, .watchRelay g txid])
  | .rawTransaction g txid hex =>
    if m.current g && m.send.sentTxid == some txid then ({ m with send := { m.send with rawTransaction := hex } }, []) else (m, [])
  | .relay g txid e => if m.current g then (m.onRelay txid e, []) else (m, [])
  | .paymentLoaded g _ =>
    if m.sameWallet g then ({ m with payment := { m.payment with loading := false } }, [.refresh m.generation]) else (m, [])
  | .pendingRate g txid milli text =>
    if !m.current g || m.feeBump.txid != txid then (m, []) else
    ({ m with feeBump := { m.feeBump with currentRateMilli := some milli, targetText := text } },
     match parseRateMilli text (trimNewlines := true) with | some r => [.previewFeeBump g txid text r] | none => [])
  | .bumpPreviewed g txid text p =>
    if m.current g && m.feeBump.txid == txid && m.feeBump.targetText == text then
      ({ m with feeBump := { m.feeBump with reviewed := some (text, p), error := none } }, [])
    else (m, [])
  | .bumped g txid r =>
    if !m.sameWallet g then ({ m with spendingInFlight := false }, []) else
    let g := m.generation
    if m.feeBump.txid != txid then ({ m with spendingInFlight := false }, [.refresh g]) else
    ({ m with feeBump := { m.feeBump with replacement := some r, bumping := false }, spendingInFlight := false }, [.refresh g])
  | _ => (m, [])

/-- Settings: the peer catalog, peers, the backup file, the recovery phrase, the person card. -/
def Model.onSettingsHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .catalogStored g stored =>
    if m.current g then ({ m with settingsDraft := { m.settingsDraft with catalog := some stored } }, []) else (m, [])
  | .peers g ps issues => if m.current g then ({ m with settingsDraft := { m.settingsDraft with peers := ps, peerIssues := issues } }, []) else (m, [])
  | .peersReset g =>
    if !m.sameWallet g then (m, []) else
    let g := m.generation
    ({ m with settingsDraft := { m.settingsDraft with resettingPeers := false } }, [.connectedPeers g, .refresh g])
  | .exported g e file =>
    if m.sensitive g e && m.hasSheet .exportBundle then
      ({ m with exportState := { m.exportState with file := some file, busy := false, error := none } }, [])
    else (m, [.removeExport file])
  | .revealed g e words =>
    if m.sensitive g e then ({ m with reveal := { words } }.present .revealPhrase, [])
    else (m, [])
  | .personCard g personName card address records =>
    if !m.current g then (m, []) else
    -- the person may be new, and now has a card: the records are current either way
    let m := { m with records }
    if m.shareCard.forName.trimAscii.copy == personName then
      let shown : ShareCard := { m.shareCard with personCard := some (personName, card), personAddress := address, making := false, error := none }
      ({ m with shareCard := shown }, [])
    else ({ m with shareCard := { m.shareCard with making := false } }, [])
  | _ => (m, [])

/-- Adding a person: the parsed paste and the sender lookup. -/
def Model.onPeopleHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .pasteParsed g text r =>
    if !m.current g || m.person.pasted != text then (m, []) else
    match r with
    | .ok p => ({ m with person := { m.person with parsed := some p, error := none } }, [])
    | .error e => ({ m with person := { m.person with parsed := none, error := some e } }, [])
  | .senderLookup g txid source addresses =>
    if m.current g && m.person.mode.txid == some txid then
      ({ m with person := { m.person with inferring := false, inferredAddresses := addresses, inferredSource := some source } }, [])
    else (m, [])
  | _ => (m, [])

/-- The shell: the copied badge, screen capture, background tasks and the scene phase. -/
def Model.onSystemHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .copiedExpired key => if m.copied == some key then ({ m with copied := none }, []) else (m, [])
  | .captured on => ({ m with captured := on }, [])
  | .backgroundRefresh available => ({ m with backgroundRefreshAvailable := available }, [])
  | .bgtask id kind tag =>
    if kind == "continued" then
      if id.startsWith lockSearchPrefix then m.onContinuedLockTaskLaunched id tag
      else m.onContinuedTaskLaunched id tag
    else
    -- `handle(_:)`: ask for the next checks first; a task launched before the wallet opened waits for boot
    -- each identifier waits, and a second launch of one replaces it: the shell has ended the first
    if m.stage == .loading then
      ({ m with pendingBackgroundTasks := m.pendingBackgroundTasks.filter (·.1 != id) ++ [(id, kind, tag)] },
        [.scheduleBackgroundTasks])
    else (m, [.scheduleBackgroundTasks, .runBackgroundTask id kind tag m.settings])
  | .bgtaskExpired id kind tag =>
    if kind == "continued" || m.continuedSync.any (·.id == id) || m.continuedLockSearch.any (·.id == id) then
      if id.startsWith lockSearchPrefix || m.continuedLockSearch.any (·.id == id) then m.onContinuedLockTaskExpired id tag
      else m.onContinuedTaskExpired id tag
    else
    -- expired before boot ran it: no run exists, so the task is answered here, once, unsuccessfully, with
    -- its launch's tag; otherwise its run is expired, and an expiry after the run completed, or one naming an
    -- older launch than the one waiting or running, changes nothing (records-test's `backgroundTaskCommands`)
    if let some (_, _, t) := m.pendingBackgroundTasks.find? (fun (i, _, t) => i == id && sameLaunch tag t) then
      ({ m with pendingBackgroundTasks := m.pendingBackgroundTasks.filter (·.1 != id) },
        [.completeBackgroundTask id false t])
    else (m, [.expireBackgroundTask id tag])
  | .continuedSyncRefused id err detail =>
    match m.continuedSync with
    | some (.requested id' _ _ _) =>
      if id' == id then
        let m' := { m with continuedSync := none, continuedSyncOutcome := .refused err detail }
        (m', if m'.active then [] else [.stopNetworking])
      else (m, [])
    | none =>
      if err == "unavailable" then
        ({ m with continuedSyncOutcome := .refused err detail }, [])
      else (m, [])
    | _ => (m, [])
  | .continuedLockSearchRefused id err detail =>
    match m.continuedLockSearch with
    | some (.requested id' lockId _ _ _) =>
      if id' == id then
        let m' := { m with continuedLockSearch := none,
                             continuedLockSearchOutcome := .refused err detail,
                             continuedLockSearchRefusedFor := some lockId }
        (m', if m'.active then [] else [.pauseLockMove m'.generation lockId])
      else (m, [])
    | none =>
      if err == "unavailable" then
        ({ m with continuedLockSearchOutcome := .refused err detail }, [])
      else (m, [])
    | _ => (m, [])
  | .scene active =>
    -- `scenePhaseChanged` journals the phase before acting on it
    let phase : Cmd := .journal "app.scenePhase" [("phase", if active then "active" else "background")]
    if active then
      let m := { m with active := true, continuedSync := m.continuedSync.map (·.withSyncGen m.generation) }
      -- the Send sheet's rate in flight was dropped with the old generation
      let rate := if m.hasSheet .send then [.resolveRate m.generation m.sendInputs m.status.feeFloorMilli] else []
      let (m, scan) := if m.stage == .ready then m.startLedgerScan else (m, [])
      let peers := if m.routes.any fun r => r == .network .sync || r == .network .peers
        then [.connectedPeers m.generation] else []
      let resume := if m.stage == .ready then [.startNetworking m.generation m.settings, .refresh m.generation] ++ peers ++ rate ++ scan ++
          m.resumeLedgerSetup
        else if m.stage == .onboarding && m.walletID.isNone then [.startNetworking m.generation m.settings, .discoverCloud]
        else if m.stage == .onboarding then [.startNetworking m.generation m.settings] else []
      let window := if m.hasSheet .receive && !m.receive.address.isEmpty then [.watchAddress m.generation m.receive.address] else []
      (m, [phase, .cloudScene true] ++ resume ++ window ++ [.backgroundRefreshStatus])
    else
      let (m, cs) := m.background
      (m, phase :: cs)
  | .sceneInactive => (m, [.journal "app.scenePhase" [("phase", "inactive")]])
  | .ledgerScanDue g again => m.onLedgerScanDue g again
  | .ledgersNearby g seen => m.onLedgersNearby g seen
  | _ => (m, [])

/-- The clipboard's text, read for `target`. -/
def Model.onPasted (m : Model) (target : PasteTarget) (text : String) : Model × List Cmd :=
  match target with
  | .destination =>
    m.editSend fun i => { i with destination := text.trimAscii.copy }
  | .person => m.setPersonPasted text
  | .importBundle => ({ m with onboarding := { m.onboarding with importText := text } }, [])
  | .multisigDescriptor => stepMultisig (.setDescriptor text) m
  | .memberKeys =>
    -- SignerPickerSheet's `paste()`: one key, or several that always sign together
    let b := m.multisigBuild
    let keys := signerKeysOf text
    if keys.isEmpty then ({ m with multisigBuild := { b with pasteError := some "The clipboard holds no key." } }, []) else
    match signerKeysError text m.settings.network with
    | some e => ({ m with multisigBuild := { b with pasteError := some e } }, [])
    | none =>
      let labelled := keys.map fun k => ({ key := k, label := "Pasted " ++ keyFingerprint k m.settings.network } : BuildKey)
      let f := b.addPick labelled none none b.pickInto
      { m with multisigBuild := { f with pasteError := none }.clamp m.settings.network }.closeSheet .signerPicker
  | .multisigRecoveryKey =>
    ({ m with multisigBuild := { m.multisigBuild with recoveryKey := Winnow.Keys.Unicode.trimWhitespace text }.clamp m.settings.network }, [])
  | .multisigPSBT => ({ m with collect := { m.collect with pasted := text } }, [])
  | .accountPSBT id =>
    -- the account page's paste: filed as the draft at once, then the collection step opens
    if m.collect.busy then (m, []) else
    if text.trimAscii.isEmpty then ({ m with collect := { m.collect with error := some "The clipboard holds no PSBT." } }, []) else
    let (m', e) := m.runCollect
    (m', [.adoptDraft m.generation e id text])
  | .signerKeys => ({ m with signerKeys := { m.signerKeys with text := text, error := none } }, [])
  | .setupRecoveryKey =>
    match m.ledgerSetup with
    | some s => ({ m with ledgerSetup := some { s with recoveryKey := Winnow.Keys.Unicode.trimWhitespace text, error := none } }, [])
    | none => (m, [])

/-- A host answer goes to its area's handler; the nearby card's Set up then moves on from what it said. -/
def onHost (h : Host) (m : Model) : Model × List Cmd :=
  let (m, cs) := onArea h m
  let (m, cs2) := m.advanceSetup h
  (m, cs ++ cs2)
where onArea (h : Host) (m : Model) : Model × List Cmd :=
  match h with
  | .launched .. | .versionRead .. | .zcashBenchLine .. | .zcashBenchDone .. | .settingsLoaded .. | .booted .. | .renamed .. | .walletPlace .. | .created .. | .imported .. | .cloud ..
  | .cloudRestored ..
  | .deleted .. =>
    m.onWalletHost h
  | .snapshot .. | .records .. | .updated .. | .receiveAddress .. | .unconfirmed .. | .failed .. =>
    m.onSyncHost h
  | .resolvedRate .. | .previewed .. | .sent .. | .rawTransaction .. | .relay .. | .paymentLoaded .. | .pendingRate ..
  | .bumpPreviewed .. | .bumped .. =>
    m.onSendHost h
  | .catalogStored .. | .peers .. | .peersReset .. | .exported .. | .revealed .. | .personCard .. =>
    m.onSettingsHost h
  | .pasteParsed .. | .senderLookup .. =>
    m.onPeopleHost h
  | .copiedExpired .. | .captured .. | .backgroundRefresh .. | .bgtask .. | .bgtaskExpired ..
  | .continuedSyncRefused .. | .continuedLockSearchRefused .. | .scene .. | .sceneInactive | .ledgerScanDue .. | .ledgersNearby .. =>
    m.onSystemHost h
  | .pasted target text => m.onPasted target text
  | .multisig .. | .multisigChecked .. | .multisigAdded .. | .multisigCreated .. | .multisigRemoved ..
  | .drafted .. | .collected .. | .handedOver .. | .draftBroadcast .. | .spendHandled .. | .ledgerPaired ..
  | .ledgerAddressShown .. | .ledgerRegistered .. =>
    m.onMultisigHost h
  | .signerSaved .. | .signerRenamed .. | .signerRemoved .. => m.onSignerHost h
  | .locks .. | .lockCreated .. | .locksFound .. | .lockMoveReviewed .. | .lockChanged ..
  | .lockBumpReviewed .. | .lockBumped .. => m.onLockHost h

/-- Switch to the other network's wallet (`switchNetwork`): a new generation, nothing carried over. -/
def Model.switchNetwork (m : Model) (net : Network) : Model × List Cmd :=
  if net == m.settings.network then (m, []) else
  -- a test session locked to one network stays there
  if m.forcedNetwork.any (· != net) then (m, []) else
  let (m, endCont) := m.endAllContinued
  let s := { m.settings with network := net }
  let m0 := m.nextWallet
  let m' := { m0 with settings := s, stage := Stage.loading, status := ({} : Status), records := ({} : Records),
                      multisig := ({} : MultisigOverview), locks := ({} : LocksOverview), lockForm := ({} : LockForm),
                      settingsDraft := { m0.settingsDraft with peers := [], peerIssues := [], resettingPeers := false },
                      collect := m0.collect.cleared,
                      phase := SyncPhase.idle, walletID := none, routes := [], sheets := [], confirm := none,
                      send := ({} : SendState), nearbyLedger := none, ledgerSetup := none }
  (m', endCont ++ [.stopNetworking, .stopWatchingAddress, .saveSettings s, .openWallet m'.generation net false])

def step (msg : Msg) (m : Model) : Model × List Cmd :=
  let g := m.generation
  match msg with
  | .createWallet =>
    ({ m with onboarding := { m.onboarding with busy := true, error := none } }, [.createWallet g m.settings.network])
  | .openImport => ({ m with onboarding := { m.onboarding with importReport := none, error := none } }.present .importWallet, [])
  | .unlockRecords => if m.status.recordsLocked then (m, [.unlockRecords g]) else (m, [])
  | .setImportText s => ({ m with onboarding := { m.onboarding with importText := s } }, [])
  | .pasteImport => (m, [.paste .importBundle])
  | .importWallet =>
    let (m', cont) := ({ m with onboarding := { m.onboarding with busy := true, error := none } }).requestContinuedSync
    (m', [.importWallet g m.settings.network m.onboarding.importText] ++ cont)
  | .finishOnboarding =>
    if m.walletID.isNone then (m, []) else
    let (m, intro) := { m with stage := .ready, sheets := [], onboarding := ({} : Onboarding) }.endOnboarding
    -- what an import or a restore asked for has done its scan by now, and one asked for here is asked because the
    -- sync is seen at work (or failing): either way the next snapshot that shows nothing running is its end
    let (m, cont) := match m.continuedSync with
      | some cs => ({ m with continuedSync := some ((cs.withSyncGen g).withSeen true) }, [])
      | none =>
        if m.phase != SyncPhase.synced || m.status.syncing then m.requestContinuedSync (seenSyncing := true) else (m, [])
    (m, [Cmd.finishOnboarding g, Cmd.refresh g, Cmd.startNetworking g m.settings] ++ intro ++ cont)
  | .closeSheet => m.closeTop
  | .setNetwork i =>
    match networks[i]? with
    | some net => m.switchNetwork net
    | none => (m, [])
  | .switchNetwork net => m.switchNetwork net
  | .dismissConfirm => ({ m with confirm := none }, [])
  | .openReceive => ({ m with receive := ({} : Receive), shareCard := {} }.present .receive, [.receiveAddress g false])
  | .openSend =>
    let m := { m with send := { inputs := { network := m.settings.network } } }.present .send
    (m, [.resolveRate g m.sendInputs m.status.feeFloorMilli])
  | .copy key t => ({ m with copied := some key }, [.copy t .interchange, .timer 2000 (.copiedExpired key)])
  | .openExplorer url exposed => ({ m with confirm := some (.openExternal url exposed) }, [])
  | .openURL url => ({ m with confirm := none }, [.openURL url])
  | .setExpanded key b =>
    ({ m with expanded := if b then (if m.expanded.contains key then m.expanded else m.expanded ++ [key]) else m.expanded.erase key }, [])
  | .syncNow =>
    let (m', cont) := m.requestContinuedSync
    (m', [.syncNow g] ++ cont)
  | .retryPeers =>
    let (m', cont) := m.requestContinuedSync
    (m', [.retryPeers g] ++ cont)
  | .retryOpen => ({ m with stage := .loading }, [.openWallet g m.settings.network true])
  | .send s => stepSend s m
  | .receive r => stepReceive r m
  | .home h => stepHome h m
  | .settings s => stepSettings s m
  | .backup b => stepBackup b m
  | .people p => stepPeople p m
  | .multisig mm => stepMultisig mm m
  | .signer sm => stepSigner sm m
  | .lock lm => stepLock lm m
  | .cloud cm => stepCloud cm m
  | .ledgerCard lm => stepLedgerCard lm m
  | .host h => onHost h m

/-- The shell's system events: background tasks launched and expired, scene phase as `scenePhaseChanged` reads it (`active` activates,
`background` suspends; `inactive` is still foreground: a system prompt such as Face ID or paste must
neither stop syncing nor discard the result it is waiting for) and screen capture. The privacy cover
over an inactive scene is the shell's. -/
def system (j : Lean.Json) : Option Host :=
  let task (key : String) : Option (String × String × Option Nat) := do
    let t ← (j.getObjVal? key).toOption
    let id ← (t.getObjValAs? String "id").toOption
    return (id, (t.getObjValAs? String "kind").toOption.getD "refresh", (t.getObjValAs? Nat "tag").toOption)
  match j.getObjValAs? String "scene", j.getObjValAs? Bool "captured", task "bgtask", task "bgtaskExpired" with
  | .ok "active", _, _, _ => some (.scene true)
  | .ok "background", _, _, _ => some (.scene false)
  | .ok "inactive", _, _, _ => some .sceneInactive
  | .ok _, _, _, _ => none
  | _, .ok on, _, _ => some (.captured on)
  -- background tasks: launched (`{"bgtask":{"id","kind","tag"}}`) and expired (`{"bgtaskExpired":…}`); the
  -- launch's `tag` is missing from a shell that sends none (records-test's `backgroundRuns`)
  | _, _, some (id, kind, tag), _ => some (.bgtask id kind tag)
  | _, _, _, some (id, kind, tag) => some (.bgtaskExpired id kind tag)
  | _, _, _, _ => none

def update (msg : Msg) (m : Model) : Model := (step msg m).1
def cmds (msg : Msg) (m : Model) : List Cmd := (step msg m).2

end WinnowApp
