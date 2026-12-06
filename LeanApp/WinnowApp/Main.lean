import LeanNative.Native
import WinnowApp.View
import WinnowApp.Update
import WinnowApp.Backend
import WinnowApp.Sample
import WinnowApp.Real
import WinnowApp.E2E
import Winnow.Pqsb.Search
import PastaBench.Run

/-! The Winnow app in LeanNative native mode: the model and screens (Update, View and the area modules),
the commands run by `perform` against the `Backend` (the Lean wallet and network) and the shell's
capabilities (auth, clipboard, open). -/

namespace WinnowApp
open LeanNative LeanNative.Native Lean

/-- Where the app keeps its files: `<Application Support>/BTCSwift`, as the Swift app did. -/
initialize rootDir : IO.Ref String ← IO.mkRef ""
/-- The temporary directory (`paths.tmp`): backup files are staged there for the share sheet. -/
initialize tmpDir : IO.Ref String ← IO.mkRef ""
initialize backendRef : IO.Ref Backend ← IO.mkRef Backend.pending
/-- The running status watcher's token: starting or stopping networking bumps it, ending the old one. -/
initialize watcherToken : IO.Ref Nat ← IO.mkRef 0
/-- The last `(Status, SyncPhase)` snapshot posted to the model, shared between direct sync commands and the 1 s
status watcher so a transient `syncing = true` posted by `reconnect`/`refresh` is always cleared on the next tick. -/
initialize lastPostedSnapshot : IO.Ref String ← IO.mkRef ""
/-- Whether an iOS 26 continued background sync is live: the status watcher sends periodic progress heartbeats
while waiting on slow peers so iOS does not expire the task for silence. -/
initialize continuedSyncActive : IO.Ref Bool ← IO.mkRef false
/-- Whether an iOS 26 continued background lock search is live, its watcher token, and the wallet generation
for `.locks` posts so progress continues even after foreground networking stops. -/
initialize continuedLockSearchActive : IO.Ref Bool ← IO.mkRef false
initialize lockWatcherToken : IO.Ref Nat ← IO.mkRef 0
initialize lockSearchGen : IO.Ref Nat ← IO.mkRef 0
/-- The background checks running, by task identifier, each with the serial of its launch here and the
shell's tag for it (`BackgroundSyncRun`): at most one per identifier, since a later launch supersedes the
run before it. -/
initialize backgroundRuns : IO.Ref (List (String × Nat × Option Nat × Real.BackgroundSyncRun)) ← IO.mkRef []
/-- The next launch's serial: a run's completion removes its own entry and no other. -/
initialize backgroundSerial : IO.Ref Nat ← IO.mkRef 0
instance : Nonempty LeanNative.Native.BackgroundRun.Deadline := ⟨.never⟩
/-- How a launched task's budget (`backgroundBudgetMs`) becomes the deadline that expires its run:
`Deadline.after`. Only records-test's `backgroundTaskCommands` replaces it, with a manual deadline that
records the budget it was given and that the test fires. -/
initialize backgroundDeadline : IO.Ref (Nat → BaseIO LeanNative.Native.BackgroundRun.Deadline) ←
  IO.mkRef fun ms => pure (.after ms)
/-- Test mode (`E2E.lean`), resolved at boot in a Debug build only. -/
initialize e2eRef : IO.Ref (Option E2E.Mode) ← IO.mkRef none
/-- `<Application Support>` itself: test mode's journal lives in its run directory there. -/
initialize supportDir : IO.Ref String ← IO.mkRef ""
/-- The settings saves asked for so far, and the lock their writes take: each save writes only while it is
still the last one asked for (`performWallet`'s `saveSettings`). -/
initialize settingsAsked : IO.Ref Nat ← IO.mkRef 0
initialize settingsWrite : Std.Mutex Unit ← Std.Mutex.new ()
/-- Networking start/stop requests asked for so far, and the lock serializing start, stop, reconnect,
retryPeers, and resetPeers so an older `stopNetworking` can never tear down a newer `startNetworking`. -/
initialize networkAsked : IO.Ref Nat ← IO.mkRef 0
initialize networkLock : Std.Mutex Unit ← Std.Mutex.new ()
/-- A Debug build, as the shell's `build` capability answers at boot. Test mode, sample data and tracing
are Debug-only: a Release build ignores their environment variables. -/
initialize debugBuild : IO.Ref Bool ← IO.mkRef false

/-- `e2e?.journal(_:fields:)`: nothing outside test mode. -/
def journal (name : String) (fields : List (String × String) := []) : IO Unit := do
  if let some m ← e2eRef.get then m.journal (← supportDir.get) name fields

/-- The launch-environment names test mode reads. -/
def e2eVariables : List String :=
  ["WINNOW_E2E", "WINNOW_E2E_ENTROPY", "WINNOW_E2E_RUN", "WINNOW_E2E_PEER",
   "WINNOW_E2E_CHALLENGE", "WINNOW_E2E_RESET", "WINNOW_E2E_CLIPBOARD", "WINNOW_E2E_NETWORK",
   "WINNOW_E2E_DEVICE_AUTH", "WINNOW_E2E_KEYCHAIN_PROTECTION", "WINNOW_E2E_CONTROL_FILE", "WINNOW_E2E_PEER_COUNT",
   "WINNOW_E2E_SYNC_INTERVAL", "WINNOW_E2E_LEDGER", "WINNOW_E2E_LIVE_GATEWAYS", "WINNOW_E2E_CLOUD"]

/-- `E2EMode.current` in a Debug build: inactive, active, or — without pinned entropy — a stop, because a
capture run that generated a real seed would publish it. -/
def resolveE2E : IO (Option E2E.Mode) := do
  let mut env : List (String × String) := []
  for k in e2eVariables do
    if let some v ← IO.getEnv k then env := (k, v) :: env
  match E2E.resolve (fun k => env.lookup k) with
  | .inactive => return none
  | .active m =>
    if m.ledgerEntropy == some none then
      IO.eprintln "WINNOW_E2E_LEDGER is not 16 to 32 bytes of hex entropy. A run asked for the simulated Ledger must not reach for a real one."
      IO.Process.exit 1
    return some m
  | .missingPinnedEntropy =>
    IO.eprintln "WINNOW_E2E=1 without a readable WINNOW_E2E_ENTROPY. A capture run must never generate a real seed: its screenshots are published."
    IO.Process.exit 1

def settingsPath : IO System.FilePath := return System.FilePath.mk (← rootDir.get) / "settings.json"
/-- The network's directory: its first wallet's own, and the one the wallets added beside it are kept under. -/
def networkDir (n : Network) : IO String := return ((System.FilePath.mk (← rootDir.get)) / n.name).toString

/-- The place the last `openWallet` or `openSlot` opened: the generation it was asked in, the network, the
slot. What makes, imports, restores or deletes a wallet acts there and nowhere else. -/
initialize openPlace : IO.Ref (Option (Nat × Network × String)) ← IO.mkRef none

/-- The directory a command of generation `gen` for `n` acts in: the place open, when it was opened no later
than the command was given. A command given before another place was opened is of the wallet that was open
then, and is refused rather than run where it was not meant. -/
def placeDir (gen : Nat) (n : Network) : IO String := do
  match ← openPlace.get with
  | some (opened, network, slot) =>
    unless network == n && opened ≤ gen do Real.failWith .walletReplaced
    return Real.slotDir (← networkDir n) slot
  -- nothing was opened by a command yet (the app always opens first; a test may not): the network's own place
  | none => networkDir n

/-- Opens `slot` of `n` for generation `gen` and says which place it is and what is kept (`walletPlace`) before
the answer. An added place left empty (an addition given up) is taken away once another is open. -/
def openPlaceAt (b : Backend) (fx : Effects Host) (gen : Nat) (n : Network) (slot : String) : IO BootResult := do
  let network ← networkDir n
  let dir := Real.slotDir network slot
  IO.FS.createDirAll dir
  let before ← openPlace.get
  let r ← b.openWallet n dir
  openPlace.set (some (gen, n, slot))
  if let some (_, was, old) := before then
    if was != n || old != slot then Real.discardEmptySlot (Real.slotDir (← networkDir was) old)
  fx.post (.walletPlace gen slot (← b.wallets network))
  return r

/-- The wallets kept for the place open, told again (one was made, imported or restored there). -/
def tellWallets (b : Backend) (fx : Effects Host) (gen : Nat) (n : Network) : IO Unit := do
  if let some (_, network, slot) ← openPlace.get then
    if network == n then fx.post (.walletPlace gen slot (← b.wallets (← networkDir n)))

def loadSettings : IO Settings := do
  let p ← settingsPath
  if !(← p.pathExists) then return {}
  match Winnow.Text.parseJson (← IO.FS.readFile p) >>= fromJson? with
  | .ok s => pure s
  | .error _ => pure {}

/-- The settings and whether they name a network (test mode starts on signet when they do not). -/
def loadSettingsNoting : IO (Settings × Bool) := do
  let p ← settingsPath
  if !(← p.pathExists) then return ({}, false)
  match Winnow.Text.parseJson (← IO.FS.readFile p) with
  | .ok j => return ((fromJson? j).toOption.getD {}, (j.getObjVal? "network").isOk)
  | .error _ => return ({}, false)

def trace (msg : String) : IO Unit := do
  if (← debugBuild.get) && (← IO.getEnv "WINNOW_LEAN_TRACE") == some "1" then IO.eprintln s!"[trace] {msg}"

/-- `WINNOW_PQSB_BENCH=1` (Debug builds only; passed with `SIMCTL_CHILD_` by `simctl launch`): measures the
PQSB signer's search (`Winnow/Pqsb/Search.lean`) in the app as it is built, on one thread and then on one for
every core, three seconds each, and writes the tries a second to standard error. It is `pqsb-bench` for the
device at hand: what a phone prints here says which levels of a lock it can spend in a reasonable time. -/
def pqsbBench : IO Unit := do
  unless (← debugBuild.get) && (← IO.getEnv "WINNOW_PQSB_BENCH") == some "1" do return
  discard <| IO.asTask (prio := .dedicated) do
    let cores := max 1 (System.Platform.Internal.getHardwareConcurrency ()).toNat
    for threads in (if cores > 1 then [1, cores] else [1]) do
      let rate ← Winnow.Pqsb.Search.calibrate threads 3000
      IO.eprintln s!"[pqsb-bench] {threads} of {cores} threads: {rate.toUInt64} tries a second"

/-- `WINNOW_ZCASH_BENCH=1` (Debug builds only; passed with `SIMCTL_CHILD_` by `simctl launch`, or in the
environment `devicectl` launches a phone's app with): runs `zcash-bench` in the app as it is built, on a thread
of its own, and writes its lines to standard error. It is the same checks and timings the Mac prints
(`PastaBench.run`), so what a phone prints here says whether proving and scanning in Lean are fast enough on
it. `WINNOW_ZCASH_BENCH=quick` shortens the timings. -/
def zcashBench : IO Unit := do
  unless (← debugBuild.get) do return
  let quick ← match (← IO.getEnv "WINNOW_ZCASH_BENCH") with
    | some "1" => pure false
    | some "quick" => pure true
    | _ => return
  discard <| IO.asTask (prio := .dedicated) do
    let ok ← PastaBench.run quick fun line => IO.eprintln s!"[zcash-bench] {line}"
    IO.eprintln s!"[zcash-bench] {if ok then "done" else "a check failed"}"

/-- Run `act` in a task and post its answer, or `failed gen target false message`. -/
def background (fx : Effects Host) (gen : Nat) (target : FailTarget) (act : IO Host) : IO Unit :=
  discard <| IO.asTask do
    try fx.post (← act) catch e => do trace s!"failed {gen} {reprStr target}: {e}"; fx.post (.failed gen target false (toString e))

/-- How long the shell keeps an authentication for the Keychain reads of the action it was asked for, at
most (seconds; the shell's own ceiling). The action ends it sooner (`Real.withKeychainContext`). -/
def authenticationKeptFor : Nat := 60

/-- The `auth` request: the reason, and that a yes be kept for the reads that follow, so the Keychain, which
holds the wallet's secret behind the person's presence, is satisfied by this one prompt. -/
def authRequest (reason : String) : Json :=
  Json.mkObj [("reason", Json.str reason), ("keep", toJson authenticationKeptFor)]

/-- `authenticateSensitiveAction`: device-owner authentication before `act` (inside a task). A
cancelled prompt is a decision, not a failure: `cancelled := true` clears the busy state quietly for targets
that treat cancellation as a dismissal. `act` runs under the authentication the shell kept, which ends with it;
a search for cards that waits for the wallet's secret gets what it needs of it first (`Backend.personPresent`). -/
def authenticated (fx : Effects Host) (gen : Nat) (target : FailTarget) (reason : String) (act : IO Host) : IO Unit :=
  discard <| IO.asTask do
    -- automated Debug runs skip it unless they ask for it (`WINNOW_E2E_DEVICE_AUTH=1`)
    if let some m ← e2eRef.get then
      if !m.requireDeviceAuthentication then
        try fx.post (← act) catch e => fx.post (.failed gen target false (toString e))
        return
    let auth ← IO.wait (← fx.ask "auth" (authRequest reason))
    if (auth.getObjValAs? Bool "ok").toOption.getD false then
      Real.withKeychainContext fx.ask (auth.getObjValAs? String "context").toOption do
        try (← backendRef.get).personPresent catch _ => pure ()
        try fx.post (← act) catch e => fx.post (.failed gen target false (toString e))
    else
      let err := (auth.getObjValAs? String "error").toOption.getD "Device authentication failed."
      let name := (auth.getObjValAs? String "name").toOption.getD ""
      let cancelled := name == "userCancel" || name == "appCancel" || name == "systemCancel" ||
        (err.toLower.splitOn "cancel").length > 1
      fx.post (.failed gen target cancelled err)

/-- `authenticateSensitiveAction(reason:)` for the backend's own flows (the iCloud backup's preparation
and restore): throws when the owner declines or cancels. Skipped in automated Debug runs, as `authenticated`.
cloud-backup-test's `declinedDeviceCheck` runs it against a shell that declines, then approves, and in
test mode with and without `WINNOW_E2E_DEVICE_AUTH=1`. -/
def authenticateNow (fx : Effects Host) (reason : String) : IO Unit := do
  if let some m ← e2eRef.get then
    if !m.requireDeviceAuthentication then return
  let auth ← IO.wait (← fx.ask "auth" (authRequest reason))
  unless (auth.getObjValAs? Bool "ok").toOption.getD false do
    throw (IO.userError ((auth.getObjValAs? String "error").toOption.getD "Device authentication failed."))
  -- what follows (the words for a first iCloud copy; a restore) reads under this authentication. Nothing
  -- brackets it here, so it ends at its time, when the app leaves the front, or when the next one is asked for
  Real.keychainContext.set (auth.getObjValAs? String "context").toOption

/-- What the shell's `clipboard.set` is asked for: the recovery phrase stays on this device and expires after
two minutes, anything else may sync and lasts five (records-test's `backupScreens`). -/
def clipPolicyArgs (text : String) : ClipPolicy → Json
  -- the shell's `clipboard.set` takes `text`; the policy rides along for a shell that honours it
  | .recoveryPhrase => Json.mkObj [("text", Json.str text), ("localOnly", Json.bool true), ("expiresIn", toJson (120 : Nat))]
  | .interchange => Json.mkObj [("text", Json.str text), ("localOnly", Json.bool false), ("expiresIn", toJson (300 : Nat))]

/-- The backend, chosen once at boot: `Backend.realWithCloud` over the shell's Keychain and `http.get`
capabilities. `WINNOW_LEAN_SAMPLE=1` (passed with `SIMCTL_CHILD_` by `simctl launch`) runs the screens
on sample data instead — a UI harness like Winnow's E2EMode (Debug builds only). -/
def chooseBackend (fx : Effects Host) (mode : Option E2E.Mode := none) : IO Unit := do
  if (← debugBuild.get) && (← IO.getEnv "WINNOW_LEAN_SAMPLE") == some "1" then
    -- `WINNOW_LEAN_SAMPLE_LEDGER=1` also has a Nano X advertising nearby, for the nearby card
    let ledger := (← IO.getEnv "WINNOW_LEAN_SAMPLE_LEDGER") == some "1"
    backendRef.set { Backend.sample with scanLedgers := pure (if ledger then [sampleNearbyLedger] else []) }
  else
    let service := (mode.map (·.keychainService)).getD Real.walletService
    -- the wallet's secret is behind the person's presence; a test run's is only when it asks
    let userPresence := (mode.map (·.keychainProtection)).getD true
    let deps : Real.Deps := { keyStore := Real.shellKeyStore fx.ask service userPresence, fetch := Real.shellFetch fx.ask,
                              discoverGateways := some (Winnow.IO.discoverGateways) }
    let deps := match mode with
      | none => deps
      | some m =>
        { deps with
          peerCount := m.peerCount.getD deps.peerCount
          syncIntervalMs := (m.syncIntervalSeconds.map fun s => (s * 1000).toUInt64.toNat).getD deps.syncIntervalMs
          networkParams := m.networkParams
          entropy := m.entropy
          journal := fun n f => journal n f
          -- UI journeys never probe the developer's real tailnet, except the live gateway journey
          discoverGateways := if m.liveGateways then deps.discoverGateways else none }
    -- the Ledger: Bluetooth through the shell, or test mode's simulated device with its pinned seed
    let ledger ← match mode.bind (·.ledgerEntropy) |>.join with
      | some entropy =>
        match Winnow.Keys.BIP39.mnemonic entropy with
        | .ok words =>
          match Winnow.Keys.HDKey.ofSeed (Winnow.Keys.BIP39.seed words) with
          | .ok master =>
            -- a test locked to regtest gets a device that shows regtest addresses
            let network := (mode.bind (·.forcedNetwork)).map Real.Network.tx |>.getD .signet
            let device ← IO.mkRef (Winnow.Ledger.Simulator.new master network)
            pure (Real.simulatedLedger device)
          | .error _ => pure Real.noLedger
        | .error _ => pure Real.noLedger
      | none => pure (Real.openLedger fx.ask)
    -- automatic iCloud backup through the shell's CloudKit and iCloud Keychain; never in test mode, which has
    -- none, or a directory a journey gives two runs to be two devices of one person (`WINNOW_E2E_CLOUD`)
    let (b, _, _) ← match mode.bind (·.cloudDirectory) with
      | some dir =>
        Backend.realWithCloud deps ledger (Real.directoryCloudStore dir) (Real.directoryCloudKeys dir)
          (allows := true) (authenticate := authenticateNow fx) (scheduleDelayMs := 1_000) (devicesIntervalMs := 2_000)
      | none =>
        Backend.realWithCloud deps ledger (Real.shellCloudStore fx.ask) (Real.shellCloudKeys fx.ask)
          (allows := mode.isNone) (authenticate := authenticateNow fx)
    -- nearby Ledgers: the radio through the shell; under test mode the simulated Ledger advertises when there
    -- is one, and nothing touches Bluetooth either way
    let b := match mode with
      | none => { b with scanLedgers := Real.scanLedgers fx.ask, askBluetooth := Real.askBluetooth fx.ask }
      | some m => { b with scanLedgers := pure (if (m.ledgerEntropy.join).isSome then [Real.simulatedAdvertisement] else []) }
    b.observeCloud fun st => fx.post (.cloud st)
    backendRef.set b

/-- `perform`'s trace line for the commands worth following (`WINNOW_LEAN_TRACE=1`, Debug only). -/
def traceCmd : Cmd → IO Unit
  | .refresh g => trace s!"refresh {g}"
  | .syncNow g => trace s!"syncNow {g}"
  | .exportBundle g _ _ name => trace s!"exportBundle {g} {name}"
  | .removeExport file => trace s!"removeExport {file}"
  | .startNetworking g _ => trace s!"startNetworking {g}"
  | .stopNetworking => trace "stopNetworking"
  | .openWallet g _ _ => trace s!"openWallet {g}"
  | .openSlot g _ slot => trace s!"openSlot {g} {slot}"
  | _ => pure ()

/-- People and labels changed: the records after `r`, with what the screen does next. -/
def recordsAfter (g : Nat) (d : Done) (r : IO Records) : IO Host := do return .updated g d (← r)

/-- This build's version, from the `Info.plist` beside the executable (on iOS the bundle's root, where
`CensusCatalog.bundled` finds `peers.json`). None outside an app bundle, as in the tests. -/
def readBundleVersion : IO (Option String) := do
  try
    let some dir := (← IO.appPath).parent | return none
    return BundleInfo.versionText? (← IO.FS.readBinFile (dir / "Info.plist"))
  catch _ => return none

/-- `boot()`: the build and paths, test mode, the backend, the storage directory and the settings. -/
def bootApp (fx : Effects Host) : IO Unit := discard <| IO.asTask do
  if let some text ← readBundleVersion then fx.post (.versionRead text)
  let build := (← IO.wait (← fx.ask "build" Json.null))
  let debug := (build.getObjValAs? Bool "debug").toOption.getD false
  debugBuild.set debug
  pqsbBench
  zcashBench
  let mode ← if debug then resolveE2E else pure none
  let paths := (← IO.wait (← fx.ask "paths" Json.null))
  let support := (paths.getObjValAs? String "support").toOption.getD "."
  supportDir.set support
  let root := System.FilePath.mk support / ((mode.map (·.storageDirectoryName)).getD "BTCSwift")
  if let some m := mode then
    -- `wipeIfRequested()`: this run's storage and its Keychain namespace
    if m.reset then
      try IO.FS.removeDirAll root catch _ => pure ()
      discard <| IO.wait (← fx.ask "keychain.clear" (Json.mkObj [("service", Json.str m.keychainService)]))
  e2eRef.set mode
  Faults.arm (mode.bind (·.controlFile))
  chooseBackend fx mode
  IO.FS.createDirAll root
  let _ ← fx.ask "exclude-from-backup" (Json.mkObj [("path", Json.str root.toString)])
  rootDir.set root.toString
  -- `ExportStagingFile.sweep()`: a crash with the export sheet open leaves a file that may hold the phrase
  let tmp := (paths.getObjValAs? String "tmp").toOption.getD ""
  tmpDir.set tmp
  unless tmp.isEmpty do Winnow.ExportStagingFile.sweep tmp
  let settings ← match mode with
    | none => loadSettings
    | some m => do
      let (s, hadNetwork) ← loadSettingsNoting
      -- the fixture is a signet (or a forced network), with the local node as the only peer; a run without
      -- the simulated Ledger has no Bluetooth to ask for, so onboarding's Bluetooth card is not shown
      let network := m.forcedNetwork.getD (if hadNetwork then s.network else .signet)
      let s := { s with network, bluetoothIntroShown := s.bluetoothIntroShown || m.ledgerEntropy.isNone }
      let s := match m.peer with
        | some p => if s.scoped.manualPeers.contains p then s else s.withScoped fun n => { n with manualPeers := [p] }
        | none => s
      IO.FS.writeFile (← settingsPath) (toJson s).pretty
      if let some text := m.clipboard then
        discard <| IO.wait (← fx.ask "clipboard.set" (Json.mkObj [("text", Json.str text)]))
      fx.post (.launched m.forcedNetwork)
      journal "app.initialized" [("network", s.network.name)]
      pure s
  fx.post (.settingsLoaded settings)

/-- The wallet itself: settings, opening, creating, importing and deleting it. -/
def performWallet (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .saveSettings s => do
      -- each save runs in a task of its own, and two quick changes (a manual peer added, then removed) can
      -- finish out of order: a save that a later one has superseded writes nothing, so the file and the
      -- backend end with the last settings (records-test's `settingsScreen`)
      let n ← settingsAsked.modifyGet fun k => (k + 1, k + 1)
      discard <| IO.asTask do
        settingsWrite.atomically do
          if (← settingsAsked.get) != n then return
          IO.FS.writeFile (← settingsPath) (toJson s).pretty
          b.updateSettings s
  | .openWallet g n isBoot => background fx g (.wallet .openWallet) do
      -- the wallet that was open last, or the network's own place while it keeps none
      let r ← openPlaceAt b fx g n (← Real.resolveSlot (← networkDir n))
      if isBoot then
        -- `boot()`: a resumed backup, then the stage it lands on (a damaged store journals nothing)
        match r with
        | .opened id => journal "app.booted" [("stage", "ready"), ("walletID", id)]
        | .missing => journal "app.booted" [("stage", "onboarding"), ("walletID", "")]
        | .damaged _ => pure ()
      return .booted g r
  | .openSlot g n slot => background fx g (.wallet .openWallet) do
      let network ← networkDir n
      let slot ← match slot with
        | some slot =>
          unless (← Real.listSlots network).contains slot do Real.failWith .noWallet
          pure slot
        | none => Real.freeSlot network
      return .booted g (← openPlaceAt b fx g n slot)
  | .createWallet g n => authenticated fx g (.wallet .create) "Create and protect your wallet" do
      let id ← b.createWallet n (← placeDir g n)
      tellWallets b fx g n
      return .created g id
  | .importWallet g n json =>
    let act : IO Host := do
      let dir ← placeDir g n
      -- onboarding offers this only where no wallet is: one that is there is never written over from here
      if ← Real.holdsWallet dir then Real.failWith .walletAlreadyHere
      let (id, report) ← b.importBundle n dir json
      tellWallets b fx g n
      return .imported g id report
    -- a bundle carrying recovery words is imported only after device authentication, as AppModel
    let seeded := match Winnow.Text.parseJson json with
      | .ok j => match j.getObjVal? "mnemonic" with | .ok .null | .error _ => false | .ok _ => true
      | .error _ => false
    if seeded then authenticated fx g (.wallet .importWallet) "Import this wallet's recovery phrase" act
    else background fx g (.wallet .importWallet) act
  | .finishOnboarding _ => discard <| IO.asTask b.finishOnboarding
  | .renameWallet g name => background fx g (.wallet .sync) do
      match ← (b.renameWallet name).toBaseIO with
      | .ok () =>
        tellWallets b fx g (← loadSettings).network
        return .renamed g none
      | .error e => return .renamed g (some (toString e))
  | .deleteWallet g => background fx g (.wallet .delete) do
      -- the wallet open when this was asked: another opened since is not the one meant
      if let some (_, network, _) ← openPlace.get then discard <| placeDir g network
      b.deleteWallet
      return .deleted g
  | _ => pure ()

/-- Syncing: refreshes, the peers and the networking with its status watcher. -/
def performSync (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  let snapshotMsg (g : Nat) (settled : Bool := false) : IO Host := do
    let (s, p) ← b.snapshot
    lastPostedSnapshot.set (reprStr (s, p))
    return .snapshot g s p settled
  match c with
  | .refresh g => do
      background fx g (.wallet .sync) (snapshotMsg g)
      background fx g (.wallet .sync) do return .records g (← b.records)
      background fx g (.multisig .overview) do return .multisig g (← b.multisigOverview)
      background fx g (.multisig .overview) do return .locks g (← b.locksOverview)
      -- `refresh()` ends by scheduling the iCloud backup's update (and a preparation when due)
      discard <| IO.asTask (try b.cloudTick catch _ => pure ())
  | .records g => background fx g (.wallet .sync) do return .records g (← b.records)
  | .syncNow g => background fx g (.wallet .sync) do
      b.syncNow
      snapshotMsg g (settled := true)
  -- the dial round is over when `retryPeers` answers: with a peer seated the pass the person is waiting for
  -- runs now and not at the loop's next turn, and either way this snapshot is the retry's own (`settled`), so
  -- a continued sync asked for with it ends when there is nothing to go on with
  | .retryPeers g => background fx g (.wallet .sync) do
      networkLock.atomically b.retryPeers
      if (← b.snapshot).1.peerCount > 0 then b.syncNow
      snapshotMsg g (settled := true)
  | .reconnect g s => background fx g (.wallet .sync) do
      networkLock.atomically (b.reconnect s)
      snapshotMsg g (settled := true)
  | .startNetworking g s => do
      let n ← networkAsked.modifyGet fun k => (k + 1, k + 1)
      discard <| IO.asTask (prio := .dedicated) do
        networkLock.atomically do
          if (← networkAsked.get) != n then return
          b.startNetworking s
      -- AppModel's 1 s `phaseTask`: what the sync loop changed reaches the model as a snapshot.
      -- It runs while the scene is active, so it gets its own thread: on Lean's shared pool a task
      -- queued right behind it can wait forever (LeanNative's `Native.App.perform` says why)
      lastPostedSnapshot.set ""
      let token ← watcherToken.modifyGet fun t => (t + 1, t + 1)
      discard <| IO.asTask (prio := .dedicated) do
        let mut lastMultisig : Option MultisigOverview := none
        let mut lastLocks : Option LocksOverview := none
        let mut idleTicks : Nat := 0
        while (← watcherToken.get) == token do
          try
            let (st, p) ← b.snapshot
            let key := reprStr (st, p)
            if key != (← lastPostedSnapshot.get) then
              lastPostedSnapshot.set key
              idleTicks := 0
              try b.cloudTick catch _ => pure ()
              trace s!"watcher {g} posts balance {st.balance} peers {st.peerCount} tip {st.tipHeight} scan {st.nextScanHeight} error {st.lastSyncError}"
              fx.post (.snapshot g st p)
            else if ← continuedSyncActive.get then
              idleTicks := idleTicks + 1
              if idleTicks ≥ 5 then
                idleTicks := 0
                fx.post (.snapshot g st p)
            -- `refresh()` also mirrors `multisigAccounts`: what the sync credited reaches the screens
            let o ← b.multisigOverview
            if lastMultisig != some o then
              lastMultisig := some o
              fx.post (.multisig g o)
            -- the locks beside them: what a block or a search changed, and a running search's count of tries.
            -- Their own poll, not part of the status: a count that moves every second is not a reason to
            -- write a backup
            let locks ← b.locksOverview
            if lastLocks != some locks then
              lastLocks := some locks
              fx.post (.locks g locks)
          catch e => trace s!"watcher {g}: {e}"
          IO.sleep 1000
  | .stopNetworking => do
      continuedSyncActive.set false
      lastPostedSnapshot.set ""
      watcherToken.modify (· + 1)
      let n ← networkAsked.modifyGet fun k => (k + 1, k + 1)
      discard <| IO.asTask (prio := .dedicated) do
        networkLock.atomically do
          if (← networkAsked.get) != n then return
          b.stopNetworking
  | _ => pure ()

/-- Receiving, sending, a payment's details and a fee bump. -/
def performPayments (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .receiveAddress g fresh => background fx g (.payment .receive) do return .receiveAddress g (← b.receiveAddress fresh)
  | .watchAddress g address => discard <| IO.asTask do
      try b.watchAddress address (fun txid amount => fx.post (.unconfirmed g address txid amount)) catch _ => pure ()
  | .stopWatchingAddress => discard <| IO.asTask b.stopWatchingAddress
  | .setReceiveLabel g address label => background fx g (.payment .label) (recordsAfter g .labelSaved (b.setReceiveLabel address label))
  | .resolveRate g inputs _ => background fx g (.payment .rate) do
      return .resolvedRate g inputs (← b.resolveFeeRate inputs.priority (parseRateMilli inputs.override))
  | .previewSend g inputs => background fx g (.payment .send) do return .previewed g inputs (← b.previewSend inputs)
  | .sendPayment g inputs p =>
      authenticated fx g (.payment .send) s!"Send {satsText p.amount} to {p.destination}" do
        let r ← b.sendPayment inputs p
        return .sent g r.txid r.derivedAddresses
  | .rawTransaction g txid => background fx g (.wallet .sync) do return .rawTransaction g txid (← b.rawTransactionHex txid)
  | .watchRelay g txid => discard <| IO.asTask do
      try b.watchRelay txid (fun e => fx.post (.relay g txid e)) catch _ => pure ()
  | .loadPaymentDetails g txid => background fx g (.payment .payment) do
      b.loadPaymentDetails txid
      return .paymentLoaded g txid
  | .pendingFeeRate g txid => background fx g (.payment .feeBump) do
      let (milli, suggested) ← b.pendingFeeRate txid
      return .pendingRate g txid milli suggested
  | .previewFeeBump g txid text milli => background fx g (.payment .feeBump) do
      return .bumpPreviewed g txid text (← b.previewFeeBump txid milli)
  | .bumpFee g txid p =>
      authenticated fx g (.payment .feeBump) "Replace this transaction with a higher fee" do
        return .bumped g txid (← b.bumpFee txid p)
  | _ => pure ()

/-- Settings: the peer catalog and peers, the backup file, the recovery phrase and the person card
(records-test's `settingsScreen` and `receiveScreen`). -/
def performSettings (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .catalogStatus g => background fx g (.settings .catalog) do return .catalogStored g (← b.catalogStatus)
  | .connectedPeers g => background fx g (.settings .peers) do return .peers g (← b.connectedPeers) (← b.peerIssues)
  | .resetPeers g => background fx g (.settings .peers) do
      networkLock.atomically b.resetPeers
      return .peersReset g
  | .exportBundle g e withPhrase name =>
      let act : IO Host := do
        let text ← b.exportBundle withPhrase
        let staging ← Winnow.ExportStagingFile.new (← tmpDir.get)
        let file ← staging.write text name
        -- `protect`: the file and its directory are excluded from backup and readable only while unlocked
        for p in [file, file.parent.getD file] do
          let r ← IO.wait (← fx.ask "exclude-from-backup" (Json.mkObj [("path", Json.str p.toString), ("complete", Json.bool true)]))
          unless (r.getObjValAs? Bool "ok").toOption.getD false do
            staging.remove
            throw (IO.userError "The backup file could not be protected on this device.")
        return .exported g e file.toString
      -- a file that carries the recovery phrase is the phrase: it is asked for as showing the phrase is
      if withPhrase then authenticated fx g (.settings .exportBundle) "Export your recovery phrase" act
      else background fx g (.settings .exportBundle) act
  | .removeExport file => discard <| IO.asTask do
      -- only a staging directory, never anything else a stale path could name
      let some dir := (System.FilePath.mk file).parent | return
      if (dir.fileName.getD "").startsWith Winnow.ExportStagingFile.prefix_ then
        try IO.FS.removeDirAll dir catch _ => pure ()
  | .revealPhrase g e =>
      authenticated fx g (.settings .reveal) "Show your recovery phrase" do
        let words ← b.revealMnemonic
        let required := (← e2eRef.get).any (·.requireDeviceAuthentication)
        journal "backup.phraseRevealReady" [("deviceAuthenticationRequired", toString required)]
        return .revealed g e words
  | .personCard g personID personName ownName =>
    let act : IO Host := do
      let (card, records) ← b.personCard personID personName ownName
      -- the address is an extra beside the card: a failure to derive it does not keep the card back
      let address ← try some <$> b.personAddress personID personName catch _ => pure none
      return .personCard g personName card address records
    -- making a card reads the wallet's private key, so the device's owner is asked, as before every read of
    -- it; a card already made is read back without a key
    discard <| IO.asTask do
      if ← (try b.hasPersonCard personID personName catch _ => pure false) then background fx g (.people .personCard) act
      else authenticated fx g (.people .personCard) s!"Make {personName}’s address and card" act
  | _ => pure ()

/-- People and sender labels. -/
def performPeople (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .parsePaste g text => discard <| IO.asTask do
      try fx.post (.pasteParsed g text (.ok (← b.parsePaste text)))
      catch e => fx.post (.pasteParsed g text (.error (toString e)))
  | .addPerson g name paste prov source labelTxid => background fx g (.people .person) do
      return .updated g (if labelTxid.isSome then .senderLabeled else .personSaved)
        (← b.addPerson name paste prov source labelTxid)
  | .editPerson g pid name attach => background fx g (.people .person) do
      if let some (paste, prov, source) := attach then discard <| b.attachDestination pid paste prov source
      return .updated g .personSaved (← b.updateRecipient pid (some name) true)
  | .updateRecipient g pid name saved fromPayment =>
      let target : FailTarget := if fromPayment then .payment .payment else .people .recipients
      background fx g target (recordsAfter g .none (b.updateRecipient pid name saved))
  | .labelSender g txid pid => background fx g (.people .person) (recordsAfter g .senderLabeled (b.labelSender txid pid))
  | .removeSenderLabel g txid => background fx g (.payment .payment) (recordsAfter g .none (b.removeSenderLabel txid))
  | .lookupSender g txid base => background fx g (.people .person) do return .senderLookup g txid base (← b.lookupSender txid base)
  | _ => pure ()

/-- Multisig accounts, their drafts, the Ledger and saved signers. -/
def performMultisig (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .multisigOverview g => background fx g (.multisig .overview) do return .multisig g (← b.multisigOverview)
  | .checkMultisigDescriptor g text => discard <| IO.asTask do
      try fx.post (.multisigChecked g text (.ok (← b.checkMultisigDescriptor text)))
      catch e => fx.post (.multisigChecked g text (.error (toString e)))
  | .addMultisigAccount g name d => background fx g (.multisig .add) do
      let (id, registration) ← b.addMultisigAccount name d
      return .multisigAdded g id registration
  | .removeMultisigAccount g id => background fx g (.multisig .account) do
      b.removeMultisigAccount id
      return .multisigRemoved g id
  | .setAsideMultisig g => background fx g (.multisig .account) do
      b.setAsideDamagedMultisig
      return .multisig g (← b.multisigOverview)
  | .newMultisigAddress g id => background fx g (.multisig .account) do
      b.newMultisigReceiveAddress id
      return .multisig g (← b.multisigOverview)
  | .createMultisigAccount g name k members rec => background fx g (.multisig .build) do
      let (id, d, registration) ← b.createMultisigAccount name k members rec
      return .multisigCreated g id d registration
  | .registerLedger g id => discard <| IO.asTask do
      try
        b.registerLedger id
        fx.post (.ledgerRegistered g id (.ok ()))
      catch e => fx.post (.ledgerRegistered g id (.error (toString e)))
  | .pairLedger g name => background fx g (.multisig .ledgerPair) do return .ledgerPaired g (← b.pairLedger name)
  | .addSignerKeys g name text => background fx g (.multisig .signerKeys) do
      return .signerSaved g (← b.addSignerKeys name text)
  | .renameSigner g id name => background fx g (.multisig .signer) do
      b.renameSigner id name
      return .signerRenamed g id
  | .removeSigner g id => background fx g (.multisig .signer) do
      b.removeSigner id
      return .signerRemoved g id
  | .verifyLedgerAddress g id index => discard <| IO.asTask do
      try fx.post (.ledgerAddressShown g id index (.ok (← b.verifyLedgerAddress id index)))
      catch e => fx.post (.ledgerAddressShown g id index (.error (toString e)))
  | .signAndDraft g inputs p =>
      -- "Sign and continue": one device authentication, this phone's signature, the draft filed
      authenticated fx g (.payment .send) "Sign this multisig payment" do
        return .drafted g (← b.signAndDraft inputs p)
  | .signDraft g e id =>
      authenticated fx g (.multisig (.collect e)) "Sign this multisig payment" do
        b.signDraft id
        return .collected g e id
  | .handOverDraft g e id slot => background fx g (.multisig (.collect e)) do
      -- no key is read: the other wallet signs once it is open, asked for there
      b.handOverDraft id slot
      return .handedOver g e id slot
  | .signDraftWithLedger g e id => background fx g (.multisig (.collect e)) do
      b.signDraftWithLedger id
      return .collected g e id
  | .adoptDraft g e id psbt => background fx g (.multisig (.collect e)) do
      b.adoptDraft id psbt
      return .collected g e id true
  | .broadcastDraft g e id => background fx g (.multisig (.collect e)) do
      return .draftBroadcast g e id (← b.broadcastDraft id)
  | .discardDraft g e id => background fx g (.multisig (.collect e)) do
      b.discardDraft id
      return .collected g e id
  | .rebroadcastSpend g id txid => background fx g (.multisig .spend) do
      b.rebroadcastSpend id txid
      return .spendHandled g id txid
  | .abandonSpend g id txid => background fx g (.multisig .spend) do
      b.abandonSpend id txid
      return .spendHandled g id txid
  | .scanLedgers g => discard <| IO.asTask do
      -- Bluetooth off, not allowed or absent sees nothing: the card simply does not come
      let seen ← try b.scanLedgers catch _ => pure []
      fx.post (.ledgersNearby g seen)
  | .askBluetooth => discard <| IO.asTask do try b.askBluetooth catch _ => pure ()
  | _ => pure ()

/-- `bgtask.complete`: task `id` is over, naming its launch's `tag` when the shell gave one, so that the shell
ignores the answer if a later launch of `id` is pending rather than end it. records-test's
`backgroundTaskCommands` reads every one. -/
def answerBackgroundTask (fx : Effects Host) (id : String) (success : Bool) (tag : Option Nat) : IO Unit :=
  discard <| fx.ask "bgtask.complete" (Json.mkObj ([("id", Json.str id), ("success", Json.bool success)] ++
    tag.toList.map fun t => ("tag", toJson t)))

/-- `bgtask.progress`: shared helper for continued background sync and continued lock search. -/
def sendBackgroundProgress (fx : Effects Host) (activeFlag : IO.Ref Bool) (id : String) (tag : Option Nat)
    (completed total : Nat) (title subtitle : String) : IO Unit := discard <| IO.asTask do
  activeFlag.set true
  let args := Json.mkObj (
    [("id", Json.str id), ("completed", toJson completed), ("total", toJson total),
     ("title", Json.str title), ("subtitle", Json.str subtitle)] ++
    tag.toList.map fun t => ("tag", toJson t))
  discard <| fx.ask "bgtask.progress" args

/-- `bgtask.continue`: submit a continued processing task and decode the shell's acceptance/refusal. -/
def askContinueBackgroundTask (fx : Effects Host) (id title subtitle : String) : IO (Bool × String × String) := do
  let args := Json.mkObj [("id", Json.str id), ("title", Json.str title), ("subtitle", Json.str subtitle)]
  let r ← IO.wait (← fx.ask "bgtask.continue" args)
  let ok := (r.getObjValAs? Bool "ok").toOption.getD false
  let err := (r.getObjValAs? String "error").toOption.getD "unknown"
  let detail := (r.getObjValAs? String "detail").toOption.getD ""
  journal "bgtask.continue" [("id", id), ("ok", toString ok), ("error", if ok then "" else err)]
  return (ok, err, detail)

/-- The shell's capabilities: the clipboard, timers, links, the journal, iCloud and background tasks. -/
def performShell (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .copy text policy => fx.cap "clipboard.set" (clipPolicyArgs text policy) fun _ => .copiedExpired ""
  | .timer ms h => discard <| IO.asTask do
      IO.sleep ms.toUInt32
      fx.post h
  | .openURL url => fx.cap "open" (Json.mkObj [("url", Json.str url)]) fun _ => .copiedExpired ""
  | .setAppearance a => discard <| IO.asTask (discard <| fx.ask "appearance" (Json.mkObj [("style", Json.str a.style)]))
  | .journal name fields => journal name fields
  | .unlockRecords g => authenticated fx g (.wallet .unlock) "Unlock Winnow's records" do
      let (s, p) ← b.snapshot
      return .snapshot g s p
  | .discoverCloud => discard <| IO.asTask (try b.discoverCloudBackups catch _ => pure ())
  | .setAutomaticCloud enabled => discard <| IO.asTask (try b.setAutomaticCloudBackup enabled catch _ => pure ())
  | .restoreCloud g n id => background fx g (.wallet .cloudRestore) do
      let dir ← placeDir g n
      if ← Real.holdsWallet dir then Real.failWith .walletAlreadyHere
      match ← b.restoreCloudBackup n dir id with
      | .cancelled => return .failed g (.wallet .cloudRestore) true ""
      | .restored walletID verified context =>
        tellWallets b fx g n
        return .cloudRestored g walletID verified context
  | .suspendCloud => discard <| IO.asTask b.suspendCloud
  | .cloudScene active => discard <| IO.asTask (try b.cloudScene active catch _ => pure ())
  | .scheduleBackgroundTasks => discard <| IO.asTask do
      -- replacing our own requests keeps one of each pending; a refused request (Background App Refresh
      -- off, or the simulator) changes nothing: Settings shows when the chain was last checked
      discard <| fx.ask "bgtask.schedule" (Json.mkObj [("id", Json.str Real.backgroundRefreshID), ("kind", Json.str "refresh"),
        ("after", toJson (900 : Nat))])
      discard <| fx.ask "bgtask.schedule" (Json.mkObj [("id", Json.str Real.backgroundProcessingID), ("kind", Json.str "processing"),
        ("after", toJson (900 : Nat)), ("requiresNetwork", Json.bool true), ("requiresPower", Json.bool false)])
  | .runBackgroundTask id kind tag s => do
      -- iOS's task, its kind's budget, and one `bgtask.complete` with the launch's tag however it ends
      -- (records-test's `backgroundTaskCommands`: done, short of the tip, failed, expired by iOS and by its
      -- budget, launched again under the same identifier, both kinds at once, a launch without a tag)
      let n ← backgroundSerial.modifyGet fun n => (n, n + 1)
      let complete (success : Bool) : IO Unit := do
        let current ← backgroundRuns.modifyGet fun rs => (rs.any (·.2.1 == n), rs.filter (·.2.1 != n))
        -- a superseded run's task is over already: the shell completed it unsuccessfully when iOS launched
        -- its successor, and a `bgtask.complete` under the same identifier would now end the successor
        if current then answerBackgroundTask fx id success tag
      let run ← Real.BackgroundSyncRun.new (Real.backgroundBudgetMs kind) (b.runBackgroundSync s) b.cancelBackgroundSync complete
        (deadline := ← backgroundDeadline.get)
      let (superseded, ahead) ← backgroundRuns.modifyGet fun rs =>
        ((rs.filter (·.1 == id), rs.filter (·.1 != id)), (id, n, tag, run) :: rs.filter (·.1 != id))
      if superseded.isEmpty && ahead.isEmpty then run.start
      else
        -- the backend runs one check at a time and refuses a second, so the newer run starts once every older
        -- one has drained: a run of the same identifier is expired first, as LeanNative's
        -- `BackgroundTasks.launch` does, and one of the other kind is left to finish
        for (_, _, _, r) in superseded do r.expire
        discard <| IO.asTask (prio := .dedicated) do
          for (_, _, _, r) in superseded ++ ahead do r.wait
          run.start
  | .expireBackgroundTask id tag => do
      -- records-test's `backgroundTaskCommands`: while it runs, after it completed, and naming an older launch
      match (← backgroundRuns.get).find? fun (i, _, t, _) => i == id && sameLaunch tag t with
      | some (_, _, _, run) => run.expire
      -- the run has completed and the shell has its answer: a second `bgtask.complete` could only end a
      -- task iOS launched since under the same identifier, and a task still pending is the shell's to end;
      -- an expiry naming an older launch than the run registered under `id` leaves that run alone
      | none => pure ()
  | .completeBackgroundTask id success tag => do
      -- expired before boot ran it, or a continued sync / lock search that finished/expired
      if id.startsWith Real.backgroundContinuedPrefix then continuedSyncActive.set false
      if id.startsWith WinnowApp.lockSearchPrefix then
        continuedLockSearchActive.set false
        lockWatcherToken.modify (· + 1)
      answerBackgroundTask fx id success tag
  | .continueBackgroundSync id title subtitle => discard <| IO.asTask do
      let (ok, err, detail) ← askContinueBackgroundTask fx id title subtitle
      unless ok do
        continuedSyncActive.set false
        fx.post (.continuedSyncRefused id err detail)
  | .continueBackgroundLockSearch id title subtitle => discard <| IO.asTask do
      let (ok, err, detail) ← askContinueBackgroundTask fx id title subtitle
      if !ok then
        continuedLockSearchActive.set false
        lockWatcherToken.modify (· + 1)
        fx.post (.continuedLockSearchRefused id err detail)
      else
        continuedLockSearchActive.set true
        let token ← lockWatcherToken.modifyGet fun t => (t + 1, t + 1)
        discard <| IO.asTask (prio := .dedicated) do
          let mut lastLocks : Option LocksOverview := none
          let mut idleTicks : Nat := 0
          while (← lockWatcherToken.get) == token && (← continuedLockSearchActive.get) do
            try
              let locks ← b.locksOverview
              if !locks.locks.any (·.phase == .searching) then
                if lastLocks != some locks then
                  fx.post (.locks (← lockSearchGen.get) locks)
                break
              if lastLocks != some locks then
                lastLocks := some locks
                idleTicks := 0
                fx.post (.locks (← lockSearchGen.get) locks)
              else
                idleTicks := idleTicks + 1
                if idleTicks ≥ 5 then
                  idleTicks := 0
                  fx.post (.locks (← lockSearchGen.get) locks)
            catch _ => pure ()
            IO.sleep 1000
  | .progressBackgroundSync id tag completed total title subtitle =>
      sendBackgroundProgress fx continuedSyncActive id tag completed total title subtitle
  | .progressBackgroundLockSearch id tag completed total title subtitle =>
      sendBackgroundProgress fx continuedLockSearchActive id tag completed total title subtitle
  | .backgroundRefreshStatus =>
    fx.cap "bgtask.refreshStatus" Json.null fun r =>
      .backgroundRefresh ((r.getObjValAs? String "status").toOption.getD "available" == "available")
  | .paste target => discard <| IO.asTask do
      -- `pasteboardText()`: the runner's control file under test mode, the pasteboard otherwise
      let fromControl ← match ← e2eRef.get with
        | some m => pure ((← m.control).bind (·.clipboard))
        | none => pure none
      match fromControl with
      | some text => fx.post (.pasted target text)
      | none =>
        let j ← IO.wait (← fx.ask "clipboard.get" Json.null)
        fx.post (.pasted target ((j.getObjValAs? String "text").toOption.getD ""))
  | _ => pure ()

/-- Quantum-safe locks. Making one, looking for them and starting a move read the wallet's key, so each asks
the person first. -/
def performLocks (b : Backend) (fx : Effects Host) (c : Cmd) : IO Unit := do
  match c with
  | .locksOverview g => background fx g (.multisig .overview) do
      -- the screens are open: what a search takes here is worth measuring
      lockSearchGen.set g
      b.measureLockSearch
      return .locks g (← b.locksOverview)
  | .createLock g level =>
      authenticated fx g .locks "Make a quantum-safe lock" do return .lockCreated g (← b.createLock level)
  | .findLocks g =>
      authenticated fx g .locks "Look for this wallet's quantum-safe locks" do return .locksFound g (← b.findLocks)
  | .takeOverLock g id => background fx g .locks do
      b.takeOverLock id
      return .lockChanged g id
  | .previewLockMove g id priority overrideMilli => background fx g .locks do
      return .lockMoveReviewed g (← b.previewLockMove id priority overrideMilli)
  | .startLockMove g move =>
      authenticated fx g .locks s!"Move {satsText move.receives} out of this lock to your wallet" do
        lockSearchGen.set g
        b.startLockMove move
        return .lockChanged g move.id
  | .cancelLockMove g id => background fx g .locks do
      continuedLockSearchActive.set false
      lockWatcherToken.modify (· + 1)
      b.cancelLockMove id
      return .lockChanged g id
  | .pauseLockMove g id => background fx g .locks do
      continuedLockSearchActive.set false
      lockWatcherToken.modify (· + 1)
      b.pauseLockMove id
      return .lockChanged g id
  | .expireLockSearch g lockId taskId tag => discard <| IO.asTask (prio := .dedicated) do
      continuedLockSearchActive.set false
      lockWatcherToken.modify (· + 1)
      try b.pauseLockMove lockId catch _ => pure ()
      answerBackgroundTask fx taskId false tag
      fx.post (.lockChanged g lockId)
  | .announceLock g id => background fx g .locks do
      b.announceLock id
      return .lockChanged g id
  | .previewLockBump g id _ milli => background fx g .locks do
      return .lockBumpReviewed g (← b.previewLockBump id milli)
  | .bumpLockFee g bump =>
      authenticated fx g .locks "Send a child transaction to speed up this lock spend" do
        return .lockBumped g bump.id (← b.bumpLockFee bump)
  | _ => pure ()

def perform (c : Cmd) (fx : Effects Host) : IO Unit := do
  traceCmd c
  let b ← backendRef.get
  match c with
  | .boot => bootApp fx
  | .runZcashBench =>
    -- the same function the Debug hook runs, on a thread of its own; a failure inside it ends as a failed check
    discard <| IO.asTask (prio := .dedicated) do
      -- test mode runs the short timings: a journey waits for the end, and its figures are not the point
      let quick := (← e2eRef.get).isSome
      let ok ← try PastaBench.run quick (fun line => fx.post (.zcashBenchLine line)) catch _ => pure false
      fx.post (.zcashBenchDone ok)
  | .saveSettings .. | .openWallet .. | .openSlot .. | .createWallet .. | .importWallet .. | .finishOnboarding ..
  | .deleteWallet .. | .renameWallet .. =>
    performWallet b fx c
  | .refresh .. | .records .. | .syncNow .. | .retryPeers .. | .reconnect .. | .startNetworking .. | .stopNetworking =>
    performSync b fx c
  | .receiveAddress .. | .watchAddress .. | .stopWatchingAddress | .setReceiveLabel .. | .resolveRate ..
  | .previewSend .. | .sendPayment .. | .rawTransaction .. | .watchRelay .. | .loadPaymentDetails ..
  | .pendingFeeRate .. | .previewFeeBump .. | .bumpFee .. =>
    performPayments b fx c
  | .catalogStatus .. | .connectedPeers .. | .resetPeers .. | .exportBundle .. | .removeExport ..
  | .revealPhrase .. | .personCard .. =>
    performSettings b fx c
  | .parsePaste .. | .addPerson .. | .editPerson .. | .updateRecipient .. | .labelSender ..
  | .removeSenderLabel .. | .lookupSender .. =>
    performPeople b fx c
  | .multisigOverview .. | .checkMultisigDescriptor .. | .addMultisigAccount .. | .removeMultisigAccount ..
  | .setAsideMultisig ..
  | .newMultisigAddress .. | .createMultisigAccount .. | .registerLedger .. | .pairLedger .. | .addSignerKeys ..
  | .renameSigner .. | .removeSigner .. | .verifyLedgerAddress .. | .signAndDraft .. | .signDraft .. | .handOverDraft ..
  | .signDraftWithLedger .. | .adoptDraft .. | .broadcastDraft .. | .discardDraft .. | .rebroadcastSpend ..
  | .abandonSpend .. | .scanLedgers .. | .askBluetooth =>
    performMultisig b fx c
  | .locksOverview .. | .createLock .. | .findLocks .. | .takeOverLock .. | .previewLockMove .. | .startLockMove ..
  | .cancelLockMove .. | .pauseLockMove .. | .expireLockSearch .. | .announceLock .. | .previewLockBump .. | .bumpLockFee .. =>
    performLocks b fx c
  | .copy .. | .timer .. | .openURL .. | .setAppearance .. | .journal .. | .unlockRecords .. | .discoverCloud | .setAutomaticCloud .. | .restoreCloud ..
  | .suspendCloud | .cloudScene .. | .scheduleBackgroundTasks | .runBackgroundTask .. | .expireBackgroundTask ..
  | .completeBackgroundTask .. | .continueBackgroundSync .. | .progressBackgroundSync ..
  | .continueBackgroundLockSearch .. | .progressBackgroundLockSearch ..
  | .backgroundRefreshStatus | .paste .. =>
    performShell b fx c

def app : Native.App Model Msg Cmd Host :=
  { init := {}, update, view, cmds, host := Msg.host, perform := fun c fx => do
      perform c fx
    boot := [.boot], system }

initialize Native.register app

end WinnowApp
