import WinnowApp.Backup
import WinnowApp.Signers
import WinnowApp.Locks
import WinnowApp.Protect
import WinnowApp.Ids

/-! SettingsView.swift as one mode's Settings, pushed from the home's toolbar: Appearance; Network (the
network, then its own screens: Sync, Peers — routing, the census peer list, manual peers, connected peers with
the reset confirmation —, the external block explorer and chain verification); Security (hardware wallets
and keys, multisig accounts); Backup; About with the design papers (Components.swift `DesignPapersView`,
bundled HTML); and the danger zone. -/

namespace WinnowApp
open LeanNative

def explorers : List Explorer := [.blockstream, .mempool, .custom]

/-- `DesignPapersView.papers`: the bundled resource (docs/<name>.html), title, blurb. -/
def papers : List (String × String × String) :=
  [ ("mobile", "A phone wallet", "What the device forces, and what the product refuses.")
  , ("read-side", "The read side", "How the phone learns which coins are its own.")
  , ("write-side", "The write side", "Build, price, sign, and get a transaction out.")
  , ("import", "Import", "The bundle is the history. There is no back-scan.") ]

/-- What Settings → Network's peers screen loads when it appears. -/
def Model.settingsAppear (m : Model) : List Cmd :=
  if m.stage == .ready then [.connectedPeers m.generation, .catalogStatus m.generation] else []

def gatewayModes : List String := Winnow.IO.PeerGatewaySettings.modes

/-- PeerGatewaysSection's `onAppear`: the staged edits start from the saved settings, once; a later
appearance keeps what was staged. -/
def Model.loadGatewayDraft (m : Model) : Model :=
  let d := m.settingsDraft
  if d.gatewaysLoaded then m else
  let g := m.settings.peerGatewaySettings
  let tor := (g.manual.torProxy.map gatewayAddressText).getD ""
  let i2p := (g.manual.i2pProxy.map gatewayAddressText).getD ""
  let d' : SettingsDraft := { d with gatewaysLoaded := true, gatewayMode := (gatewayModes.idxOf? g.mode).getD 0,
                                     gatewayNetworks := g.manual.networks, torAddress := tor, i2pAddress := i2p }
  { m with settingsDraft := d' }

/-- PeerGatewaysSection's Apply: the manual gateways parsed (only for the networks selected), then
`setPeerGatewaySettings`, which refuses an invalid manual configuration and leaves the saved settings as
they were. Applied settings rebuild networking (`reconnect`); discovery and connection continue in the
foreground. -/
def Model.applyGateways (m : Model) : Model × List Cmd :=
  let d := m.settingsDraft
  let mode := (gatewayModes[d.gatewayMode]?).getD "automatic"
  let fail (e : Winnow.IO.PeerGatewayConfiguration.Invalid) : Model × List Cmd :=
    ({ m with settingsDraft := { d with gatewayError := some e.description, applyingGateways := false } }, [])
  let parsed : Except Winnow.IO.PeerGatewayConfiguration.Invalid Winnow.IO.PeerGatewayConfiguration :=
    if mode != "manual" then pure m.settings.peerGatewaySettings.manual else do
      let networks := Winnow.IO.PeerNetwork.allCases.filter d.gatewayNetworks.contains
      let tor ← if networks.contains .tor then some <$> Winnow.IO.PeerGatewayConfiguration.parseProxy d.torAddress else pure none
      let i2p ← if networks.contains .i2p then some <$> Winnow.IO.PeerGatewayConfiguration.parseProxy d.i2pAddress else pure none
      pure { networks, torProxy := tor, i2pProxy := i2p }
  match parsed with
  | .error e => fail e
  | .ok manual =>
    if mode == "manual" && !manual.isValid then fail .configuration else
    let s := { m.settings with peerGatewaySettings := { mode, manual } }
    ({ m with settings := s, settingsDraft := { d with gatewayError := none, applyingGateways := false } },
     [.saveSettings s, .reconnect m.generation s])

/-- Settings' controls (records-test's `settingsScreen` and `peerGatewayModel`). -/
def stepSettings (msg : SettingsMsg) (m : Model) : Model × List Cmd :=
  let g := m.generation
  let d := m.settingsDraft
  let save (s : Settings) : Model × List Cmd := ({ m with settings := s }, [.saveSettings s])
  match msg with
  | .setAppearance i => match Appearance.all[i]? with
    | some a => ({ m with settings := { m.settings with appearance := a } }, [.saveSettings { m.settings with appearance := a }, .setAppearance a])
    | none => (m, [])
  | .setManualPeer s => ({ m with settingsDraft := { d with manualPeer := s, error := none } }, [])
  | .addManualPeer =>
    match parsePeer d.manualPeer with
    | .error e => ({ m with settingsDraft := { d with error := some e } }, [])
    | .ok p =>
      if m.settings.manualPeers.contains p then ({ m with settingsDraft := { d with manualPeer := "", error := none } }, []) else
      let s := m.settings.withScoped fun n => { n with manualPeers := n.manualPeers ++ [p] }
      ({ m with settings := s, settingsDraft := { d with manualPeer := "", error := none } }, [.saveSettings s])
  | .removeManualPeer i => save (m.settings.withScoped fun n => { n with manualPeers := n.manualPeers.eraseIdx i })
  | .reconnect => (m, [.reconnect g m.settings])
  | .setVerifyFromGenesis b =>
    if b == m.settings.verifyFromGenesis then (m, []) else
    let s := { m.settings with verifyFromGenesis := b }
    let m' := { m with settings := s }
    let (m', cont) := if b then m'.requestContinuedSync else (m', [])
    (m', [.saveSettings s, .journal "setting.verifyFromGenesis" [("enabled", toString b)], .reconnect g s] ++ cont)
  | .setExplorer i => match explorers[i]? with
    | some e => save (m.settings.withScoped fun n => { n with explorer := e })
    | none => (m, [])
  | .setEsploraURL s => save (m.settings.withScoped fun n => { n with esploraURL := s.trimAscii.copy })
  | .openReadSide => (m.present .readSide, [])
  | .openPapers => ({ m with paper := none }.present .papers, [])
  | .openPaper i => ({ m with paper := some i }, [])
  | .closePaper => ({ m with paper := none }, [])
  | .openZcashBench => (m.present .zcashBench, [])
  | .runZcashBench =>
    if m.zcashBench.running then (m, []) else ({ m with zcashBench := { running := true } }, [.runZcashBench])
  | .refreshPeers => (m, [.connectedPeers g])
  | .askResetPeers => ({ m with confirm := some .resetPeers }, [])
  | .resetPeers => ({ m with confirm := none, settingsDraft := { d with resettingPeers := true } }, [.resetPeers g])
  | .askDelete => ({ m with confirm := some .deleteWallet }, [])
  | .deleteWallet => ({ m with confirm := none }, [.deleteWallet g])
  | .selectWallet slot =>
    if slot == m.slot || !m.wallets.any (·.slot == slot) then (m, [])
    else m.switchWallet fun g => .openSlot g m.settings.network (some slot)
  | .addWallet => m.switchWallet fun g => .openSlot g m.settings.network none
  | .cancelAddWallet =>
    if m.walletID.isSome || m.wallets.isEmpty then (m, [])
    else m.switchWallet fun g => .openWallet g m.settings.network false
  | .openRename =>
    if m.walletID.isNone then (m, []) else
    let name := (m.wallets.find? (·.slot == m.slot)).map (·.name) |>.getD ""
    ({ m with renameDraft := name, renameBusy := false, renameError := none }.present .renameWallet, [])
  | .setRenameDraft s => ({ m with renameDraft := s, renameError := none }, [])
  | .saveRename =>
    if m.renameBusy || m.renameDraft.trimAscii.isEmpty then (m, []) else
    ({ m with renameBusy := true, renameError := none }, [.renameWallet g m.renameDraft.trimAscii.copy])
  | .dismissTor => save { m.settings with torRemovedNotice := false }
  | .setGatewayMode i => ({ m with settingsDraft := { d with gatewayMode := i } }, [])
  | .setGatewayNetwork n on =>
    let ns := if on then (if d.gatewayNetworks.contains n then d.gatewayNetworks else d.gatewayNetworks ++ [n])
              else d.gatewayNetworks.erase n
    ({ m with settingsDraft := { d with gatewayNetworks := ns } }, [])
  | .setTorAddress t => ({ m with settingsDraft := { d with torAddress := t } }, [])
  | .setI2PAddress t => ({ m with settingsDraft := { d with i2pAddress := t } }, [])
  | .applyGateways => if d.applyingGateways then (m, []) else m.applyGateways
  -- "Check gateways and reconnect"
  | .checkGateways => if m.status.discoveringGateways then (m, []) else (m, [.reconnect g m.settings])

/-! ## View -/

def networkIndex (n : Network) : Nat := if n == .mainnet then 0 else 1

/-- The picker, or the network alone when a test session is locked to it (SettingsView disables the picker). -/
def networkPicker (m : Model) : H :=
  if m.forcedNetwork.isSome then .labeled "Network" m.settings.network.label
  else .picker "Network" ["Mainnet", "Signet"] (networkIndex m.settings.network) Msg.setNetwork

/-- SettingsView's footer under the network picker. -/
def networkFooter (m : Model) : String :=
  if m.forcedNetwork.isSome then
    s!"This debug session is locked to {match m.settings.network with | .mainnet => "mainnet" | .signet => "public signet" | .regtest => "a local regtest node"}."
  else "Each network has a separate wallet. Signet uses test coins with no value."

/-- PeerGatewaysSection: stage edits until Apply so incomplete addresses never disrupt live peers. -/
def peerGatewaysSection (m : Model) : H :=
  let d := m.settingsDraft
  let active := m.status.activeGateways
  let off := d.applyingGateways
  let act (msg : SettingsMsg) : Option Msg := if off then none else some (.settings msg)
  let networkRow (n : Winnow.IO.PeerNetwork) : H :=
    .identified (Ids.peerType (n.rawValue))
      (.toggle (match n with | .clearnet => "Clearnet peers" | .tor => "Tor peers" | .i2p => "I2P peers")
        (d.gatewayNetworks.contains n) fun on => .settings (.setGatewayNetwork n on))
  .section "Peer networks" "Automatic uses only your Tailscale Tor and I2P gateways when either answers, and clearnet only when neither does, Connect Tailscale first; discovery checks winnow-tor-gateway:9050 and winnow-i2p-gateway:4447 on launch, foregrounding, and reconnect. Tor and I2P peers always use their gateway. The peer list ships with the app, so finding peers downloads nothing. Explorer requests use clearnet when selected, Tor otherwise; with I2P alone they are unavailable. A SOCKS check does not guarantee overlay connectivity."
    ([ .identified Ids.gatewayRoutingMode
         (.picker "Gateway routing" ["Automatic", "Direct only", "Manual"] d.gatewayMode fun i => .settings (.setGatewayMode i)) ] ++
     (if d.gatewayMode == 2 then
       (Winnow.IO.PeerNetwork.allCases.map networkRow) ++
       (if d.gatewayNetworks.contains .tor then
         [.identified Ids.torGatewayAddress (.input .plain "" "Tor SOCKS gateway — host:port" d.torAddress (fun t => .settings (.setTorAddress t)) none)] else []) ++
       (if d.gatewayNetworks.contains .i2p then
         [.identified Ids.i2pGatewayAddress (.input .plain "" "I2P SOCKS gateway — host:port" d.i2pAddress (fun t => .settings (.setI2PAddress t)) none)] else [])
      else []) ++
     [ .identified Ids.applyPeerRouting (.button (if off then "Applying…" else "Apply routing") .plain (act .applyGateways)) ] ++
     errorRows d.gatewayError ++
     (if m.status.discoveringGateways then [.progress "Checking Tailscale gateways…"] else
       (match active.torProxy with | some e => [.labeled "Active Tor gateway" (gatewayAddressText e)] | none => []) ++
       (match active.i2pProxy with | some e => [.labeled "Active I2P gateway" (gatewayAddressText e)] | none => []) ++
       (if active.networks == [.clearnet] then [caption "Using clearnet peers."] else []) ++
       (if !active.isValid then errorRows (some "Gateway settings are invalid. Networking is offline.") else [])) ++
     [ .identified Ids.checkPeerGateways (.button "Check gateways and reconnect" .plain
         (if m.status.discoveringGateways || off then none else some (.settings .checkGateways))) ])

/-- Settings → Network → Peers: routing, the census list, manual peers and the connected peers. -/
def peersSections (m : Model) : List H :=
  let s := m.settings
  let d := m.settingsDraft
  let set (f : String → SettingsMsg) : String → Msg := fun v => .settings (f v)
  [ peerGatewaysSection m
  , .section "Mainnet peer list" "Each release carries the census of its day, the list it starts from. Every selected peer still undergoes Winnow's normal checks."
      (match d.catalog with | some line => [.identified Ids.censusCatalogText (body line)] | none => [])
  , .section "Manual peers" "Manual peers are tried first when their network is enabled. Clearnet seeds resolve over HTTPS (Cloudflare 1.1.1.1), with system DNS as the fallback. Overlay names are resolved by their SOCKS gateway. The default port is 8333 (mainnet) / 38333 (signet). Peers must advertise compact filters and pass Winnow's checks."
      ((s.manualPeers.zipIdx.map fun (p, i) => .row [literal p, .spacer, .button "Remove" .destructive (some (.settings (.removeManualPeer i)))]) ++
       [.row [.identified Ids.manualPeerField (.input .plain "" "host:port" d.manualPeer (set .setManualPeer) (some (.settings .addManualPeer))),
              .button "Add" .plain (if d.manualPeer.trimAscii.isEmpty then none else some (.settings .addManualPeer))]] ++
       errorRows d.error ++
       [.button "Reconnect peers" .plain (some (.settings .reconnect))])
  , .section "Connected peers" ""
      ((d.peers.map fun p =>
          .col [.identified Ids.peerNetwork (Html.tone (if p.network == .clearnet then .warning else .secondary) (caption (peerNetworkLabel p.network))),
                .identified Ids.peerEndpoint (literal p.endpoint),
                caption (s!"{p.userAgent} · height {p.startHeight}" ++ (match p.feeFilter with | some f => s!" · floor {f} sat/kvB" | none => ""))]) ++
       (if d.peers.isEmpty then [caption "No peers connected."] else []) ++
       [ .button "Refresh" .plain (some (.settings .refreshPeers))
       , .button (if d.resettingPeers then "Resetting…" else "Reset and shuffle peers") .plain
           (if d.resettingPeers then none else some (.settings .askResetPeers)) ]) ] ++
  (if d.peerIssues.isEmpty then [] else
    [.identified Ids.peerIssuesSection (.section "Recent peer issues" "Peers recently cooled down or dropped by Winnow's checks."
      (d.peerIssues.map fun (endpoint, reason) => .col [literal endpoint, caption reason]))])

/-- Settings → Network → Block explorer. -/
def explorerSections (m : Model) : List H :=
  let s := m.settings
  let set (f : String → SettingsMsg) : String → Msg := fun v => .settings (f v)
  [.section "External block explorer" "Winnow does not use the explorer for balances, synchronization, fees or broadcasting. Every funding-address lookup asks for consent and explains the transaction-ID disclosure; you must explicitly select any result. External browser links have their own warning: the browser shares its IP address with the site. On signet, the blockstream.info preset uses mempool.space."
    ([ .picker "Block explorer" ["blockstream.info", "mempool.space", "Custom"] (explorers.idxOf s.scoped.explorer) (fun i => .settings (.setExplorer i)) ] ++
     (if s.scoped.explorer == .custom then
       [.identified Ids.esploraURLField (.input .plain "" "Esplora-compatible website URL" s.scoped.esploraURL (set .setEsploraURL) none)] else []) ++
     [ caption s!"Selected: {s.esploraBaseURL}"
     , .button "What this trades away" .plain (some (.settings .openReadSide)) ])]

/-- Settings → Network → Chain verification. -/
def verificationSections (m : Model) : List H :=
  let s := m.settings
  [.section "Chain verification" "Winnow normally starts from a block header built into the app, then verifies every block after it. That header was produced by syncing this same code from block 0, and anyone can reproduce it — but on your phone it begins as a value you are taking from us rather than one you computed. Turn this on to skip it and re-derive the entire chain from block 0 instead. It downloads and proof-of-work-checks every header ever mined, which takes several minutes and discards the headers already stored."
    ([.toggle "Verify the chain from genesis" s.verifyFromGenesis (fun b => .settings (.setVerifyFromGenesis b))] ++
     (if s.verifyFromGenesis then [caption "Turning this off later keeps the chain you already verified."] else []))]

/-- A Settings row that pushes a screen, with its state at the trailing end. -/
def settingsRow (id title symbol detail : String) (msg : Msg) : H :=
  .row ([.identified id (navLink title (some msg) (symbol := symbol)), .spacer] ++
        (if detail.isEmpty then [] else [Html.tone .secondary (body detail)]))

/-- Settings → Network: the network, then a row per screen. -/
def networkSection (m : Model) : H :=
  let s := m.settings
  let summary := match m.phase.summary m.status.syncing with
    | .synced => "Up to date" | .peersUnavailable => "Offline" | .syncing => "Syncing"
  .section "Network" (networkFooter m)
    [ networkPicker m
    , settingsRow Ids.networkSyncButton "Sync" "arrow.triangle.2.circlepath" summary (.home (.openNetwork .sync))
    , settingsRow Ids.networkPeersButton "Peers and routing" "point.3.connected.trianglepath.dotted" s!"{m.status.peerCount}" (.home (.openNetwork .peers))
    , settingsRow Ids.networkExplorerButton "Block explorer" "safari" (urlHost s.esploraBaseURL |>.getD "") (.home (.openNetwork .explorer))
    , settingsRow Ids.chainVerificationButton "Chain verification" "checkmark.shield" (if s.verifyFromGenesis then "From genesis" else "Built-in header")
        (.home (.openNetwork .verification)) ]

/-- Settings → Security: hardware wallets and keys, multisig accounts. -/
def securitySection (m : Model) : H :=
  let count := m.multisig.accounts.length
  .section "Security" (s!"Pair a Ledger once, and save the keys other people send; multisig accounts are built from them." ++
      (if totalBalance m < hardwareWalletThresholdSats then "" else
        if m.multisig.ledgers.isEmpty then " This balance is more than a phone should hold alone." else ""))
    ([ settingsRow Ids.signersButton "Hardware wallets and keys" "person.2" (signersSummary m.multisig) (.signer .openSigners)
     , settingsRow Ids.multisigAccountsButton "Multisig accounts" "person.3" (if count == 0 then "" else s!"{count}")
         (.home .openMultisigAccounts) ] ++
     -- on the networks that offer them
     (if m.settings.network.offersLocks then
        [settingsRow Ids.locksButton "Quantum-safe locks" "lock.shield" (locksSummary m.locks) (.lock .openLocks)]
      else []))

/-- The profiles kept on this device for the network, the open one marked, the others opened by a tap; a
name for the open one, and a way to add one more. -/
def walletRows (m : Model) : List H :=
  (m.wallets.map fun w =>
      if w.slot == m.slot then
        .identified (Ids.walletRow w.id) (.row [Html.symbol "checkmark.circle" (body w.label), .spacer, Html.tone .secondary (body "Open")])
      else
        .identified (Ids.walletRow w.id) (Html.symbol "circle" (.button w.label .plain (some (.settings (.selectWallet w.slot)))))) ++
  [ .identified Ids.renameWalletButton (Html.symbol "pencil" (.button "Rename this profile" .plain (some (.settings .openRename))))
  , .identified Ids.addWalletButton (Html.symbol "plus.circle" (.button "Add a profile" .plain (some (.settings .addWallet)))) ]

def walletsText : String :=
  "A profile is one key and what it holds: its own balance, payments, contacts and backup, and the multisig accounts its key is in. Every profile on this device is kept up to date, the ones not open too."

/-- Settings → Profiles. Shown once a profile is open. -/
def walletsSection (m : Model) : List H :=
  if m.walletID.isNone then [] else [.section "Profiles" walletsText (walletRows m)]

/-- The home's list of profiles (its name of the open one, tapped). -/
def walletsSheet (m : Model) (inner : List H) : H :=
  formSheet "Profiles" (some .closeSheet) [closeBar "Done"] [.section "" walletsText (walletRows m)] inner

/-- "Rename this profile": its name, here and on the person's other devices. -/
def renameWalletSheet (m : Model) (inner : List H) : H :=
  let canSave := !m.renameBusy && !m.renameDraft.trimAscii.isEmpty
  formSheet "Rename this profile" (if m.renameBusy then none else some .closeSheet) []
    [ .section "" "The name shows here and on your other devices with this profile."
        ([ .identified Ids.renameWalletField
             (.input .plain "" "Phone, Savings…" m.renameDraft (fun s => .settings (.setRenameDraft s)) (some (.settings .saveRename))) ] ++
         (match m.renameError with | some e => [body e] | none => []))
    , .section "" ""
        [ .identified Ids.saveWalletNameButton (.button "Save" .primary (if canSave then some (.settings .saveRename) else none))
        , .button "Cancel" .plain (if m.renameBusy then none else some .closeSheet) ] ] inner

def settingsSections (m : Model) : List H :=
  let s := m.settings
  [.section "" "System follows your phone's light and dark setting." [.identified Ids.appearancePicker
    (.picker "Appearance" (Appearance.all.map (·.label)) (Appearance.all.idxOf s.appearance) (fun i => .settings (.setAppearance i)))]] ++
  [networkSection m] ++ walletsSection m ++ [securitySection m, backupSection m] ++
  [.section "About" ""
    ([.identified Ids.appVersion (.labeled "Version" (m.appVersion.getD "Unknown")), .labeled "Wallet ID" (m.walletID.getD "—")] ++
     [navLink "Design papers" (some (.settings .openPapers)) (symbol := "doc.text"),
      .identified Ids.zcashBenchLink (navLink "Zcash speed test" (some (.settings .openZcashBench)) (symbol := "speedometer"))])] ++
  (if m.walletID.isSome then
    [.section "Danger zone" s!"Removes {m.walletLabel} ({m.walletID.getD ""}), this device's {s.network.name} profile that is open, so you can create or import another. The key is deleted from this device; restore it from your iCloud backup or a backup file that includes the recovery phrase, or the money is gone. People you added stay on this phone, and block headers are kept, so the next wallet does not re-sync the chain."
      [.button "Delete wallet from this device" .destructive (some (.settings .askDelete))]] else [])

/-- `DesignPapersView` and `DesignPaperView`. The pages are the HTML files the site serves, bundled
with the app (`<name>.html` in the bundle's resources). -/
def papersSheet (m : Model) (inner : List H) : H :=
  match m.paper.bind (papers[·]?) with
  | some (resource, title, _) =>
    .sheet title (some .closeSheet)
      ([.toolbar [Html.symbol "chevron.backward" (.button "Design papers" .plain (some (.settings .closePaper)))] .leading,
        .toolbar [.button "Done" .primary (some .closeSheet)] .confirm,
        .page s!"{resource}.html"] ++ inner)
  | none =>
    formSheet "Design papers" (some .closeSheet) [closeBar "Done"]
      (papers.zipIdx.map fun ((_, title, blurb), i) =>
          .col [navLink title (some (.settings (.openPaper i))), caption blurb]) inner

/-- Settings → About → "Zcash speed test". Winnow is to hold Zcash's shielded pool with a prover and a block
scanner written in Lean, and whether that is fast enough is a question about each phone. This runs the
arithmetic they will rest on (`PastaBench.run`: checked first against plain arithmetic, then timed) and shows
what it prints, for the person to copy and send. It uses no key and no network. -/
def zcashBenchText (m : Model) : String := "\n".intercalate m.zcashBench.lines.toList

def zcashBenchSheet (m : Model) (inner : List H) : H :=
  let b := m.zcashBench
  formSheet "Zcash speed test" (some .closeSheet) [closeBar "Done"]
    ([.section "" "Times the arithmetic that Zcash's shielded payments will need, on this device. It uses no key and no network, and nothing is sent anywhere. It takes a minute or two, on every core, and warms the phone: run it plugged in, out of Low Power Mode, and keep Winnow open until it ends."
        [.identified Ids.zcashBenchRun
          (.button (if b.running then "Running…" else if b.finished.isSome then "Run again" else "Run") .plain
            (if b.running then none else some (.settings .runZcashBench)))]] ++
     (match b.finished with
      | some ok =>
        [.section (if ok then "Finished" else "A check failed") (if ok then "Copy the results and send them to whoever asked you to run this." else "A check of the arithmetic failed on this device, so nothing was timed. Copy what is below and send it.")
          [.identified Ids.zcashBenchCopy
            (.button (if m.copied == some "zcash.bench" then "Copied" else "Copy results") .plain
              (some (.copy "zcash.bench" (zcashBenchText m))))]]
      | none => []) ++
     (if b.lines.isEmpty then [] else
        [.identified Ids.zcashBenchLines (.section "Results" "" (b.lines.toList.map fun line => literal line))])) inner

/-- `ReadSideDocumentView`. -/
def readSideSheet (inner : List H) : H :=
  .sheet "The Read Side" (some .closeSheet) ([closeBar "Done", .page "read-side.html"] ++ inner)

end WinnowApp
