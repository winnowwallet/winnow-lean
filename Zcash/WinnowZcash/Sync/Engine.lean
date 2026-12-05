import Winnow.IO.Base
import WinnowZcash.IO.Zaino
import WinnowZcash.Sync.Types
import WinnowZcash.Sync.Store

/-! # Zcash Zaino compact-block sync engine

Implements:
* Server selection, failover across `NetworkParams.defaultServers`, and `ServerPolicy` cross-checking
  (fail-closed on hash / `consensusBranchId` / tip-skew disagreement; warn-and-proceed when secondary is
  unreachable).
* Consensus upgrade interlock against `NetworkParams.upgrades`.
* Initial / birthday tree-state seeding via `GetTreeState` (decoding display-order `TreeState.hash` to
  wire order and validating against `GetBlock`).
* Chunked `GetBlockRange` forward sync with `onBatch`, rolling `BlockAnchor` window (`maxReorgDepth`),
  reorg rollback via `onRollback` (fail-closed on deep reorg beyond anchor window), and atomic persistence
  via `Sync.Store`.
* Decoy-batched memo fetch (`fetchTxWithDecoys`) shuffling `k + 1` `GetTransaction` requests. -/

namespace Winnow.Zcash.Sync

open Winnow Winnow.IO Winnow.Net Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO

/-- Configuration and callbacks for one `Engine.sync` run. -/
structure SyncConfig where
  params : NetworkParams := NetworkParams.mainnet
  post : GrpcPost
  gateways : PeerGatewayConfiguration := {}
  requireTls : Bool := false
  batchSize : Nat := 500
  maxTipSkew : Nat := 2
  storePath : Option System.FilePath := none
  onBatch : Array CompactBlock → IO Unit := fun _ => pure ()
  onRollback : UInt64 → IO Unit := fun _ => pure ()

namespace Engine

private def liftIO {α} (act : IO α) : NetM α := act

private def isCrossCheckFailClosed (e : NetError) : Bool :=
  match e with
  | .other msg =>
    msg == "empty consensusBranchId from server" ||
    msg == "cross-check servers must share the same Zcash network" ||
    msg.startsWith "cross-check requires two distinct servers" ||
    msg.startsWith "consensusBranchId mismatch:" ||
    msg.startsWith "tip height skew " ||
    msg.startsWith "tip hash mismatch at height " ||
    msg.startsWith "primary returned height " ||
    msg.startsWith "secondary returned height " ||
    msg.startsWith "chain mismatch:" ||
    msg.startsWith "invalid tip block hash length " ||
    msg.startsWith "invalid compact block hash length "
  | _ => false

private def connectServer (cfg : SyncConfig) (url : String) :
    NetM (ZainoClient × LightdInfo × BlockID) := do
  let client ← match ZainoClient.new cfg.params url cfg.post cfg.gateways cfg.requireTls with
    | .ok c => pure c
    | .error e => throw e
  let info ← client.getLightdInfo
  let tip ← client.getLatestBlock
  return (client, info, tip)

private def selectPrimaryAndCrossCheck (cfg : SyncConfig) (state : SyncState) :
    NetM (ZainoClient × LightdInfo × BlockID × CrossCheckOutcome) := do
  let policy := state.serverPolicy cfg.maxTipSkew
  if let some url := policy.customServer then
    let (primary, info, tip) ← connectServer cfg url
    return (primary, info, tip, .skippedCustomServer)
  if cfg.params.defaultServers.isEmpty then
    throw (.other s!"no default Zaino servers configured for {cfg.params.network.name}")
  let mut primaryOpt : Option (ZainoClient × LightdInfo × BlockID) := none
  let mut lastPrimaryErr : Option NetError := none
  for url in cfg.params.defaultServers do
    match ← (connectServer cfg url).attempt with
    | .ok res =>
      primaryOpt := some res
      break
    | .error e =>
      lastPrimaryErr := some e
  let some (primary, primaryInfo, primaryTip) := primaryOpt
    | throw (lastPrimaryErr.getD (.other "no reachable Zaino server"))
  if !policy.effectiveCrossCheck then
    return (primary, primaryInfo, primaryTip, .disabled)
  let mut secondaries : Array ZainoClient := #[]
  for url in cfg.params.defaultServers do
    if let .ok sec := ZainoClient.new cfg.params url cfg.post cfg.gateways cfg.requireTls then
      if sec.baseUrl != primary.baseUrl && !(secondaries.any (fun s => s.baseUrl == sec.baseUrl)) then
        secondaries := secondaries.push sec
  if secondaries.isEmpty then
    return (primary, primaryInfo, primaryTip, .warnSecondaryUnreachable "no distinct secondary server configured")
  let mut lastUnreachable : Option String := none
  for sec in secondaries do
    match ← (crossCheckTip primary sec policy.maxTipSkew).attempt with
    | .ok xc =>
      return (primary, xc.primaryInfo, xc.primaryTip, .verified xc.commonHeight xc.commonHash)
    | .error e =>
      if isCrossCheckFailClosed e then
        throw e
      lastUnreachable := some e.description
  return (primary, primaryInfo, primaryTip, .warnSecondaryUnreachable (lastUnreachable.getD "secondary server unreachable"))

private def checkUpgradeInterlock (params : NetworkParams) (info : LightdInfo) (tipHeight : UInt64) :
    Option String :=
  let branchLower := info.consensusBranchId.toLower
  let known := !branchLower.isEmpty &&
    params.upgrades.any (fun u => u.upgrade.branchIdHex.toLower == branchLower)
  if known then none
  else some s!"unknown consensusBranchId '{info.consensusBranchId}' at height {tipHeight}; wallet upgrade required"

private def persistIfConfigured (cfg : SyncConfig) (state : SyncState) : NetM Unit := do
  if let some path := cfg.storePath then
    liftIO (Store.save path state)

private def initializeFromTreeState (cfg : SyncConfig) (primary : ZainoClient)
    (primaryTip : BlockID) (state : SyncState) : NetM SyncState := do
  let initHeight : UInt64 :=
    if state.birthdayHeight > 0 then max state.birthdayHeight cfg.params.ironwoodActivationHeight
    else primaryTip.height
  if initHeight == 0 then
    throw (.other "cannot initialize sync at height 0")
  if initHeight > primaryTip.height then
    throw (.other s!"birthday height {initHeight} exceeds primary tip height {primaryTip.height}")
  let ts ← primary.getTreeState { height := initHeight }
  if ts.height != initHeight then
    throw (.other s!"tree state height mismatch: expected {initHeight}, got {ts.height}")
  let some tsHash := SyncState.parseTreeStateHash? ts.hash
    | throw (.other s!"invalid TreeState.hash '{ts.hash}' at height {initHeight}")
  let blk ← primary.getBlock { height := initHeight }
  if blk.height != initHeight then
    throw (.other s!"GetBlock height mismatch: expected {initHeight}, got {blk.height}")
  if blk.hash != tsHash then
    throw (.other s!"TreeState.hash at height {initHeight} disagrees with GetBlock hash")
  if blk.prevHash.size != 32 then
    throw (.other s!"invalid prevHash length {blk.prevHash.size} at height {initHeight}")
  let anchor : BlockAnchor := {
    height := initHeight
    hash := tsHash
    prevHash := blk.prevHash
    time := blk.time
  }
  let nextState : SyncState := {
    state with
    birthdayTreeState := some ts
    syncedHeight := initHeight
    syncedHash := tsHash
    anchors := #[anchor]
  }
  persistIfConfigured cfg nextState
  return nextState

/-- Walks backward through `state.anchors` querying `primary.getBlock` to locate the most recent
common ancestor. Fails closed if no anchor in the window matches. -/
private def rollbackToCommonAncestor (primary : ZainoClient) (state : SyncState)
    (primaryTipHeight : UInt64) (triggerPrevMismatch : Bool) : NetM (SyncState × UInt64) := do
  let n := state.anchors.size
  let rec walk : (idx : Nat) → idx ≤ n → NetM (SyncState × UInt64)
    | 0, _ =>
      throw (.other s!"deep reorg beyond anchor window (syncedHeight {state.syncedHeight}, anchors {n}); manual resync required")
    | i + 1, hBound => do
      have hi : i < state.anchors.size := by omega
      let anchor := state.anchors[i]'hi
      if anchor.height > primaryTipHeight then
        walk i (by omega)
      else
        let blk ← primary.getBlock { height := anchor.height }
        if blk.height == anchor.height && blk.hash == anchor.hash then
          if triggerPrevMismatch && anchor.height == state.syncedHeight then
            throw (.other s!"inconsistent server at height {anchor.height}: block matches anchor but child prevHash disagrees")
          let truncated := state.anchors.extract 0 (i + 1)
          let rolled : SyncState := {
            state with
            syncedHeight := anchor.height
            syncedHash := anchor.hash
            anchors := truncated
          }
          return (rolled, anchor.height)
        else
          walk i (by omega)
  walk n (Nat.le_refl n)

/-- Executes one compact-block sync pass from `initialState` to the primary server's tip.
Fail-closed cross-check and deep-reorg errors leave `initialState` and any persisted store untouched. -/
def sync (cfg : SyncConfig) (initialState : SyncState) : NetM SyncReport := do
  if cfg.batchSize == 0 then
    throw (.other "sync batchSize must be > 0")
  if let .error err := Store.validate initialState (some cfg.params.network) then
    throw (.other s!"invalid initial SyncState: {err}")
  let (primary, primaryInfo, primaryTip, crossCheck) ← selectPrimaryAndCrossCheck cfg initialState
  if let some msg := checkUpgradeInterlock cfg.params primaryInfo primaryTip.height then
    return {
      startHeight := initialState.syncedHeight
      endHeight := initialState.syncedHeight
      blocksProcessed := 0
      reorgsHandled := 0
      rollbackTo := none
      crossCheck
      upgradeRequired := some msg
      state := initialState
    }
  let mut state := initialState
  if state.syncedHeight == 0 then
    state ← initializeFromTreeState cfg primary primaryTip state
  let mut reorgsHandled : Nat := 0
  let mut rollbackTo : Option UInt64 := none
  let mut blocksProcessed : Nat := 0
  let mut firstSyncedHeight : Option UInt64 := none
  let mut lastSyncedHeight : UInt64 := state.syncedHeight
  -- Handle a tip shrinkage or same-height fork at `state.syncedHeight` before forward range fetch.
  if state.syncedHeight > primaryTip.height ||
     (state.syncedHeight == primaryTip.height && primaryTip.hash != state.syncedHash) then
    let (rolled, commonHeight) ← rollbackToCommonAncestor primary state primaryTip.height false
    state := rolled
    reorgsHandled := reorgsHandled + 1
    rollbackTo := some commonHeight
    liftIO (cfg.onRollback commonHeight)
    persistIfConfigured cfg state
  let chunk := min cfg.batchSize primary.maxBlockRange
  let maxLoops := (if primaryTip.height ≥ state.syncedHeight then (primaryTip.height - state.syncedHeight).toNat else 0) +
    SyncState.maxReorgDepth + 16
  let mut loops := 0
  while state.syncedHeight < primaryTip.height do
    if loops ≥ maxLoops then
      throw (.other "sync loop exceeded maximum iterations")
    loops := loops + 1
    let nextHeight := state.syncedHeight + 1
    let batchEnd := (min primaryTip.height.toNat (nextHeight.toNat + chunk - 1)).toUInt64
    let blocks ← primary.getBlockRange nextHeight batchEnd
    match blocks[0]? with
    | none =>
      throw (.other s!"empty GetBlockRange response for {nextHeight}..{batchEnd}")
    | some first =>
      if first.prevHash.size != 32 then
        throw (.other s!"invalid prevHash length {first.prevHash.size} at height {first.height}")
      if first.prevHash != state.syncedHash then
        let (rolled, commonHeight) ← rollbackToCommonAncestor primary state primaryTip.height true
        state := rolled
        reorgsHandled := reorgsHandled + 1
        rollbackTo := some (match rollbackTo with | none => commonHeight | some prev => min prev commonHeight)
        liftIO (cfg.onRollback commonHeight)
        persistIfConfigured cfg state
      else
        let batchAnchors := blocks.map BlockAnchor.ofCompactBlock
        let nextAnchors := SyncState.trimAnchors (state.anchors ++ batchAnchors)
        match blocks.back? with
        | none => throw (.other "empty block batch")
        | some last =>
          if firstSyncedHeight.isNone then
            firstSyncedHeight := some first.height
          lastSyncedHeight := last.height
          blocksProcessed := blocksProcessed + blocks.size
          state := {
            state with
            syncedHeight := last.height
            syncedHash := last.hash
            anchors := nextAnchors
          }
          liftIO (cfg.onBatch blocks)
          persistIfConfigured cfg state
  let startHeight := firstSyncedHeight.getD state.syncedHeight
  let endHeight := if blocksProcessed > 0 then lastSyncedHeight else state.syncedHeight
  return {
    startHeight
    endHeight
    blocksProcessed
    reorgsHandled
    rollbackTo
    crossCheck
    upgradeRequired := none
    state
  }

/-- Loads `SyncState` from `cfg.storePath` (or creates an initial state for `cfg.params.network`
and `birthdayHeight`) and runs `Engine.sync`. -/
def syncFromStore (cfg : SyncConfig) (birthdayHeight : UInt64 := 0) : NetM SyncReport := do
  let loaded ← match cfg.storePath with
    | some path => liftIO (Store.load? path (some cfg.params.network))
    | none => pure none
  let initial : SyncState := loaded.getD {
    network := cfg.params.network
    birthdayHeight
  }
  sync cfg initial

/-- Fetches a full transaction for memo decryption, batched with up to `decoyCount` deduplicated
32-byte decoy txids in cryptographically shuffled order (`Winnow.IO.shuffle`). Decoy RPC errors are
ignored; only a failure fetching `targetTxid` fails the call. -/
def fetchTxWithDecoys (client : ZainoClient) (targetTxid : ByteArray)
    (candidateDecoys : Array ByteArray) (decoyCount : Nat := 10) : NetM RawTransaction := do
  if targetTxid.size != 32 then
    throw (.other s!"invalid target txid length {targetTxid.size}, expected 32")
  let mut decoys : Array ByteArray := Array.mkEmpty (min decoyCount candidateDecoys.size)
  for d in candidateDecoys do
    if decoys.size ≥ decoyCount then
      break
    if d.size == 32 && d != targetTxid && !decoys.contains d then
      decoys := decoys.push d
  let batch := decoys.push targetTxid
  let shuffled ← liftIO (Winnow.IO.shuffle batch)
  let mut targetRes : Option (Except NetError RawTransaction) := none
  for txid in shuffled do
    let res ← (client.getTransaction { hash := txid }).attempt
    if txid == targetTxid then
      targetRes := some res
  match targetRes with
  | some (.ok rawTx) => return rawTx
  | some (.error e) => throw e
  | none => throw (.other "target txid missing from shuffled decoy batch")

end Engine

end Winnow.Zcash.Sync
