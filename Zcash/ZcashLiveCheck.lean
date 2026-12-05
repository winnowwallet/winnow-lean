import WinnowZcash

/-! # zcash-live-check: read-only verification against live Zaino / lightwalletd servers

    zcash-live-check [testnet] [primaryUrl [secondaryUrl]]

Defaults to `NetworkParams.mainnet.defaultServers` (or `testnet` if requested). Queries
`GetLightdInfo`, `GetLatestBlock`, `GetBlockRange` (last 3 blocks with strict height and `prevHash`
continuity), `GetTreeState` at the tip, `GetSubtreeRoots` (1 Ironwood/Orchard root), and runs
`crossCheckTip` across two distinct endpoints. Read-only; never submits transactions or holds keys. -/

open Winnow Winnow.Zcash Winnow.Zcash.Net Winnow.Zcash.IO
open Winnow.Net (displayHex)
open Winnow.IO (NetM)

def step {α} (what : String) (x : NetM α) : IO α := do
  match ← x.attempt with
  | .ok a => return a
  | .error e => throw (IO.userError s!"{what}: {e.description}")

def checkLive (params : NetworkParams) (primaryUrl secondaryUrl : String) : IO Unit := do
  IO.println s!"Primary:   {primaryUrl} ({params.network.name})"
  IO.println s!"Secondary: {secondaryUrl} ({params.network.name})"
  let primary ← match ZainoClient.new params primaryUrl curlHttp2Post (requireTls := true) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"primary config: {e.description}")
  let secondary ← match ZainoClient.new params secondaryUrl curlHttp2Post (requireTls := true) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"secondary config: {e.description}")

  let t0 ← IO.monoMsNow
  let xc ← step "crossCheckTip" (crossCheckTip primary secondary)
  let elapsed := (← IO.monoMsNow) - t0
  IO.println s!"  crossCheckTip ok in {elapsed} ms: common height {xc.commonHeight}, hash {displayHex xc.commonHash}"
  IO.println s!"  primary:   {xc.primaryInfo.vendor} {xc.primaryInfo.version} ({xc.primaryInfo.zcashdSubversion}), branch {xc.primaryInfo.consensusBranchId}, tip {xc.primaryTip.height}"
  IO.println s!"  secondary: {xc.secondaryInfo.vendor} {xc.secondaryInfo.version} ({xc.secondaryInfo.zcashdSubversion}), branch {xc.secondaryInfo.consensusBranchId}, tip {xc.secondaryTip.height}"

  let startH := if xc.commonHeight ≥ 2 then xc.commonHeight - 2 else 0
  let blocks ← step "getBlockRange" (primary.getBlockRange startH xc.commonHeight)
  IO.println s!"  getBlockRange {startH}..{xc.commonHeight}: {blocks.size} contiguous blocks verified"

  let ts ← step "getTreeState" (primary.getTreeState { height := xc.commonHeight })
  IO.println s!"  getTreeState({ts.height}): network={ts.network}, sapling={ts.saplingTree.length} hex chars, orchard={ts.orchardTree.length} hex chars, ironwood={ts.ironwoodTree.length} hex chars"

  let roots ← step "getSubtreeRoots" (primary.getSubtreeRoots { startIndex := 0, shieldedProtocol := .orchard, maxEntries := 1 })
  IO.println s!"  getSubtreeRoots(orchard, max=1): {roots.size} root(s)"

def main (args : List String) : IO UInt32 := do
  let testnet := args.contains "testnet"
  let params := if testnet then NetworkParams.testnet else NetworkParams.mainnet
  let urls := args.filter (· != "testnet")
  let (primaryUrl, secondaryUrl) ← match urls with
    | [u1, u2] => pure (u1, u2)
    | [u1] =>
      let u2 := (params.defaultServers.find? (· != u1)).getD u1
      pure (u1, u2)
    | _ =>
      if h : params.defaultServers.size ≥ 2 then
        pure (params.defaultServers[0], params.defaultServers[1])
      else
        IO.eprintln "zcash-live-check: need at least 2 server URLs"
        return 2
  discard <| IO.asTask (prio := .dedicated) do
    IO.sleep 45_000
    IO.eprintln "zcash-live-check: timed out after 45 seconds"
    (IO.Process.exit 2 : IO Unit)
  try
    checkLive params primaryUrl secondaryUrl
    IO.println "zcash-live-check: ok"
    IO.Process.exit 0
  catch e =>
    IO.eprintln s!"zcash-live-check: FAILED: {e}"
    IO.Process.exit 1
