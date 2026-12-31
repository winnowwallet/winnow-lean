import Winnow.Net.UInt256
import Winnow.Net.Params
import Winnow.Net.Header
import Std.Data.HashMap

/-! # The header chain (`Network/Headers/HeaderChain.swift`)

The Swift `HeaderChain` is an actor owning a file. Here it is a value: `connect` returns the next chain,
what the batch did, and the storage writes the I/O layer must apply in order (`StorageWrite`). The device
clock (`now`) is an argument.

Validated per header, as in Swift: linkage, compact bits → target ≤ powLimit, SHA256d(header) ≤ target,
the timestamp at most two hours past `now` and later than the median time of the eleven headers under it,
and the required difficulty (every `difficultyAdjustmentInterval` blocks; bounded to ≤ 4× easier when a
checkpoint hides the period start). A chain held from below the network's checkpoint must pass through it:
the header at its height is the checkpoint, so everything under it is the real chain, and a filter scan waits
(`proven`) until the chain has reached it. Fork choice is cumulative work over a whole branch: a replacement
must carry strictly more, and a branch a peer is still sending is held (`Branch`, `syncBranchStep`) and
compared when the peer has no more, never one batch of it at a time.

Left for the I/O layer (`sync(using:)`): the getheaders loop against a peer (described at `syncStep`),
reading the file (size-capped at `maximumHeaderFileBytes` before and after reading) and writing it
(atomic rewrite, or payload-then-count append with `synchronize()` between). -/

namespace Winnow.Net

inductive HeaderChainError where
  | doesNotConnect
  | invalidTarget (height : UInt32)
  | targetAbovePowLimit (height : UInt32)
  | insufficientProofOfWork (height : UInt32)
  | unexpectedDifficulty (height : UInt32)
  | timestampTooFarInFuture (height : UInt32)
  | reorgWithoutMoreWork
  | storageCorrupt (reason : String)
  | storageUnavailable (reason : String)
  | badPeerResponse (reason : String)
  | startMismatch (stored wanted : UInt32)
  /-- A header at the checkpoint's height that is not the checkpoint. -/
  | checkpointMismatch (height : UInt32)
  /-- A branch that would replace headers below a checkpoint the chain already holds. -/
  | forkBelowCheckpoint (height : UInt32)
  /-- A header dated at or before the median time of the eleven under it. -/
  | timestampNotAfterMedianTime (height : UInt32)
  deriving Repr, BEq, Inhabited

def HeaderChainError.name : HeaderChainError → String
  | .doesNotConnect => "doesNotConnect"
  | .invalidTarget _ => "invalidTarget"
  | .targetAbovePowLimit _ => "targetAbovePowLimit"
  | .insufficientProofOfWork _ => "insufficientProofOfWork"
  | .unexpectedDifficulty _ => "unexpectedDifficulty"
  | .timestampTooFarInFuture _ => "timestampTooFarInFuture"
  | .reorgWithoutMoreWork => "reorgWithoutMoreWork"
  | .storageCorrupt _ => "storageCorrupt"
  | .storageUnavailable _ => "storageUnavailable"
  | .badPeerResponse _ => "badPeerResponse"
  | .startMismatch .. => "startMismatch"
  | .checkpointMismatch _ => "checkpointMismatch"
  | .forkBelowCheckpoint _ => "forkBelowCheckpoint"
  | .timestampNotAfterMedianTime _ => "timestampNotAfterMedianTime"

/-- Where a fresh chain begins. -/
inductive ChainStart where
  | genesis | checkpoint
  deriving BEq, Inhabited, Repr

/-- `Start.forWallet`: the checkpoint is a speed decision, never a correctness one — a wallet whose
history begins below it starts at genesis. -/
def ChainStart.forWallet (birthday : Option UInt32) (checkpoint : Option Checkpoint) (verifyFromGenesis : Bool) : ChainStart :=
  if verifyFromGenesis then .genesis
  else match checkpoint with
    | none => .genesis
    | some c => match birthday with
      | none => .checkpoint
      | some b => if b ≥ c.height then .checkpoint else .genesis

/-- What one batch of headers did. -/
structure ConnectOutcome where
  appended : Nat
  forkHeight : Option UInt32 := none
  disconnectedHeaders : Nat := 0
  deriving BEq, Inhabited, Repr

/-- What a whole sync did (the lowest fork height of any swap). -/
structure SyncOutcome where
  connected : Nat := 0
  minForkHeight : Option UInt32 := none
  disconnectedHeaders : Nat := 0
  staleSiblings : Nat := 0
  deriving BEq, Inhabited, Repr

def SyncOutcome.absorb (o : SyncOutcome) (b : ConnectOutcome) : SyncOutcome :=
  let o := { o with connected := o.connected + b.appended, disconnectedHeaders := o.disconnectedHeaders + b.disconnectedHeaders }
  match b.forkHeight with
  | none => o
  | some f => { o with minForkHeight := some (match o.minForkHeight with | some m => min m f | none => f) }

/-- A write to the header file, in the order the Swift code performs them. -/
inductive StorageWrite where
  /-- Atomic rewrite of the whole file. -/
  | replace (bytes : ByteArray)
  /-- Append: write `payload` at `offset`, truncate (or zero-extend) to `length`, then write `count` at `countOffset`. -/
  | append (offset : Nat) (payload : ByteArray) (length : Nat) (countOffset : Nat) (count : ByteArray)
  deriving Inhabited

structure HeaderChain where
  params : NetworkParams
  /-- Main chain; element 0 is at `baseHeight`. -/
  headers : Array BlockHeader
  /-- Cumulative work aligned with `headers` (element 0 carries everything up to it). -/
  chainwork : Array UInt256
  baseHeight : UInt32
  /-- Whether a storage file backs the chain (Swift's `storageURL != nil`). -/
  storage : Bool := false
  /-- Headers the file currently claims. -/
  persistedCount : Nat := 0
  deriving Inhabited

namespace HeaderChain

def maxHeadersPerRequest : Nat := 2_000
def maximumFutureDrift : UInt32 := 2 * 60 * 60
def maxReplayedBatches : Nat := 4
def maximumHeaderFileBytes : Nat := 256 * 1_024 * 1_024
def formatMarker : UInt32 := 0xFFFFFFFF
def formatVersion : UInt32 := 1

def genesisHeader (p : NetworkParams) : BlockHeader :=
  BlockHeader.mk' 1 (ByteArray.mk (Array.replicate 32 0)) p.genesisMerkleRoot p.genesisTime p.genesisBits p.genesisNonce

def tip (c : HeaderChain) : BlockHeader := c.headers.back!
def tipHash (c : HeaderChain) : ByteArray := c.tip.hash
def height (c : HeaderChain) : UInt32 := c.baseHeight + (c.headers.size - 1).toUInt32
def startHeight (c : HeaderChain) : UInt32 := c.baseHeight

def header? (c : HeaderChain) (height : UInt32) : Option BlockHeader :=
  if height < c.baseHeight then none else c.headers[(height - c.baseHeight).toNat]?

def blockHash? (c : HeaderChain) (height : UInt32) : Option ByteArray := (c.header? height).map (·.hash)

/-- getheaders locator: ten heights step 1, then doubling steps, ending at the first header held. -/
def blockLocator (c : HeaderChain) : Array ByteArray := Id.run do
  let mut locator : Array ByteArray := #[]
  let mut step := 1
  let mut index := c.headers.size - 1
  while index > 0 do
    locator := locator.push c.headers[index]!.hash
    if locator.size ≥ 10 then step := step * 2
    index := if index ≥ step then index - step else 0
  return locator.push c.headers[0]!.hash

/-! ## The checkpoint -/

/-- The checkpoint this chain must pass through: the network's, for a chain held from below it. A chain held
from the checkpoint starts on it, and a network without one has nothing to pass. -/
def pinnedCheckpoint? (c : HeaderChain) : Option Checkpoint :=
  match c.params.checkpoint with
  | some cp => if c.baseHeight < cp.height then some cp else none
  | none => none

/-- The header at the checkpoint's height must be the checkpoint. Every header commits to its parent, so a
chain that passes through it is the real chain everywhere under it, whatever work another claims. -/
def requireCheckpoint (c : HeaderChain) (h : BlockHeader) (height : UInt32) : Except HeaderChainError Unit :=
  match c.pinnedCheckpoint? with
  | some cp => if height == cp.height && h.serialized != cp.header then .error (.checkpointMismatch height) else .ok ()
  | none => .ok ()

/-- Whether the chain is known to be the real one: it starts on the checkpoint, or holds it, or the network has
none. A chain held from genesis that has not yet reached the checkpoint is not, and no filter is scanned on it:
a peer can make such a chain cheaply, and the wallet's history is never read from one. -/
def proven (c : HeaderChain) : Bool :=
  match c.pinnedCheckpoint? with
  | none => true
  | some cp => match c.header? cp.height with
    | some h => h.serialized == cp.header
    | none => false

/-! ## Proof-of-work rules -/

/-- Target and block work for `bits` (they depend on nothing else). -/
def targetAndWork (bits : UInt32) (p : NetworkParams) (height : UInt32) : Except HeaderChainError (UInt256 × UInt256) := do
  let some target := UInt256.target bits | throw (.invalidTarget height)
  if !(target ≤ UInt256.ofLittleEndian p.powLimit) then throw (.targetAbovePowLimit height)
  let some work := UInt256.blockWork target | throw (.invalidTarget height)
  return (target, work)

/-- Validates one header's proof of work; returns its work. -/
def checkedWork (h : BlockHeader) (p : NetworkParams) (height : UInt32) : Except HeaderChainError UInt256 := do
  let (target, work) ← targetAndWork h.bits p height
  if !(UInt256.ofLittleEndian h.hash ≤ target) then throw (.insufficientProofOfWork height)
  return work

/-- Core's CalculateNextWorkRequired (regtest: fixed). `none`: the period's first header is unavailable.
Every test node is regtest, so crypto-test's `mainnetRetargets` is what runs the arithmetic. -/
def expectedBits (height : UInt32) (previous : BlockHeader) (periodFirst : Option BlockHeader) (p : NetworkParams) :
    Except HeaderChainError (Option UInt32) := do
  if p.noRetargeting || height % p.difficultyAdjustmentInterval != 0 then return some previous.bits
  let some first := periodFirst | return none
  let some target := UInt256.target previous.bits | throw (.invalidTarget (height - 1))
  let timespan : Int := p.powTargetTimespan.toNat
  let raw : Int := (previous.time.toNat : Int) - (first.time.toNat : Int)
  let elapsed := Min.min (Max.max raw (timespan / 4)) (timespan * 4)
  let adjusted := (target.multiplied elapsed.toNat.toUInt32).quotientAndRemainder (UInt256.ofUInt64 timespan.toNat.toUInt64) |>.1
  return some (min adjusted (UInt256.ofLittleEndian p.powLimit)).compact

/-- The one adjustment a mid-period checkpoint cannot verify exactly: at most 4× easier, never past powLimit
(crypto-test's `retargetRules`). -/
def requireBoundedAdjustment (h previous : BlockHeader) (p : NetworkParams) (height : UInt32) : Except HeaderChainError Unit := do
  let (some target, some previousTarget) := (UInt256.target h.bits, UInt256.target previous.bits)
    | throw (.invalidTarget height)
  let ceiling := min (previousTarget.multiplied 4) (UInt256.ofLittleEndian p.powLimit)
  if !(target ≤ ceiling) then throw (.unexpectedDifficulty height)

/-- The required difficulty; `preceding i` is the header at index `i` of the branch being checked. -/
def requireDifficulty (h : BlockHeader) (height baseHeight : UInt32) (p : NetworkParams)
    (preceding : Nat → BlockHeader) : Except HeaderChainError Unit := do
  if height ≤ baseHeight then return
  let interval := p.difficultyAdjustmentInterval
  let firstIndex : Int := (height.toNat : Int) - interval.toNat - baseHeight.toNat
  let first := if height % interval == 0 && firstIndex ≥ 0 then some (preceding firstIndex.toNat) else none
  let previous := preceding ((height - baseHeight).toNat - 1)
  match ← expectedBits height previous first p with
  | some expected => if h.bits != expected then throw (.unexpectedDifficulty height)
  | none => requireBoundedAdjustment h previous p height

/-- Core's future-drift rule (the limit wraps like Swift's `&+`). -/
def requireTimestamp (h : BlockHeader) (height now : UInt32) : Except HeaderChainError Unit :=
  if h.time > now + maximumFutureDrift then .error (.timestampTooFarInFuture height) else .ok ()

/-- How many headers under one Core's median time past reads. -/
def medianTimeSpan : Nat := 11

/-- Core's median time past for the header at index `i` of a branch held from index 0: the median of the times
of the (at most) eleven headers under it; `none` for index 0, which has none held. -/
def medianTimePast (preceding : Nat → BlockHeader) (i : Nat) : Option UInt32 :=
  if i == 0 then none else
  let n := min medianTimeSpan i
  let times := ((List.range n).map fun k => (preceding (i - 1 - k)).time).toArray.qsort (· < ·)
  times[n / 2]?

/-- Core's `time-too-old`: a header must be later than the median time of those under it. Without it a chain
can date the start of every period back and the end forward, and so make each period's difficulty 4× easier. -/
def requireMedianTime (h : BlockHeader) (height : UInt32) (preceding : Nat → BlockHeader) (i : Nat) :
    Except HeaderChainError Unit :=
  match medianTimePast preceding i with
  | some median => if h.time ≤ median then .error (.timestampNotAfterMedianTime height) else .ok ()
  | none => .ok ()

/-! ## Persistence (file layout) -/

/-- Bytes before the first header: a bare count at genesis, marker + version + base + work + count otherwise. -/
def prefixSize (c : HeaderChain) : Nat := if c.baseHeight == 0 then 4 else 4 + 4 + 4 + 32 + 4
def countOffset (c : HeaderChain) : Nat := if c.baseHeight == 0 then 0 else 4 + 4 + 4 + 32

def fileBytes (c : HeaderChain) : ByteArray := Id.run do
  let mut data :=
    if c.baseHeight == 0 then u32LE c.headers.size.toUInt32
    else u32LE formatMarker ++ u32LE formatVersion ++ u32LE c.baseHeight ++ c.chainwork[0]!.bigEndianData ++
      u32LE c.headers.size.toUInt32
  for h in c.headers do data := data ++ h.serialized
  return data

def persist (c : HeaderChain) : HeaderChain × Array StorageWrite :=
  if !c.storage then (c, #[]) else ({ c with persistedCount := c.headers.size }, #[.replace c.fileBytes])

/-- Writes only the headers appended since the last save (payload first, then the count); a full
rewrite when the file is not in the state that assumes. -/
def persistAppended (c : HeaderChain) (oldCount : Nat) : HeaderChain × Array StorageWrite :=
  if !c.storage then (c, #[])
  else if !(oldCount == c.persistedCount && oldCount > 0) then c.persist
  else
    let payload := (c.headers.extract oldCount c.headers.size).foldl (fun d h => d ++ h.serialized) .empty
    ({ c with persistedCount := c.headers.size },
     #[.append (c.prefixSize + oldCount * 80) payload (c.prefixSize + c.headers.size * 80) c.countOffset
        (u32LE c.headers.size.toUInt32)])

/-- The file's prefix: (baseHeight, baseWork, count, prefix size). -/
def parsePrefix (data : @& ByteArray) : Except HeaderChainError (UInt32 × UInt256 × UInt32 × Nat) := do
  if data.size < 4 then throw (.storageCorrupt "bad length")
  let s := ByteSpan.whole data
  let first := s.getU32LE data 0
  if first != formatMarker then return (0, UInt256.zero, first, 4)
  if data.size < 8 || s.getU32LE data 4 != formatVersion then
    throw (.storageCorrupt "unsupported header-file version")
  if data.size < 48 then throw (.storageCorrupt "truncated header-file prefix")
  return (s.getU32LE data 8, UInt256.ofBigEndianSpan data (s.slice 12 32), s.getU32LE data 44, 48)

/-- Reads a header file: every header is proof-of-work, lineage and difficulty checked; a file longer
than its count (an interrupted append) is read up to the count. -/
def load (data : ByteArray) (p : NetworkParams) : Except HeaderChainError (Array BlockHeader × Array UInt256 × UInt32) := do
  if data.size > maximumHeaderFileBytes then
    throw (.storageCorrupt s!"header file is {data.size} bytes, above the {maximumHeaderFileBytes}-byte limit")
  let (baseHeight, baseWork, count, pre) ← parsePrefix data
  if data.size < pre + count.toNat * 80 then throw (.storageCorrupt "bad length")
  let genesis := genesisHeader p
  let whole := ByteSpan.whole data
  let mut loaded : Array BlockHeader := Array.mkEmpty count.toNat
  let mut works : Array UInt256 := Array.mkEmpty count.toNat
  let mut work := UInt256.zero
  let mut prevHash : ByteArray := .empty
  let mut cache : Std.HashMap UInt32 (UInt256 × UInt256) := {}
  for index in [0:count.toNat] do
    let off : USize := (pre + index * 80).toUSize
    let hdrSpan := whole.slice off 80
    let height := baseHeight + index.toUInt32
    let bits := hdrSpan.getU32LE data 72
    let (target, blockWork) ← match cache[bits]? with
      | some tw => pure tw
      | none => targetAndWork bits p height
    cache := cache.insert bits (target, blockWork)
    let hdrHash := sha256dSpan data hdrSpan
    if !(UInt256.ofLittleEndian hdrHash ≤ target) then throw (.insufficientProofOfWork height)
    let prevSpan := hdrSpan.slice 4 32
    let previousHash ←
      if index > 0 then
        if !ByteSpan.eqBytes data prevSpan prevHash (ByteSpan.whole prevHash) then
          throw (.storageCorrupt s!"broken linkage at {height}")
        else
          pure prevHash
      else
        pure (prevSpan.toByteArray data)
    let h : BlockHeader := {
      version := (hdrSpan.getU32LE data 0).toInt32
      previousHash
      merkleRoot := (hdrSpan.slice 36 32).toByteArray data
      time := hdrSpan.getU32LE data 68
      bits
      nonce := hdrSpan.getU32LE data 76
      hash := hdrHash
    }
    work := if index == 0 && baseHeight > 0 then baseWork else work + blockWork
    if baseHeight == 0 && index == 0 && !(h == genesis) then throw (.storageCorrupt "genesis mismatch")
    let soFar := loaded
    requireDifficulty h height baseHeight p fun i => soFar[i]!
    prevHash := hdrHash
    loaded := loaded.push h
    works := works.push work
  return (loaded, works, baseHeight)

/-- A stored chain answers one question — "starting where?"; a genesis-rooted file is always accepted. -/
def checkStoredStart (storedBase : UInt32) (headers : Array BlockHeader) (wanted : Option Checkpoint) :
    Except HeaderChainError Unit := do
  if storedBase == 0 then return
  let some w := wanted | throw (.startMismatch storedBase 0)
  if !(storedBase == w.height && (headers[0]?.map (·.serialized == w.header) |>.getD false)) then
    throw (.startMismatch storedBase w.height)

/-- `HeaderChain.init`: from the stored file's bytes when one exists, else the checkpoint or genesis.
(A stored file of zero headers is refused here; Swift accepts it and then traps on the first `tip`.) -/
def create (p : NetworkParams) (stored : Option ByteArray) (start : ChainStart := .genesis) (storage : Bool := stored.isSome) :
    Except HeaderChainError HeaderChain := do
  let checkpoint := if start == .checkpoint then p.checkpoint else none
  match stored with
  | some data =>
    let (headers, chainwork, baseHeight) ← load data p
    checkStoredStart baseHeight headers checkpoint
    if headers.isEmpty then throw (.storageCorrupt "empty header file")
    let c : HeaderChain := { params := p, headers, chainwork, baseHeight, storage, persistedCount := headers.size }
    -- a chain kept by a build that did not check the checkpoint, and that went past it on another header
    if let some cp := c.pinnedCheckpoint? then
      if let some h := c.header? cp.height then
        if h.serialized != cp.header then throw (.checkpointMismatch cp.height)
    return c
  | none =>
    match checkpoint with
    | some c =>
      let header ← match BlockHeader.decode c.header with
        | .ok h => pure h
        | .error _ => throw (.storageCorrupt "checkpoint header")
      let _ ← checkedWork header p c.height
      return { params := p, headers := #[header], chainwork := #[UInt256.ofBigEndian c.chainwork],
               baseHeight := c.height, storage }
    | none =>
      let genesis := genesisHeader p
      let work ← checkedWork genesis p 0
      return { params := p, headers := #[genesis], chainwork := #[work], baseHeight := 0, storage }

/-! ## Connecting headers -/

/-- Index of the header with this hash: the tip, or found through its child's `previousHash`. -/
def indexOf? (c : HeaderChain) (hash : ByteArray) : Option Nat := Id.run do
  if hash == c.tipHash then return some (c.headers.size - 1)
  let mut i := c.headers.size
  while i > 0 do
    i := i - 1
    if c.headers[i]!.previousHash == hash then
      return if i > 0 then some (i - 1) else none
  return none

/-- The checks every new header passes, at `height`, as the header at index `i` of the branch `preceding` reads
(index 0 is the chain's `baseHeight`). -/
def requireHeader (c : HeaderChain) (h : BlockHeader) (height : UInt32) (now : UInt32) (preceding : Nat → BlockHeader)
    (i : Nat) : Except HeaderChainError UInt256 := do
  let work ← checkedWork h c.params height
  requireTimestamp h height now
  requireMedianTime h height preceding i
  requireDifficulty h height c.baseHeight c.params preceding
  c.requireCheckpoint h height
  return work

def appendToTip (c : HeaderChain) (newHeaders : Array BlockHeader) (now : UInt32) :
    Except HeaderChainError (HeaderChain × ConnectOutcome × Array StorageWrite) := do
  let mut previous := c.tip
  let mut work := c.chainwork.back!
  let mut appended : Array BlockHeader := #[]
  let mut appendedWork : Array UInt256 := #[]
  for h in newHeaders do
    let i := c.headers.size + appended.size
    let height := c.baseHeight + i.toUInt32
    if !(h.previousHash == previous.hash) then throw .doesNotConnect
    let soFar := appended
    work := work + (← c.requireHeader h height now
      (fun j => if j < c.headers.size then c.headers[j]! else soFar[j - c.headers.size]!) i)
    appended := appended.push h
    appendedWork := appendedWork.push work
    previous := h
  let c' := { c with headers := c.headers ++ appended, chainwork := c.chainwork ++ appendedWork }
  let (c'', writes) := c'.persistAppended (c'.headers.size - appended.size)
  return (c'', { appended := newHeaders.size }, writes)

/-- A branch being put together: the chain's own headers through the one it forks from (`forkIndex`), then the
branch's, with their cumulative work. `over` is the tip it was begun against: a chain that has moved since
makes it stale. -/
structure Branch where
  forkIndex : Nat
  headers : Array BlockHeader
  chainwork : Array UInt256
  over : ByteArray
  deriving Inhabited

def Branch.tip (b : Branch) : BlockHeader := b.headers.back!

/-- A branch forking after the header at `forkIndex`. One that would replace a header at or below a checkpoint
the chain already holds is refused: that part of the chain is proven. -/
def startBranch (c : HeaderChain) (forkIndex : Nat) : Except HeaderChainError Branch := do
  let firstReplaced := c.baseHeight + (forkIndex + 1).toUInt32
  if let some cp := c.pinnedCheckpoint? then
    if c.proven && firstReplaced ≤ cp.height then throw (.forkBelowCheckpoint firstReplaced)
  return { forkIndex, headers := c.headers.extract 0 (forkIndex + 1), chainwork := c.chainwork.extract 0 (forkIndex + 1),
           over := c.tipHash }

/-- `newHeaders` added to the branch, each checked as on the chain itself. -/
def stage (c : HeaderChain) (b : Branch) (newHeaders : Array BlockHeader) (now : UInt32) : Except HeaderChainError Branch := do
  let mut staged := b.headers
  let mut stagedWork := b.chainwork
  for h in newHeaders do
    let i := staged.size
    let height := c.baseHeight + i.toUInt32
    if !(h.previousHash == staged.back!.hash) then throw .doesNotConnect
    let soFar := staged
    let work ← c.requireHeader h height now (fun j => soFar[j]!) i
    staged := staged.push h
    stagedWork := stagedWork.push (stagedWork.back! + work)
  return { b with headers := staged, chainwork := stagedWork }

/-- The branch in place of the chain's headers after its fork, when it carries strictly more work. -/
def adopt (c : HeaderChain) (b : Branch) : Except HeaderChainError (HeaderChain × ConnectOutcome × Array StorageWrite) := do
  if b.forkIndex < c.headers.size - 1 && b.chainwork.back! ≤ c.chainwork.back! then throw .reorgWithoutMoreWork
  let disconnected := c.headers.size - 1 - b.forkIndex
  let (c', writes) := { c with headers := b.headers, chainwork := b.chainwork }.persist
  return (c', { appended := b.headers.size - 1 - b.forkIndex,
                forkHeight := if disconnected > 0 then some (c.baseHeight + b.forkIndex.toUInt32) else none,
                disconnectedHeaders := disconnected }, writes)

def replaceBranch (c : HeaderChain) (newHeaders : Array BlockHeader) (forkHeight now : UInt32) :
    Except HeaderChainError (HeaderChain × ConnectOutcome × Array StorageWrite) := do
  let b ← c.stage (← c.startBranch (forkHeight - c.baseHeight).toNat) newHeaders now
  c.adopt b

/-- Where a batch goes on the chain: the index after the header it builds on, and the batch without the
headers already held at its front. `none`: every header of it is held. -/
def locate (c : HeaderChain) (newHeaders : Array BlockHeader) : Except HeaderChainError (Option (Nat × Array BlockHeader)) := do
  let some first := newHeaders[0]? | return none
  let some parent := c.indexOf? first.previousHash | throw .doesNotConnect
  let mut nextIndex := parent + 1
  let mut skip := 0
  while skip < newHeaders.size && nextIndex < c.headers.size && newHeaders[skip]! == c.headers[nextIndex]! do
    skip := skip + 1
    nextIndex := nextIndex + 1
  if skip == newHeaders.size then return none
  return some (nextIndex, newHeaders.extract skip newHeaders.size)

/-- Connects a batch from a peer: it must build on a header already held (an earlier one means a
reorg, accepted only with strictly more work). Known headers at the front are skipped. -/
def connect (c : HeaderChain) (newHeaders : Array BlockHeader) (now : UInt32) :
    Except HeaderChainError (HeaderChain × ConnectOutcome × Array StorageWrite) := do
  let some (nextIndex, rest) ← c.locate newHeaders | return (c, { appended := 0 }, #[])
  if nextIndex == c.headers.size then c.appendToTip rest now
  else c.replaceBranch rest (c.baseHeight + (nextIndex - 1).toUInt32) now

/-- One reply of the sync loop (`connectSyncReply`): connect it, and say whether it answered nothing
(only known headers, a racing one-header announcement that does not connect — within the replay
budget — or a losing sibling of the tip). -/
def connectSyncReply (c : HeaderChain) (batch : Array BlockHeader) (replays : Nat) (outcome : SyncOutcome) (now : UInt32) :
    Except HeaderChainError (HeaderChain × SyncOutcome × Bool × Array StorageWrite) :=
  match c.connect batch now with
  | .ok (c', connected, writes) => .ok (c', outcome.absorb connected, connected.appended == 0, writes)
  | .error .doesNotConnect =>
    if batch.size == 1 then
      if replays < maxReplayedBatches then .ok (c, outcome, true, #[]) else .error .doesNotConnect
    else .error .doesNotConnect
  | .error .reorgWithoutMoreWork =>
    if batch.size == 1 && batch[0]!.previousHash == c.tip.previousHash then
      .ok (c, { outcome with staleSiblings := outcome.staleSiblings + 1 }, true, #[])
    else .error .reorgWithoutMoreWork
  | .error e => .error e

/-- What the sync loop does with a reply (`sync(using:timeout:)`, whose requests are I/O): send
`getheaders(locator: blockLocator)`, expect `headers` (anything else: `badPeerResponse "expected headers"`);
an empty batch ends the sync; a reply that answered nothing counts a replay and asks again until more
than `maxReplayedBatches`; a batch shorter than `maxHeadersPerRequest` ends it. `none`: continue. -/
def syncStep (c : HeaderChain) (batch : Array BlockHeader) (replays : Nat) (outcome : SyncOutcome) (now : UInt32) :
    Except HeaderChainError (HeaderChain × SyncOutcome × Nat × Bool × Array StorageWrite) := do
  if batch.isEmpty then return (c, outcome, replays, true, #[])
  let (c', o, answeredNothing, writes) ← c.connectSyncReply batch replays outcome now
  if answeredNothing then
    let r := replays + 1
    return (c', o, r, r > maxReplayedBatches, writes)
  return (c', o, replays, batch.size < maxHeadersPerRequest, writes)

/-- What a reply did in a sync that may be putting a branch together. -/
inductive BranchStep where
  /-- A branch with no more work than the chain yet, of which the peer has more: ask from its tip. -/
  | pending (b : Branch)
  /-- `syncStep`'s answer: the chain, the outcome, the replays, whether the sync is over, the writes. -/
  | stepped (c : HeaderChain) (outcome : SyncOutcome) (replays : Nat) (finished : Bool) (writes : Array StorageWrite)
  deriving Inhabited

/-- The most headers a branch may run past the chain's own before it is compared as it stands. A branch with
more work never needs to be longer than the chain by more than this: work only grows with height. -/
def branchSlack : Nat := maxHeadersPerRequest

/-- `syncStep`, with fork choice over a whole branch. A full batch that forks onto a branch with no more work
than the chain *so far* is not refused: the peer has more of it (`pending`), and the loop asks from the
branch's tip. The branch is compared once, by its total work (`adopt`), when the peer's answer is short or
empty, or when the branch has run `branchSlack` headers past the chain and is still not heavier. Comparing a
batch at a time let a cheap fork from genesis stand for good: the real chain's first 2,000 headers carry less
work than a long fake chain, so the peer that offered them was refused, and so was every honest peer after it.
A branch begun against a tip that has moved since is dropped, and the next request starts again. -/
def syncBranchStep (c : HeaderChain) (pending : Option Branch) (batch : Array BlockHeader) (replays : Nat)
    (outcome : SyncOutcome) (now : UInt32) : Except HeaderChainError BranchStep := do
  let full := batch.size == maxHeadersPerRequest
  match pending with
  | none =>
    match c.syncStep batch replays outcome now with
    | .ok (c', o, r, finished, writes) => return .stepped c' o r finished writes
    | .error .reorgWithoutMoreWork =>
      if !full then throw .reorgWithoutMoreWork
      let some (nextIndex, rest) ← c.locate batch | throw .reorgWithoutMoreWork
      return .pending (← c.stage (← c.startBranch (nextIndex - 1)) rest now)
    | .error e => throw e
  | some b =>
    if b.over != c.tipHash then return .stepped c outcome replays false #[]
    let b' ← if batch.isEmpty then pure b else c.stage b batch now
    if full && b'.chainwork.back! ≤ c.chainwork.back! && b'.headers.size ≤ c.headers.size + branchSlack then
      return .pending b'
    let (c', connected, writes) ← c.adopt b'
    return .stepped c' (outcome.absorb connected) replays (!full) writes

end HeaderChain
end Winnow.Net
