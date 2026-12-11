import Winnow.Shrincs.Hash

/-! # BIP SHRINCS Winternitz one-time signature schemes (WOTS-TW and WOTS+C)

- WOTS-TW (stateless SLH-DSA path): checksummed 35-chain Winternitz OTS.
- WOTS+C (stateful FXMSS path): constant-sum 32-chain Winternitz OTS with deterministic
  lowest-valid 16-bit counter grinding (`WOTS_C_CONSTANT_SUM = 240`).

`chainIterLoop` is written via tail-recursive structural recursion on `Nat` so chain
iteration compositionality (`start → mid → stop = start → stop`) is directly provable. -/

namespace Winnow.Shrincs

/-- Iterates `step j node` for `j = start, start + 1, ..., start + steps - 1`. -/
def chainIterSteps (step : UInt32 → ByteArray → ByteArray) (node : ByteArray) (start : UInt32) :
    Nat → ByteArray
  | 0 => node
  | k + 1 => chainIterSteps step (step start node) (start + 1) k

/-- Iterates `step j node` for `j ∈ [start, stop)`. Returns `node` unchanged if `stop ≤ start`. -/
def chainIterLoop (step : UInt32 → ByteArray → ByteArray) (node : ByteArray) (start stop : UInt32) :
    ByteArray :=
  if start < stop then
    chainIterSteps step node start (stop.toNat - start.toNat)
  else
    node

/-! ## WOTS-TW (stateless path) -/

/-- WOTS-TW chain iteration using a precomputed `SeedMidstate`. -/
def wotsTwChainIterWith (seed : SeedMidstate) (node : ByteArray) (start stop : UInt32)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex chainIndex : UInt32) : ByteArray :=
  chainIterLoop
    (fun j acc => FWith seed (.wotsTw { height := layer, index := treeAddress, keypairIndex, chainIndex, hashIndex := j }) acc)
    node start stop

/-- WOTS-TW hash chain iteration (`wots_tw_chain_iter`). -/
def wotsTwChainIter (node : ByteArray) (start stop : UInt32) (pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex chainIndex : UInt32) : ByteArray :=
  wotsTwChainIterWith (SeedMidstate.ofPkSeed pkSeed) node start stop layer treeAddress keypairIndex chainIndex

/-- Maps a 16-byte message to `WOTS_TW_CHAIN_COUNT` (35) base-16 chain indexes with checksum. -/
def wotsTwMessageToIndexes (message : ByteArray) : Array Nat := Id.run do
  let msgIndexes := base2b message WOTS_TW_CHAIN_BITS WOTS_TW_CHAIN_COUNT1
  let mut sum := 0
  for idx in msgIndexes do sum := sum + idx
  let checksum := WOTS_TW_CHECKSUM_MAX - sum
  let mut out := Array.emptyWithCapacity WOTS_TW_CHAIN_COUNT
  for idx in msgIndexes do out := out.push idx
  let mask := (1 <<< WOTS_TW_CHAIN_BITS) - 1
  for j in [0:WOTS_TW_CHAIN_COUNT2] do
    let shift := WOTS_TW_CHAIN_BITS * (WOTS_TW_CHAIN_COUNT2 - 1 - j)
    out := out.push ((checksum >>> shift) &&& mask)
  return out

/-- WOTS-TW public key generation using a precomputed `SeedMidstate`. -/
def wotsTwPubkeyGenWith (seed : SeedMidstate) (skSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray := Id.run do
  let maxStep : UInt32 := ((1 <<< WOTS_TW_CHAIN_BITS) - 1).toUInt32
  let mut tips := ByteArray.emptyWithCapacity WOTS_TW_CHAINS_SIZE
  for i in [0:WOTS_TW_CHAIN_COUNT] do
    let ci := i.toUInt32
    let sk := PRFWith seed skSeed (.wotsTw { height := layer, index := treeAddress, keypairIndex, chainIndex := ci })
    let tip := wotsTwChainIterWith seed sk 0 maxStep layer treeAddress keypairIndex ci
    tips := tips ++ tip
  return T_slWith seed { height := layer, index := treeAddress, keypairIndex } tips

/-- WOTS-TW public key generation (`wots_tw_pubkey_gen`). -/
def wotsTwPubkeyGen (skSeed pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  wotsTwPubkeyGenWith (SeedMidstate.ofPkSeed pkSeed) skSeed layer treeAddress keypairIndex

/-- WOTS-TW signing using a precomputed `SeedMidstate`. -/
def wotsTwSignWith (seed : SeedMidstate) (message skSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray := Id.run do
  let indexes := wotsTwMessageToIndexes message
  let mut sig := ByteArray.emptyWithCapacity WOTS_TW_CHAINS_SIZE
  for i in [0:WOTS_TW_CHAIN_COUNT] do
    let ci := i.toUInt32
    let stop := (indexes[i]?.getD 0).toUInt32
    let sk := PRFWith seed skSeed (.wotsTw { height := layer, index := treeAddress, keypairIndex, chainIndex := ci })
    let elem := wotsTwChainIterWith seed sk 0 stop layer treeAddress keypairIndex ci
    sig := sig ++ elem
  return sig

/-- WOTS-TW signing (`wots_tw_sign`). -/
def wotsTwSign (message skSeed pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  wotsTwSignWith (SeedMidstate.ofPkSeed pkSeed) message skSeed layer treeAddress keypairIndex

/-- WOTS-TW public key recovery from signature using a precomputed `SeedMidstate`. -/
def wotsTwPubkeyFromSigWith (seed : SeedMidstate) (signature message : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray := Id.run do
  let indexes := wotsTwMessageToIndexes message
  let maxStep : UInt32 := ((1 <<< WOTS_TW_CHAIN_BITS) - 1).toUInt32
  let mut tips := ByteArray.emptyWithCapacity WOTS_TW_CHAINS_SIZE
  for i in [0:WOTS_TW_CHAIN_COUNT] do
    let ci := i.toUInt32
    let start := (indexes[i]?.getD 0).toUInt32
    let elem := signature.extract (i * 16) ((i + 1) * 16)
    let tip := wotsTwChainIterWith seed elem start maxStep layer treeAddress keypairIndex ci
    tips := tips ++ tip
  return T_slWith seed { height := layer, index := treeAddress, keypairIndex } tips

/-- WOTS-TW verification / public key recovery (`wots_tw_pubkey_from_sig`). -/
def wotsTwPubkeyFromSig (signature message pkSeed : ByteArray)
    (layer : UInt8) (treeAddress : UInt64) (keypairIndex : UInt32) : ByteArray :=
  wotsTwPubkeyFromSigWith (SeedMidstate.ofPkSeed pkSeed) signature message layer treeAddress keypairIndex

/-! ## WOTS+C (stateful path) -/

/-- WOTS+C chain iteration using a precomputed `SeedMidstate`. -/
def wotsCChainIterWith (seed : SeedMidstate) (node : ByteArray) (start stop : UInt32)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (chainIndex : UInt32) : ByteArray :=
  chainIterLoop
    (fun j acc => FWith seed (.wotsC { height := nodeHeight, index := nodeIndex, chainIndex, hashIndex := j }) acc)
    node start stop

/-- WOTS+C hash chain iteration (`wots_c_chain_iter`). -/
def wotsCChainIter (node : ByteArray) (start stop : UInt32) (pkSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (chainIndex : UInt32) : ByteArray :=
  wotsCChainIterWith (SeedMidstate.ofPkSeed pkSeed) node start stop nodeHeight nodeIndex chainIndex

/-- Evaluates grinding `counter` and returns its constant-sum chain index array if valid (`wots_c_map_digest`). -/
def wotsCMapDigestWith (seed : SeedMidstate) (messageDigest : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (counter : UInt16) : Option (Array Nat) :=
  let hashed := H_grindWith seed { height := nodeHeight, index := nodeIndex } messageDigest counter
  let indexes := base2b hashed WOTS_C_CHAIN_BITS WOTS_C_CHAIN_COUNT
  let sum := indexes.foldl (· + ·) 0
  if sum == WOTS_C_CONSTANT_SUM then some indexes else none

/-- WOTS+C digest map (`wots_c_map_digest`). -/
def wotsCMapDigest (pkSeed messageDigest : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (counter : UInt16) : Option (Array Nat) :=
  wotsCMapDigestWith (SeedMidstate.ofPkSeed pkSeed) messageDigest nodeHeight nodeIndex counter

/-- Grinds counters `0..65535` in ascending order, returning the lowest valid counter and index set. -/
def wotsCGrindToConstantSumWith (seed : SeedMidstate) (messageDigest : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) : Except ShrincsError (UInt16 × Array Nat) := Id.run do
  for i in [0:65536] do
    let c := i.toUInt16
    if let some indexes := wotsCMapDigestWith seed messageDigest nodeHeight nodeIndex c then
      return .ok (c, indexes)
  return .error .wotsCGrindExhausted

/-- WOTS+C grinding function (`wots_c_grind_to_constant_sum`). -/
def wotsCGrindToConstantSum (pkSeed messageDigest : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) : Except ShrincsError (UInt16 × Array Nat) :=
  wotsCGrindToConstantSumWith (SeedMidstate.ofPkSeed pkSeed) messageDigest nodeHeight nodeIndex

/-- WOTS+C public key generation using a precomputed `SeedMidstate`. -/
def wotsCPubkeyGenWith (seed : SeedMidstate) (skSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (treeShape treeDepth : UInt8) : ByteArray := Id.run do
  let maxStep : UInt32 := ((1 <<< WOTS_C_CHAIN_BITS) - 1).toUInt32
  let mut tips := ByteArray.emptyWithCapacity WOTS_C_CHAINS_SIZE
  for i in [0:WOTS_C_CHAIN_COUNT] do
    let ci := i.toUInt32
    let sk := PRFWith seed skSeed (.wotsC {
      height := nodeHeight, index := nodeIndex, treeShape, treeDepth, chainIndex := ci
    })
    let tip := wotsCChainIterWith seed sk 0 maxStep nodeHeight nodeIndex ci
    tips := tips ++ tip
  return T_sfWith seed { height := nodeHeight, index := nodeIndex } tips

/-- WOTS+C public key generation (`wots_c_pubkey_gen`). -/
def wotsCPubkeyGen (skSeed pkSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (treeShape treeDepth : UInt8) : ByteArray :=
  wotsCPubkeyGenWith (SeedMidstate.ofPkSeed pkSeed) skSeed nodeHeight nodeIndex treeShape treeDepth

/-- WOTS+C signing using a precomputed `SeedMidstate`. -/
def wotsCSignWith (seed : SeedMidstate) (messageDigest skSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (treeShape treeDepth : UInt8) :
    Except ShrincsError ByteArray := do
  let (counter, indexes) ← wotsCGrindToConstantSumWith seed messageDigest nodeHeight nodeIndex
  let mut sig := pushU16BE (ByteArray.emptyWithCapacity (2 + WOTS_C_CHAINS_SIZE)) counter
  for i in [0:WOTS_C_CHAIN_COUNT] do
    let ci := i.toUInt32
    let stop := (indexes[i]?.getD 0).toUInt32
    let sk := PRFWith seed skSeed (.wotsC {
      height := nodeHeight, index := nodeIndex, treeShape, treeDepth, chainIndex := ci
    })
    let elem := wotsCChainIterWith seed sk 0 stop nodeHeight nodeIndex ci
    sig := sig ++ elem
  return sig

/-- WOTS+C signing (`wots_c_sign`). -/
def wotsCSign (messageDigest skSeed pkSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) (treeShape treeDepth : UInt8) :
    Except ShrincsError ByteArray :=
  wotsCSignWith (SeedMidstate.ofPkSeed pkSeed) messageDigest skSeed nodeHeight nodeIndex treeShape treeDepth

/-- WOTS+C public key recovery from signature using a precomputed `SeedMidstate`. -/
def wotsCPubkeyFromSigWith (seed : SeedMidstate) (signature messageDigest : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) : Option ByteArray := Id.run do
  if signature.size != 2 + WOTS_C_CHAINS_SIZE then return none
  let counter := (fromBytesBE (signature.extract 0 2)).toUInt16
  let some indexes := wotsCMapDigestWith seed messageDigest nodeHeight nodeIndex counter
    | return none
  let maxStep : UInt32 := ((1 <<< WOTS_C_CHAIN_BITS) - 1).toUInt32
  let mut tips := ByteArray.emptyWithCapacity WOTS_C_CHAINS_SIZE
  for i in [0:WOTS_C_CHAIN_COUNT] do
    let ci := i.toUInt32
    let start := (indexes[i]?.getD 0).toUInt32
    let elem := signature.extract (2 + i * 16) (2 + (i + 1) * 16)
    let tip := wotsCChainIterWith seed elem start maxStep nodeHeight nodeIndex ci
    tips := tips ++ tip
  return some (T_sfWith seed { height := nodeHeight, index := nodeIndex } tips)

/-- WOTS+C verification / public key recovery (`wots_c_pubkey_from_sig`). -/
def wotsCPubkeyFromSig (signature messageDigest pkSeed : ByteArray)
    (nodeHeight : UInt8) (nodeIndex : UInt64) : Option ByteArray :=
  wotsCPubkeyFromSigWith (SeedMidstate.ofPkSeed pkSeed) signature messageDigest nodeHeight nodeIndex

end Winnow.Shrincs
