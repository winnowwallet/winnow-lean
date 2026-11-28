import TestKit.Stitch

/-! # Calls a fuzzer can chain: one wallet, and the chain and mempool it lives beside

A wallet's coins are a function of two things outside it: the blocks of the chain as it now is, and the
transactions every mempool has. `Model` keeps both, the way a node would, and each call here changes the model
and the wallet together: a block that pays the wallet, a send, a fee bump, a block that takes a pending send, a
block that takes another spend of the same coin, a reorganisation, a block that brings back what one took away.

After every call the wallet is held to the model (`audit`):

* the coins it counts are exactly the outputs to its scripts, among the transactions in the chain and those in
  the mempool that could be in the next block, that nothing in the chain or the mempool spends, each at its
  block's height, or 0 for the mempool;
* a coin it holds back for a pending spend is held for a transaction the mempool has;
* every pending send it lists is in the mempool;
* a transaction in a block is listed at that block's height, one in the mempool as pending;
* its state written and read back is the same state.

What a reorganisation leaves in the mempool is the wallet's own rule (`HistoryLedger.rewind`): a transaction
that spent a coin of the wallet is back in every mempool that saw it, and a transaction that only paid the
wallet is gone until a block has it again. The model follows that rule and holds the wallet to its consequences. -/

namespace TestKit.Stitch
open Winnow Winnow.Keys

/-- A transaction with its id, which is a hash and is asked for often. -/
structure Known where
  txid : ByteArray
  tx : Transaction
  deriving Inhabited

def Known.of (tx : Transaction) : Known := { txid := tx.txid, tx }
def Known.spends (k : Known) (txid : ByteArray) (vout : UInt32) : Bool :=
  k.tx.inputs.any fun i => i.previousOutput.txid == txid && i.previousOutput.vout == vout
/-- Whether `k` spends any output of `parent`. -/
def Known.spendsFrom (k : Known) (parent : Known) : Bool := k.tx.inputs.any (·.previousOutput.txid == parent.txid)
/-- Whether two transactions spend one coin. -/
def Known.conflictsWith (k other : Known) : Bool :=
  k.txid != other.txid && k.tx.inputs.any fun i => other.spends i.previousOutput.txid i.previousOutput.vout

structure Model where
  /-- The height of the chain's last block. -/
  tip : UInt32
  /-- The highest the chain has been. The wallet forgets a spent coin `Wallet.spentCoinHorizon` blocks after
  the block that spent it, so a reorganisation is held to that depth below this: a deeper one is not a chain
  the wallet claims to follow. -/
  highest : UInt32 := 0
  /-- The blocks that hold something of the wallet's, oldest first. -/
  blocks : Array (UInt32 × Array Known) := #[]
  /-- What every mempool has: the wallet's sends no block has taken, and whatever spent a coin of the wallet in
  a block a reorganisation took away. A transaction comes after the ones it spends from. -/
  pending : Array Known := #[]
  /-- What a reorganisation took away that only paid the wallet. -/
  dropped : Array Known := #[]
  /-- The wallet's own sends that no block has ever had, each with the position of its change output. Of such
  a send the wallet counts the change and nothing else (`Wallet.commit`): a payment to one of its own addresses
  is not a coin until a block has it. Once a block has had it, a reorganisation puts it back in the mempool
  with every output of the wallet's counted (`Wallet.rewindCoins`). -/
  fresh : Array (ByteArray × Option UInt32) := #[]
  /-- Transactions a reorganisation put back in the mempool after taking away a coin they spent. The wallet's
  rule (`Wallet.standingRepended`): the outputs of such a transaction are no coins of the wallet's until a
  block has the transaction again, even once a block has its coin again. -/
  waiting : Array ByteArray := #[]
  /-- Every transaction there has been, for what an input spends. -/
  everything : Array Known := #[]
  /-- Tells one outside transaction from the next. -/
  salt : UInt32 := 0

/-- A wallet and the world it is in. The wallet keeps its state behind a reference, and so does this. -/
structure Sim where
  wallet : Wallet
  model : IO.Ref Model

def askW {α} (x : WM α) : CM α := do
  match ← liftM (m := IO) x.run with | .ok a => pure a | .error e => refuse e.name

def owedW {α} (what : String) (x : WM α) : CM α := do
  match ← liftM (m := IO) x.run with | .ok a => pure a | .error e => broken s!"{what}: {e.name}"

def outside : ByteArray := ByteArray.mk (#[0x51, 0x20] ++ Array.replicate 32 0x99)

/-- `k` and everything in `among` that spends from it, directly or through another. -/
partial def withDescendants (among : Array Known) (roots : Array Known) : Array Known :=
  let more := among.filter fun k => !roots.any (·.txid == k.txid) && roots.any k.spendsFrom
  if more.isEmpty then roots else withDescendants among (roots ++ more)

/-- The mempool once `confirmed` are in a block: without them, without whatever spends a coin one of them
spends, and without what spent from those. -/
def Model.without (m : Model) (confirmed : Array Known) : Array Known :=
  let rest := m.pending.filter fun p => !confirmed.any (·.txid == p.txid)
  let losers := withDescendants rest (rest.filter fun p => confirmed.any p.conflictsWith)
  rest.filter fun p => !losers.any (·.txid == p.txid)

def blockOf (height : UInt32) (txs : Array Known) : Net.BlockMatch :=
  let root := sha256 (txs.foldl (fun b k => b ++ k.txid) (u32LE height))
  let header := Net.BlockHeader.mk' 2 (ByteArray.mk (Array.replicate 32 0)) root (1_700_000_000 + height) 0x207F_FFFF 0
  let block : Net.Block := { header, transactions := txs.map (·.tx) }
  { height, blockHash := block.hash, block }

/-! ## The wallet held to the model -/

/-- The mempool's transactions that could be in the next block: every coin one spends is in the chain, or is
the output of another that could. One that spent a coin a reorganisation took away waits for that coin, and
until a block has the coin again its own outputs are nobody's. -/
def Model.standing (m : Model) : Array Known := Id.run do
  let inChain (txid : ByteArray) : Bool := m.blocks.any (·.2.any (·.txid == txid))
  let mut standing := m.pending
  for _ in [0:m.pending.size] do
    let next := standing.filter fun k => k.tx.inputs.all fun i =>
      let parent := i.previousOutput.txid
      -- a parent the model never saw is money from outside, which is there
      inChain parent || standing.any (·.txid == parent) || !m.everything.any (·.txid == parent)
    if next.size == standing.size then break
    standing := next
  return standing

/-- The coins the chain and the mempool give the wallet: (txid, vout, amount, height). An output counts when its
transaction is in the chain or could be in the next block; it is spent when anything in the chain or the
mempool spends it, a transaction that is waiting included (the wallet holds a coin back for it). -/
def Model.coins (m : Model) (owned : ByteArray → Bool) : Array (ByteArray × UInt32 × Int64 × UInt32) := Id.run do
  let confirmed : Array (UInt32 × Known) := m.blocks.flatMap fun (h, txs) => txs.map (h, ·)
  let all := confirmed ++ m.pending.map (0, ·)
  let mut coins := #[]
  for (height, k) in confirmed ++ (m.standing.filter fun k => !m.waiting.contains k.txid).map (0, ·) do
    for h : vout in [0:k.tx.outputs.size] do
      let output := k.tx.outputs[vout]
      let counted := match m.fresh.find? (·.1 == k.txid) with
        | some (_, change) => height != 0 || change == some vout.toUInt32
        | none => true
      if counted && owned output.scriptPubKey && !all.any (fun (_, other) => other.spends k.txid vout.toUInt32) then
        coins := coins.push (k.txid, vout.toUInt32, output.value, height)
  return coins

def audit (sim : Sim) (after : String) : CM Unit := do
  let m ← sim.model.get
  let state ← sim.wallet.state
  let scripts ← owedW s!"after {after}: the scripts the wallet watches" sim.wallet.watchScripts
  let expected := m.coins scripts.contains
  let held := state.utxos.map fun u => (u.txid, u.vout, u.amount, u.height)
  must (state.allUtxos.all fun u => (state.allUtxos.filter fun v => v.txid == u.txid && v.vout == u.vout).size == 1)
    s!"after {after}: the wallet lists one coin twice"
  let show_ (c : ByteArray × UInt32 × Int64 × UInt32) : String :=
    let place := if m.pending.any (·.txid == c.1) then "in the mempool"
      else if m.blocks.any (·.2.any (·.txid == c.1)) then "in a block"
      else if m.dropped.any (·.txid == c.1) then "taken away by a reorganisation"
      else if m.everything.any (·.txid == c.1) then "replaced or beaten by another spend"
      else "unknown to the model"
    s!"output {c.2.1} of {(hex c.1).take 16}…, {c.2.2.1} sats, at height {c.2.2.2}; its transaction is {place}"
  for coin in expected do
    let (txid, vout, amount, height) := coin
    match held.find? fun (t, v, _, _) => t == txid && v == vout with
    | none => brokenWith s!"after {after}: the wallet does not count a coin the chain and the mempool give it" (show_ coin)
    | some (_, _, a, h) =>
      unless a == amount do
        brokenWith s!"after {after}: the wallet counts a coin at another amount" s!"{show_ coin}; the wallet has {a}"
      unless h == height do
        brokenWith s!"after {after}: the wallet has a coin at another height than its block's" s!"{show_ coin}; the wallet has {h}"
  for coin in held do
    unless expected.any fun (t, v, _, _) => t == coin.1 && v == coin.2.1 do
      brokenWith s!"after {after}: the wallet counts a coin neither the chain nor the mempool has" (show_ coin)
  let inMempool (txid : ByteArray) : Bool := m.pending.any (·.txid == txid)
  let inBlock (txid : ByteArray) (height : UInt32) : Bool :=
    m.blocks.any fun (h, txs) => h == height && txs.any (·.txid == txid)
  for u in state.allUtxos do
    if let some marker := u.spent then
      match marker.height with
      | none => must (inMempool marker.spentBy) s!"after {after}: a coin is held back for a transaction no mempool has"
      | some h => must (inBlock marker.spentBy h) s!"after {after}: a coin is marked spent in a block that did not spend it"
  for p in state.pendingSends do
    must ((Wallet.pendingTxid p).any inMempool) s!"after {after}: the wallet lists a pending send no mempool has"
  for entry in state.history do
    if entry.replacedBy.isSome then continue
    if inMempool entry.txid then must (entry.height == 0) s!"after {after}: a transaction in the mempool is listed in a block"
    for (h, txs) in m.blocks do
      if txs.any (·.txid == entry.txid) then
        must (entry.height == h) s!"after {after}: a transaction is listed at another height than its block's"
  match state.encode with
  | .error e => brokenWith s!"after {after}: the wallet's state is not written" e
  | .ok text =>
    match WalletState.decode text with
    | .error e =>
      brokenWith s!"after {after}: the wallet does not read the state it wrote"
        s!"{e}; fee rates it has seen: {state.observedFeeRates}"
    | .ok again =>
      unless again == state do
        let differs := [("coins", again.allUtxos == state.allUtxos), ("history", again.history == state.history),
          ("fee rates", again.observedFeeRates == state.observedFeeRates), ("pending sends", again.pendingSends == state.pendingSends),
          ("cards", again.cards == state.cards)].filterMap fun (name, same) => if same then none else some name
        brokenWith s!"after {after}: the wallet's state written and read back is another state" s!"differs in: {differs}"

/-! ## The calls -/

initialize walletKey : IO.Ref (Option (HDKey × UInt32)) ← IO.mkRef none

/-- The account key every wallet here is made from: derived once, as the masters are. -/
def accountKeyOnce : CM (HDKey × UInt32) := do
  if let some found ← walletKey.get then return found
  let m ← master (n := IO) 0xA1
  let key ← owedE "the wallet's account key" (·.name) (BIP86.accountKey m (Wallet.coinType .signet) 0)
  walletKey.set (some (key, m.fingerprint))
  return (key, m.fingerprint)

def pinned : Randomness :=
  { entropy := pure (ByteArray.mk (Array.replicate 16 0)), draw := pure 0.5, changePosition := fun n => pure n,
    auxRand := pure aux0 }

def creationHeight : UInt32 := 100

/-- A wallet nothing has paid, at a chain 100 blocks long. -/
def newWallet : CM Sim := do
  let (key, fingerprint) ← accountKeyOnce
  let keyStore := inMemoryKeyStore (← IO.mkRef {})
  let wallet ← owedW "a new wallet" (Wallet.createFromAccountKey key fingerprint .signet keyStore none creationHeight 0 pinned)
  return { wallet, model := ← IO.mkRef { tip := creationHeight } }

/-- The next block, holding `txs`. -/
def connect (sim : Sim) (txs : Array Known) : CM Unit := do
  let m ← sim.model.get
  let height := m.tip + 1
  discard (owedW "a block" (sim.wallet.apply (blockOf height txs)))
  owedW "the scan height" (sim.wallet.recordScanHeight (height + 1))
  sim.model.set { m with
    tip := height
    highest := max m.highest height
    blocks := m.blocks.push (height, txs)
    pending := m.without txs
    fresh := m.fresh.filter fun f => !txs.any (·.txid == f.1)
    waiting := m.waiting.filter fun t => !txs.any (·.txid == t)
    dropped := m.dropped.filter fun d => !txs.any (·.txid == d.txid)
    everything := m.everything ++ txs.filter fun k => !m.everything.any (·.txid == k.txid) }

/-- A block with a transaction from outside that pays the wallet `amount` at (`chain`, `index`), and half of
it again at the next index when `twice`. -/
def receive (sim : Sim) (amount : UInt64) (chain : UInt8) (index : UInt32) (twice coinbase : Bool) : CM Unit := do
  let m ← sim.model.get
  let side : AddressChain := if chain == 0 then .receive else .change
  let script ← owedW "an address" (sim.wallet.scriptPubKey side index)
  let other ← owedW "an address" (sim.wallet.scriptPubKey side (index + 1))
  let input : Transaction.Input := if coinbase then
      { previousOutput := ⟨ByteArray.mk (Array.replicate 32 0), 0xFFFF_FFFF⟩, scriptSig := ByteArray.mk #[0x04] ++ u32LE m.salt,
        sequence := 0xFFFF_FFFF }
    else { previousOutput := ⟨sha256 (u32LE m.salt), 0⟩, scriptSig := .empty, sequence := 0xFFFF_FFFD }
  let outputs : Array Transaction.Output := #[{ value := amount.toInt64, scriptPubKey := script }] ++
    (if twice then #[{ value := amount.toInt64 / 2 + 1, scriptPubKey := other }] else #[]) ++
    #[{ value := 1_000, scriptPubKey := outside }]
  sim.model.set { m with salt := m.salt + 1 }
  connect sim #[Known.of { version := 2, locktime := 0, inputs := #[input], outputs }]
  audit sim "a payment in a block"

/-- `count` blocks with nothing of the wallet's in them. -/
def mine (sim : Sim) (count : UInt32) : CM Unit := do
  let m ← sim.model.get
  owedW "the scan height" (sim.wallet.recordScanHeight (m.tip + count + 1))
  sim.model.set { m with tip := m.tip + count, highest := max m.highest (m.tip + count) }
  audit sim "empty blocks"

/-- The wallet sends `percent` hundredths of what it can spend: outside, or to its own address when `toSelf`. -/
def send (sim : Sim) (percent feeRate : UInt32) (toSelf : Bool) : CM Unit := do
  let m ← sim.model.get
  let spendable ← sim.wallet.spendableUtxos
  let total : Int64 := spendable.foldl (fun t u => t + u.amount) 0
  let amount := total / 100 * percent.toUInt64.toInt64
  if amount ≤ 0 then refuse "nothing to spend"
  let paid ← if toSelf then owedW "an address" (sim.wallet.scriptPubKey .receive 1) else pure outside
  let prepared ← askW (sim.wallet.buildSend #[{ amount, scriptPubKey := paid }] feeRate.toFloat m.tip)
  askW (sim.wallet.commit prepared)
  let sent := Known.of prepared.built.transaction
  sim.model.set { m with pending := m.pending.push sent, everything := m.everything.push sent
                         fresh := m.fresh.push (sent.txid, prepared.changeOutputIndex) }
  audit sim "a send"

/-- A wallet that has been paid `amount` and has a send in the mempool: what a block can take, a fee bump can
replace and a rival can beat, from the first call on. -/
def walletWithASend (amount : UInt64) (percent feeRate : UInt32) (toSelf : Bool) : CM Sim := do
  let sim ← newWallet
  receive sim amount 0 0 false false
  send sim percent feeRate toSelf
  return sim

/-- A block takes one of the mempool's transactions, and with it the ones it spends from. -/
def confirm (sim : Sim) (pick : UInt32) : CM Unit := do
  let m ← sim.model.get
  if m.pending.isEmpty then refuse "nothing in the mempool"
  let chosen := m.pending[pick.toNat % m.pending.size]!
  -- its ancestors in the mempool, which a block must hold before it
  let rec ancestors (fuel : Nat) (of : Array Known) : Array Known :=
    match fuel with
    | 0 => of
    | fuel + 1 =>
      let more := m.pending.filter fun p => !of.any (·.txid == p.txid) && of.any (·.spendsFrom p)
      if more.isEmpty then of else ancestors fuel (of ++ more)
  let family := ancestors m.pending.size #[chosen]
  let block := m.pending.filter fun p => family.any (·.txid == p.txid)
  if block.any fun k => m.dropped.any k.spendsFrom then refuse "its coin is not in the chain"
  connect sim block
  audit sim "a pending transaction in a block"

/-- The wallet replaces one of its pending sends with one that pays `extra` sat/vB more. -/
def bump (sim : Sim) (pick extra : UInt32) : CM Unit := do
  let candidates ← sim.wallet.feeBumpableTxids
  if candidates.isEmpty then refuse "nothing to bump"
  let txid := candidates[pick.toNat % candidates.size]!
  let rate ← askW (sim.wallet.pendingFeeRate txid)
  let prepared ← askW (sim.wallet.buildFeeBump txid (rate + extra.toFloat))
  askW (sim.wallet.commitFeeBump prepared)
  let replacement := Known.of prepared.built.transaction
  let m ← sim.model.get
  let replaced := withDescendants m.pending (m.pending.filter (·.txid == txid))
  sim.model.set { m with
    pending := (m.pending.filter fun p => !replaced.any (·.txid == p.txid)).push replacement
    fresh := m.fresh.push (replacement.txid, prepared.changeOutputIndex)
    everything := m.everything.push replacement }
  audit sim "a fee bump"

/-- A block takes another spend of a coin one of the mempool's transactions spends: one made outside, which pays
the wallet a part back when `paysUs`, as a second device with the same keys would. -/
def conflict (sim : Sim) (pick inputPick : UInt32) (paysUs overpays : Bool) : CM Unit := do
  let m ← sim.model.get
  if m.pending.isEmpty then refuse "nothing in the mempool"
  let chosen := m.pending[pick.toNat % m.pending.size]!
  let spent := chosen.tx.inputs[inputPick.toNat % chosen.tx.inputs.size]!.previousOutput
  let some coin := (m.blocks.flatMap (·.2)).findSome? fun k =>
      if k.txid == spent.txid then k.tx.outputs[spent.vout.toNat]? else none
    | refuse "its coin is not in a block"
  if coin.value < 3_000 then refuse "a coin too small to split"
  let back ← owedW "an address" (sim.wallet.scriptPubKey .receive 2)
  -- to the miner: 1,000 sats, as a wallet would pay, or half the coin when `overpays`, which no wallet would
  let fee : Int64 := if overpays then coin.value / 2 else 1_000
  let left := coin.value - fee
  let outputs : Array Transaction.Output := if paysUs then
      #[{ value := left / 2, scriptPubKey := outside }, { value := left - left / 2, scriptPubKey := back }]
    else #[{ value := left, scriptPubKey := outside }]
  let rival : Transaction := { version := 2, locktime := m.salt, outputs
                               inputs := #[{ previousOutput := spent, scriptSig := .empty, sequence := 0xFFFF_FFFD }] }
  sim.model.set { m with salt := m.salt + 1 }
  connect sim #[Known.of rival]
  audit sim "another spend of a pending transaction's coin in a block"

/-- The chain loses its last blocks to a longer one that has none of their transactions: as many as `pick`
chooses among the depths there are, down to the wallet's first block and no deeper than the wallet remembers
spent coins for. -/
def rollBack (sim : Sim) (pick : UInt32) : CM Unit := do
  let m ← sim.model.get
  let toTheWallet := m.tip - creationHeight
  let toTheHorizon := if m.tip + Wallet.spentCoinHorizon > m.highest then m.tip + Wallet.spentCoinHorizon - m.highest else 0
  let deepest := min toTheWallet toTheHorizon
  if deepest == 0 then refuse "no block to lose"
  let fork := m.tip - (1 + pick % deepest)
  owedW "a reorganisation" (sim.wallet.rollBack fork)
  let scripts ← owedW "the scripts the wallet watches" sim.wallet.watchScripts
  let lost := (m.blocks.filter (·.1 > fork)).flatMap (·.2)
  -- the wallet's rule: what spent a coin of the wallet is in the mempools again, what only paid it is gone
  let spentOurs (k : Known) : Bool := k.tx.inputs.any fun i =>
    m.everything.any fun parent => parent.txid == i.previousOutput.txid &&
      (parent.tx.outputs[i.previousOutput.vout.toNat]?.any fun o => scripts.contains o.scriptPubKey)
  let after : Model := { m with
    tip := fork
    blocks := m.blocks.filter (·.1 ≤ fork)
    pending := lost.filter spentOurs ++ m.pending
    dropped := m.dropped ++ lost.filter (!spentOurs ·) }
  -- whatever is pending on a coin that is gone waits for a block of its own: what this reorganisation put
  -- back, and what was pending already
  let fallen := after.pending.filter fun k => !after.standing.any (·.txid == k.txid)
  sim.model.set { after with waiting := m.waiting ++ fallen.map (·.txid) }
  audit sim "a reorganisation"

/-- A block has again a payment a reorganisation took away. -/
def reconfirm (sim : Sim) (pick : UInt32) : CM Unit := do
  let m ← sim.model.get
  if m.dropped.isEmpty then refuse "nothing was taken away"
  connect sim #[m.dropped[pick.toNat % m.dropped.size]!]
  audit sim "a payment in a block again"

/-! ## The calls, as C sees them -/

@[export winnow_stitch_warm_wallet] def warmWalletCall : IO (Outcome Unit) := run (discard accountKeyOnce)

@[export winnow_stitch_new_wallet] def newWalletCall : IO (Outcome Sim) := run newWallet

@[export winnow_stitch_wallet_with_a_send]
def walletWithASendCall (amount : UInt64) (percent feeRate : UInt32) (toSelf : Bool) : IO (Outcome Sim) :=
  run (walletWithASend amount percent feeRate toSelf)

@[export winnow_stitch_wallet_receive]
def receiveCall (sim : Sim) (amount : UInt64) (chain : UInt8) (index : UInt32) (twice coinbase : Bool) : IO (Outcome Unit) :=
  run (receive sim amount chain index twice coinbase)

@[export winnow_stitch_wallet_mine]
def mineCall (sim : Sim) (count : UInt32) : IO (Outcome Unit) := run (mine sim count)

@[export winnow_stitch_wallet_send]
def sendCall (sim : Sim) (percent feeRate : UInt32) (toSelf : Bool) : IO (Outcome Unit) := run (send sim percent feeRate toSelf)

@[export winnow_stitch_wallet_confirm]
def confirmCall (sim : Sim) (pick : UInt32) : IO (Outcome Unit) := run (confirm sim pick)

@[export winnow_stitch_wallet_bump]
def bumpCall (sim : Sim) (pick extra : UInt32) : IO (Outcome Unit) := run (bump sim pick extra)

@[export winnow_stitch_wallet_conflict]
def conflictCall (sim : Sim) (pick inputPick : UInt32) (paysUs overpays : Bool) : IO (Outcome Unit) :=
  run (conflict sim pick inputPick paysUs overpays)

@[export winnow_stitch_wallet_roll_back]
def rollBackCall (sim : Sim) (pick : UInt32) : IO (Outcome Unit) := run (rollBack sim pick)

@[export winnow_stitch_wallet_reconfirm]
def reconfirmCall (sim : Sim) (pick : UInt32) : IO (Outcome Unit) := run (reconfirm sim pick)

end TestKit.Stitch
