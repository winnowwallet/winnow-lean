import Journeys.Screens

/-! # A quantum-safe lock, start to end

One journey of Settings → Security → Quantum-safe locks, at level 64 so that the search takes a moment: the
lock made and looked for, a payment too small refused, the lock paid from the wallet, the move reviewed, the
write of the signed spend made to fail (nothing reaches the node), the search taken up again, the spend kept
and announced, and a block later the coins back in the wallet. The node is the judge of the spend: it must
take it into its mempool and mine it. -/

namespace WinnowJourneys
open Lean LeanNative LeanNative.Journey WinnowApp.Ids

/-- What the lock is paid. -/
def lockDeposit : Nat := 200000

/-- Settings → Security → Quantum-safe locks. -/
def openLocks : UI Unit := do
  openSettings
  scrolled locksButton
  tap locksButton
  waitFor createLockButton 10

/-- A lock of level 64 made, looked for, paid once and moved out again; with the save of its spend failing
once on the way. -/
def quantumSafeLock : Journey := ⟨"quantumSafeLock", do
  let r ← Run.new "locks"
  let h := r.host
  r.launch "locks"

  step "create the wallet and fund it from the node" do
    createWallet
    let address ← Receive.address
    Receive.close
    discard <| h.fund address funding
    waitForBalance funding
    waitSynced

  step "make a lock of level 64: it is looked for on the chain, and then shows its address" do
    openLocks
    waitFor locksEmpty 10
    shot "locks-01-list"
    tap lockLevelPicker
    tap (.button "64")
    waitFor (.text "about a second") 20
    tap createLockButton
    waitFor payLockButton 90
    let address ← text lockAddress
    expect (address.startsWith "bcrt1q") s!"not a regtest script address: {address}"
    shot "locks-02-fresh"

  step "a payment too small to move out again is refused at the review" do
    tap payLockButton
    waitFor amountField 20
    type amountField "5000"
    tap reviewButton
    waitFor (.beginning "A quantum-safe lock of level 64 should be paid at least") 30
    shot "locks-03-too-little"
    tap closeSendButton

  let deposit ← step "pay the lock from the wallet: a block later it is paid" do
    tap payLockButton
    waitFor amountField 20
    type amountField (toString lockDeposit)
    tap reviewButton
    waitFor sendButton 30
    let fee := (← amount reviewFee).getD 0
    let txid ← Send.send h
    h.mine 1
    waitFor broadcastConfirmed 90
    tap closeSendButton
    waitFor reviewLockMoveButton 90
    pure (txid, fee)

  let moveFee ← step "the move is reviewed; the save of its spend fails, and nothing reaches the node" do
    tap reviewLockMoveButton
    waitFor startLockMoveButton 30
    expectEq "what the lock holds" (← amount lockMoveAmount) (some lockDeposit)
    let receives := (← amount lockMoveReceives).getD 0
    expect (receives > 0 && receives < lockDeposit) s!"the wallet would receive {receives}"
    waitFor (.beginning "The fee cannot be raised afterwards") 5
    shot "locks-04-review"
    r.fail "locks.save"
    let before ← h.mempool
    tap startLockMoveButton
    waitFor lockFailure 180
    waitFor (.beginning "The spend could not be saved, so it was not announced") 5
    shot "locks-05-not-saved"
    pause 2
    expect ((← h.mempool) == before) "a spend that was not saved reached the node"
    pure (lockDeposit - receives)

  let spend ← step "taken up again, the search finds the spend, which is kept and then announced" do
    waitFor (.button "Review and continue") 20
    tap reviewLockMoveButton
    waitFor (.button "Continue the search") 30
    let before ← h.mempool
    tap startLockMoveButton
    let spend ← h.newMempoolTransaction before 180
    waitFor announceLockButton 60
    expectEq "the spend the lock shows" (← text lockSpendTxid) spend
    expect (!(← exists? reviewLockMoveButton)) "a signed lock offers another move"
    shot "locks-06-signed"
    -- announced again, it is the same transaction
    tap announceLockButton
    pause 1
    expect ((← h.mempool).contains spend) "the spend left the node's mempool"
    pure spend

  step "a block later the lock is moved out, and the wallet holds its coins again, less the two fees" do
    h.mine 1
    expect ((← h.tipTransactions).contains spend) "the node's block does not have the lock's spend"
    waitFor (.text "^Moved out$") 90
    shot "locks-07-moved-out"
    backToWalletList
    waitUntil 60 "the balance after the lock was moved out" (every := 1) do
      return (← balance) == some (funding - deposit.2 - moveFee)⟩

end WinnowJourneys
