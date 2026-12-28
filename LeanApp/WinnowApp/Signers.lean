import WinnowApp.Multisig
import WinnowApp.Ids

/-! SignerViews.swift (upstream d2ca878): Settings → Security → Hardware wallets and keys: this phone's key, the
Ledgers it paired and the keys other people sent, which multisig accounts are built from; one
signer's detail (rename, keys, remove); LedgerPairView (moved here from the Multisig section: it files
the Ledger's key and registers nothing); SignerKeysAddView ("Save keys someone sent"). -/

namespace WinnowApp
open LeanNative

/-! ## Update -/

/-- The keys of SignerKeysAddView's text (`text.split(whereSeparator: \.isWhitespace)`). -/
def signerKeysOf (text : String) : List String :=
  let isSpace (c : Char) := Winnow.Keys.Unicode.isWhitespaceOrNewline c && c.toNat != 0x200B
  (text.split isSpace).toList.map (·.toString) |>.filter (!·.isEmpty)

def Network.bitcoin : Network → Winnow.Tx.BitcoinNetwork
  | .mainnet => .mainnet | .signet => .signet | .regtest => .regtest

/-- `SignerLabel.fingerprint(of:network:)`: "6824f543", or "?" for text that is not a signer key. -/
def keyFingerprint (key : String) (network : Network) : String :=
  match Winnow.MultisigAccount.signerKey key network.bitcoin with
  | .ok single => (single.origin.map (Winnow.Wallet.hex8 ·.fingerprint)).getD "?"
  | .error _ => "?"

/-- SignerKeysAddView's `parseError`: why the pasted text is not a signer, if it is not. -/
def signerKeysError (text : String) (network : Network) : Option String := Id.run do
  let mut seen : List ByteArray := []
  for key in signerKeysOf text do
    match Winnow.MultisigAccount.signerKey key network.bitcoin with
    | .ok single =>
      match single.base with
      | .extended xpub _ =>
        if seen.contains xpub.publicKey then return some "That text repeats the same key."
        seen := xpub.publicKey :: seen
      | _ => return some "a signer key is not an extended key"
    | .error (.account e) => return some e.description
    | .error (.named n) => return some n
  return none

def SignerKeysForm.canSave (f : SignerKeysForm) (network : Network) : Bool :=
  !f.saving && (Winnow.DisplayName.normalized f.name).isSome && !(signerKeysOf f.text).isEmpty &&
    (signerKeysError f.text network).isNone

/-- SignerDetailView's `rename()` on submit and on leaving: only a usable, changed name. -/
def Model.renameSignerCmds (m : Model) : List Cmd :=
  let f := m.signerDetail
  match m.signer? f.id, Winnow.DisplayName.normalized f.name with
  | some s, some n => if n != s.name then [.renameSigner m.generation s.id n] else []
  | _, _ => []

/-- Leave the innermost Signers screen (its state goes with it; the detail screen renames first). -/
def Model.popSigner (m : Model) : Model × List Cmd :=
  match m.routes.getLast? with
  | some (.signer _) =>
    let cs := m.renameSignerCmds
    ({ m with routes := m.routes.dropLast, signerDetail := {} }, cs)
  | some .signerKeysAdd => ({ m with routes := m.routes.dropLast, signerKeys := {} }, [])
  | some .ledgerMove => ({ m with routes := m.routes.dropLast }, [])
  | some .ledgerTampered => ({ m with routes := m.routes.dropLast }, [])
  | some .ledgerPair => ({ m with routes := m.routes.dropLast, ledgerPair := {} }, [])
  | some .signers => ({ m with routes := m.routes.dropLast }, [])
  | _ => (m, [])

/-- Settings → Security → Hardware wallets and keys (multisig-app-test's `testSignersAddOpenRenameRemove`). -/
def stepSigner (msg : SignerMsg) (m : Model) : Model × List Cmd :=
  let g := m.generation
  let keys := m.signerKeys
  match msg with
  | .openSigners => ({ m with routes := m.routes ++ [.signers] }, [.multisigOverview g])
  | .openSigner id =>
    let name := ((m.signer? id).map (·.name)).getD ""
    ({ m with routes := m.routes ++ [.signer id], signerDetail := { id, name } }, [])
  | .openKeysAdd => ({ m with routes := m.routes ++ [.signerKeysAdd], signerKeys := {} }, [])
  | .openLedgerMove => ({ m with routes := m.routes ++ [.ledgerMove] }, [])
  | .openLedgerTampered => ({ m with routes := m.routes ++ [.ledgerTampered] }, [])
  | .setKeysName s => ({ m with signerKeys := { keys with name := s } }, [])
  | .pasteKeys => (m, [.paste .signerKeys])
  | .saveKeys =>
    if !keys.canSave m.settings.network then (m, []) else
    ({ m with signerKeys := { keys with saving := true, error := none } },
     [.addSignerKeys g keys.name keys.text])
  | .setSignerName s => ({ m with signerDetail := { m.signerDetail with name := s } }, [])
  | .renameSigner => (m, m.renameSignerCmds)
  | .removeSigner =>
    match m.routes.getLast? with
    | some (.signer id) => ({ m with signerDetail := { m.signerDetail with error := none } }, [.removeSigner g id])
    | _ => (m, [])
  | .askSetAside => if m.multisig.signerNotice.isSome then ({ m with confirm := some .setAsideSigners }, []) else (m, [])
  | .setAside =>
    match m.confirm with
    | some .setAsideSigners => ({ m with confirm := none }, [.setAsideSigners g])
    | _ => (m, [])
  | .pop => m.popSigner

/-- The backend's signer answers (`onHost` hands them here). -/
def Model.onSignerHost (m : Model) (h : Host) : Model × List Cmd :=
  match h with
  | .signerSaved g _ =>
    if !m.sameWallet g then (m, []) else
    let m' := { m with signerKeys := { m.signerKeys with saving := false } }
    -- `dismiss()`
    let m' := if m'.routes.getLast? == some .signerKeysAdd then { m' with routes := m'.routes.dropLast, signerKeys := {} } else m'
    (m', [.multisigOverview m.generation])
  | .signerRenamed g _ => if m.sameWallet g then (m, [.multisigOverview m.generation]) else (m, [])
  | .signerRemoved g id =>
    if !m.sameWallet g then (m, []) else
    let m' := if m.routes.getLast? == some (.signer id) then { m with routes := m.routes.dropLast, signerDetail := {} } else m
    (m', [.multisigOverview m.generation])
  | _ => (m, [])

/-! ## View -/

/-- Settings → Security's "Hardware wallets and keys" row: how many signers are saved, none for this phone alone
(the row's title is long, so its detail stays a number). -/
def signersSummary (o : MultisigOverview) : String :=
  if o.signers.isEmpty then "" else s!"{o.signers.length}"

/-- `SignerRow`. -/
def signerRow (s : SignerInfo) (action : Option Msg) (id : String := (Ids.signerRow (s.id))) : H :=
  .col ([.identified id (navLink s.name action),
         caption (s.keysText ++ (if s.keys.length > 1 then " · one signer" else ""))] ++
        -- it came with the person's other device: this one has not talked to it yet
        (if s.elsewhere then
          [.identified (Ids.signerElsewhere s.id) (caption "Paired on another device. The first time you use it here, the Ledger asks to pair with this one.")]
         else []) ++
        -- what the firmware check says of a Ledger's key
        (if s.isLedger then [.identified (Ids.signerFirmware s.id) (caption (s.standing.caption s.firmware))] else []))

/-- SignersView. -/
def signersSections (m : Model) : List H :=
  let o := m.multisig
  (match o.signerNotice with
   | some n => [.section "" "" [ .identified Ids.signerStorageNotice (body n)
                               , .identified Ids.signerSetAsideButton (.button "Set the damaged file aside" .plain (some (.signer .askSetAside))) ]]
   | none => []) ++
  [ .section "This phone" "Send this key to whoever builds an account you join. To count this phone and its Ledger as one signer of their account, send both keys together from Settings → Security → Multisig accounts → Join an account."
      (match o.keyExpression with
       | some key =>
         [ .identified Ids.signersOwnFingerprint (.labeled "Fingerprint" (o.ownFingerprint.getD "?"))
         , literalRow m "signers.own" key "signersOwnKeyCopy" ]
       | none => [caption "This wallet has no shareable account key."])
  , .section "Ledgers" "Paired once, a Ledger can be a member of any account you build, or sign with this phone as one member; the account is then approved on its screen."
      ((o.ledgers.map fun s => signerRow s (some (.signer (.openSigner s.id)))) ++
       [.identified Ids.signersPairLedgerButton (navLink "Pair a Ledger" (some (.multisig .openLedgerPair)) (symbol := "plus.circle"))])
  , .section "Other people's keys" "One key, or a phone's and its Ledger's sent together, which then count as one signer."
      ((o.savedKeys.map fun s => signerRow s (some (.signer (.openSigner s.id)))) ++
       [.identified Ids.signersAddKeysButton (navLink "Save keys someone sent" (some (.signer .openKeysAdd)) (symbol := "key"))]) ] ++
  errorSection m.signerDetail.error

/-- SignerDetailView. -/
def signerDetailSections (m : Model) (id : String) : List H :=
  match m.signer? id with
  | none => [.section "" "" [caption "This signer is no longer on this phone."]] ++ errorSection m.signerDetail.error
  | some s =>
    [ .section ""
        (if s.isLedger then "A paired Ledger. Its key sits at the Ledger's multisig path on this network."
         else s!"{if s.keys.length == 1 then "A key" else s!"{s.keys.length} keys that sign together,"} someone sent you.")
        [.identified Ids.signerNameField
          (.input .plain "" "Name" m.signerDetail.name (fun t => .signer (.setSignerName t)) (some (.signer .renameSigner)))]
    , .section "Keys" "" (s.keys.map fun k => literalRow m s!"signer.key.{k}" k s!"signerKeyCopy-{String.ofList (k.toList.drop (k.length - 8))}")
    ] ++
    (if s.isLedger then
      [.section "Firmware" "Winnow reads the OS version from the Ledger's home screen when it pairs, checks that the Bitcoin app is 2.6.0 or later when pairing, registering, verifying an address and signing, and cannot know what the Ledger ran before."
        ([.identified (Ids.signerFirmware s.id)
            (if s.standing.needsAttention then warningRow (s.standing.caption s.firmware) else caption (s.standing.caption s.firmware))] ++
         (if s.standing.isTampered then
           [.identified Ids.ledgerTamperedButton (navLink "Stop using this Ledger: What to do" (some (.signer .openLedgerTampered)))]
          else if s.standing.needsAttention then
           [.identified Ids.ledgerMoveButton (navLink "Don't panic: Move to a new Ledger key" (some (.signer .openLedgerMove)))]
          else []))]
     else []) ++
    [ .section "" "Accounts already built with it are not changed."
        [.identified Ids.signerRemoveButton (.button "Remove signer" .destructive (some (.signer .removeSigner)))] ] ++
    errorSection m.signerDetail.error

/-- "Move to a new Ledger key" (not from upstream): the order that keeps the coins spendable at every
step. The account's coins need the Ledger's old key to move, so they leave the account before the Ledger
gets a new recovery phrase. Each step is a screen the app already has. -/
def ledgerMoveSteps : List String :=
  [ "1. Update both the Ledger OS and the Bitcoin app (to 2.6.0 or later) in Ledger's own app, from ledger.com. Ledger does not email asking you to update, and nothing genuine asks for your 24 words."
  , "2. Send the account's whole balance to this wallet: open the account, Send, with this wallet's receive address. This phone and the updated Ledger both sign. Wait until it confirms."
  , "3. Check that nothing else is held under the Ledger's recovery phrase. Then, in the Ledger's own settings, reset it and set it up as a new device with a new recovery phrase, written down."
  , "4. Pair it here again, from its home screen: Winnow reads the firmware, then the new key. It is listed as a second Ledger."
  , "5. Build a new account with the new key (Protect with a Ledger, or New multisig account), approve it on the Ledger and compare the first address on both screens."
  , "6. Send the coins from this wallet to the new account. Then remove the old account and the old Ledger key here." ]

def ledgerMoveSections : List H :=
  [ .section "Don't panic" "The exception is an account that one key can spend, at once or on its recovery path. Its screen says so: move that one first."
      [.identified Ids.ledgerDontPanic (.col
        [ body "Your coins are not behind the Ledger's key alone. An account that needs two keys needs this phone's key too, so someone holding only the Ledger's key can move nothing."
        , body "That is what multisig is for: one key can fail without the coins going with it. You have time to do this carefully, and the same two keys that protect the coins now are the ones that move them." ])]
  , .section "What happened" "Until the move, the account is as safe as this phone's key: one key fewer than it was built with."
      [caption "In December 2026 Ledger confirmed a signing randomness flaw in older Ledger OS releases and Bitcoin app versions older than 2.6.0. Repeated Taproot spends signed on affected versions can leak a Taproot private key. Winnow's accounts with a Ledger are Taproot, so a Ledger key used on older firmware or an older Bitcoin app, or whose history Winnow cannot vouch for, is best replaced."]
  , .section "Steps" "Between steps 2 and 6 the coins are held by this phone's key alone."
      [.identified Ids.ledgerMoveSteps (.col (ledgerMoveSteps.map body))]
  , .section "" "Keeping the same recovery phrase and only updating does not make a key that older firmware handled a new key."
      [] ]

/-- "Stop using this Ledger": incident guidance when Winnow quarantined a Ledger after catching an active
protocol or cryptographic disagreement (wrong address, wrong policy ID, unverified signature, leaked key,
or uncommitted callback probe). -/
def ledgerTamperedSteps : List String :=
  [ "1. Unplug or turn off this Ledger immediately and do not approve anything on its screen."
  , "2. Never type its 24 recovery words into any app, phone, computer, website, or replacement prompt."
  , "3. In accounts where every spend and recovery path requires 2 or more keys (such as 2-of-2 or 2-of-3 without a single-key recovery leaf), a compromised Ledger cannot move coins without this phone or your other co-signers."
  , "4. If an account has enough other co-signers (for example 2-of-3, or a separate recovery key after its delay), move its funds to a fresh account without connecting the suspect Ledger."
  , "5. If a 2-of-2 account has no other recovery key, prepare a fresh destination wallet first, obtain a brand-new hardware wallet from the manufacturer, restore the 24 recovery words onto that new device, remove the blocked signer entry on this phone, pair the new device, sweep all funds to the fresh wallet, and retire the old recovery phrase."
  , "6. If this block was caused by a false positive or after replacing the device, open Settings → Security → Hardware wallets and keys, tap the Ledger, and tap Remove signer: that lifts the block. Pair it again so that Winnow can check its firmware and block it again if needed." ]

def ledgerTamperedSections : List H :=
  [ .section "What Winnow caught" "Winnow blocked this Ledger from signing in this profile so you cannot approve a tampered transaction by accident."
      [ body "During registration, address verification, or signing, a device answering as this Ledger broke the protocol or returned a policy, address, or signature that disagreed with this phone's own cryptographic check." ]
  , .section "What to do next" "Do not connect or trust this Ledger again unless you have verified the cause and removed the signer to lift the block."
      [.identified Ids.ledgerTamperedSteps (.col (ledgerTamperedSteps.map body))] ]

/-- LedgerPairView ("Pair a Ledger"): files the Ledger's key among the signers. -/
def ledgerPairSections (m : Model) : List H :=
  let f := m.ledgerPair
  [ .section "" "What this phone calls the Ledger, such as Nano X."
      [.identified Ids.ledgerNameField (.input .plain "" "Name" f.name (fun s => .multisig (.setLedgerName s)) none)]
  , .section "Steps"
      "Winnow checks firmware floors and verifies every address and signature on this phone. No app can detect a physical screen-reading implant inside a tampered device, so always keep Ledger funds in accounts requiring at least 2 keys (this phone and the Ledger)."
      [ body "1. Unlock the Ledger and leave it on its home screen, with no app open."
      , body "2. Tap Pair. The first time, confirm the same pairing code on the phone and the Ledger. Winnow reads the firmware version; a Ledger known to be too old is not paired."
      , body "3. When Winnow says so, open the Ledger's Bitcoin app, version 2.6.0 or later (Bitcoin Test on signet), and tap Pair again."
      , body "4. The Ledger's multisig key is saved here. Nothing is approved on the Ledger until an account uses it." ]
  , .section "" ""
      ([.identified Ids.ledgerPairButton
         (.button (if f.pairing then "Pairing…" else "Pair") .primary (if f.pairing || !f.nameIsUsable then none else some (.multisig .pairLedger)))] ++
       (if f.pairing then [.progress ""] else [])) ] ++
  (match f.error with
   | some e => [.section "" "" [.identified Ids.ledgerPairError (body e)]]
   | none => [])

/-- SignerKeysAddView ("Save keys"). -/
def signerKeysSections (m : Model) : List H :=
  let f := m.signerKeys
  let network := m.settings.network
  let keys := signerKeysOf f.text
  [ .section "" "Whose keys these are, such as Bob, or Bob's phone and Ledger."
      [.identified Ids.signerKeysNameField (.input .plain "" "Name" f.name (fun s => .signer (.setKeysName s)) none)]
  , .section "" "Another Winnow shows its key under Settings → Security → Multisig accounts → Join an account → This phone's key, alone or together with its Ledger's. Any signer's key works: [fingerprint/path]xpub…/<0;1>/*."
      ([.identified Ids.signerKeysPasteButton (.button "Paste keys" .plain (some (.signer .pasteKeys)))] ++
       (keys.map fun k => .col [caption (keyFingerprint k network), literal k]) ++
       (match signerKeysError f.text network with
        | some e => [.identified Ids.signerKeysError (body e)]
        | none => if keys.length > 1 then [caption s!"{keys.length} keys that always sign together: one signer."] else [])) ] ++
  (match f.error with
   | some e => [.section "" "" [.identified Ids.signerKeysError (body e)]]
   | none => [])

def signerKeysScreen (m : Model) (inner : List H) : H :=
  let f := m.signerKeys
  .screen "Save keys" (some (.signer .pop))
    ([ .toolbar [.identified Ids.signerKeysSaveButton
                   (.button (if f.saving then "Saving…" else "Save") .primary
                      (if f.canSave m.settings.network then some (.signer .saveKeys) else none))]
     , .list (signerKeysSections m) ] ++ inner)

/-- SignerPickerSheet ("Add a member"): a paired Ledger, keys someone sent, an account already on this
phone (its keys, signing as its policy says), or keys pasted now. A key already among the members
cannot be picked twice, except this phone's own inside a whole account, which moves into it. -/
def signerPickerSheet (m : Model) (inner : List H) : H :=
  let f := m.multisigBuild
  let used := f.usedKeys
  let whole := f.pickInto.isNone
  let phone := m.multisig.keyExpression
  let signerButton (s : SignerInfo) : H :=
    signerRow s (if s.standing.isTampered || s.keys.any used.contains then none else some (.multisig (.pickSigner s.id))) s!"signerPick-{s.id}"
  formSheet "Add a member" (some .closeSheet) [closeBar "Cancel"]
    [ .section "Ledgers" ""
         ((if m.multisig.ledgers.isEmpty then [caption "None paired. Pair one under Settings → Security → Hardware wallets and keys."] else []) ++
          m.multisig.ledgers.map signerButton)
     , .section "Saved keys" ""
         ((if m.multisig.savedKeys.isEmpty then
             [caption "None saved. Save keys someone sent under Settings → Security → Hardware wallets and keys, or paste them below."] else []) ++
          m.multisig.savedKeys.map signerButton)
     , .section "Accounts on this phone" "A whole account as one member: its keys sign for it as its own policy says, every key of a 2-of-2, any 2 of a 2-of-3. This phone's key moves into it. Its own recovery path stays with it, and a nested account cannot be one member yet."
         ((if m.multisig.accounts.isEmpty then [caption "None yet."] else []) ++
          (m.multisig.accounts.filter (·.policy.isSome)).map fun a =>
            let eligible := pickerAccountEligible a whole
            let taken := a.signerExpressions.any fun k => some k != phone && used.contains k
            .col [.identified (Ids.signerPickAccount (a.id))
                    (navLink a.name (if eligible && !taken then some (.multisig (.pickAccount a.id)) else none)),
                  caption (pickerAccountText a eligible)])
     , .section "" "One key, or several that always sign together, as another Winnow shows them under Join an account."
         ([.identified Ids.signerPickerPasteButton (.button "Paste keys from the clipboard" .plain (some (.multisig .pasteMemberKeys)))] ++
          (match f.pasteError with
           | some e => [.identified Ids.signerPickerPasteError (body e)]
           | none => [])) ] inner

end WinnowApp
