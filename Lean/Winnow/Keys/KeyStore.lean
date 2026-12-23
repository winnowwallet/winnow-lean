import Std.Data.HashMap
import Winnow.Keys.Unicode
import Winnow.Text.UTF8

/-! # Wallet secret storage (port of `Keys/KeyStore.swift`)

`KeyStore` is a structure of functions over a monad, the Lean form of the Swift protocol. The device
implementation (`KeychainStore.swift`, Security framework) is not ported here: it becomes an iOS capability. -/

namespace Winnow.Keys

inductive KeyStoreError where
  | notFound (walletID : String)
  | alreadyExists (walletID : String)
  | malformedSecret
  /-- A recognizable account-secret format that this version cannot read (its bounded label). -/
  | unsupportedSecretVersion (label : String)
  /-- An `OSStatus` from the keychain. -/
  | keychain (status : Int32)
  deriving Repr, DecidableEq

/-- Swift's case name, which the errors and texts that carry this one read (crypto-test `errorNames`). -/
def KeyStoreError.name : KeyStoreError → String
  | .notFound _ => "notFound" | .alreadyExists _ => "alreadyExists"
  | .malformedSecret => "malformedSecret" | .unsupportedSecretVersion _ => "unsupportedSecretVersion"
  | .keychain _ => "keychain"

def errSecUserCanceled : Int32 := -128
def errSecAuthFailed : Int32 := -25293
def errSecInteractionNotAllowed : Int32 := -25308

/-- `errorDescription`. A keychain status other than the three named ones says which status it was (the
Swift app has the Security framework's sentence for it, which belongs to the keychain capability). Every case
is what a send and the recovery phrase show with the Keychain refusing (backend-test `refusalsFlow`). -/
def KeyStoreError.errorDescription : KeyStoreError → String
  | .notFound w => s!"The protected key for wallet {w} is missing from this device."
  | .alreadyExists w => s!"This device already contains a protected key for wallet {w}."
  | .malformedSecret => "The protected wallet key is damaged or has an unsupported format."
  | .unsupportedSecretVersion _ =>
    "This wallet key uses an unsupported format version. Keep the key and open it with compatible wallet software."
  | .keychain s =>
    if s == errSecUserCanceled then "Unlocking the wallet key was cancelled."
    else if s == errSecAuthFailed then "The device did not confirm it was you, so the wallet key stays locked."
    else if s == errSecInteractionNotAllowed then
      "The wallet key can only be unlocked while Winnow is on screen and the device is unlocked."
    else s!"The device could not reach the protected wallet key (keychain status {s})."

/-- The signing secret of a wallet, as held by a `KeyStore`. Never formatted by `Repr`. -/
inductive WalletSecret where
  /-- BIP39 mnemonic sentence (single spaces, checksummed). -/
  | mnemonic (words : String)
  /-- BIP32 master extended private key, Base58Check (xprv/tprv). -/
  | masterKey (xprv : String)
  /-- An account extended private key at the descriptor's origin, with the master fingerprint supplied
  separately (a child key records its parent's fingerprint, not the master's). -/
  | accountKey (xprv : String) (masterFingerprint : UInt32)
  deriving DecidableEq, Inhabited

instance : Repr WalletSecret := ⟨fun _ _ => "<WalletSecret>"⟩

namespace WalletSecret

def accountPrefix : String := "account/"
def accountHeader : String := "account/1"

private def mnemonicHeaderBytes : ByteArray := "mnemonic".toUTF8
private def xprvHeaderBytes : ByteArray := "xprv".toUTF8
private def accountPrefixBytes : ByteArray := accountPrefix.toUTF8
private def accountHeaderBytes : ByteArray := accountHeader.toUTF8

def hex8 (n : UInt32) : String :=
  let h := String.ofList (Nat.toDigits 16 n.toNat)
  String.ofList (List.replicate (8 - h.length) '0') ++ h

/-- Tagged bytes: the legacy `mnemonic` / `xprv` header and payload, or `account/1`, an eight-digit
lowercase master fingerprint, and an xprv. Concatenated directly as `ByteArray` without creating
intermediate secret `String` copies. -/
def serialized : WalletSecret → ByteArray
  | .mnemonic w => "mnemonic\n".toUTF8 ++ w.toUTF8
  | .masterKey x => "xprv\n".toUTF8 ++ x.toUTF8
  | .accountKey x fp => (accountHeader ++ "\n" ++ hex8 fp ++ "\n").toUTF8 ++ x.toUTF8

/-- Split raw UTF-8 bytes on standalone LF (`0x0A`) not preceded by CR (`0x0D`), matching UAX #29 /
Swift `split(separator: "\n")` without allocating a whole-buffer `String` copy of the secret payload. -/
private def splitLinesBytes (b : ByteArray) : List ByteArray := Id.run do
  let mut pieces : Array ByteArray := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b[i]! == 0x0A && !(i > 0 && b[i - 1]! == 0x0D) then
      pieces := pieces.push (b.extract start i)
      start := i + 1
  return (pieces.push (b.extract start b.size)).toList

private def bytesStartsWith (b pref : ByteArray) : Bool :=
  b.size ≥ pref.size && b.extract 0 pref.size == pref

private def decodeAccountBytes (lines : List ByteArray) : Except KeyStoreError WalletSecret := do
  let [_, fp, xprv] := lines | throw .malformedSecret
  unless fp.size == 8 do throw .malformedSecret
  let mut value : Nat := 0
  for i in [0:8] do
    let c := fp[i]!
    if 48 ≤ c && c ≤ 57 then
      value := value * 16 + (c.toNat - 48)
    else if 97 ≤ c && c ≤ 102 then
      value := value * 16 + (c.toNat - 87)
    else
      throw .malformedSecret
  return .accountKey (Text.decodeUTF8Lossy xprv) value.toUInt32

def decodeAccount (lines : List String) : Except KeyStoreError WalletSecret :=
  decodeAccountBytes (lines.map String.toUTF8)

/-- `WalletSecret(serialized:)`: splits on standalone LF directly on raw bytes (matching Swift's
`Character` splitting where `"\r\n"` does not end a line) and validates headers/fingerprints on raw bytes
so only the payload slice is decoded to `String`. A header `account/<digits>` other than this build's
`account/1` is an unsupported version, reported by its bounded label (at most eight digits) alone; any other
`account/…` header is damage. -/
def parse (b : ByteArray) : Except KeyStoreError WalletSecret := do
  let lines := splitLinesBytes b
  let some first := lines.head? | throw .malformedSecret
  if first == mnemonicHeaderBytes && lines.length == 2 then
    return .mnemonic (Text.decodeUTF8Lossy lines[1]!)
  if first == xprvHeaderBytes && lines.length == 2 then
    return .masterKey (Text.decodeUTF8Lossy lines[1]!)
  if first == accountHeaderBytes then return ← decodeAccountBytes lines
  if bytesStartsWith first accountPrefixBytes then
    let mut digits : Array Char := #[]
    let mut i := accountPrefixBytes.size
    while i < first.size && digits.size < 8 do
      let c := first[i]!
      if 48 ≤ c && c ≤ 57 then
        digits := digits.push (Char.ofNat c.toNat)
        i := i + 1
      else
        break
    let version := String.ofList digits.toList
    if version.isEmpty || accountPrefix ++ version == accountHeader then throw .malformedSecret
    throw (.unsupportedSecretVersion (accountPrefix ++ version))
  throw .malformedSecret

end WalletSecret

/-- Secret storage for wallets, keyed by wallet ID; secrets stay on the device. -/
structure KeyStore (m : Type → Type) [Monad m] where
  /-- Stores `secret` under `walletID`; `alreadyExists` if occupied. -/
  store : WalletSecret → String → ExceptT KeyStoreError m Unit
  /-- Loads the secret for `walletID`; `notFound` if absent. -/
  load : String → ExceptT KeyStoreError m WalletSecret
  /-- Deletes the secret for `walletID`; deleting an absent ID is a no-op. -/
  delete : String → ExceptT KeyStoreError m Unit
  /-- Brings a secret stored by an earlier version up to the store's current protection; whether
  anything changed. Stores with one notion of protection have nothing to do. -/
  upgradeProtection : String → ExceptT KeyStoreError m Bool := fun _ => pure false
  /-- The item under `id` as stored, whatever wrote it (the Swift app kept raw bytes where this one keeps
  text); none if absent. Stores that hold only secrets have none to show. -/
  loadBytes : String → ExceptT KeyStoreError m (Option ByteArray) := fun _ => pure none
  /-- Keeps `bytes` under `id` as they are; `alreadyExists` if occupied. -/
  storeBytes : ByteArray → String → ExceptT KeyStoreError m Unit := fun _ id => throw (.alreadyExists id)

/-- The contents of an in-memory store. Swift dictionary keys compare by canonical equivalence, so IDs
are kept in NFD. -/
abbrev InMemorySecrets := Std.HashMap String WalletSecret

end Winnow.Keys
