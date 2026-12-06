import Std.Sync.Mutex
import WinnowApp.Real.RecordsStores
import Winnow.Wallet.PqsbLock

/-! # The lock file: a wallet's quantum-safe locks, kept apart from the wallet

One sealed JSON file for each wallet, `locks.<wallet id>.json`, in the network's directory: the array of
`PqsbLockRecord`s (`Winnow/Wallet/PqsbLock.lean`). It holds scripts, what the chain showed and, once there is
one, a signed spend; no secret.

It is not among the wallet's own files (`walletOwnFiles`), which go when a wallet is deleted or a backup is
imported over it, and it is named for the wallet, not for the place the wallet is kept in. A lock's record
must outlive both: a lock can be signed once, and a phone that forgot it had signed would sign again. So a
wallet imported again finds its locks as it left them, and a backup's records are merged into them
(`PqsbLockRecord.mergeAll`), never written over them.

The seal is the stores' own (`RecordsSeal.lean`): a MAC under a key in the Keychain. A file that does not
verify reads as damage and is left where it is; nothing is done with a lock until the file reads again. -/

namespace WinnowApp.Real
open Winnow WinnowApp.RecordsReal
open Tx (BitcoinNetwork)

/-- The locks of the open wallet. -/
structure PqsbStore where
  records : Array PqsbLockRecord := #[]
  path : Option System.FilePath := none
  network : BitcoinNetwork := .signet
  /-- The file is there and could not be read or verified. -/
  isDamaged : Bool := false
  /-- The file's key could not be read (a locked phone): the store is empty only for want of it. -/
  unavailable : Bool := false
  /-- In-memory copy of the store's HMAC key for the open unlocked session so background lock searches can
  save checkpoints and completed spends even when the screen locks (`-25308`). -/
  sealKey : Option ByteArray := none
  deriving Inhabited

namespace PqsbStore

def storeName : String := "locks"
def maximumFileBytes : Nat := 4 * 1_024 * 1_024

def damagedMessage : String :=
  "Winnow found quantum-safe lock data it could not read or verify. The file was left untouched, and no lock is shown or spent until it reads again. Restore the wallet from a backup made after the locks, or ask for help before changing anything."

def unavailableMessage : String :=
  "Winnow could not read its quantum-safe locks while this device is locked. They are read again once it is unlocked."

/-- The file of a wallet's locks: named for the wallet, with nothing in the name but letters, digits and
hyphens. -/
def fileName (walletID : String) : String :=
  s!"locks.{String.ofList (walletID.toList.filter fun c => c.isAlphanum || c == '-')}.json"

def storeSeal (keys : StoreKeyVault) : StoreSeal := { store := storeName, keys }

def encode (records : Array PqsbLockRecord) : ByteArray :=
  (SwiftJSON.write (.arr (records.map PqsbLockRecord.toJV))).toUTF8

def decode (payload : ByteArray) : RM (Array PqsbLockRecord) := do
  let some text := String.fromUTF8? payload | throw (.named "dataCorrupted" "The lock file is not valid JSON.")
  let records ← RM.lift (fun e => .named e "The lock file could not be decoded.")
    (SwiftJSON.decodeText text (SwiftJSON.asArray PqsbLockRecord.ofJV))
  RM.lift (fun e => .named "dataCorrupted" e) (PqsbLockRecord.checkShape records)
  return records

/-- The store of `path` read: no file is no locks; a file that does not read is damage, but for a key the
Keychain will not give now. -/
def configure (keys : StoreKeyVault) (path : Option System.FilePath) (network : BitcoinNetwork) : IO PqsbStore := do
  let empty : PqsbStore := { path, network }
  let some p := path | return empty
  unless ← fileExists p do return empty
  let attempt : RM (Array PqsbLockRecord × Option ByteArray) := do
    let data ← boundedRead p maximumFileBytes (.named "tooLarge" "The lock file is too large.")
    let (payload, predates, sealKey) ← (storeSeal keys).readWithKey data network
    if predates then throw (.seal .unsealed)
    let records ← decode payload
    return (records, sealKey)
  match ← attempt.run with
  | .ok (records, sealKey) => return { empty with records, sealKey }
  | .error (.keyVault (.keychain _)) => return { empty with unavailable := true }
  | .error _ => return { empty with isDamaged := true }

/-- The records written, then adopted: the store in memory changes only when the file has. -/
def mutate (s : PqsbStore) (keys : StoreKeyVault) (writeData : WriteData) (candidate : Array PqsbLockRecord) :
    RM PqsbStore := do
  if s.unavailable then throw (.named "unavailable" unavailableMessage)
  if s.isDamaged then throw (.named "damaged" damagedMessage)
  match s.path with
  | some p =>
    let sealKey ← (storeSeal keys).writeWithKey (encode candidate) s.network p writeData s.sealKey
    return { s with records := candidate, sealKey := some sealKey }
  | none => return { s with records := candidate }

def record? (s : PqsbStore) (id : String) : Option PqsbLockRecord := s.records.find? (·.id == id)

/-- What the lock screens say when the file cannot be used. -/
def notice (s : PqsbStore) : Option String :=
  if s.isDamaged then some damagedMessage else if s.unavailable then some unavailableMessage else none

end PqsbStore
end WinnowApp.Real
