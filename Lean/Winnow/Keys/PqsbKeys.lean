import Winnow.Keys.BIP32

/-! # The seed of a PQSB lock, from the wallet's account key

A lock has 79 secret numbers and a key of its own (`Winnow/Pqsb/KeyGen.lean`), all made from 32 bytes: the
lock's seed. The seed of lock `n` is made here from the wallet's account key, so the wallet's phrase gives
every lock it ever made, and a wallet that holds only its account key can make locks too.

    node = account / 0x50515342' / n'            two hardened steps of BIP32; the first is "PQSB"
    seed = hash_Winnow/Pqsb/LockSeed(private key of node ‖ chain code of node)

Both steps are hardened: the account's public key, which a watching device or a cosigner holds, gives nothing
of a lock. The seed is hashed out of the node, not the node's key itself, so that nothing that signs with a
key at this path could show a lock's secrets, and the other way round.

A seed is as secret as the wallet's key for the coins of its lock, and for nothing else. -/

namespace Winnow.Keys
namespace PqsbKeys

/-- The first step below the account key, hardened: the letters "PQSB". -/
def purpose : UInt32 := HDKey.hardenedOffset + 0x50515342

/-- The seed of lock `index` of the wallet whose account key is `account`, 32 bytes. Fails for a key with no
private part, and for an index that leaves no room for the hardened bit. -/
def lockSeed (account : HDKey) (index : UInt32) : Except BIP32Error ByteArray := do
  if index ≥ HDKey.hardenedOffset then throw .derivationFailed
  let node ← (← account.child purpose).child (HDKey.hardenedOffset + index)
  match node.privateKey with
  | some key => pure (taggedHash "Winnow/Pqsb/LockSeed" (key ++ node.chainCode))
  | none => throw .hardenedDerivationFromPublicKey

end PqsbKeys
end Winnow.Keys
