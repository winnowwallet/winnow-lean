import SecpCt.Keys
import Winnow.Crypto

/-! # secp256k1 as the wallet uses it

Every curve operation the wallet does goes through here, and from here to `SecpCt` (`Lean/SecpCt/`): one
implementation, on machine words, each operation proved against the curve as specified
(`SecpCt/Gate.lean`). There is no arithmetic in this file. What it adds is the shape the rest of the wallet
calls: which input is refused and with which error.

The names and the refusals are those of the P256K Swift package the wallet was written against
(`Signing.PrivateKey`, `Signing.PublicKey`, `Schnorr.PrivateKey`, `Schnorr.XonlyKey`): `incorrectKeySize`
(a key of the wrong byte count), `incorrectParameterSize` (a signature, tweak or randomness of the wrong
length) and `underlyingCryptoError` (libsecp256k1 would have returned 0).

Two types keep the rest of the wallet from the two mistakes that matter:

  - a `Point` is made only by a function that has checked it is on the curve (the parsers) or computed it
    from points that were. The addition formulas are right only on this curve, and `publicMultiply`
    multiplies a point someone else supplied by a number that is secret;
  - a `Secret` is made only from 32 bytes that are a key as they stand (1 to N − 1), is never a `Nat`, and
    cannot be printed or compared. What is done with one (the public point, a tweak added, a signature) is
    done by code that does the same work whatever it is.

`Secret` is a secret type of the Lean fork this is built with (`@[secret]`, `SecpCt/SecretOps.lean`): a value
has one owner (`@*`) or is lent (`@&`), is never shared, and its words are zeroed when the owner drops it.
The public point of one (`pointOfSecret`) and a BIP 340 signature under one (`schnorrSign`) are computed
without the key leaving such cells (`SecpCt.publicPointSecret`, `SecpCt.signVerifiedSecret`). Everything else
a `Secret` is used for here still reads it out as a plain scalar first, through `Secret.scalar`, the one
place this file declassifies: tweaks, negation, products, ECDSA signing and writing a key as bytes are not
under secret types yet.

Timing: see SECURITY.md, "Timing side channels", for what is and is not checked about the compiled code. -/

namespace Winnow.Keys

-- This module makes keys (`Secret`): the fork compiler's ownership check, off for the package
-- (Lean/lakefile.toml), is on here.
set_option compiler.ownership.check true

-- Lean reuses the cell of a result it has just taken apart for the result it is about to build. Where that
-- cell held a `Secret`, the path for "someone else still holds this cell" takes a second reference to the
-- `Secret`, which the fork's ownership check refuses (E0003), though a `Secret`'s cell never has a second
-- holder. Reuse is off in this file; each result here gets a cell of its own.
set_option compiler.reuse false

inductive P256KError where
  | incorrectKeySize | incorrectParameterSize | underlyingCryptoError
  deriving Repr, DecidableEq, Inhabited

/-- Swift's case name, which the errors and texts that carry this one read (crypto-test `errorNames`). -/
def P256KError.name : P256KError → String
  | .incorrectKeySize => "incorrectKeySize"
  | .incorrectParameterSize => "incorrectParameterSize"
  | .underlyingCryptoError => "underlyingCryptoError"

abbrev PK := Except P256KError

/-- A point of the curve, never the point at infinity. -/
abbrev Point := SecpCt.Affine

/-- A secret key: a number from 1 to N − 1, in a cell only its owner holds and that is zeroed when dropped. -/
@[secret]
structure Secret where
  private mk ::
  key : @* SecpCt.SecretSc

/-- The same error, made again. A function that returns a `Secret` cannot hand on an error it took out of
another result: the fork's ownership check counts that as a second reference to something inside a value that
must have one owner. A new error value has none. Not inlined, or the compiler would see that nothing changed
and hand the old one on after all. -/
@[noinline] def P256KError.again : P256KError → P256KError
  | .incorrectKeySize => .incorrectKeySize
  | .incorrectParameterSize => .incorrectParameterSize
  | .underlyingCryptoError => .underlyingCryptoError

/-- The key as a plain scalar. This is where a key leaves its secret cell, for everything that is not yet
under secret types: adding a tweak, negating, multiplying, ECDSA signing, and writing the key out as bytes.
The public point does not come through here (`pointOfSecret`), and neither does BIP 340 signing
(`schnorrSign`). -/
def Secret.scalar (d : @& Secret) : SecpCt.Sc :=
  ⟨declassify% "key arithmetic, ECDSA signing and serialisation are not under secret types yet: word 0" d.key.a0,
   declassify% "key arithmetic, ECDSA signing and serialisation are not under secret types yet: word 1" d.key.a1,
   declassify% "key arithmetic, ECDSA signing and serialisation are not under secret types yet: word 2" d.key.a2,
   declassify% "key arithmetic, ECDSA signing and serialisation are not under secret types yet: word 3" d.key.a3⟩

/-- A scalar this file has computed from keys, back in a secret cell. Private: only what is checked below to
be a key goes in. -/
private def Secret.ofScalar (s : SecpCt.Sc) : @* Secret := ⟨SecpCt.SecretSc.ofSc s⟩

/-- The `Secret` whose number is `s`, as something to state theorems with (`Winnow/Proofs/Custody.lean`). It
cannot be run, so it is no way to make a `Secret` that was not checked to be a key. -/
noncomputable def Secret.withScalar (s : SecpCt.Sc) : Secret := Secret.ofScalar s

/-- `base + tweak` modulo N as a key, for a tweak that was read or refused: the refusal again, and a refusal
of its own for a sum of zero. What `privateAdd` and `keypairXonlyAdd` both end in. Written as a match that
makes the error again, not as a `do`: see `P256KError.again`. -/
private def Secret.sum (base : SecpCt.Sc) (tweak : PK SecpCt.Sc) : PK (@* Secret) :=
  match tweak with
  | .error e => .error e.again
  | .ok t =>
    let s := SecpCt.Sc.add base t
    if s.isZero == 1 then throw .underlyingCryptoError else pure (Secret.ofScalar s)

/-- `Secret.sum`, as something to state theorems with; it cannot be run. -/
noncomputable def Secret.sumOf (base : SecpCt.Sc) (tweak : PK SecpCt.Sc) : PK Secret := Secret.sum base tweak

def found {α} (o : Option α) : PK α :=
  match o with
  | some a => pure a
  | none => throw .underlyingCryptoError

/-- `secp256k1_ec_seckey_verify`: 32 bytes, nonzero, below the order. -/
def isValidSecret (b : ByteArray) : Bool := b.size == 32 && SecpCt.Sc.isKey b == 1

/-- `P256K.Signing.PrivateKey(dataRepresentation:)`: the key 32 bytes are. The bytes go into a secret cell as
they are read; whether they are a key is asked of the cell, and the cell is reduced in place. -/
def secretOf (b : ByteArray) : PK (@* Secret) :=
  if b.size != 32 then throw .incorrectKeySize
  else
    let raw := SecpCt.SecretSc.load b
    if SecpCt.SecretSc.isKey raw == 1 then pure ⟨SecpCt.SecretSc.reduceInPlace raw⟩
    else throw .underlyingCryptoError

/-- The key as 32 bytes. -/
def Secret.bytes (d : @& Secret) : ByteArray := d.scalar.bytes

/-- `d·G`, by the ladder that keeps the key in secret cells (`SecpCt/SecretLadder.lean`). -/
def pointOfSecret (d : @& Secret) : PK Point := found (SecpCt.publicPointSecret d.key)

def serializeCompressed (p : Point) : ByteArray := p.compressed
def serializeUncompressed (p : Point) : ByteArray := p.uncompressed
def xonlyBytes (p : Point) : ByteArray := p.xBytes
def hasOddY (p : Point) : Bool := p.isOdd

/-- `P256K.Signing.PublicKey(dataRepresentation:format:)`: exactly 33 (compressed) or 65 (uncompressed, or
hybrid `06`/`07` whose first byte matches y's parity) bytes that are a point of the curve. -/
def parsePublicKey (b : ByteArray) (compressed : Bool := true) : PK Point :=
  if b.size != (if compressed then 33 else 65) then throw .incorrectKeySize
  else found (if compressed then SecpCt.parseCompressed b else SecpCt.parseUncompressed b)

/-- `PrivateKey.publicKey.dataRepresentation`, compressed or uncompressed. -/
def publicKeyOf (secret : ByteArray) (compressed : Bool := true) : PK ByteArray := do
  let p ← pointOfSecret (← secretOf secret)
  return if compressed then serializeCompressed p else serializeUncompressed p

/-- `PublicKey.xonly`: the x coordinate and whether y is odd. -/
def xonlyOf (p : Point) : ByteArray × Bool := (xonlyBytes p, hasOddY p)

/-- A 32-byte tweak: a number below N (libsecp256k1 refuses one that overflows). -/
def tweak32 (t : ByteArray) : PK SecpCt.Sc :=
  if t.size != 32 then throw .incorrectParameterSize else found (SecpCt.scalar? t)

/-! ## Signing keys (`ECDSA+Tweak.swift`) -/

/-- `Signing.PrivateKey.add`: `secp256k1_ec_seckey_tweak_add`; a tweak ≥ N or a zero sum fails. -/
def privateAdd (d : @& Secret) (tw : ByteArray) : PK (@* Secret) := Secret.sum d.scalar (tweak32 tw)

/-- `PrivateKey.negation`: `N − d`. -/
def privateNegate (d : @& Secret) : @* Secret := Secret.ofScalar (SecpCt.Sc.neg d.scalar)

/-- The sum of two keys modulo N; a zero sum fails. -/
def Secret.add (a b : @& Secret) : PK (@* Secret) :=
  let s := SecpCt.Sc.add a.scalar b.scalar
  if s.isZero == 1 then throw .underlyingCryptoError else pure (Secret.ofScalar s)

/-- The product of two keys modulo N. -/
def Secret.multiply (a b : @& Secret) : PK (@* Secret) :=
  let s := SecpCt.Sc.mul a.scalar b.scalar
  if s.isZero == 1 then throw .underlyingCryptoError else pure (Secret.ofScalar s)

/-- `Signing.PublicKey.add`: `t·G + P` (`secp256k1_ec_pubkey_tweak_add`); infinity fails. -/
def publicAdd (p : Point) (tw : ByteArray) : PK Point := do
  found (SecpCt.pointAdd p (← tweak32 tw))

/-- `Signing.PublicKey.multiply`: `t·P` (`secp256k1_ec_pubkey_tweak_mul`), for a `t` from 1 to N − 1 that
may be secret. -/
def publicMultiply (p : Point) (tw : ByteArray) : PK Point := do
  let t ← (secretOf tw).mapError fun
    | .incorrectKeySize => .incorrectParameterSize
    | e => e
  found (SecpCt.pointMul t.scalar p)

/-- `PublicKey.combine`: the sum of all keys (`secp256k1_ec_pubkey_combine`); infinity fails. -/
def combine (ps : List Point) : PK Point := found (SecpCt.combine ps)

/-! ## Schnorr keys (`Schnorr+Tweak.swift`, `Schnorr+Signature.swift`) -/

/-- `secp256k1_xonly_pubkey_parse` of the first 32 bytes. -/
def parseXonly (b : ByteArray) : PK Point :=
  if b.size < 32 then throw .incorrectParameterSize
  else found (SecpCt.parseXOnly (b.extract 0 32))

/-- `Schnorr.XonlyKey.add`: `t·G + lift_x(x)`, returned as x-only bytes and the parity of y. -/
def xonlyAdd (x : ByteArray) (tw : ByteArray) : PK (ByteArray × Bool) := do
  let p ← parseXonly x
  return xonlyOf (← found (SecpCt.pointAdd p (← tweak32 tw)))

/-- `Schnorr.PrivateKey.add`: `secp256k1_keypair_xonly_tweak_add` (negate the secret when its point has
odd y, then add). -/
def keypairXonlyAdd (d : @& Secret) (tw : ByteArray) : PK (@* Secret) :=
  Secret.sum (SecpCt.evenKey d.scalar) (tweak32 tw)

/-- `Schnorr.PrivateKey.signature(message:auxiliaryRand:)`: BIP 340 with 32 bytes of auxiliary randomness,
over a message of any length. The signature is verified under the signer's own key before it is returned.
The key is lent to the signing from its secret cell: it is not written out as bytes or as a plain scalar on
the way (`SecpCt.signCellKeyed`).
`crypto-test` holds it to BIP 340's test vectors signature for signature. -/
def schnorrSign (d : @& Secret) (msg aux : ByteArray) : PK ByteArray :=
  if aux.size != 32 then throw .incorrectParameterSize else found (SecpCt.signVerifiedSecret d.key msg aux)

/-- `SchnorrSignature(dataRepresentation:)` then `XonlyKey.isValid(_:for:)`. -/
def schnorrVerify (xonly msg sig : ByteArray) : PK Bool := do
  if sig.size != 64 then throw .incorrectParameterSize
  if xonly.size < 32 then throw .incorrectParameterSize
  return SecpCt.verify sig msg (xonly.extract 0 32)

end Winnow.Keys
