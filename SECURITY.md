# Bug and security reports

Report bugs, including security vulnerabilities, in a
[public GitHub issue](https://github.com/winnowwallet/winnow-lean/issues/new).
Include the affected version, steps to reproduce, expected and actual behavior,
and relevant logs or a minimal example.

Do not include recovery words, private keys, credentials, or personal wallet data.

Reports and fixes are tracked publicly. The
[findings register](docs/security/findings.md) records security findings and
their disposition; its entries from SEC-039 on are the Lean app's. The other
files in [docs/security](docs/security/README.md) are dated records of the Swift
app's audits. What the Lean app is checked by is in
[docs/testing.md](docs/testing.md) and [PORT.md](PORT.md).

## Timing side channels

Winnow's cryptography is written in Lean.

Its secp256k1 code is one implementation, `Lean/SecpCt`: the field, scalars,
points, reading keys, tweaks, BIP340 and ECDSA, on machine words. Everything the
app does on the curve runs on it: signing, deriving keys (BIP32), Taproot
tweaks, sending silent payments and checking signatures. It is written so that
what is done with a secret is the same work whatever the secret is. The
multiplication of a key or a nonce, the sums and negations of keys and the
arithmetic of a signature have no branch on a secret and no table looked up by
one. What is public (the tweak of a public derivation, a signature being
checked) is handled plainly. The rest of the wallet reaches it through
`Lean/Winnow/Keys/Secp256k1.lean`, where a secret key is a type that is never a
`Nat` and cannot be printed or compared.

Each operation is proved against the curve as specified
(`Lean/SecpCt/Gate.lean`: over 1,100 theorems, no axiom beyond Lean's three; primality of both `P` and `N`,
the curve's abelian group law, and generator order `N` are proved unconditionally in
`Lean/Secp/Proofs/Primes.lean` and `Lean/Secp/Proofs/Group.lean`). The proofs are about the source. The
compiled code is held to answers computed without it (`Lean/Vectors/secp-known-answers.json`, by
`scripts/secp-vectors`; the vectors of BIP340, BIP32, BIP341 and BIP352; signatures OpenSSL made) and to
Bitcoin Core on regtest. Nothing that ships is a second implementation to compare with. A signature is still
verified before it leaves, by code that shares the field and point arithmetic with the signing it checks;
what that check accepting means is itself proved (`verify_sound`, `Ecdsa.verify_sound`).

What the proofs and tests say is that the answers are right. Secret keys, nonces, signing (BIP 340 and
ECDSA), Taproot tweaks, and scalar arithmetic run in `@[secret]` linear cells checked by the Lean++ compiler
and audited on compiled ARM64 binaries by `lean-bincheck` (`scripts/audit-secret-keys`,
`docs/secpct-secret-v1-migration.md`). Even so, the app does not rely on constant-time execution alone, and
the list below is what it relies on for every signature.

The AES code behind backup encryption (`Lean/Winnow/Crypto/AES.lean`, `AESGCM.lean`) computes `SubBytes` and
`MixColumns` algebraically and branchlessly without secret-indexed S-box or T-table lookups, and is checked
against FIPS 197, Wycheproof, and CryptoKit test vectors. It is not a hardware-accelerated AES implementation
and is not audited by `lean-bincheck`.

That is an acceptable risk for this app because of how it is used:

- Signing is rare and the user approves each payment on screen. Nothing outside
  the app can ask it to sign, so no one can collect the many timed signatures a
  timing attack needs.
- There is no remote oracle: no peer or server can make the app sign, derive a
  key or decrypt. The app does no secret-key work on what peers send it (it
  sends silent payments but does not scan for them).
- BIP340 nonces are derived from the key, the message and fresh auxiliary
  randomness for each signature, so even signing the same message again does not
  repeat a nonce. ECDSA nonces are made the same way under tags of their own
  (`Lean/Secp/Signing.lean`), not by RFC 6979, so a key used for both kinds of
  signature never has one nonce in both.
- The app runs sandboxed on the user's own device (iOS's app sandbox; the App
  Sandbox on the Mac). Another app cannot run code in its process, and code that
  can measure its cache timing closely enough is already past the sandbox.
- With a Ledger, the Ledger signs on the device; Winnow's own key is only one of
  the multisig signers.
- The backup key is used rarely: when a backup is written or restored.

Do not reuse this code where those conditions do not hold: in servers, signing
services, shared or multi-tenant hosts, or anything that signs, derives keys,
encrypts or decrypts on someone else's request. Use a constant-time library
such as libsecp256k1 or the platform's hardware AES there.
