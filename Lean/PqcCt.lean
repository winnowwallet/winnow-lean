import PqcCt.Keccak
import PqcCt.MlKemHybrid
import PqcCt.BootVerify
import PqcCt.Shrincs
import PqcCt.Gate

/-! # `PqcCt`: Constant-Time Post-Quantum Cryptography Primitives

Zero-OS-dependency library beside `SecpCt`:
- `PqcCt.Keccak`: FIPS 202 `Keccak-f[1600]`, `SHA3-256`, `SHA3-512`, `SHAKE128`, `SHAKE256` (pure +
  spill-free `@* SecretBuffer` secret sponge).
- `PqcCt.MlKem768` / `PqcCt.MlKemHybrid`: FIPS 203 ML-KEM-768 (64-byte `(d, z)` seed at rest,
  streamed `A-hat`, signed Montgomery/Barrett reductions, constant-time FO implicit rejection, and
  `X25519MLKEM768` / `MLKEM768-P256` hybrid combiners).
- `PqcCt.Shrincs`: BIP SHRINCS Draft v0.2.0 (`bitcoin/bips#2407`) routing secret hashing (`PRF`,
  `PRF_msg_sl`, `PRF_msg_sf`) through `SecpCt.SecretSha256.compress`.
- `PqcCt.BootVerify`: standalone minimal-TCB FXMSS / XMSS SHA-256 verifier for early boot images.

Importing `PqcCt.Gate` ensures `lake build PqcCt` verifies every proof with standard axioms only. -/
