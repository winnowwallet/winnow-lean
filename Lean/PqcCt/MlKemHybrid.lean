import PqcCt.MlKemSecret
import Secp.Sha256

/-! # Hybrid KEM combiners: `X25519MLKEM768` and `MLKEM768-P256` (`PqcCt.MlKemHybrid`)

Wire framing and domain-separated KDF combiners pairing FIPS 203 `ML-KEM-768` with classical
`X25519` (TLS 1.3 group `0x11EC`, `draft-ietf-tls-ecdhe-mlkem`) and `P-256` (MailVault HPKE
`MLKEM768-P256`). Classical DH operations stay in the platform/enclave layer so `PqcCt` stays
zero-OS-dependency and small. -/

namespace PqcCt.MlKemHybrid

open MlKem768

/-! ## Wire Sizes -/

def x25519PkSize : Nat := 32
def x25519CtSize : Nat := 32
def x25519SsSize : Nat := 32

def x25519MlKemPkSize : Nat := ekSize + x25519PkSize       -- 1216 bytes
def x25519MlKemCtSize : Nat := ctSize + x25519CtSize       -- 1120 bytes
def x25519MlKemRawSsSize : Nat := ssSize + x25519SsSize    -- 64 bytes

def p256PkSize : Nat := 65                                 -- uncompressed SEC1 point (0x04 || x || y)
def p256CtSize : Nat := 65
def p256SsSize : Nat := 32

def mlKemP256PkSize : Nat := ekSize + p256PkSize           -- 1249 bytes
def mlKemP256CtSize : Nat := ctSize + p256CtSize           -- 1153 bytes
def mlKemP256SsSize : Nat := 32

/-! ## `X25519MLKEM768` (TLS 1.3 `0x11EC` & X-Wing Combiner) -/

/-- Parse a 1216-byte `X25519MLKEM768` public key share into `(mlkemEk, x25519Pk)`. -/
def splitX25519MlKemPk (pk : ByteArray) : Option (ByteArray × ByteArray) :=
  if pk.size == x25519MlKemPkSize then
    let ek := pk.extract 0 ekSize
    let xPk := pk.extract ekSize x25519MlKemPkSize
    if checkEncapsulationKey ek then some (ek, xPk) else none
  else none

/-- Parse a 1120-byte `X25519MLKEM768` ciphertext/server share into `(mlkemCt, x25519Ct)`. -/
def splitX25519MlKemCt (ct : ByteArray) : Option (ByteArray × ByteArray) :=
  if ct.size == x25519MlKemCtSize then
    some (ct.extract 0 ctSize, ct.extract ctSize x25519MlKemCtSize)
  else none

/-- `draft-ietf-tls-ecdhe-mlkem` raw TLS 1.3 `X25519MLKEM768` combiner: `mlkem_ss (32B) || x25519_ss (32B)`. -/
def combineX25519MlKemTls (mlkemSs x25519Ss : ByteArray) : Option ByteArray :=
  if mlkemSs.size == ssSize && x25519Ss.size == x25519SsSize then
    some (mlkemSs ++ x25519Ss)
  else none

/-- X-Wing-style SHA3-256 domain-separated combiner:
`SHA3-256(mlkem_ss || x25519_ss || x25519_ct || x25519_pk || "\./^\\")`. -/
def combineX25519MlKemSha3 (mlkemSs x25519Ss x25519Ct x25519Pk : ByteArray) : Option ByteArray :=
  if mlkemSs.size == ssSize && x25519Ss.size == x25519SsSize &&
     x25519Ct.size == x25519CtSize && x25519Pk.size == x25519PkSize then
    let label : ByteArray := ⟨#[0x5c, 0x2e, 0x2f, 0x5e, 0x5c, 0x5c]⟩ -- "\\./^\\\\"
    some (Keccak.sha3_256 (mlkemSs ++ x25519Ss ++ x25519Ct ++ x25519Pk ++ label))
  else none

/-! ## `MLKEM768-P256` (MailVault HPKE Hybrid Combiner) -/

/-- Parse a 1249-byte `MLKEM768-P256` public key into `(mlkemEk, p256Pk)`. -/
def splitMlKemP256Pk (pk : ByteArray) : Option (ByteArray × ByteArray) :=
  if pk.size == mlKemP256PkSize then
    let ek := pk.extract 0 ekSize
    let pPk := pk.extract ekSize mlKemP256PkSize
    if checkEncapsulationKey ek then some (ek, pPk) else none
  else none

/-- Parse a 1153-byte `MLKEM768-P256` encapsulated key into `(mlkemCt, p256Enc)`. -/
def splitMlKemP256Ct (ct : ByteArray) : Option (ByteArray × ByteArray) :=
  if ct.size == mlKemP256CtSize then
    some (ct.extract 0 ctSize, ct.extract ctSize mlKemP256CtSize)
  else none

/-- Domain-separated `MLKEM768-P256` hybrid combiner (32-byte output for `AES-256-GCM` HPKE):
`SHA3-256("MLKEM768-P256" || mlkem_ss || p256_ss || p256_enc || p256_pk || mlkem_ct)`. -/
def combineMlKemP256 (mlkemSs p256Ss p256Enc p256Pk mlkemCt : ByteArray) : Option ByteArray :=
  if mlkemSs.size == ssSize && p256Ss.size == p256SsSize &&
     p256Enc.size == p256CtSize && p256Pk.size == p256PkSize && mlkemCt.size == ctSize then
    let label := "MLKEM768-P256".toUTF8
    some (Keccak.sha3_256 (label ++ mlkemSs ++ p256Ss ++ p256Enc ++ p256Pk ++ mlkemCt))
  else none

end PqcCt.MlKemHybrid
