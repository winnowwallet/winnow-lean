import PqcCt.Shrincs.Shrincs
import PqcCt.Shrincs.State

/-! # `PqcCt.Shrincs`: BIP SHRINCS Draft v0.2.0 (SHA-256 + `SecpCt.SecretSha256`)

Rebased from `winnow-lean-shrincs` (`5cb2067`) onto `v4.38.0-lnpp.4` with all secret-keyed hashing
(`PRF`, `PRF_msg_sl`, `PRF_msg_sf`) routed through `SecpCt.SecretSha256.compress`. -/
