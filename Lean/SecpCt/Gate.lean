import Secp.Gate
import SecpCt.Word
import SecpCt.Field
import SecpCt.Scalar
import SecpCt.Point
import SecpCt.Schnorr
import SecpCt.Ecdsa
import SecpCt.Keys
import SecpCt.Proofs
import SecpCt.ScalarProofs
import SecpCt.ScalarMulProofs
import SecpCt.CurveProofs
import SecpCt.BytesProofs
import SecpCt.KeyProofs
import SecpCt.SignProofs
import SecpCt.EcdsaProofs
import SecpCt.KeySpecs
import SecpCt.CompleteProofs
import SecpCt.SecretOps
import SecpCt.SecretLadder
import SecpCt.SecretProofs
import SecpCt.SecretLadderProofs
import SecpCt.SecretShaProofs
import SecpCt.NonceProofs

/-! # The gate for `SecpCt`: what it computes is what the specification says

Imported by the library root, so `lake build` fails if any of these depends on a `sorry` or on any axiom
beyond the standard three (`propext`, `Quot.sound`, `Classical.choice`). Primality of `P` and `N`, the
curve's abelian group law, and generator order `N` are proved unconditionally. No proof here uses
`bv_decide` or `native_decide`, which would each add an axiom the gate refuses. -/

-- the field and the scalars: each operation is the arithmetic modulo P, or modulo N
#assert_axioms SecpCt.add_spec
#assert_axioms SecpCt.sub_spec
#assert_axioms SecpCt.neg_spec
#assert_axioms SecpCt.mul_spec
#assert_axioms SecpCt.canon_spec
#assert_axioms SecpCt.inv_spec
#assert_axioms SecpCt.Fe.ctEq_spec
#assert_axioms SecpCt.Fe.ctEq_eq_sameVar
#assert_axioms SecpCt.Sc.add_spec
#assert_axioms SecpCt.Sc.neg_spec
#assert_axioms SecpCt.Sc.mul_spec
#assert_axioms SecpCt.Sc.inv_spec
#assert_axioms SecpCt.Sc.isHigh_spec
#assert_axioms SecpCt.Sc.ctEq_spec
#assert_axioms SecpCt.Sc.ctEq_eq_sameVar
-- keys and BIP 340: the public key is the specification's, the signature the reference's (`Secp.Bip340.signWith`)
#assert_axioms SecpCt.publicKey_spec
#assert_axioms SecpCt.addRaw_spec
#assert_axioms SecpCt.signRaw_eq
#assert_axioms SecpCt.sign_eq
-- ECDSA: the signature is the reference's (`Secp.Ecdsa.signWith`)
#assert_axioms SecpCt.Ecdsa.signRaw_eq
#assert_axioms SecpCt.Ecdsa.sign_eq
-- the curve: multiplying any point of it, doubling, and reading a result off, are the specification's
#assert_axioms SecpCt.rep_add
#assert_axioms SecpCt.rep_double
#assert_axioms SecpCt.mul_rep
#assert_axioms SecpCt.mulPublic_rep
#assert_axioms SecpCt.affine_spec
-- generator order N and prime-order subgroup algebra
#assert_axioms SecpCt.smul_N_G
#assert_axioms SecpCt.nsmul_mod_N
#assert_axioms SecpCt.smul_G_ne_inf
#assert_axioms SecpCt.smul_neg_G
-- public keys: soundness and lossless round-trip completeness
#assert_axioms SecpCt.Fe.sqrt?_complete
#assert_axioms SecpCt.liftX?_spec
#assert_axioms SecpCt.liftX?_complete
#assert_axioms SecpCt.parseXOnly_spec
#assert_axioms SecpCt.parseXOnly_xBytes
#assert_axioms SecpCt.parseCompressed_spec
#assert_axioms SecpCt.parseCompressed_compressed
#assert_axioms SecpCt.parseUncompressed_spec
#assert_axioms SecpCt.scalar?_spec
-- tweaks: the specification's sums and products
#assert_axioms SecpCt.generatorMul_spec
#assert_axioms SecpCt.publicPoint_spec
#assert_axioms SecpCt.publicPoint_complete
#assert_axioms SecpCt.pointAdd_spec
#assert_axioms SecpCt.pointMul_spec
#assert_axioms SecpCt.combine_spec
#assert_axioms SecpCt.evenKey_spec
-- verification and signing completeness: accepted iff curve equation holds, and `sign` always verifies
#assert_axioms SecpCt.verify_sound
#assert_axioms SecpCt.verify_sign
#assert_axioms SecpCt.signVerified_verifies
#assert_axioms SecpCt.signVerified_eq_sign
#assert_axioms SecpCt.Ecdsa.verify_sound
#assert_axioms SecpCt.Ecdsa.verify_sign
#assert_axioms SecpCt.Ecdsa.signVerified_verifies
#assert_axioms SecpCt.Ecdsa.signVerified_eq_sign
-- the loops that run count in a machine word, and each is the loop it replaced; signing multiplies the secret
-- by the generator once, and is what it was
#assert_axioms SecpCt.Fe.power_eq_powerRange
#assert_axioms SecpCt.Sc.power_eq_powerRange
#assert_axioms SecpCt.Point.mul_eq_mulRange
#assert_axioms SecpCt.signRaw_def
#assert_axioms SecpCt.signVerified_eq_twice
-- `@[secret]` + `@*` linear field and scalar kernels match `Fe` / `Sc` bit-for-bit
#assert_axioms SecpCt.SecretFe.canonInPlace_toFe
#assert_axioms SecpCt.SecretFe.addInPlace_toFe
#assert_axioms SecpCt.SecretFe.subInPlace_toFe
#assert_axioms SecpCt.SecretFe.chooseInPlace_toFe
#assert_axioms SecpCt.SecretFe.ctEq_eq
#assert_axioms SecpCt.SecretFe.tempStackEq_eq
#assert_axioms SecpCt.SecretSc.reduceOnceInPlace_toSc
#assert_axioms SecpCt.SecretSc.addInPlace_toSc
#assert_axioms SecpCt.SecretSc.chooseInPlace_toSc
#assert_axioms SecpCt.SecretSc.ctEq_eq
#assert_axioms SecpCt.SecretSc.isBelowN_eq
#assert_axioms SecpCt.SecretSc.isBelowNWords_eq
#assert_axioms SecpCt.SecretSc.isKey_eq
-- the rest of what deriving a public key needs, under secret types: multiplication in a cell, the scalar read
-- out of bytes and reduced, and what is revealed at the end
#assert_axioms SecpCt.SecretFe.mulInPlace_toFe
#assert_axioms SecpCt.SecretFe.setInPlace_toFe
#assert_axioms SecpCt.SecretFe.isZero_eq
#assert_axioms SecpCt.SecretFe.reveal_eq
#assert_axioms SecpCt.SecretSc.reduceInPlace_toSc
#assert_axioms SecpCt.SecretSc.load_reduce
#assert_axioms SecpCt.SecretSc.load_isKey
-- what signing adds to the scalars: negation by a mask, the zero test, and a product in three steps on a wide
-- cell, which is `Sc.mul`
#assert_axioms SecpCt.select64_eq_select
#assert_axioms SecpCt.SecretSc.negIfInPlace_toSc
#assert_axioms SecpCt.SecretSc.lowSInPlace_toSc
#assert_axioms SecpCt.SecretSc.toBytes_eq
#assert_axioms SecpCt.SecretSc.inv_toSc
#assert_axioms SecpCt.SecretSc.isZero_eq
#assert_axioms SecpCt.SecretWide.setLowInPlace_low
#assert_axioms SecpCt.SecretWide.mulInPlace_words
#assert_axioms SecpCt.SecretSc.reduceWideInPlace_toSc
#assert_axioms SecpCt.SecretSc.mul_steps
-- SHA-256 on a secret cell: the standard's compression is the rounds and schedules of `Sha256Words` on a block's
-- sixteen words, and that is what `SecretSha256.compress` leaves in the cell
#assert_axioms SecpCt.Sha256.compress_eq_words
#assert_axioms SecpCt.SecretSha256.compress_chain
-- the secret number of a signature, hashed on a cell: what padding appends, a hash as a chain of blocks, the
-- block that holds the key, the digest as a scalar, and the whole as BIP 340's / ECDSA's line
#assert_axioms SecpCt.Sha256.pad_eq
#assert_axioms SecpCt.Sha256.hash_eq_chain
#assert_axioms SecpCt.Sha256.hash_two_blocks
#assert_axioms SecpCt.SecretSha256.compress_keyBlock
#assert_axioms SecpCt.SecretSha256.absorb_chain
#assert_axioms SecpCt.SecretSha256.digestInPlace_toSc
#assert_axioms SecpCt.SecretSc.nonce_toSc
#assert_axioms SecpCt.SecretSc.ecdsaNonce_toSc
-- signing on secret cells is the signing every other theorem here is about
#assert_axioms SecpCt.signRawKeyed_def
#assert_axioms SecpCt.Ecdsa.signRaw_def
-- and signing / tweaking / point multiplication with a key lent from its cell is what it was
#assert_axioms SecpCt.SecretSc.load_bytes
#assert_axioms SecpCt.signVerifiedSecret_eq
#assert_axioms SecpCt.Ecdsa.signVerifiedSecret_eq
#assert_axioms SecpCt.pointMulSecret_eq
#assert_axioms SecpCt.evenKeySecret_toSc
-- the ladder on its cells: each step is the lines of `Point.double` and `Point.add` it stands for, the loop is
-- `Point.mulFrom`, the power loop is `Fe.powerFrom`, the division is `Fe.inv`
#assert_axioms SecpCt.SecretLadder.double_spec
#assert_axioms SecpCt.SecretLadder.add_spec
#assert_axioms SecpCt.SecretLadder.choose_spec
#assert_axioms SecpCt.SecretLadder.run_spec
#assert_axioms SecpCt.SecretLadder.powerFrom_spec
#assert_axioms SecpCt.SecretLadder.invert_spec
-- so multiplying under secret types is `Point.mul`, and the public key it gives is the public key
#assert_axioms SecpCt.SecretSc.mulAffine_eq
#assert_axioms SecpCt.publicRaw_def
#assert_axioms SecpCt.publicPointSecret_eq

#assert_all_axioms SecpCt
