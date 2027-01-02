import Secp.Gate
import PqcCt.KeccakProofs
import PqcCt.MlKemProofs

/-! # The verification gate for `PqcCt`

Imported by `PqcCt.lean`, so `lake build PqcCt` fails if any theorem below uses `sorry` or any
axiom beyond Lean's standard three (`propext`, `Quot.sound`, `Classical.choice`). -/

#assert_axioms PqcCt.KeccakProofs.round_row_decomp
#assert_axioms PqcCt.KeccakProofs.permute_def

#assert_axioms PqcCt.MlKemProofs.sMontReduce_eq
#assert_axioms PqcCt.MlKemProofs.sBarrettReduce_eq
#assert_axioms PqcCt.MlKemProofs.sCanonQ_eq
#assert_axioms PqcCt.MlKemProofs.sCompress1_eq
#assert_axioms PqcCt.MlKemProofs.sCompress4_eq
#assert_axioms PqcCt.MlKemProofs.sCompress10_eq
#assert_axioms PqcCt.MlKemProofs.montgomeryReduce_spec
#assert_axioms PqcCt.MlKemProofs.fqmul_spec
#assert_axioms PqcCt.MlKemProofs.barrettReduce_spec
#assert_axioms PqcCt.MlKemProofs.caddq_spec
#assert_axioms PqcCt.MlKemProofs.csubq_spec
#assert_axioms PqcCt.MlKemProofs.canonQ_spec
#assert_axioms PqcCt.MlKemProofs.compress1_spec
#assert_axioms PqcCt.MlKemProofs.compress4_spec
#assert_axioms PqcCt.MlKemProofs.compress10_spec
#assert_axioms PqcCt.MlKemProofs.ntt_invNtt_butterfly_spec
#assert_axioms PqcCt.MlKemProofs.butterfly_roundtrip_modQ
#assert_axioms PqcCt.MlKemProofs.basemul_spec

#assert_all_axioms PqcCt
