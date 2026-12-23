import SecpCt.Field

/-! # The same leak with the compiler's check out of the way (`scripts/audit-secret-keys --leak`)

`Marked.lean`'s step on the plain `Fe`, with no `@[secret]`: the compiler has nothing to check and compiles
it. The audit script then tells the binary audit what the compiler was not told, that `bit` and the two
field elements are secret, by a manifest entry written by hand, and fails unless the audit reports a branch
on a secret in the compiled function, on arm64 and on x86-64.

No library has this file as a root and nothing imports it. -/

namespace SecpCt.SecretLeak

/-- `b + a` if `bit` is 1, else `b`: the addition is skipped for a bit of 0. -/
@[noinline]
def addIfSetPlain (bit : UInt64) (a b : Fe) : Fe :=
  if bit == 1 then Fe.add a b else b

end SecpCt.SecretLeak
