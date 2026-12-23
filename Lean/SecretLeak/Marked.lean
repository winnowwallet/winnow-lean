import SecpCt.SecretOps

/-! # A leak the compiler must refuse (`scripts/audit-secret-keys --leak`)

One step of a multiplication written the fast way: add only where the scalar's bit is set. How long it takes
then says what the bit was. `SecretFe.chooseInPlace` exists so that nobody has to write this; this file
writes it anyway, marked `@[secret]`, to show that the fork's compiler does not let it through:

    `@[secret]` function `SecpCt.SecretLeak.addIfSet` branches on a secret value

No library has this file as a root and nothing imports it: `lake build` never sees it. The audit script
compiles it and fails unless the compiler fails with that message. `Unmarked.lean` is the same step with the
mark and the secret type taken off, for the check that comes after the compiler. -/

set_option compiler.postponeCompile false

namespace SecpCt.SecretLeak

/-- `b + a` if `bit` is 1, else `b`: the addition is skipped for a bit of 0. -/
@[noinline, secret]
def addIfSet (bit : UInt64) (a : @& SecretFe) (b : @* SecretFe) : @* SecretFe :=
  if bit == 1 then SecretFe.addInPlace a b else b

end SecpCt.SecretLeak
