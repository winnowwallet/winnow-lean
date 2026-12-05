import PastaBench.Native

/-! # zcash-bench-native

The routines of `zcash-bench` again in C (`native/pasta_native.c`), each checked against the Lean and then
timed; `--quick` shortens the timings. Built by `native/build`, which compiles the C first. Exit status 1 if a
check fails. -/

def main (args : List String) : IO UInt32 := do
  return if (← PastaBench.Native.run (args.contains "--quick") IO.println) then 0 else 1
