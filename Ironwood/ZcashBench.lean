import PastaBench.Run

/-! # zcash-bench

`zcash-bench` runs the checks and the full timings of `PastaBench.run`; `zcash-bench --quick` shortens the
timings. Exit status 1 if a check fails. -/

def main (args : List String) : IO UInt32 := do
  return if (← PastaBench.run (args.contains "--quick") IO.println) then 0 else 1
