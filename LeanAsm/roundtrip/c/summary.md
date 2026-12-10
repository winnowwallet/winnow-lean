# Stage 1: Multi-Pass `Lean -> C -> Lean` Round-Trip Summary

Pipeline executed on Silo's pinned `SecpCt/Field.lean` via `lake env lean -c`:
`Lean_0 (SecpCt) -> C_1 -> Lean_1 -> C_2 -> Lean_2 -> C_3 -> Lean_3 -> C_4`.

## C Pass-by-Pass Metrics (`C_1 .. C_4`)

| Function | Pass | C Lines | Locals (`u64`/`u8`/`obj`) | `if` (refcount / data) | `goto` (refcount / data) | Alpha SHA-256 | Raw SHA-256 (mod sym) |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `Fe.add` | `C_1` | 137 | 98 (`93`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `287e97f8d08f332a` | `0d502eb862aa80f3` |
| `Fe.add` | `C_2` | 137 | 98 (`93`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `287e97f8d08f332a` | `8605cee887e61e28` |
| `Fe.add` | `C_3` | 137 | 98 (`93`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `287e97f8d08f332a` | `8605cee887e61e28` |
| `Fe.add` | `C_4` | 137 | 98 (`93`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `287e97f8d08f332a` | `8605cee887e61e28` |
| `Fe.sub` | `C_1` | 104 | 65 (`60`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `4cf26499ba1cafa3` | `830a9e53e483659d` |
| `Fe.sub` | `C_2` | 104 | 65 (`60`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `4cf26499ba1cafa3` | `e2fd64a6b2cb38db` |
| `Fe.sub` | `C_3` | 104 | 65 (`60`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `4cf26499ba1cafa3` | `e2fd64a6b2cb38db` |
| `Fe.sub` | `C_4` | 104 | 65 (`60`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `4cf26499ba1cafa3` | `e2fd64a6b2cb38db` |
| `Fe.choose` | `C_1` | 65 | 26 (`21`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `f4bde796d00290fb` | `70dbc3bb3f54b290` |
| `Fe.choose` | `C_2` | 65 | 26 (`21`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `f4bde796d00290fb` | `49245a234b5b7d45` |
| `Fe.choose` | `C_3` | 65 | 26 (`21`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `f4bde796d00290fb` | `49245a234b5b7d45` |
| `Fe.choose` | `C_4` | 65 | 26 (`21`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `f4bde796d00290fb` | `49245a234b5b7d45` |
| `Fe.same` | `C_1` | 43 | 12 (`8`/`4`/`0`) | 3 (`0` / `3`) | 0 (`0` / `0`) | `675aaa452607c5c9` | `0ab140ced7c3600a` |
| `Fe.same` | `C_2` | 43 | 12 (`8`/`4`/`0`) | 3 (`0` / `3`) | 0 (`0` / `0`) | `675aaa452607c5c9` | `505aa1fd5be63ac5` |
| `Fe.same` | `C_3` | 43 | 12 (`8`/`4`/`0`) | 3 (`0` / `3`) | 0 (`0` / `0`) | `675aaa452607c5c9` | `505aa1fd5be63ac5` |
| `Fe.same` | `C_4` | 43 | 12 (`8`/`4`/`0`) | 3 (`0` / `3`) | 0 (`0` / `0`) | `675aaa452607c5c9` | `505aa1fd5be63ac5` |
| `Fe.mul` | `C_1` | 800 | 761 (`756`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `d626948c4d283f56` | `4eeb607bd7e876c7` |
| `Fe.mul` | `C_2` | 800 | 761 (`756`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `d626948c4d283f56` | `286a5756f1464282` |
| `Fe.mul` | `C_3` | 800 | 761 (`756`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `d626948c4d283f56` | `286a5756f1464282` |
| `Fe.mul` | `C_4` | 800 | 761 (`756`/`2`/`3`) | 2 (`2` / `0`) | 4 (`4` / `0`) | `d626948c4d283f56` | `286a5756f1464282` |

## Lean Pass-by-Pass Metrics (`Lean_0 .. Lean_3`)

| Function | Pass | Lean Lines | `let` Bindings | Data Branches | Norm SHA-256 |
| --- | --- | ---: | ---: | ---: | --- |
| `Fe.add` | `Lean_0` | 10 | 8 | 0 | `6ece99e5cad1563e` |
| `Fe.add` | `Lean_1` | 95 | 93 | 0 | `d47dccce865aa09b` |
| `Fe.add` | `Lean_2` | 95 | 93 | 0 | `d47dccce865aa09b` |
| `Fe.add` | `Lean_3` | 95 | 93 | 0 | `d47dccce865aa09b` |
| `Fe.sub` | `Lean_0` | 10 | 8 | 0 | `9e232f2186a9793f` |
| `Fe.sub` | `Lean_1` | 62 | 60 | 0 | `3b59a6535bdbc877` |
| `Fe.sub` | `Lean_2` | 62 | 60 | 0 | `3b59a6535bdbc877` |
| `Fe.sub` | `Lean_3` | 62 | 60 | 0 | `3b59a6535bdbc877` |
| `Fe.choose` | `Lean_0` | 2 | 0 | 0 | `c3f068559a1115eb` |
| `Fe.choose` | `Lean_1` | 23 | 21 | 0 | `50d16b7779e51806` |
| `Fe.choose` | `Lean_2` | 23 | 21 | 0 | `50d16b7779e51806` |
| `Fe.choose` | `Lean_3` | 23 | 21 | 0 | `50d16b7779e51806` |
| `Fe.same` | `Lean_0` | 1 | 0 | 3 | `324fa0b1959842f4` |
| `Fe.same` | `Lean_1` | 26 | 12 | 3 | `14d6fdd90e4e5a6a` |
| `Fe.same` | `Lean_2` | 26 | 12 | 3 | `14d6fdd90e4e5a6a` |
| `Fe.same` | `Lean_3` | 26 | 12 | 3 | `14d6fdd90e4e5a6a` |
| `Fe.mul` | `Lean_0` | 18 | 16 | 0 | `fec15e39b542bde8` |
| `Fe.mul` | `Lean_1` | 758 | 756 | 0 | `81e8bea6b8f315fa` |
| `Fe.mul` | `Lean_2` | 758 | 756 | 0 | `81e8bea6b8f315fa` |
| `Fe.mul` | `Lean_3` | 758 | 756 | 0 | `81e8bea6b8f315fa` |

## Fixed-Point Convergence Analysis

| Function | `C_1 == C_2` (alpha) | `C_2 == C_3 == C_4` (alpha) | `C_2 == C_3 == C_4` (raw) | `Lean_1 == Lean_2 == Lean_3` | Converged At |
| --- | :---: | :---: | :---: | :---: | :---: |
| `Fe.add` | YES | YES | YES | YES | Pass 1 (`C_1 == C_2 == C_3 == C_4`) |
| `Fe.sub` | YES | YES | YES | YES | Pass 1 (`C_1 == C_2 == C_3 == C_4`) |
| `Fe.choose` | YES | YES | YES | YES | Pass 1 (`C_1 == C_2 == C_3 == C_4`) |
| `Fe.same` | YES | YES | YES | YES | Pass 1 (`C_1 == C_2 == C_3 == C_4`) |
| `Fe.mul` | YES | YES | YES | YES | Pass 1 (`C_1 == C_2 == C_3 == C_4`) |

## Observations

1. **Immediate Pass-1 alpha fixed point (`C_1 == C_2 == C_3 == C_4`) and Pass-2 raw byte-for-byte fixed point (`C_2 == C_3 == C_4`)**:
   Once `Lean_0` is lowered to flat `UInt64` SSA bindings (`Lean_1`), Lean 4's LCNF pipeline (`Simp`, `ResetReuse`, `Borrow`, `EmitC`) is completely idempotent:
   - Every constant-time field operation (`Fe.add`, `Fe.sub`, `Fe.choose`, `Fe.mul`) keeps `0` data `if`s and re-synthesizes the exact same `2` refcount `if`s (`!lean_is_exclusive(b)`) and `4` `goto`s (`v_resetjp_`, `v_reusejp_`) with `a` borrowed and `b` owned.
   - The negative control `Fe.same` preserves its `3` short-circuit data `if`s, `0` refcount `if`s, and `0` `goto`s across all four C passes.
2. **Why `Bool` reconstruction from C `uint8_t` matters (`Fe.same`)**:
   Lean's C ABI erases `Bool` (`false = 0, true = 1`) to `uint8_t`. Lifting `lean_uint64_dec_eq` + `if (v == 0)` back to `Bool` (`match v with | false => ... | true => ...`) preserves the exact LCNF IR (`43` C lines, `12` locals, `3` data `if`s, `0` `goto`s). By contrast, lifting `uint8_t` literally as `UInt8` (`if a == b then (1 : UInt8) else 0` + `if x == 0`) causes LCNF to emit extra `lean_uint8_dec_eq` checks and join points, inflating `Fe.same` on `C_2` from `43 -> 137` lines, `12 -> 34` locals, `3 -> 8` data `if`s, and `0 -> 8` `goto`s.
