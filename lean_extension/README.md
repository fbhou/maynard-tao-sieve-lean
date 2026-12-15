# `XorOpenProblems` — Paper V Lean 4 Extension (`v4.36.0`)

This directory archives the Lean 4 (`v4.36.0`, Mathlib4) extension library `XorOpenProblems` accompanying **Paper V** (*The Exact Constant, Inverse-Logarithmic Asymptotics, and Upper Spectral Structure of the Maynard–Tao Sieve Operator*). It builds directly atop the compiled `MaynardTaoAnalytic` library in `../lean_analytic/`.

## Scope and Audit Summary

- **Source files:** `341` `.lean` modules (`46,770` lines total, including the `64` integer nodal-check chunks `Mesh/Block00.lean`–`Mesh/Block63.lean` verifying all `160,801` mesh nodes of the in-kernel upper bound on $c$).
- **Audited headline declarations:** `293` declarations in [`Audit.lean`](Audit.lean), with full kernel build and `#print axioms` output recorded verbatim in [`Audit.log`](Audit.log).
- **Axiom hygiene:** Strictly within `{propext, Classical.choice, Quot.sound}`; `0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `native_decide`, `0` compiler warnings.

## Main Namespaces in `Audit.lean`

| Namespace | Audited Decls | Headline Mathematical Coverage |
|---|---:|---|
| `Ladder`, `Coefficient`, `DirectUpper` | 72 | Unconditional inverse-logarithmic expansion $M_n = \log n + c + \beta/\log n + o(1/\log n)$, uniqueness $\beta > 0$, conditional implication $c \ge -0.260869 \implies \beta > 0.2602$ |
| `Tilt`, `Laplace`, `PriceTable` | 53 | Pure-Lean two-decimal enclosure $-0.2648 < c \le -0.25501$, $\beta > 0.2548$, and all-dimension bound $M_n > \log n - 0.37136$ |
| `Charge`, `Count`, `Marked`, `Weighted` | 51 | Universal finiteness of upper eigenvalues $N_+(A_u; B(u)) < \infty$ for all $u \in (0,\infty)^n$, unweighted rank-one criterion, and exact marked-weight threshold interval $(0, q_*(u)]$ |
| `Face`, `Bridge`, `Variation`, `Signed`, `Ky`, `Transition` | 112 | Zero-face identity, adjacent spectral-gap recurrence and finite-window bounds, unconditional quadratic variation ($\le 2\log 2$ on dyadic blocks), sharp critical-weight bridge $M_d(q_{d,2}^{-1}-1) = \log\frac{1}{d\gamma_d} + o(1)$, and polynomial-gap equivalence |
| `Directions` + root `compression`, `threshold_of_comparison` | 5 | Abstract finite-rank normal lower bound and Hilbert–Schmidt polynomial compression theorem (`RankKernel.lean`) |

## Reproducing the Live Build

Once `../lean_analytic/` has been built with Lean 4 `v4.36.0` (so its `.lake/build/lib/lean` and Mathlib `.lake/packages` are populated), run:

```powershell
pwsh -NoLogo -NoProfile -ExecutionPolicy Bypass -File .\Check.ps1 -Build E:\Temp\lean_ext_build
```

The root `../verify_all.ps1` automatically audits `Audit.log` against all `293` declarations in `Audit.lean` (and accepts `-BuildExtension` to invoke `Check.ps1` live).
