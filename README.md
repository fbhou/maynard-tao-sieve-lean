# Maynard–Tao Sieve Operator Series — Manuscripts and Verification Archive (`2026`)

**Author:** Quanxi Ju  
**Declared AI tools:** Gemini 4 Neon, GPT-6.2 Sol (Papers I–II), and GPT-6.3 Astra (Paper II extended smooth tuples; Papers III–VIII) — primarily AI-generated mathematical derivations, proofs, and companion code developed under human direction and iterative cross-model auditing. Statement-to-prose correspondence has not yet undergone a line-by-line human review.  
**Date:** December 15, 2026

This repository archives an eight-paper series on the analytic, spectral, asymptotic, and combinatorial theory of the multidimensional Maynard–Tao sieve operator $A_u = \sum_{i=1}^k u_i T_i^* T_i$ on $L^2(\Delta_k)$, together with companion Lean 4 (`v4.36.0`) formalizations, exact rational/integer certificate verifiers, and the automated reproduction script [`verify_all.ps1`](verify_all.ps1).

---

## Papers in the Series

1. **Paper I — Operator & Spectral Foundations (`hexagon:2612.00877`):**  
   *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator*  
   [PDF](paper1/paper1_maynard_tao_spectral_theory_2026.pdf) · [LaTeX](paper1/paper1_maynard_tao_spectral_theory_2026.tex)  
   Existence, uniqueness, closed-simplex strict positivity, coordinatewise decrease, and real analyticity $F_u \in C^\omega(\Delta_k)$ for all $u \in (0,\infty)^k$; exact essential spectrum $\sigma_{\mathrm{ess}}(A_u) = [0, B(u)]$ and $\sigma_{\mathrm{ess}}(A_k) = [0, M_{k-1}]$; universal gap upper bound $\gamma(u) < \min_j u_j \partial_{u_j} M(u) \le M(u)/k$; exact Hessian nullspace $\ker \nabla^2 M(u) = \mathbb{R}u$; and the complete two-dimensional spectrum.

2. **Paper II — Chromatic Obstructions, Detector Polytopes & Smooth Prime Gaps (`hexagon:2612.00999`):**  
   *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences*  
   [PDF](paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.pdf) · [LaTeX](paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex)  
   Fractional-chromatic and detector-polytope ($P_\Gamma$) obstruction theory for linear-detector sieves, the Clique-Collapse Conjecture $\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$ (established for $h$-perfect graphs, odd anticycles, and $W_5$), explicit $47$-, $43$-, $37$-, and $31$-smooth admissible tuples ($\mathcal{H}_{50}$, $T_{48}$, $T_{45}$, $T_{37}$, $T_{36}$, $T_{35}$), and bipartite Liouville parity weights $W_{\mathrm{bip}}$.

3. **Paper III — Weighted Deletion, Block Compression & Universal Clique Collapse:**  
   *Weighted Deletion, Block Compression, and Universal Clique Collapse in the Maynard–Tao Sieve*  
   [PDF](paper3/paper3_clique_collapse_and_weighted_deletion_2026.pdf) · [LaTeX](paper3/paper3_clique_collapse_and_weighted_deletion_2026.tex)  
   Coordinate block compression $M(b, v) \le M(M(b), v)$, weighted deletion $m(b)(m(b) - m_0) \le b^2 m'(b)$ with exponential harmonic-mean and threshold interpolation, full proof of universal clique collapse $\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$ with uniform stability and classification of maximizing detectors, strict increment ceiling $0 < M_n - M_{n-1} < 1/n$, and existence of $c := \lim_{n \to \infty}(M_n - \log n) \in [-\gamma_{\mathrm{EM}}, 0]$.

4. **Paper IV — Empirical Product Structure & Universal Weighted Implicit Formula:**  
   *Empirical Product Structure, Weighted Transitions, and the Universal Implicit Formula for the Maynard–Tao Sieve Operator*  
   [PDF](paper4/paper4_empirical_product_and_weighted_transitions_2026.pdf) · [LaTeX](paper4/paper4_empirical_product_and_weighted_transitions_2026.tex)  
   Quantitative rates $n(M_n - M_{n-1}) = 1 + O(\frac{\log\log n}{(\log n)^2})$ and $M_n = \log n + c + O(\frac{\log\log n}{\log n})$ with $c < 0$; second-difference bound $\limsup n^2(\Delta_n^* - \Delta_{n+1}^*) \le 2$; empirical uniform-quantile concentration and approximate product structure; the uniform implicit formula $\sum_i e^{-\tau/u_i} = e^{-c}$; uniform relative asymptotics $M(1^n, b) - M_n \sim e^c Q$; critical weight-class transitions; and uniform fixed-order moments.

5. **Paper V — Exact Asymptotic Constant $c$ & Inverse-Logarithmic Expansion:**  
   *The Exact Asymptotic Constant and Inverse-Logarithmic Expansion of the Maynard–Tao Sieve Norm*  
   [PDF](paper5/paper5_exact_constant_and_inverse_log_expansion_2026.pdf) · [LaTeX](paper5/paper5_exact_constant_and_inverse_log_expansion_2026.tex)  
   Cutoff variational characterization $c = \inf_{a > 0} c(a)$ with explicit error $O(a^{2/3})$ and asymptotic rate $O(a^{\sqrt{3}-1})$, Poisson point-process and Laguerre matrix formulas, inverse-logarithmic expansion $M_n = \log n + c + \beta/\log n + o(1/\log n)$ ($\beta > 0$) and $1 - n(M_n - M_{n-1}) \sim \beta/(\log n)^2$, variational bounds $0.2602 < \beta < 4.84$, third-order lower limit $> 0.0707$, exact rational enclosure $-0.260869 < c \le -0.257650$, and appendices with self-contained finite-comparison and real/integer mesh certificates ($-0.2648 < c \le -0.25501$, $\beta > 0.2548$).

6. **Paper VI — General Upper Spectral Theory, Finiteness & Critical-Weight Bridge:**  
   *Upper Spectral Structure, Finiteness of Isolated Eigenvalues, and Critical-Weight Transitions for the Maynard–Tao Sieve Operator*  
   [PDF](paper6/paper6_upper_spectrum_finiteness_and_critical_weights_2026.pdf) · [LaTeX](paper6/paper6_upper_spectrum_finiteness_and_critical_weights_2026.tex)  
   Spectrum coinciding with the essential spectrum $[0, M_{k-1}]$ on every transposition-antisymmetric sector and full symmetry above $M_{k-1}$; finiteness of upper eigenvalues $N_+(A_u; B(u)) < \infty$ for every $n \ge 2$ and every $u \in (0,\infty)^n$ with Hilbert–Schmidt count $1 + N_+(\mathcal{T}; 1)$; exact marked-weight threshold interval $(0, q_*(u)]$; zero-face identity, adjacent/window gap bounds, and unconditional quadratic variation $\limsup \sum_{N \le d < 2N}((d+1)\gamma_{d+1} - d\gamma_d)^2 \le 2\log 2$; sharp critical-weight bridge $M_d(q_{d,2}^{-1} - 1) = \log(1/(d\gamma_d)) + o(1)$ and polynomial-gap equivalence ($\gamma_d \ge c_0 d^{-C}$ eventually $\iff$ $\exists$ fixed $q > 0$ isolating $M(1^d, q)$ eventually, with uniform $\gamma_d \ge e^{-9-1/q} M_d d^{-1-1/q}$).

7. **Paper VII — Exact Upper Spectrum in Dimensions Three Through Thirteen:**  
   *Exact Upper Spectrum of the Maynard–Tao Sieve Operator in Dimensions Three Through Thirteen*  
   [PDF](paper7/paper7_low_dimensional_exact_upper_spectrum_2026.pdf) · [LaTeX](paper7/paper7_low_dimensional_exact_upper_spectrum_2026.tex)  
   Exact upper spectrum $\sigma(A_k) \cap (M_{k-1}, \infty) = \{M_k\}$ and $\gamma_k = M_k - M_{k-1}$ for all $3 \le k \le 13$, forty-decimal enclosure of $M_3$, tightened rational Chebyshev–Temple enclosure $1.84540790386 < M_4 < 1.84540798911$ and $0.19896741656 < \gamma_4 < 0.19896750182$, universal planar-marginal decay bound, general finite-rank normal lower bound and Hilbert–Schmidt polynomial compression theorem, and exact rational certificates through dimension thirteen.

8. **Paper VIII — High-Dimensional Spectral-Gap Lower Bounds & Scale-Path Flows:**  
   *High-Dimensional Spectral-Gap Lower Bounds and Scale-Path Flows for the Maynard–Tao Sieve Operator*  
   [PDF](paper8/paper8_high_dimensional_spectral_gap_scale_paths_2026.pdf) · [LaTeX](paper8/paper8_high_dimensional_spectral_gap_scale_paths_2026.tex)  
   Baseline quantile-scale subexponential lower bound $\gamma_n \ge \exp(-C' n(\log\log n/\log n)^2)$ and scale-path refinements via affine envelopes, fixed-moment paths, and radius-dependent divergence flows proving $\log(1/\gamma_n) = o(n/(\log n)^4)$ individually and $\frac{1}{N}\sum_{N \le n < 2N}\log(1/\gamma_n) = O(N^{11/19}(\log N)^5)$ on dyadic average, together with critical-weight corollaries $q_{d,2}^{-1} - 1 = o(d/(\log d)^5)$ and $\frac{1}{N}\sum_{N \le d < 2N} q_{d,2}^{-1} = O(N^{11/19}(\log N)^4)$.

---

## Companion Code and Verification

| Path | Contents |
| :--- | :--- |
| `paper1/`–`paper8/` | LaTeX sources and compiled PDFs for Papers I–VIII. |
| `lean/` | Zero-dependency Lean 4 (`v4.36.0`) discrete library `WcntSmoothGaps` (`AuditAxioms.lean`, `BUILD_AND_AXIOM_AUDIT.log`). |
| `lean_analytic/` | Mathlib4 (`v4.36.0`) analytic library `MaynardTaoAnalytic` (`README.md`, `PAPERS_III_IV.md`, `AuditAnalyticAxioms.lean`, `BUILD_AND_AXIOM_AUDIT.log`). |
| `lean_extension/` | Mathlib4 (`v4.36.0`) extension library `XorOpenProblems` (`README.md`, `Audit.lean`, `Audit.log`, `Check.ps1`, `MeshCheck.ps1`). |
| `scripts/` | Exact rational Python/C++ verifiers for smooth tuples, clique collapse, low-dimensional cross-checks, constant $c$ bounds, and dimensions $5$–$13$ (`scripts/paper5_certificates/`). |
| `verify_all.ps1` | End-to-end Windows PowerShell verification script covering Python verifiers, Lean 4 libraries, and 3-pass `pdflatex` compilation of Papers I–VIII (`-CompilePdf`). |

```powershell
pwsh -NoLogo -NoProfile -ExecutionPolicy Bypass -File .\verify_all.ps1 -CompilePdf
```
