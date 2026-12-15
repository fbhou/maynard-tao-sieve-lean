# Maynard–Tao Sieve Quintet — Publication & Lean 4 Formalization Archive (`2026`)

**Contributor:** Quanxi Ju  
**Declared AI tools:** Gemini 4 Neon, GPT-6.2 Sol (Papers I–II), and GPT-6.3 Astra (Paper II extended smooth tuples; Papers III–V) — primarily AI-generated mathematical derivations, proofs, Lean 4 formalizations, and independent certificate verifiers developed under human direction and iterative cross-model auditing. Statement-to-prose correspondence has not yet undergone a line-by-line human review.  
**Date:** December 15, 2026

This repository archives five standalone companion papers on the analytic, spectral, asymptotic, and combinatorial theory of the multidimensional Maynard–Tao sieve operator, together with their three-library Lean 4 (`v4.36.0`) formalization (zero-dependency discrete/combinatorial library `WcntSmoothGaps`, Mathlib4 continuous-analysis library `MaynardTaoAnalytic`, and Mathlib4 Paper V extension `XorOpenProblems`), independent Python/C++ exact rational certificate verifiers, and unified verification workflow. The [Papers III–IV verification map](lean_analytic/PAPERS_III_IV.md) and [Paper V extension README](lean_extension/README.md) link the main statements to their exact Lean 4 declarations and formal hypotheses.

---

## Proof Coverage Summary

| Library | Local Proof Modules | Audited Declarations | Evidence |
|---|---:|---:|---|
| `MaynardTaoAnalytic` (Papers I–IV) | 533 | 1,104 | [Lean source index](lean_analytic/README.md) · [Build and axiom audit](lean_analytic/BUILD_AND_AXIOM_AUDIT.log) |
| `XorOpenProblems` (Paper V) | 341 | 293 | [Extension README](lean_extension/README.md) · [Build and axiom audit](lean_extension/Audit.log) |
| `WcntSmoothGaps` (Papers I–II discrete) | 6 | 88 | [Discrete library](lean/) · [Build and axiom audit](lean/BUILD_AND_AXIOM_AUDIT.log) |
| **Total** | **880** | **1,485** | Unified strict-whitelist check via [`verify_all.ps1`](verify_all.ps1) |

Across all three libraries, **1,485 headline declarations** are kernel-audited in Lean 4 (`v4.36.0`) strictly within `{propext, Classical.choice, Quot.sound}` with zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`, and zero compiler warnings.

---

## Companion Papers

1. **Paper I (Operator & Spectral Theory — 22 pages, `hexagon:2612.00877`):**  
   *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator*  
   [PDF](paper1/paper1_maynard_tao_spectral_theory_2026.pdf) · [LaTeX](paper1/paper1_maynard_tao_spectral_theory_2026.tex) (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1:** All-dimension existence, uniqueness, real analyticity $F_u \in C^\omega(\Delta_k)$ ($\|D^\alpha F_u\|_\infty \le \|F_u\|_\infty L^{|\alpha|} |\alpha|!$ with global holomorphic extension on $\Omega_u \subset \mathbb{C}^k$), closed-simplex strict positivity, uniform strict coordinatewise decrease, strict dimension & coordinatewise monotonicity ($M(u,b) > M(u)$, $1 = M_1 < M_2 < \cdots$), and complete attainability dichotomy for nonzero $u \in \mathbb{R}_{\ge 0}^k$ (resolving Polymath 8b's positive-eigenfunction conjecture in $C^\omega(\Delta_k)$).
   - **Theorem 1.2 & Corollary 5.1:** Exact essential spectrum $\sigma_{\mathrm{ess}}(A_u) = [0, B(u)]$ and $\sigma_{\mathrm{ess}}(A_k) = [0, M_{k-1}]$, isolated simple top eigenvalue with positive spectral gap $\gamma(u) > 0$, worst-case optimal uniform exponential power-iteration contraction factor $\lambda_2(u)/M(u) < 1$, real analyticity of $u \mapsto (M(u), \hat{F}_u)$ with Hellmann–Feynman gradient, and universal spectral-gap upper bound $0 < \gamma(u) \le M(u) - B(u) < \min_j u_j \partial_{u_j} M(u) \le M(u)/k$.
   - **Theorem 1.3 & Theorem 1.4:** Exact Hessian structure $\nabla^2 M(u) \succeq 0$ with $\ker \nabla^2 M(u) = \mathbb{R} u$ ($\operatorname{rank} = k - 1$), strict convexity on the normalized weight simplex, strict subadditivity and Abel layer-cake equality classifications, and complete two-dimensional spectrum $\sigma(A_{(a,b)}) = [0, \max(a,b)] \cup \{M(a,b)\}$.
   - **Lean 4 mapping:** Inline pointers and Table 1 mapping all **82** Paper I Mathlib4 declarations and **8** zero-dependency discrete cores.

2. **Paper II (Chromatic/Polyhedral Sieve Theory & Smooth Prime Differences — 38 pages, `hexagon:2612.00999`):**  
   *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences*  
   [PDF](paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.pdf) · [LaTeX](paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex) (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1 & Theorem 1.5:** Fractional chromatic variational reduction on the standard simplex $\Delta_k$ (showing $S = \{2,3,5\}$ is exact under full $\mathrm{EH}$ within the fixed-tuple linear-detector standard-simplex sieve) and rescaling bound on the $\mathrm{EH}$-type enlarged simplex $(1+\varepsilon)\Delta_k$, rational re-verification of $M_5 > 2$, and method-independent linear-sieve chromatic dimension reduction.
   - **Theorem 1.3, Conjecture 1.4, Section 4:** Detector polytope $P_\Gamma$, Fulkerson antiblocking duality, strict four-level separation, strict fractional-chromatic inequality ($\mathcal{M}(\Gamma) < M(1,\dots,1,\eta)$ for non-integer $\chi_f$) and integer-$\chi_f$ clique characterization ($\mathcal{M}(\Gamma) = M_r \iff \omega(\Gamma) = r$), clique collapse for $h$-perfect graphs, odd anticycles $\overline{C_{2r+1}}$, and $W_5$, clique-cutset closure, homomorphism monotonicity, admissible $S$-smooth realizability, minimal-counterexample excess bound, and dual $\mathrm{STAB}(\Gamma)$ characterization of the **Clique-Collapse Conjecture** ($\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$).
   - **Theorem 1.6 & Theorem 1.7:** Explicit $47$-smooth unconditional admissible $50$-tuple $\mathcal{H}_{50}$ ($\operatorname{diam} = 35{,}280$ via $\mathrm{DHL}[50,2]$), conditional $43$-, $37$-, and $31$-smooth families (including $T_{48}$ at $30{,}240$, $T_{45}$ at $27{,}720$, $T_{36}$ compressing the $31$-smooth bound under $\mathrm{DHL}[36,2]$ by $80\%$ from $18{,}000$ to $3{,}600$, $T_{35}$ at $3{,}240$, and the single-exception $37$-tuple $T_{37}$ isolating the unique non-$31$-smooth difference $444 = 2^2 \cdot 3 \cdot 37$), ambient-space optimality, and bipartite fractional-chromatic ($\chi_f(\Gamma) \le 2$) Liouville parity weights $W_{\mathrm{bip}}$.
   - **Lean 4 mapping:** Inline pointers and Tables 6–7 mapping all **80** Paper II zero-dependency declarations (`61` baseline + `19` extended tuple/fixed-gap declarations in `TupleReview.lean`) and **9** Paper II Mathlib4 continuous-analysis declarations.

3. **Paper III (Weighted Deletion, Block Compression & Universal Clique Collapse — 17 pages):**  
   *Weighted Deletion, Block Compression, and Universal Clique Collapse in the Maynard–Tao Sieve*  
   [PDF](paper3/paper3_clique_collapse_and_weighted_deletion_2026.pdf) · [LaTeX](paper3/paper3_clique_collapse_and_weighted_deletion_2026.tex) · [Principal Lean theorems](lean_analytic/MaynardTaoAnalytic/CliqueCollapse.lean) (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Lemmas 2.5 & 2.6 (General Operator Inequalities):** Coordinate block compression $M(b, v) \le M(M(b), v)$ via Hilbert-space dilation isometry; weighted deletion $m(b)(m(b) - m_0) \le b^2 m'(b)$, strengthened exponential harmonic-mean interpolation, and threshold interpolation against random $\{0,1\}$-weights.
   - **Theorem 1.1 & Theorem 1.3 (Full Resolution of Conjecture 1.4 of Paper II):** Uniform prefix comparison $M(1^r, u) \le M_{r+s}$ for all $r, s \ge 0$, every finite simple graph $\Gamma$ with $\omega(\Gamma) \le s$, and every $u \in P_\Gamma$; universal clique collapse $\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$ and universal stable-set membership; uniform stability with constant $10^{-6}$ and exact classification of all maximizing detectors as maximum-clique indicators.
   - **Theorem 1.4:** Strict increment bound $0 < M_n - M_{n-1} < 1/n$ for all $n \ge 2$, convergence of $\sum_{n \ge 2}(1/n - (M_n - M_{n-1}))$, existence of $c := \lim_{n \to \infty}(M_n - \log n) \in [-\gamma_{\mathrm{EM}}, 0]$, and the elementary $O(r^{-2})$ bound for $K_r + C_5$.

4. **Paper IV (High-Dimensional Asymptotics, Weighted Transitions & Upper Spectrum — 45 pages):**  
   *Sharp High-Dimensional Asymptotics, Weighted Transitions, and the Upper Spectrum of the Maynard–Tao Sieve Operator*  
   [PDF](paper4/paper4_asymptotics_and_upper_spectrum_2026.pdf) · [LaTeX](paper4/paper4_asymptotics_and_upper_spectrum_2026.tex) · [Verification map](lean_analytic/PAPERS_III_IV.md) (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1:** Strict negativity $-\gamma_{\mathrm{EM}} \le c < 0$, quantitative rates $M_n = \log n + c + O(\frac{\log\log n}{\log n})$ and $n(M_n - M_{n-1}) = 1 + O(\frac{\log\log n}{(\log n)^2})$, $\limsup n^2(\Delta_n^* - \Delta_{n+1}^*) \le 2$, empirical uniform-quantile concentration and mean single-coordinate projection for all unit trials of deficit $o(1)$, and exponential tail bounds for near-top eigenvectors.
   - **Theorem 1.2:** Uniform implicit formula $\tau - O((\sum_i e^{-2\tau/u_i})^{1/2}) \le M(u) \le \tau + O(\frac{\log\tau}{\tau})$ ($\sum_i e^{-\tau/u_i} = e^{-c}$), uniform relative asymptotics $M(1^n, b) - M_n \sim e^c Q$ as $Q = \sum_i e^{-M_n/b_i} \to 0$, critical weight-class transitions, relative entropy, uniform fixed-order moments, mass concentration, and clique-join deficits for $\alpha(H) \le 2$.
   - **Theorem 1.3 & Proposition 4.9:** Complete purely essential odd-sector spectrum $\sigma(A_k|_{\mathrm{odd}(ij)}) = \sigma_{\mathrm{ess}}(A_k|_{\mathrm{odd}(ij)}) = [0, M_{k-1}]$, full symmetry above $M_{k-1}$, exact upper spectra $\sigma(A_k) \cap (M_{k-1}, \infty) = \{M_k\}$ and $\gamma_k = M_k - M_{k-1}$ in dimensions $3$ and $4$ ($0.19896738 < \gamma_4 < 0.19896792$), $40$-decimal enclosure of $M_3$ via a degree-$56$ trial, strict rational gap bounds through dimension $12$, and high-dimensional lower bound $\gamma_n \ge \exp(-2\,112\,000\,000\,n(\log\log n/\log n)^2)$.

5. **Paper V (Exact Constant $c$, Inverse-Logarithmic Asymptotics & Upper Spectral Structure — 114 pages):**  
   *The Exact Constant, Inverse-Logarithmic Asymptotics, and Upper Spectral Structure of the Maynard–Tao Sieve Operator*  
   [PDF](paper5/paper5_exact_constant_and_upper_spectrum_2026.pdf) · [LaTeX](paper5/paper5_exact_constant_and_upper_spectrum_2026.tex) · [Extension Lean audit](lean_extension/README.md) (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Part I / Theorem 1.1 (Resolution of Paper IV, Open Problem 6.2):** Cutoff variational characterization $c = \inf_{a>0} c(a)$ with explicit error $c(a) - c \le \frac34(2\pi^2)^{1/3} a^{2/3}$ (improved to $O(a^{\sqrt3-1})$), cutoff-free Poisson and Laguerre representations, unconditional Lean-verified inverse-logarithmic expansion $M_n = \log n + c + \beta/\log n + o(1/\log n)$ with unique $\beta > 0$, pure-Lean two-decimal enclosure $-0.2648 < c \le -0.25501$ and $\beta > 0.2548$ ($160{,}801$ nodal checks in kernel), external exact rational refinement $-0.260869 < c \le -0.257650$ and $0.2602 < \beta < 4.84$, individual increment asymptotic $1 - n(M_n - M_{n-1}) \sim \beta/(\log n)^2$, and third-order lower limit $> 0.0707$.
   - **Part II / Theorem 1.2:** Universal finiteness $N_+(A_u; B(u)) < \infty$ with multiplicities for every $n \ge 2$ and every $u \in (0,\infty)^n$ (Lean 4), Hilbert–Schmidt counting identity $N_+(A_u; B(u)) = 1 + N_+(\mathcal{T}; 1)$ (written proof), sharp unweighted rank-one criterion (Lean 4), and exact marked-weight threshold interval $(0, q_*(u)]$ (Lean 4).
   - **Part III / Theorem 1.3:** Zero-face identity, adjacent spectral-gap recurrence and finite-window bounds, unconditional quadratic variation $\limsup \sum_{N \le d < 2N}((d+1)\gamma_{d+1} - d\gamma_d)^2 \le 2\log 2$, sharp critical-weight bridge $M_d(q_{d,2}^{-1} - 1) = \log(1/(d\gamma_d)) + o(1)$, and exact polynomial-gap equivalence ($\gamma_d \ge c_0 d^{-C}$ eventually $\iff$ $\exists q > 0$ isolating $M(1^d, q)$ eventually, with uniform $\gamma_d \ge e^{-9-1/q} M_d d^{-1-1/q}$) — all unconditionally kernel-verified in Lean 4.
   - **Part IV / Theorem 1.4 (written proof):** High-dimensional scale-path bounds sharpening Paper IV to $\log(1/\gamma_n) = o(n/(\log n)^4)$ individually and $\frac{1}{N}\sum_{N \le n < 2N} \log(1/\gamma_n) = O(N^{11/19}(\log N)^5)$ on dyadic average.
   - **Part V / Theorem 1.5 (Lean 4 abstract comparison + external rational certificates):** Exact upper spectrum $\sigma(A_k) \cap (M_{k-1}, \infty) = \{M_k\}$ and $\gamma_k = M_k - M_{k-1}$ for all $5 \le k \le 13$, using finite-rank normal lower bounds and Hilbert–Schmidt polynomial compression (`RankKernel.lean` + `scripts/paper5_certificates/five/`–`thirteen/`). Parts I–IV are completely independent of Part V.

---

## Shared Formalization & Verification Contents (1,485 Kernel-Audited Lean 4 Declarations)

| Path | Description |
| :--- | :--- |
| `paper1/`–`paper5/` | LaTeX sources and compiled PDFs for Papers I, II, III, IV, and V. |
| `lean/` | Zero-dependency Lean 4 (`v4.36.0`) library `WcntSmoothGaps` (6 proof modules, 256 theorems/lemmas, 5,269 lines + `AuditAxioms.lean`, **88** kernel-audited declarations, 0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 warnings) + verbatim `BUILD_AND_AXIOM_AUDIT.log`. |
| `lean_analytic/` | Mathlib4 (`v4.36.0`) continuous-analysis library `MaynardTaoAnalytic` (533 proof modules, 90,064 module lines + `MaynardTaoAnalytic.lean` + `AuditAnalyticAxioms.lean`, **1,104** kernel-audited declarations strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorry`, 0 warnings) + `BUILD_AND_AXIOM_AUDIT.log` + `PAPERS_III_IV.md`. |
| `lean_extension/` | Mathlib4 (`v4.36.0`) Paper V extension library `XorOpenProblems` (341 proof modules, 46,770 lines + `Audit.lean`, **293** kernel-audited declarations strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorry`, 0 warnings) + `Audit.log` + `Check.ps1` + `MeshCheck.ps1`. |
| `scripts/` | Pure-stdlib / exact rational Python cross-check verifiers for Papers I–IV (`wcnt_96_12_37smooth.py`, `verify_paper3_clique_collapse.py`, `verify_paper3_3d_poly.py`, `verify_paper3_dim4_gap.py`) and Paper V exact rational/C++ certificates in `scripts/paper5_certificates/` (`verify_lower.py`, `audit_lower.py`, `verify_upper.cpp`, `integrals/`, `five/`–`thirteen/`). |
| `verify_all.ps1` | Unified 5-stage Windows PowerShell verifier: (1) Python verifiers (including Paper V dual-contour lower-bound checks `verify_lower.py` & `audit_lower.py`, plus optional `-IncludeDim4`), (2) clean zero-dependency Lean 4 build & exact 88/88 audit of `lean/`, (3) exact 1,104/1,104 strict-whitelist audit of `lean_analytic/` (optional `-BuildAnalytic`), (4) exact 293/293 strict-whitelist audit of `lean_extension/` (optional `-BuildExtension`), and (5) spotless 3-pass `pdflatex` compilation of **all five papers** (`-CompilePdf`). |

## Reproducing the Archive Checks on Windows

```powershell
pwsh -NoLogo -NoProfile -ExecutionPolicy Bypass -File .\verify_all.ps1 -CompilePdf
# Add -BuildAnalytic (after `lake exe cache get` in lean_analytic/) for a full live Mathlib4 rebuild.
# Add -BuildExtension (after building lean_analytic/) for a full live Paper V extension rebuild.
# Add -IncludeDim4 to also run the optional ~80-minute 1,144-slab 4D interval cross-check.
```
