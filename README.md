# Maynard–Tao Sieve Quartet — Publication & Lean 4 Formalization Archive (`2026`)

**Contributor:** Quanxi Ju  
**Declared AI tools:** Gemini 4 Neon, GPT-6.2 Sol, and GPT-6.3 Astra (primarily AI-generated text, proofs, Lean 4 formalizations, and exact certificate verifiers developed under human direction and iterative multi-model independent review; **214** headline declarations kernel-verified in Lean 4 `v4.36.0` across 26 modules strictly within `{propext, Classical.choice, Quot.sound}`, supplemented by four independent Python verifiers for finite instances and exact rational/integer/interval certificates; statement-to-prose correspondence and remaining conventionally proved sections have not yet been line-by-line human-verified)  
**Date:** December 13, 2026  

This repository archives four standalone companion papers on the analytic, spectral, asymptotic, and combinatorial theory of the multidimensional Maynard–Tao sieve operator, together with their two-tier Lean 4 (`v4.36.0`) formalization (zero-dependency discrete/combinatorial library `WcntSmoothGaps` + Mathlib4 continuous-analysis library `MaynardTaoAnalytic`), exact Python certificate verifiers, and automated end-to-end verification script.

---

## Companion Papers

1. **Paper I (Operator & Spectral Theory — 22 pages, `hexagon:2612.00877`):**  
   *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator*  
   `paper1/paper1_maynard_tao_spectral_theory_2026.tex` & `.pdf` (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1:** All-dimension existence, uniqueness, real analyticity $F_u \in C^\omega(\Delta_k)$ ($\|D^\alpha F_u\|_\infty \le \|F_u\|_\infty L^{|\alpha|} |\alpha|!$ with global holomorphic extension on $\Omega_u \subset \mathbb{C}^k$), closed-simplex strict positivity, uniform strict coordinatewise decrease, strict dimension & coordinatewise monotonicity ($M(u,b) > M(u)$, $1 = M_1 < M_2 < \cdots$), and complete attainability dichotomy for nonzero $u \in \mathbb{R}_{\ge 0}^k$ (resolving Polymath 8b's positive-eigenfunction conjecture in $C^\omega(\Delta_k)$).
   - **Theorem 1.2 & Corollary 5.1:** Exact essential spectrum $\sigma_{\mathrm{ess}}(A_u) = [0, B(u)]$ and $\sigma_{\mathrm{ess}}(A_k) = [0, M_{k-1}]$, isolated simple top eigenvalue with positive spectral gap $\gamma(u) > 0$, worst-case optimal uniform exponential power-iteration contraction factor $\lambda_2(u)/M(u) < 1$, real analyticity of $u \mapsto (M(u), \hat{F}_u)$ with Hellmann–Feynman gradient, and universal spectral-gap upper bound $0 < \gamma(u) \le M(u) - B(u) < \min_j u_j \partial_{u_j} M(u) \le M(u)/k$.
   - **Theorem 1.3 & Theorem 1.4:** Exact Hessian structure $\nabla^2 M(u) \succeq 0$ with $\ker \nabla^2 M(u) = \mathbb{R} u$ ($\operatorname{rank} = k - 1$), strict convexity on the normalized weight simplex, strict subadditivity and Abel layer-cake equality classifications, and complete two-dimensional spectrum $\sigma(A_{(a,b)}) = [0, \max(a,b)] \cup \{M(a,b)\}$.
   - **1-to-1 Lean 4 mapping:** Inline pointers and Table 1 mapping all **82** Paper I Mathlib4 declarations and **8** zero-dependency discrete cores.

2. **Paper II (Chromatic/Polyhedral Sieve Theory & Smooth Prime Differences — 35 pages, `hexagon:2612.00999`):**  
   *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences*  
   `paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex` & `.pdf` (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1 & Theorem 1.5:** Fractional chromatic variational reduction on the standard simplex $\Delta_k$ (showing $S = \{2,3,5\}$ is exact under full $\mathrm{EH}$ within the fixed-tuple linear-detector standard-simplex sieve) and rescaling bound on the $\mathrm{EH}$-type enlarged simplex $(1+\varepsilon)\Delta_k$, rational re-verification of $M_5 > 2$, and method-independent linear-sieve chromatic dimension reduction.
   - **Theorem 1.3, Conjecture 1.4, Section 4:** Detector polytope $P_\Gamma$, Fulkerson antiblocking duality, strict four-level separation, strict fractional-chromatic inequality ($\mathcal{M}(\Gamma) < M(1,\dots,1,\eta)$ for non-integer $\chi_f$) and integer-$\chi_f$ clique characterization ($\mathcal{M}(\Gamma) = M_r \iff \omega(\Gamma) = r$), clique collapse for $h$-perfect graphs, odd anticycles $\overline{C_{2r+1}}$, and $W_5$, clique-cutset closure, homomorphism monotonicity, admissible $S$-smooth realizability, minimal-counterexample excess bound, and dual $\mathrm{STAB}(\Gamma)$ characterization of the **Clique-Collapse Conjecture** ($\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$).
   - **Theorem 1.6 & Theorem 1.7:** Explicit $47$-smooth unconditional admissible $50$-tuple $\mathcal{H}_{50}$ ($\operatorname{diam} = 35{,}280$ via $\mathrm{DHL}[50,2]$), conditional $37$- and $31$-smooth families, ambient-space optimality, and bipartite fractional-chromatic ($\chi_f(\Gamma) \le 2$) Liouville parity weights $W_{\mathrm{bip}}$.
   - **1-to-1 Lean 4 mapping:** Inline pointers and Table 6 mapping all **61** Paper II zero-dependency declarations and **9** Paper II Mathlib4 continuous-analysis declarations.

3. **Paper III (Weighted Deletion, Block Compression & Universal Clique Collapse — 17 pages):**  
   *Weighted Deletion, Block Compression, and Universal Clique Collapse in the Maynard–Tao Sieve*  
   `paper3/paper3_clique_collapse_and_weighted_deletion_2026.tex` & `.pdf` (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Lemmas 2.5 & 2.6 (General Operator Inequalities):** Coordinate block compression $M(b, v) \le M(M(b), v)$ via Hilbert-space dilation isometry; weighted deletion $m(b)(m(b) - m_0) \le b^2 m'(b)$, strengthened exponential harmonic-mean interpolation $m(b) \le (\frac{1-q}{m_0} + \frac{q}{m(1)})^{-1}$, and threshold interpolation against random $\{0,1\}$-weights.
   - **Theorem 1.1 & Theorem 1.3 (Full Resolution of Conjecture 1.4 of Paper II):** Uniform prefix comparison $M(1^r, u) \le M_{r+s}$ for all $r, s \ge 0$, every finite simple graph $\Gamma$ with $\omega(\Gamma) \le s$, and every $u \in P_\Gamma$; universal clique collapse $\mathcal{M}(\Gamma) = M_{\omega(\Gamma)}$ and universal stable-set membership $(J_1(F), \dots, J_k(F))/(M_{\omega(\Gamma)} I_k(F)) \in \mathrm{STAB}(\Gamma)$; uniform stability $M_w - M(1^r, u) \ge 10^{-6}\,(M_w - M_{w-1})(1 - u_{(s)})$ and exact classification of all maximizing detectors as maximum-clique indicators.
   - **Theorem 1.4:** Immediate asymptotic consequences: strict increment bound $0 < M_n - M_{n-1} < 1/n$ for all $n \ge 2$, convergence of $\sum_{n \ge 2}(1/n - (M_n - M_{n-1}))$, existence of $c := \lim_{n \to \infty}(M_n - \log n) \in [-\gamma_{\mathrm{EM}}, 0]$, and the elementary $O(r^{-2})$ bound for $K_r + C_5$.
   - **1-to-1 Lean 4 & Certificate mapping:** Inline pointers and Table 1 mapping all **51** Paper III Mathlib4 declarations and pure-integer/rational Certificates A–C (`verify_paper3_clique_collapse.py`).

4. **Paper IV (High-Dimensional Asymptotics, Weighted Transitions & Upper Spectrum — 31 pages):**  
   *Sharp High-Dimensional Asymptotics, Weighted Transitions, and the Upper Spectrum of the Maynard–Tao Sieve Operator*  
   `paper4/paper4_asymptotics_and_upper_spectrum_2026.tex` & `.pdf` (0 errors, 0 warnings, 0 overfull/underfull boxes).
   - **Theorem 1.1 (Asymptotics, Empirical Product Structure & $c < 0$):** Strict negativity $-\gamma_{\mathrm{EM}} \le c < 0$, quantitative rates $M_n = \log n + c + O(\frac{\log\log n}{\log n})$ and $n(M_n - M_{n-1}) = 1 + O(\frac{\log\log n}{(\log n)^2})$, $\limsup n^2(\Delta_n^* - \Delta_{n+1}^*) \le 2$, elementary deficit $M_{r+2} - M(1^r, (\frac{1}{2})^5) \sim 2/r$, and empirical uniform-quantile concentration ($u_i = \frac{n M_n x_i}{1 + n M_n x_i} \to \operatorname{Unif}[0,1]$, single-coordinate projection onto $\varphi_n(x) = \sqrt{n M_n}/(1 + n M_n x)$).
   - **Theorem 1.2 (General-Weight Asymptotics & Transitions):** Uniform implicit formula $M(u) = \tau + O(\frac{\log\tau}{\tau})$ ($\sum_i e^{-\tau/u_i} = e^{-c}$), relative asymptotics $M(1^n, b) - M_n = (1 + o(1)) e^c \sum_i e^{-M_n/b_i}$ on both sides of $1$ (including $M(1^r, (\frac{1}{2})^5) - M_r \sim 5e^{-c}r^{-2}$), three-regime transitions, uniform energy-marginal/mass concentration, and clique-join deficits for $\alpha(H) \le 2$.
   - **Theorem 1.3 (Upper Spectrum & Spectral Gaps):** Complete purely essential spectrum $\sigma(A_k|_{\mathrm{odd}(ij)}) = \sigma_{\mathrm{ess}}(A_k|_{\mathrm{odd}(ij)}) = [0, M_{k-1}]$ of every transposition-antisymmetric sector and full symmetry of all spectral subspaces above $M_{k-1}$ (**3** Lean 4 declarations covering upper norm bound, symmetry above $M_{k-1}$, and $\gamma_k \le 1/k$); exact upper spectrum $\sigma(A_k) \cap (M_{k-1}, \infty) = \{M_k\}$ and $\gamma_k = M_k - M_{k-1}$ for $k = 3$ (purely analytic) and $k = 4$ (certified degree-$400$ integer Bernstein polynomial + $1{,}144$ outward-rounded interval slabs); strict rational spectral-gap lower bounds for $5 \le k \le 10$; and high-dimensional lower bound $\gamma_n \ge \exp(-C' n(\log\log n)^2/(\log n)^2)$.

---

## Shared Formalization & Verification Contents (214 Kernel-Audited Lean 4 Declarations)

| Path | Description |
| :--- | :--- |
| `paper1/`, `paper2/`, `paper3/`, `paper4/` | LaTeX sources and compiled PDFs for Papers I, II, III, and IV. |
| `lean/` | Zero-dependency Lean 4 (`v4.36.0`) library `WcntSmoothGaps` (5 proof modules, 236 theorems/lemmas, 5,072 lines + `AuditAxioms.lean`, **69** kernel-audited declarations, 0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 warnings) + verbatim `BUILD_AND_AXIOM_AUDIT.log`. |
| `lean_analytic/` | Mathlib4 (`v4.36.0`) continuous-analysis library `MaynardTaoAnalytic` (21 proof modules, 714 theorems/lemmas, 38,692 module lines + `MaynardTaoAnalytic.lean` + `AuditAnalyticAxioms.lean`, **145** kernel-audited declarations strictly within `{propext, Classical.choice, Quot.sound}`, 0 `sorry`, 0 custom axioms, 0 `native_decide`, 0 warnings) + verbatim `BUILD_AND_AXIOM_AUDIT.log`. |
| `scripts/wcnt_96_12_37smooth.py` | Pure-stdlib Python verifier for Papers I & II finite instances and exact rational/interval certificates + `wcnt_96_12_37smooth_verified.json`. |
| `scripts/verify_paper3_clique_collapse.py` | Pure integer/`Fraction` (zero floats) verifier for Paper III Certificates A–C (Krylov bounds $M_{20}, M_{32}, M_{36}$, clique collapse for $w \le 36$, residual bounds $4 \le s \le 9{,}999$ + stability) and Paper IV Certificate D (rational spectral gaps in dimensions $4$–$10$). |
| `scripts/verify_paper3_3d_poly.py` | Pure integer (zero floats) verifier for Paper IV Lemma 4.4: degree-$400$ triangular Bernstein polynomial for the $3$D top marginal, $40$-digit $M_3$ enclosure, and derivative bounds through order $4$. |
| `scripts/verify_paper3_dim4_gap.py` | Outward-rounded interval verifier (guard $2\cdot 10^{-14}(1 + |\text{endpoint}|)$) for Paper IV Theorem 4.5: all $128$ endpoint slabs on $[0, 1/128]$ and all $1{,}016$ away-from-zero $320 \times 320$ Cholesky slabs on $[1/128, 1]$. |
| `verify_all.ps1` | Unified 4-stage Windows PowerShell verifier: (1) Python verifiers (fast default mode + optional `-IncludeDim4`), (2) clean zero-dependency Lean 4 build & exact 69/69 audit of `lean/`, (3) exact 145/145 strict-whitelist audit of `lean_analytic/` (with optional `-BuildAnalytic` live rebuild), and (4) spotless 3-pass `pdflatex` compilation of **all four papers** (`-CompilePdf`). |

## Quick One-Click Verification (Windows)

```powershell
pwsh -NoLogo -NoProfile -ExecutionPolicy Bypass -File .\verify_all.ps1 -CompilePdf
# Add -BuildAnalytic (after `lake exe cache get` in lean_analytic/) for a full live Mathlib4 rebuild.
# Add -IncludeDim4 to also run the ~80-minute 1,144-slab 4D interval verifier.
```
