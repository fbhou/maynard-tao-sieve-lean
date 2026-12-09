# `WcntSmoothGaps` — Zero-Dependency Lean 4 Formalization

Kernel-verified zero-dependency Lean 4 (`v4.36.0`) formalization (Contributor: **Quanxi Ju**; primarily AI-generated under human direction using **Gemini 4 Neon** and **GPT-6.2 Sol**) accompanying the two companion papers:

1. **Paper I**: *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator* (`../paper1/paper1_maynard_tao_spectral_theory_2026.tex`)
2. **Paper II**: *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences* (`../paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex`)

All continuous-analysis, Hilbert-space operator, spectral-theory, real-analyticity, analytic-perturbation, Hessian-rank, and 2D operator-spectrum theorems are mechanized separately in the companion Mathlib4 library `../lean_analytic/` (`MaynardTaoAnalytic`, 12 proof modules, 491 theorems/lemmas, 21,813 module lines, **91** audited headline declarations). Together, the two libraries provide **160** kernel-audited headline declarations strictly within `{propext, Classical.choice, Quot.sound}`.

## Trust Guarantees & Formalization Scope

- **Zero `sorry` / `admit`**, **zero custom `axiom` declarations**, **zero `native_decide`** (all finite verifications run directly inside the Lean 4 kernel via `decide` / `rfl`, never invoking `Lean.ofReduceBool`).
- **Zero external dependencies**: builds purely against Lean 4 core (`v4.36.0`) in ~35 seconds from a clean checkout with zero compiler warnings.
- **Explicit preprint discipline**: the Dickson–Hardy–Littlewood statements `DHL k` are defined as ordinary mathematical propositions (`def DHL (k : Nat) : Prop`) and passed as explicit theorem hypotheses — **never** asserted as axioms.
- **Scope summary**: this library contains **236** total theorems and lemmas across **5** zero-dependency modules (**5,072** lines), of which **69** headline discrete, combinatorial, polyhedral, fractional-chromatic, algebraic, and rational-certificate declarations are audited in `AuditAxioms.lean` (mapped one-to-one in Paper II Table 5). A verbatim clean build and `#print axioms` transcript is recorded in `BUILD_AND_AXIOM_AUDIT.log`.

## Module Structure

| Module | Formalized Content |
| :--- | :--- |
| `WcntSmoothGaps/Basic.lean` | Core definitions (`IsPrime`, `IsSmooth`, `IsAdmissible`, `StrictlySorted`, `Diameter`, `DHL k`), sound computable smoothness & all-prime admissibility verifiers (via finite pigeonhole for `p > H.length`), and the master bridge `dhl_implies_infinite_smooth_prime_gaps`. |
| `WcntSmoothGaps/ChampionTuples.lean` | Explicit ambient-optimal smooth admissible tuples `H50` (47-smooth, diam `35,280`, unconditional via Polymath 8b's `DHL[50,2]`), `H49` (47-smooth, diam `32,760`, literal prefix of `H50`), `H40` (diam `21,600`, palindromic, 37-smooth), `H39` (diam `4,320`, 37-smooth), `H38` (diam `3,960`, 37-smooth, literal prefix of `H39`), `H36` (diam `18,000`, 31-smooth), `H5 = [0,2,6,8,12]` (5-smooth), `H3 = [0,2,6]` (3-smooth), with kernel proofs of sortedness, all-prime admissibility, pairwise smoothness, and all `wcnt_96_12_*` corollaries. |
| `WcntSmoothGaps/SharpnessAndChromatic.lean` | Foundational smooth-tuple characterization (`smooth_admissible_tuple_requires_all_primes_le_len` and `primorialAP_admissible_and_smooth`), admissible `S`-smooth difference-graph realization core (`admissible_graph_realization_core`), linear-sieve chromatic dimension reduction (`method_independent_linear_sieve_sharpness` and `isAdmissible_of_subset`), mod-`p` coloring (`mod_p_proper_coloring`), mod-3 dyadic bipartiteness (`mod_3_dyadic_strictly_bipartite`), and integer chromatic capacity bound (`linear_detector_capacity_bound`). |
| `WcntSmoothGaps/FractionalChromaticAndL2.lean` | Fractional capacity bound (`fractional_chromatic_capacity_bound`), greedy fractional bound (`greedy_fractional_linear_bound`), signed chromatic selection (`signed_chromatic_selection_bound`), integer Cauchy–Schwarz (`cauchy_schwarz_int`), discrete fiber bound (`discrete_fiber_cauchy_schwarz`), discrete integral Minkowski inequality (`discrete_minkowski_l2_bound`), operator-power union bound (`incomplete_words_union_bound`), iterated positivity-kernel bridge (`simplex_kernel_origin_bridge`), real-analytic direction-set closure (`analytic_direction_set_closure`), complete-word projection annihilation (`complete_word_projection_annihilates`), intermediate weighted-fractional bound (`intermediate_fractional_sandwich_bound`), quantitative strict-separation core (`weighted_fractional_strict_separation_core`), `Nodup`-enforced graph-homomorphism pushforward bound (`graph_homomorphism_pushforward_bound`), `Nodup`-enforced induced-subgraph restriction (`induced_subgraph_detector_restriction`), Abel layer-cake bound (`abel_layer_cake_variational_bound`), antiblocking convex-domination bound (`antiblocking_convex_domination_bound`), `STAB(Γ)` bipolar bound (`stab_bipolar_variational_bound`), Nemhauser–Trotter half-integrality (`nemhauser_trotter_half_integrality`), universal odd-anticycle extreme-point classification (`odd_anticycle_extreme_point_classification`), `C_7` positive extreme-point uniqueness (`C7_positive_extreme_point_unique`), path-polytope interval disjointness (`path_dp_interval_disjointness`), clique-cutset coupling & variational closure (`clique_cutset_independent_union`, `clique_cutset_clique_in_side`, `clique_cutset_stab_coupling`, `clique_cutset_variational_closure`), and fractional-chromatic bipartiteness (`fractional_chromatic_le_two_iff_balanced_dist`). |
| `WcntSmoothGaps/ParityBarrierAndAlgebra.lean` | Bipartite Liouville parity weight `W_bip` (`twoWbip_nonneg`, `twoWbip_zero_on_prime_edge`, `twoWbip_multilinear_expansion` for arbitrary dimension `k`), rational simplex certificates `maynard_tao_M5_exact_values` / `maynard_tao_M5_gt_two_certificate` ($M_5 > 2$), `maynard_tao_M3_ge_51_32_certificate` ($M_3 \ge 51/32$), and `maynard_tao_M2_ge_4_3_certificate` ($M_2 \ge 4/3$), strict monotonicity `two_term_lower_bound_strict_mono` of $L(r)$, Kummer Galois non-centrality core (`kummer_galois_complex_conj_noncentral`), and QNR `W`-trick coprimality (`qnr_w_trick_coprimality`, `qnr_even_power_coprimality`). |
| `AuditAxioms.lean` | Prints `#print axioms` for all **69** headline declarations to certify dependence strictly on Lean 4's standard axioms (`propext`, `Quot.sound`, `Classical.choice`) or none. |

## Reproducing the Build & Axiom Audit

```powershell
lake clean
lake build
```
