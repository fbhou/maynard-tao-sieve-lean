# `MaynardTaoAnalytic` — Mathlib4 Continuous-Analysis Formalization

Complete real-analysis, complex-analysis, measure-theory, Hilbert-space operator, spectral-theory, analytic-perturbation, convex-analysis, ODE, block-compression, weighted-deletion, Ramsey/threshold-rounding, and clique-collapse formalization in **Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`)** accompanying the companion trilogy:

1. **Paper I** (`hexagon:2612.00877`): *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator* (`../paper1/paper1_maynard_tao_spectral_theory_2026.tex`)
2. **Paper II** (`hexagon:2612.00999`): *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences* (`../paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex`)
3. **Paper III**: *Clique Collapse, Weighted Deletion, Asymptotics, and the Upper Spectrum of the Maynard–Tao Sieve Operator* (`../paper3/paper3_clique_collapse_and_spectrum_2026.tex`)

This library complements the zero-dependency discrete/combinatorial Lean 4 library (`../lean/`, 5 proof modules, 236 theorems/lemmas, 5,072 lines, **69** audited declarations). Together, the two libraries provide **214** kernel-audited headline declarations strictly within `{propext, Classical.choice, Quot.sound}`, with zero `sorry`, zero custom axioms, zero `native_decide`, and zero compiler warnings.

## Modules & Verified Headline Theorems (21 Proof Modules, 714 Theorems/Lemmas, 38,692 Module Lines, 145 Audited Declarations)

### Papers I & II Core Modules (12 Modules, 91 Audited Declarations)

| Module | Lines | Thms/Lemmas | Audited Headline Theorems | Paper Mapping |
|---|---:|---:|---|---|
| `AntiblockingBipolar.lean` | 495 | 22 | `STAB_downward_closed`, `bipolar_stab_characterization`, `fulkerson_antiblocking_domination`, `antiblocking_variational_bound` | Paper II Thm. 1.3(b), Prop. 4.9 |
| `TwoDimCompleteSpectrum.lean` | 864 | 18 | `two_dim_ode_first_integral`, `two_dim_ode_explicit_p`, `partial_fraction_integral`, `boundary_cond_iff_transFn_zero`, `transcendental_exists_unique_root`, `classical_A2_lambert_W_iff`, `two_dim_eigenvalue_must_solve_transcendental`, `two_dim_eigenfunction_constructive` | Paper I Thm. 1.4 & §7 |
| `SimplexSlicing.lean` | 549 | 12 | `bochner_cauchy_schwarz_Icc`, `continuous_fiber_cauchy_schwarz`, `continuous_minkowski_euclidean`, `single_coord_slicing_I`, `continuous_enlarged_simplex_rescaling`, `cantelli_one_sided` | Paper I Lem. 2.1(a); Paper II Thm. 1.1(c), Lem. 3.1(a), Lem. 4.6(b) |
| `ContinuousMainTheorems.lean` | 1,233 | 9 | `last_coord_slicing_J`, `continuous_strict_slice_bound`, `continuous_L2_symmetrization_I`, `continuous_L2_symmetrization_J`, `logarithmic_dilation_strict_monotonicity`, `continuous_weighted_strict_separation` | Paper I Thm. 1.1(b) Step 1, Lem. 2.1(b)–(c); Paper II Prop. 4.2 |
| `OperatorFramework.lean` | 2,393 | 54 | `separableSpace_L2Simplex`, `hilbert_weak_seq_compact`, `A_u_isSymmetric`, `inner_A_u_nonneg`, `M_var_eq_iSup_rayleigh`, `M_var_perm`, `L2_strict_last_coord_slicing`, `M_var_snoc_zero`, `step1_maximizer_implies_strict_dim_mono` | Paper I §2 & §3 Step 1 |
| `MaximizerExistence.lean` | 2,472 | 57 | `A_u_pow_eq_C_add_R`, `R_op_norm_le`, `step2_exists_maximizer_of_strict_gap`, `maximizer_exists_all_dim`, `maximizer_ae_pos`, `maximizer_unique`, `maximizer_perm_invariant`, `strict_dim_mono_all`, `strict_coord_mono_all`, `Mk_strict_mono`, `attainability_dichotomy` | Paper I Thm. 1.1(a)–(c) Steps 2–3 |
| `PositivityLipschitz.lean` | 3,394 | 68 | `wordMask_l1_diff_le`, `complete_wordRaw_bounds`, `isCompactOperator_wordOp_complete`, `isCompactOperator_C_op`, `T_del_C_pow_norm_le`, `maximizer_continuous_pos_lipschitz`, `strict_subadditivity_iff_proportional`, `abel_layer_cake_le`, `strict_abel_layer_cake_iff` | Paper I Thm. 1.1(a) Step 4 & Thm. 1.3(b)–(c) |
| `EssentialSpectrum.lean` | 1,774 | 34 | `weylEssSpectrum_isClosed`, `isCompactOperator_tendsto_zero_of_weak_null`, `weylEssSpectrum_A_u`, `weylEssSpectrum_Ak`, `approx_eigen_is_eigen_above_B`, `eigenspace_finiteDim_above_B`, `B_const_le_lambda2`, `lambda2_lt_M_var`, `spectralGap_pos`, `power_iteration_exp_convergence`, `cor51_weighted_gap_upper`, `cor51_unweighted_Mk_decay`, `strict_convexity_on_weight_simplex` | Paper I Thm. 1.2(a)–(b), Thm. 1.3(a), Cor. 5.1 |
| `SmoothnessDecrease.lean` | 3,839 | 97 | `maximizer_C1_and_strict_decrease`, `complete_word_P_word_fold_zero`, `T_dir_pow_opNorm_le_R_C`, `iterDir_hasSimplexGrad`, `maximizer_contDiffOn_interior` | Paper I Thm. 1.1(a) Step 5 |
| `RealAnalyticity.lean` | 1,188 | 29 | `iterDir_norm_factorial_bound`, `maximizer_cauchy_factorial_bound`, `maximizer_real_analytic_and_holomorphic_extension` | Paper I Thm. 1.1(a) Step 6 |
| `AnalyticPerturbationHessian.lean` | 1,925 | 39 | `M_var_hasFPowerSeriesAt`, `M_var_real_analytic`, `Fhat_real_analytic`, `hellmann_feynman_fderiv`, `hellmann_feynman_partial`, `cor51_weighted_gap_upper_deriv`, `M_var_second_fderiv_formula`, `M_var_second_fderiv_coercive`, `M_var_second_deriv_along_ray`, `M_var_hessian_psd_ker_rank` | Paper I Thm. 1.2(c), Cor. 5.1, Thm. 1.3(a) |
| `TopLevelBridges.lean` | 1,687 | 31 | `strict_fractional_chromatic_bound`, `integer_fractional_chromatic_eq_iff_clique`, `weylEssSpectrum_complexification_iff`, `weylEssSpectrum_complex_A_u`, `power_iteration_rate_optimal`, `two_dim_complete_operator_spectrum`, `classical_A2_complete_spectrum` | Paper II Prop. 4.3; Paper I Thm. 1.2, Thm. 1.4 |

### Paper III Modules (9 Modules, 16,879 Lines, 223 Theorems/Lemmas, 54 Audited Declarations)

| Module | Lines | Thms/Lemmas | Audited Headline Theorems | Paper III Mapping |
|---|---:|---:|---|---|
| `FiberAndRadiusBounds.lean` | 929 | 17 | `fiber_weighted_cs_bound`, `fiber_block_norm_le`, `Mk_le_k_log_k_div`, `Mk_ge_two_k_div`, `M4_ge_384_div_217`, `M4_gt_seven_fourths` | Lem. 2.3 |
| `RadiusAndIncrementLower.lean` | 1,338 | 12 | `Mk_ge_double_integral_div_radiusE`, `Mk_ge_radius_E`, `Mk_ge_log_sub_one` | Lem. 2.2 |
| `WeightedDeletion.lean` | 3,079 | 36 | `weighted_deletion_ineq_pos`, `weighted_interpolation_le`, `threshold_interpolation_le`, `weighted_unit_addition_le`, `Mk_increment_le_inv`, `spectralGap_Mk_le_inv` | Lem. 2.5, Prop. 2.7 |
| `RamseyAndThresholdRounding.lean` | 1,504 | 23 | `ramsey_binomial_bound`, `ramsey_R34_le_8`, `ramsey_R3_sharp`, `ramsey_omega3_bound`, `shearer_triangle_free_indep`, `ramsey_indep_two_shearer`, `linear_ramsey_bound` | Prop. 3.1, Lem. 3.6 |
| `BlockCompressionAndSymmetry.lean` | 941 | 15 | `exists_symm_sqrt_one_sub`, `exists_grid_compression_isometry` | Lem. 2.6 (isometry core) |
| `AsymptoticsAndIncrementLower.lean` | 1,522 | 17 | `M1_eq_one`, `summable_inv_sub_Mk_increment`, `exists_Mk_sub_log_limit`, `Mk_increment_lower_bound`, `Mk_ge_log_sub_seven_tenths`, `g_w_ge_one_div_w` | Lem. 2.4, Lem. 2.5(c), Prop. 3.9 |
| `BlockCompressionMain.lean` | 2,895 | 31 | `block_compression_step_le`, `block_compression_le`, `transposition_antisymmetric_norm_le`, `eigenspace_above_Mk_prev_symmetric` | Lem. 2.6, Prop. 2.7 |
| `ThresholdRoundingAndCliqueCollapse.lean` | 2,883 | 68 | `block_compression_any`, `five_halves_join_strict_collapse`, `bernoulli_expectation_threshold_bound`, `threshold_rounding_bernoulli_bound`, `bernoulli_chernoff_tail_bound`, `unit_norm_partition_le_three`, `uniform_comparison_clique_le_three`, `clique_collapse_omega_le_four`, `uniform_comparison_of_caps`, `universal_clique_collapse_of_caps`, `universal_stab_membership_of_caps` | Lem. 2.6, Prop. 3.1, Cor. 3.2, Lem. 3.7, Thm. 1.1 |
| `LargeResidualCliqueBounds.lean` | 1,788 | 25 | `mixed_weight_mean_bound`, `residual_cap_ge_10000`, `uniform_comparison_of_finite_range`, `universal_clique_collapse_of_finite_range`, `universal_stab_membership_of_finite_range`, `residual_stability_one`, `uniform_stability_of_certs`, `maximizer_distance_to_max_clique`, `all_maximizing_detectors_eq_max_cliques` | Lem. 3.7(b), Prop. 3.9 ($s \ge 10{,}000$), Thm. 1.1, Thm. 1.2 |

## Reproducing the Build & Axiom Audit

```powershell
$env:ELAN_HOME = 'E:\Tools\elan'
$env:PATH = "E:\Tools\elan\bin;$env:PATH"
lake build MaynardTaoAnalytic AuditAnalyticAxioms
```

A verbatim clean rebuild and strict-whitelist `#print axioms` transcript covering all 145 declarations is recorded in `BUILD_AND_AXIOM_AUDIT.log`.
