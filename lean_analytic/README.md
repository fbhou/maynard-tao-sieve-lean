# `MaynardTaoAnalytic` — Mathlib4 Continuous-Analysis Formalization

A real-analysis, complex-analysis, measure-theory, Hilbert-space operator, spectral-theory, analytic-perturbation, convex-analysis, ODE, block-compression, weighted-deletion, Ramsey/threshold-rounding, and clique-collapse formalization in **Lean 4 (`v4.36.0`) + Mathlib4 (`v4.36.0`)** accompanying four companion papers.

1. **Paper I** (`hexagon:2612.00877`): *Real-Analytic Maximizers, Exact Essential Spectrum, and Convex Geometry of the Maynard–Tao Sieve Operator* (`../paper1/paper1_maynard_tao_spectral_theory_2026.tex`)
2. **Paper II** (`hexagon:2612.00999`): *Chromatic Obstructions, Detector Polytopes, and Clique Collapse in the Maynard–Tao Sieve, with Applications to Smooth Prime Differences* (`../paper2/paper2_chromatic_polytopes_smooth_prime_gaps_2026.tex`)
3. **Paper III** — *Weighted Deletion, Block Compression, and Universal Clique Collapse in the Maynard–Tao Sieve* (`../paper3/paper3_clique_collapse_and_weighted_deletion_2026.tex`)
4. **Paper IV** — *Sharp High-Dimensional Asymptotics, Weighted Transitions, and the Upper Spectrum of the Maynard–Tao Sieve Operator* (`../paper4/paper4_asymptotics_and_upper_spectrum_2026.tex`)

See the [verification map for Papers III and IV](PAPERS_III_IV.md) for the entry points, mathematical hypotheses and proof methods. The [analytic audit](BUILD_AND_AXIOM_AUDIT.log) covers **1104** declarations in **533** proof modules. The main results of Papers III and IV are proved in Lean. The final statements discharge the finite certificates internally. The Paper IV relative estimate holds for any rate of decay of the appended mass under the stated length or backward mass hypothesis. Together with the **69** discrete declarations this gives **1173** audited declarations across the two libraries.

### Main results of Papers III and IV

| Result | Entry point |
|---|---|
| Universal clique collapse, stability and equality cases | [CliqueCollapse](MaynardTaoAnalytic/CliqueCollapse.lean) |
| Quantitative asymptotics and strict negativity | [NormRate](MaynardTaoAnalytic/NormRate.lean), [IncrementRate](MaynardTaoAnalytic/IncrementRate.lean), [StrictNegativity](MaynardTaoAnalytic/StrictNegativity.lean) |
| Uniform empirical laws and exponential tails | [NearQuantiles](MaynardTaoAnalytic/NearQuantiles.lean), [SampledTests](MaynardTaoAnalytic/SampledTests.lean), [SectorDecay](MaynardTaoAnalytic/SectorDecay.lean) |
| Implicit formula, relative equivalent and transitions | [ImplicitRate](MaynardTaoAnalytic/ImplicitRate.lean), [UniformRelative](MaynardTaoAnalytic/UniformRelative.lean), [CriticalTransition](MaynardTaoAnalytic/CriticalTransition.lean) |
| Weighted moments and concentration | [UniformMoments](MaynardTaoAnalytic/UniformMoments.lean), [VarianceRate](MaynardTaoAnalytic/VarianceRate.lean) |
| Odd spectrum and exact gaps in dimensions 3 and 4 | [OddSpectrum](MaynardTaoAnalytic/OddSpectrum.lean), [DimensionFour](MaynardTaoAnalytic/DimensionFour.lean) |
| Rational bounds and high-dimensional gaps | [FortyPlaces](MaynardTaoAnalytic/FortyPlaces.lean), [QuantitativeGaps](MaynardTaoAnalytic/QuantitativeGaps.lean), [HighDimensionalGap](MaynardTaoAnalytic/HighDimensionalGap.lean) |

## Module inventory

The paper paths in the list above refer to the split archive. The latest results are in the verification map. Earlier reductions are retained for compatibility.

### Core modules for Papers I and II, including the localization lemma for Paper IV

| Module | Lines | Thms/Lemmas | Audited Headline Theorems | Paper Mapping |
|---|---:|---:|---|---|
| [`AntiblockingBipolar.lean`](MaynardTaoAnalytic/AntiblockingBipolar.lean) | 495 | 22 | `STAB_downward_closed`, `bipolar_stab_characterization`, `fulkerson_antiblocking_domination`, `antiblocking_variational_bound` | Paper II Thm. 1.3(b), Prop. 4.9 |
| [`TwoDimCompleteSpectrum.lean`](MaynardTaoAnalytic/TwoDimCompleteSpectrum.lean) | 864 | 18 | `two_dim_ode_first_integral`, `two_dim_ode_explicit_p`, `partial_fraction_integral`, `boundary_cond_iff_transFn_zero`, `transcendental_exists_unique_root`, `classical_A2_lambert_W_iff`, `two_dim_eigenvalue_must_solve_transcendental`, `two_dim_eigenfunction_constructive` | Paper I Thm. 1.4 & §7 |
| [`SimplexSlicing.lean`](MaynardTaoAnalytic/SimplexSlicing.lean) | 549 | 12 | `bochner_cauchy_schwarz_Icc`, `continuous_fiber_cauchy_schwarz`, `continuous_minkowski_euclidean`, `single_coord_slicing_I`, `continuous_enlarged_simplex_rescaling`, `cantelli_one_sided` | Paper I Lem. 2.1(a); Paper II Thm. 1.1(c), Lem. 3.1(a), Lem. 4.6(b) |
| [`ContinuousMainTheorems.lean`](MaynardTaoAnalytic/ContinuousMainTheorems.lean) | 1,233 | 9 | `last_coord_slicing_J`, `continuous_strict_slice_bound`, `continuous_L2_symmetrization_I`, `continuous_L2_symmetrization_J`, `logarithmic_dilation_strict_monotonicity`, `continuous_weighted_strict_separation` | Paper I Thm. 1.1(b) Step 1, Lem. 2.1(b)–(c); Paper II Prop. 4.2 |
| [`OperatorFramework.lean`](MaynardTaoAnalytic/OperatorFramework.lean) | 2,446 | 55 | `separableSpace_L2Simplex`, `hilbert_weak_seq_compact`, `A_u_isSymmetric`, `inner_A_u_nonneg`, `M_var_eq_iSup_rayleigh`, `M_var_perm`, `L2_strict_last_coord_slicing`, `M_var_snoc_zero`, `step1_maximizer_implies_strict_dim_mono`, `L2_last_slicing_with_moment` | Paper I §2 & §3 Step 1 |
| [`MaximizerExistence.lean`](MaynardTaoAnalytic/MaximizerExistence.lean) | 2,472 | 57 | `A_u_pow_eq_C_add_R`, `R_op_norm_le`, `step2_exists_maximizer_of_strict_gap`, `maximizer_exists_all_dim`, `maximizer_ae_pos`, `maximizer_unique`, `maximizer_perm_invariant`, `strict_dim_mono_all`, `strict_coord_mono_all`, `Mk_strict_mono`, `attainability_dichotomy` | Paper I Thm. 1.1(a)–(c) Steps 2–3 |
| [`PositivityLipschitz.lean`](MaynardTaoAnalytic/PositivityLipschitz.lean) | 3,394 | 69 | `wordMask_l1_diff_le`, `complete_wordRaw_bounds`, `isCompactOperator_wordOp_complete`, `isCompactOperator_C_op`, `T_del_C_pow_norm_le`, `maximizer_continuous_pos_lipschitz`, `strict_subadditivity_iff_proportional`, `abel_layer_cake_le`, `strict_abel_layer_cake_iff` | Paper I Thm. 1.1(a) Step 4 & Thm. 1.3(b)–(c) |
| [`EssentialSpectrum.lean`](MaynardTaoAnalytic/EssentialSpectrum.lean) | 1,787 | 35 | `weylEssSpectrum_isClosed`, `isCompactOperator_tendsto_zero_of_weak_null`, `weylEssSpectrum_A_u`, `weylEssSpectrum_Ak`, `approx_eigen_is_eigen_above_B`, `eigenspace_finiteDim_above_B`, `B_const_le_lambda2`, `lambda2_lt_M_var`, `spectralGap_pos`, `power_iteration_exp_convergence`, `cor51_weighted_gap_upper`, `cor51_unweighted_Mk_decay`, `strict_convexity_on_weight_simplex`, `exists_localized_weyl_sequence` | Paper I Thm. 1.2(a)–(b), Thm. 1.3(a), Cor. 5.1 |
| [`SmoothnessDecrease.lean`](MaynardTaoAnalytic/SmoothnessDecrease.lean) | 3,839 | 99 | `maximizer_C1_and_strict_decrease`, `complete_word_P_word_fold_zero`, `T_dir_pow_opNorm_le_R_C`, `iterDir_hasSimplexGrad`, `maximizer_contDiffOn_interior` | Paper I Thm. 1.1(a) Step 5 |
| [`RealAnalyticity.lean`](MaynardTaoAnalytic/RealAnalyticity.lean) | 1,188 | 31 | `iterDir_norm_factorial_bound`, `maximizer_cauchy_factorial_bound`, `maximizer_real_analytic_and_holomorphic_extension` | Paper I Thm. 1.1(a) Step 6 |
| [`AnalyticPerturbationHessian.lean`](MaynardTaoAnalytic/AnalyticPerturbationHessian.lean) | 1,925 | 53 | `M_var_hasFPowerSeriesAt`, `M_var_real_analytic`, `Fhat_real_analytic`, `hellmann_feynman_fderiv`, `hellmann_feynman_partial`, `cor51_weighted_gap_upper_deriv`, `M_var_second_fderiv_formula`, `M_var_second_fderiv_coercive`, `M_var_second_deriv_along_ray`, `M_var_hessian_psd_ker_rank` | Paper I Thm. 1.2(c), Cor. 5.1, Thm. 1.3(a) |
| [`TopLevelBridges.lean`](MaynardTaoAnalytic/TopLevelBridges.lean) | 1,687 | 33 | `strict_fractional_chromatic_bound`, `integer_fractional_chromatic_eq_iff_clique`, `weylEssSpectrum_complexification_iff`, `weylEssSpectrum_complex_A_u`, `power_iteration_rate_optimal`, `two_dim_complete_operator_spectrum`, `classical_A2_complete_spectrum` | Paper II Prop. 4.3; Paper I Thm. 1.2, Thm. 1.4 |

### Earlier modules for Papers III and IV

| Module | Lines | Thms/Lemmas | Audited Headline Theorems | Paper mapping |
|---|---:|---:|---|---|
| [`FiberAndRadiusBounds.lean`](MaynardTaoAnalytic/FiberAndRadiusBounds.lean) | 929 | 17 | `fiber_weighted_cs_bound`, `fiber_block_norm_le`, `Mk_le_k_log_k_div`, `Mk_ge_two_k_div`, `M4_ge_384_div_217`, `M4_gt_seven_fourths` | Lem. 2.3 |
| [`RadiusAndIncrementLower.lean`](MaynardTaoAnalytic/RadiusAndIncrementLower.lean) | 1,338 | 14 | `Mk_ge_double_integral_div_radiusE`, `Mk_ge_radius_E`, `Mk_ge_log_sub_one` | Lem. 2.2 |
| [`WeightedDeletion.lean`](MaynardTaoAnalytic/WeightedDeletion.lean) | 3,179 | 40 | `weighted_deletion_ineq_pos`, `weighted_interpolation_le`, `threshold_interpolation_le`, `weighted_unit_addition_le`, `Mk_increment_le_inv`, `spectralGap_Mk_le_inv`, `weighted_deletion_strict_pos`, `weighted_unit_addition_lt_pos`, `Mk_increment_lt_inv`, `eq_zero_of_ae_scaled_norm_eq` | III Lem. 2.5, IV Prop. 4.1 |
| [`RamseyAndThresholdRounding.lean`](MaynardTaoAnalytic/RamseyAndThresholdRounding.lean) | 1,504 | 25 | `ramsey_binomial_bound`, `ramsey_R34_le_8`, `ramsey_R3_sharp`, `ramsey_omega3_bound`, `shearer_triangle_free_indep`, `ramsey_indep_two_shearer`, `linear_ramsey_bound` | Prop. 3.1, Lem. 3.6 |
| [`BlockCompressionAndSymmetry.lean`](MaynardTaoAnalytic/BlockCompressionAndSymmetry.lean) | 941 | 16 | `exists_symm_sqrt_one_sub`, `exists_grid_compression_isometry` | Lem. 2.6 (isometry core) |
| [`AsymptoticsAndIncrementLower.lean`](MaynardTaoAnalytic/AsymptoticsAndIncrementLower.lean) | 1,522 | 17 | `M1_eq_one`, `summable_inv_sub_Mk_increment`, `exists_Mk_sub_log_limit`, `Mk_increment_lower_bound`, `Mk_ge_log_sub_seven_tenths`, `g_w_ge_one_div_w` | Lem. 2.4, Lem. 2.5(c), Prop. 3.9 |
| [`BlockCompressionMain.lean`](MaynardTaoAnalytic/BlockCompressionMain.lean) | 2,895 | 31 | `block_compression_step_le`, `block_compression_le`, `transposition_antisymmetric_norm_le`, `eigenspace_above_Mk_prev_symmetric` | III Lem. 2.6, IV Prop. 4.1 |
| [`ThresholdRoundingAndCliqueCollapse.lean`](MaynardTaoAnalytic/ThresholdRoundingAndCliqueCollapse.lean) | 2,965 | 76 | `block_compression_any`, `five_halves_join_strict_collapse`, `bernoulli_expectation_threshold_bound`, `threshold_rounding_bernoulli_bound`, `bernoulli_chernoff_tail_bound`, `unit_norm_partition_le_three`, `uniform_comparison_clique_le_three`, `clique_collapse_omega_le_four`, `uniform_comparison_of_caps`, `universal_clique_collapse_of_caps`, `universal_stab_membership_of_caps`, `partition_with_light_margin`, `clique_four_with_light_bound`, `uniform_comparison_of_prefix_caps`, `universal_clique_collapse_of_prefix_caps`, `universal_stab_membership_of_prefix_caps` | Lem. 2.6, Prop. 3.1, Cor. 3.2, Lem. 3.7, Thm. 1.1 |
| [`LargeResidualCliqueBounds.lean`](MaynardTaoAnalytic/LargeResidualCliqueBounds.lean) | 1,858 | 32 | `mixed_weight_mean_bound`, `residual_cap_ge_10000`, `uniform_comparison_of_finite_range`, `universal_clique_collapse_of_finite_range`, `universal_stab_membership_of_finite_range`, `residual_stability_one`, `uniform_stability_of_certs`, `maximizer_distance_to_max_clique`, `all_maximizing_detectors_eq_max_cliques`, `residual_stability_ge_10000`, `uniform_stability_of_prefix_certs`, `maximizer_distance_of_prefix_certs`, `maximizing_detectors_of_prefix_certs`, `residual_stability_of_finite_range` | Lem. 3.7(b), Prop. 3.9 ($s \ge 10{,}000$), Thm. 1.1, Thm. 1.2 |

### Clique collapse, increments, weighted limits and empirical concentration

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`SharpInterpolation.lean`](MaynardTaoAnalytic/SharpInterpolation.lean) | 140 | 4 | `weighted_relative_interpolation_le`, `weighted_harmonic_interpolation_le` |
| [`RadiusCalculus.lean`](MaynardTaoAnalytic/RadiusCalculus.lean) | 223 | 14 | `radiusE_ge_neg_gamma_sub_log`, `Mk_ge_log_sub_gamma`, `exists_Mk_sub_log_limit_bounds`, `radiusE_hasDerivAt`, `roundingB_log_derivative`, `radiusE_double_bounds` |
| [`RoundingLower.lean`](MaynardTaoAnalytic/RoundingLower.lean) | 268 | 16 | `Mk_ge_roundingB`, `g_w_ge_three_halves_div_w` |
| [`RadiusEnclosures.lean`](MaynardTaoAnalytic/RadiusEnclosures.lean) | 199 | 8 | `euler_constant_enclosure`, `radiusE_rounding_enclosures` |
| [`SmallResidualStability.lean`](MaynardTaoAnalytic/SmallResidualStability.lean) | 79 | 4 | `residual_stability_two_three`, `stability_certificates_of_middle_range`, `uniform_stability_of_middle_range`, `maximizing_detectors_of_middle_range` |
| [`CapEndpoints.lean`](MaynardTaoAnalytic/CapEndpoints.lean) | 180 | 6 | `cap_endpoints_four_to_thirtysix` |
| [`ResidualEndpoints.lean`](MaynardTaoAnalytic/ResidualEndpoints.lean) | 66 | 2 | `residual_endpoint_of_log` |
| [`MiddleCapTable.lean`](MaynardTaoAnalytic/MiddleCapTable.lean) | 208 | 5 | `cap_endpoints_four_to_9999` |
| [`PrefixCertificates.lean`](MaynardTaoAnalytic/PrefixCertificates.lean) | 193 | 9 | `stability_from_packing_and_tail`, `uniform_comparison_from_packing_and_tail`, `clique_collapse_from_packing_and_tail`, `stab_membership_from_packing_and_tail`, `uniform_stability_from_packing_and_tail`, `maximizing_detectors_from_packing_and_tail` |
| [`AppendedWeights.lean`](MaynardTaoAnalytic/AppendedWeights.lean) | 129 | 5 | `appended_weights_le`, `five_halves_join_bounds` |
| [`OddSpectrum.lean`](MaynardTaoAnalytic/OddSpectrum.lean) | 262 | 12 | `odd_weyl_interior`, `transposition_odd_complete_spectrum`, `spectralGap_Mk_lt_inv`, `weyl_subset_spectrum` |
| [`IncrementLimits.lean`](MaynardTaoAnalytic/IncrementLimits.lean) | 141 | 3 | `summable_slow_rise`, `pointwise_increment_of_one_step`, `five_halves_deficit_of_one_step` |
| [`WeightRounding.lean`](MaynardTaoAnalytic/WeightRounding.lean) | 148 | 8 | `scaled_threshold_interpolation`, `two_class_rounding` |
| [`CriticalTransition.lean`](MaynardTaoAnalytic/CriticalTransition.lean) | 232 | 16 | `exists_Mk_val_limit`, `critical_root_exists_unique`, `critical_root_strict`, `critical_two_class_transition`, `critical_transition_exists` |
| [`AdaptiveRounding.lean`](MaynardTaoAnalytic/AdaptiveRounding.lean) | 185 | 9 | `adaptive_half_rounding`, `excess_step` |
| [`ImplicitLower.lean`](MaynardTaoAnalytic/ImplicitLower.lean) | 269 | 11 | `implicit_lower` |
| [`ImplicitFormula.lean`](MaynardTaoAnalytic/ImplicitFormula.lean) | 219 | 10 | `implicit_upper_of_le`, `implicit_upper`, `relative_light_upper`, `sieveConstant_spec`, `implicit_root_exists_unique`, `implicit_two_sided`, `uniform_implicit_formula` |
| [`EnergyEntropy.lean`](MaynardTaoAnalytic/EnergyEntropy.lean) | 191 | 4 | `energyError_tendsto`, `entropy_l1_sq_le`, `energy_relative_entropy` |
| [`EnergyMarginals.lean`](MaynardTaoAnalytic/EnergyMarginals.lean) | 104 | 2 | `energy_marginal_bound` |
| [`CriticalEnergy.lean`](MaynardTaoAnalytic/CriticalEnergy.lean) | 136 | 5 | `critical_energy_share` |
| [`PackingTiers.lean`](MaynardTaoAnalytic/PackingTiers.lean) | 242 | 12 | `Packing.second_tier_count`, `Packing.tier_cost`, `Packing.total_cost` |
| [`PackingTable.lean`](MaynardTaoAnalytic/PackingTable.lean) | 145 | 6 | `Packing.valid_all`, `Packing.level_le` |
| [`PackingWitnesses.lean`](MaynardTaoAnalytic/PackingWitnesses.lean) | 194 | 9 | `Packing.sizes`, `subcap_packing` |
| [`KrylovNumbers.lean`](MaynardTaoAnalytic/KrylovNumbers.lean) | 66 | 4 | `Krylov.moment_table_twenty`, `Krylov.moment_table_thirtytwo`, `Krylov.moment_table_thirtysix`, `Krylov.moment_table_fortysix` |
| [`KrylovMonomials.lean`](MaynardTaoAnalytic/KrylovMonomials.lean) | 154 | 7 | `Krylov.dp_beta`, `Krylov.mono_integral`, `Krylov.A_mono` |
| [`LowMomentNumbers.lean`](MaynardTaoAnalytic/LowMomentNumbers.lean) | 46 | 9 | `Krylov.small_moment_tables` |
| [`KrylovCounting.lean`](MaynardTaoAnalytic/KrylovCounting.lean) | 250 | 15 | `Krylov.scan_correct`, `Krylov.ways_packed`, `Krylov.count_exact` |
| [`KrylovMoments.lean`](MaynardTaoAnalytic/KrylovMoments.lean) | 118 | 9 | `Krylov.operator_moment`, `Krylov.gain_formula`, `Krylov.lower_of_gain` |
| [`KrylovBounds.lean`](MaynardTaoAnalytic/KrylovBounds.lean) | 74 | 6 | `Krylov.gains_positive`, `Krylov.extra_gain`, `krylov_strict_lower`, `krylov_bounds`, `M46_lower`, `residual_stability_through_36` |
| [`LowDimensionTrials.lean`](MaynardTaoAnalytic/LowDimensionTrials.lean) | 68 | 2 | `Krylov.low_gains`, `low_dimension_strict_lower` |
| [`TierRamsey.lean`](MaynardTaoAnalytic/TierRamsey.lean) | 206 | 5 | `Tail.shearer_linear`, `Tail.tier_two`, `Tail.tier_three`, `Tail.tier_four` |
| [`TierCharge.lean`](MaynardTaoAnalytic/TierCharge.lean) | 243 | 9 | `Tail.charge_count`, `Tail.deep_cost` |
| [`TailEnvelope.lean`](MaynardTaoAnalytic/TailEnvelope.lean) | 224 | 9 | `Tail.Envelope.mean_le` |
| [`TailThreshold.lean`](MaynardTaoAnalytic/TailThreshold.lean) | 164 | 6 | `Tail.BaseTest.lower`, `Tail.rounding_growth`, `Tail.threshold_lower` |
| [`TailChernoff.lean`](MaynardTaoAnalytic/TailChernoff.lean) | 193 | 4 | `Tail.RateTest.weighted_tail`, `Tail.Window.bound` |
| [`TailArithmetic.lean`](MaynardTaoAnalytic/TailArithmetic.lean) | 125 | 2 | `Tail.Fr.negExp_sound`, `Tail.Fr.rate_sound` |
| [`TailWindows.lean`](MaynardTaoAnalytic/TailWindows.lean) | 170 | 5 | `Tail.Row.sound` |
| [`TailCover.lean`](MaynardTaoAnalytic/TailCover.lean) | 138 | 5 | `Tail.window_cover`, `subcap_tail` |
| [`CliqueCollapse.lean`](MaynardTaoAnalytic/CliqueCollapse.lean) | 169 | 11 | `residual_stability_all`, `uniform_prefix_comparison`, `universal_clique_collapse`, `universal_stab_membership`, `detectorRank_spec`, `uniform_stability`, `prefix_max_clique_distance`, `maximizing_prefix_detectors`, `maximizing_detectors` |
| [`DeletionSequences.lean`](MaynardTaoAnalytic/DeletionSequences.lean) | 128 | 4 | `deletion_secant`, `weighted_deletion_liminf` |
| [`SlackControl.lean`](MaynardTaoAnalytic/SlackControl.lean) | 175 | 12 | `coord_add_slack`, `slack_upper`, `slack_near_threshold`, `slack_excess_step` |
| [`FifthRounding.lean`](MaynardTaoAnalytic/FifthRounding.lean) | 154 | 5 | `adaptive_variance_bound` |
| [`SharpImplicitLower.lean`](MaynardTaoAnalytic/SharpImplicitLower.lean) | 214 | 6 | `implicit_lower_sharp` |
| [`DeficitCoordinates.lean`](MaynardTaoAnalytic/DeficitCoordinates.lean) | 192 | 14 | `Deficit.means_change`, `Deficit.loads_change` |
| [`DeficitScores.lean`](MaynardTaoAnalytic/DeficitScores.lean) | 149 | 11 | `Deficit.main_gain` |
| [`DeficitGain.lean`](MaynardTaoAnalytic/DeficitGain.lean) | 184 | 7 | `Deficit.score_gain` |
| [`DeficitIntegrals.lean`](MaynardTaoAnalytic/DeficitIntegrals.lean) | 127 | 9 | `Deficit.density_moment`, `Deficit.density_centered`, `Deficit.density_bump` |
| [`DeficitWeight.lean`](MaynardTaoAnalytic/DeficitWeight.lean) | 91 | 5 | `Deficit.profile_control` |
| [`DeficitProfile.lean`](MaynardTaoAnalytic/DeficitProfile.lean) | 119 | 6 | `Deficit.profile_integral` |
| [`FiberComparison.lean`](MaynardTaoAnalytic/FiberComparison.lean) | 154 | 3 | `Deficit.general_fiber_bound` |
| [`DeficitSimplex.lean`](MaynardTaoAnalytic/DeficitSimplex.lean) | 164 | 8 | `Deficit.defect_bound`, `Deficit.double_slack_bound` |
| [`StrictNegativity.lean`](MaynardTaoAnalytic/StrictNegativity.lean) | 96 | 7 | `Deficit.Mk_log_defect`, `Deficit.eventually_log_defect`, `sieveConstant_negative`, `exists_Mk_limit_strict` |
| [`BoundedAppend.lean`](MaynardTaoAnalytic/BoundedAppend.lean) | 247 | 14 | `bounded_append_cost`, `growing_tail_small_mass`, `finite_bounded_append`, `subcritical_two_class`, `supercritical_two_class` |
| [`SpectralSubspace.lean`](MaynardTaoAnalytic/SpectralSubspace.lean) | 131 | 3 | `invariant_subspaces_orthogonal`, `upper_spectral_subspace_symmetric` |
| [`CoordinateMultipliers.lean`](MaynardTaoAnalytic/CoordinateMultipliers.lean) | 150 | 15 | `axis_comm`, `groupAxis_ae`, `groupAxis_norm` |
| [`FiberMoments.lean`](MaynardTaoAnalytic/FiberMoments.lean) | 112 | 6 | `fiber_twice`, `fiber_norm_identity`, `slice_away`, `eigen_axis_loss` |
| [`EigenLocalization.lean`](MaynardTaoAnalytic/EigenLocalization.lean) | 136 | 6 | `fiberEnergy_identity`, `eigen_second_moment`, `groupAxis_localization` |
| [`CriticalMass.lean`](MaynardTaoAnalytic/CriticalMass.lean) | 122 | 4 | `group_mass_energy`, `norm_tendsto_of_units`, `critical_mass_share` |
| [`CriticalVariance.lean`](MaynardTaoAnalytic/CriticalVariance.lean) | 168 | 7 | `groupAxis_variance`, `critical_mean_square`, `critical_mean_square_log_window` |
| [`CliqueJoin.lean`](MaynardTaoAnalytic/CliqueJoin.lean) | 106 | 6 | `cliqueJoin_simple`, `halfJoin_feasible`, `join_shearer`, `effectiveSize_spec`, `halfJoin_root` |
| [`JoinDeficit.lean`](MaynardTaoAnalytic/JoinDeficit.lean) | 134 | 6 | `effectiveSize_tendsto`, `join_deficit_additive`, `join_order_negligible`, `effectiveSize_ratio`, `join_deficit_limit`, `join_deficit_diverges` |
| [`JoinRelative.lean`](MaynardTaoAnalytic/JoinRelative.lean) | 262 | 10 | `halfJoin_cost`, `join_relative_upper`, `join_relative_of_pointwise` |
| [`ShortFiberDual.lean`](MaynardTaoAnalytic/ShortFiberDual.lean) | 245 | 15 | `ShortFiber.invTail_integral`, `ShortFiber.short_axis_bound`, `ShortFiber.short_mass`, `ShortFiber.short_fiber_mass` |
| [`FockDomain.lean`](MaynardTaoAnalytic/FockDomain.lean) | 118 | 12 | `Fock.Good.int`, `Fock.pair_sum` |
| [`FockKernel.lean`](MaynardTaoAnalytic/FockKernel.lean) | 95 | 5 | `Fock.rad_move`, `Fock.Good.K`, `Fock.pair_H` |
| [`FockRadius.lean`](MaynardTaoAnalytic/FockRadius.lean) | 121 | 11 | `Fock.Good.by_radius`, `Fock.pair_radius` |
| [`FockSlice.lean`](MaynardTaoAnalytic/FockSlice.lean) | 100 | 7 | `Fock.Good.K_sec`, `Fock.H_symm`, `Fock.H_upper`, `Fock.H_eigen` |
| [`FockCreation.lean`](MaynardTaoAnalytic/FockCreation.lean) | 134 | 7 | `Fock.create_adjoint`, `Fock.DC_diag` |
| [`FockCommute.lean`](MaynardTaoAnalytic/FockCommute.lean) | 88 | 8 | `Fock.K_create`, `Fock.H_create`, `Fock.R_create`, `Fock.D_create` |
| [`FockCross.lean`](MaynardTaoAnalytic/FockCross.lean) | 84 | 7 | `Fock.HC_loss`, `Fock.cross_gain`, `Fock.cross_radius` |
| [`FockBalance.lean`](MaynardTaoAnalytic/FockBalance.lean) | 157 | 9 | `Fock.diagonal_balance`, `Fock.off_diag_balance`, `Fock.neighboring_sectors` |
| [`FockGround.lean`](MaynardTaoAnalytic/FockGround.lean) | 112 | 2 | `Fock.ground_exists` |
| [`FockLift.lean`](MaynardTaoAnalytic/FockLift.lean) | 102 | 7 | `Fock.Ground.lift_top`, `Fock.Ground.lift_norm`, `Fock.Ground.D_symm` |
| [`FockOverlap.lean`](MaynardTaoAnalytic/FockOverlap.lean) | 149 | 9 | `Fock.Ground.part_mass`, `Fock.Ground.contract_point` |
| [`FockContraction.lean`](MaynardTaoAnalytic/FockContraction.lean) | 83 | 4 | `Fock.Ground.contraction_bound` |
| [`FockStep.lean`](MaynardTaoAnalytic/FockStep.lean) | 91 | 4 | `Fock.sector_step`, `Fock.one_step_eventually` |
| [`PointwiseIncrement.lean`](MaynardTaoAnalytic/PointwiseIncrement.lean) | 32 | 3 | `pointwise_increment`, `five_halves_deficit`, `clique_join_relative` |
| [`SectionTest.lean`](MaynardTaoAnalytic/SectionTest.lean) | 122 | 8 | `Fock.last_section_test`, `Fock.section_correlation` |
| [`SectionProfile.lean`](MaynardTaoAnalytic/SectionProfile.lean) | 95 | 4 | `Fock.profile_sq`, `Fock.profile_error` |
| [`SectionLimit.lean`](MaynardTaoAnalytic/SectionLimit.lean) | 84 | 4 | `Fock.section_L2`, `Fock.section_L2_limit` |
| [`WindowBalance.lean`](MaynardTaoAnalytic/WindowBalance.lean) | 156 | 8 | `Fock.weighted_diag`, `Fock.weighted_first`, `Fock.weighted_sectors` |
| [`WindowMoments.lean`](MaynardTaoAnalytic/WindowMoments.lean) | 81 | 6 | `Fock.gain_limit`, `Fock.taper_integral`, `Fock.taper_mass` |
| [`TaperFiber.lean`](MaynardTaoAnalytic/TaperFiber.lean) | 92 | 2 | `Fock.fiber_taper` |
| [`TaperMarginal.lean`](MaynardTaoAnalytic/TaperMarginal.lean) | 164 | 9 | `Fock.Ground.trim_bound` |
| [`ThinLift.lean`](MaynardTaoAnalytic/ThinLift.lean) | 97 | 7 | `Fock.Ground.thin_top`, `Fock.Ground.thin_norm` |
| [`TaperLower.lean`](MaynardTaoAnalytic/TaperLower.lean) | 141 | 6 | `Fock.Ground.thin_contract` |
| [`TaperNorm.lean`](MaynardTaoAnalytic/TaperNorm.lean) | 78 | 2 | `Fock.Ground.taper_contraction` |
| [`RefinedBudget.lean`](MaynardTaoAnalytic/RefinedBudget.lean) | 69 | 3 | `Fock.marginal_gain`, `Fock.sector_budget`, `Fock.combine_budget` |
| [`RefinedStep.lean`](MaynardTaoAnalytic/RefinedStep.lean) | 94 | 3 | `Fock.refined_step` |
| [`RefinedLimit.lean`](MaynardTaoAnalytic/RefinedLimit.lean) | 78 | 3 | `Fock.refined_eventually`, `Fock.second_difference_limsup` |
| [`QuantileShape.lean`](MaynardTaoAnalytic/QuantileShape.lean) | 90 | 5 | `Fock.quantile_formula`, `Fock.shape_norm`, `Fock.product_sq` |
| [`ProductDistance.lean`](MaynardTaoAnalytic/ProductDistance.lean) | 98 | 4 | `Fock.product_overlap`, `Fock.product_distance` |
| [`TopProduct.lean`](MaynardTaoAnalytic/TopProduct.lean) | 99 | 8 | `Fock.productLoss_limit`, `Fock.maximizing_product`, `Fock.maximizing_product_limit` |
| [`QuantileIntegral.lean`](MaynardTaoAnalytic/QuantileIntegral.lean) | 86 | 6 | `Fock.quantile_integral`, `Fock.centered_zero` |
| [`QuantileCovariance.lean`](MaynardTaoAnalytic/QuantileCovariance.lean) | 99 | 5 | `Fock.top_test`, `Fock.product_center`, `Fock.covariance_bound` |
| [`QuantileVariance.lean`](MaynardTaoAnalytic/QuantileVariance.lean) | 74 | 4 | `Fock.variance_formula`, `Fock.variance_bound`, `Fock.maximizing_empirical_variance` |
| [`QuantileGrid.lean`](MaynardTaoAnalytic/QuantileGrid.lean) | 124 | 6 | `Fock.empirical_uniform_probability` |
| [`QuantileChange.lean`](MaynardTaoAnalytic/QuantileChange.lean) | 96 | 4 | `Fock.quantile_change`, `Fock.factor_zero`, `Fock.coordinate_test`, `Fock.factor_zero_integrable` |
| [`CubeTests.lean`](MaynardTaoAnalytic/CubeTests.lean) | 80 | 3 | `Fock.cube_reduce` |
| [`JointQuantiles.lean`](MaynardTaoAnalytic/JointQuantiles.lean) | 152 | 5 | `Fock.avg_zero`, `Fock.joint_bound`, `Fock.joint_quantile_tv`, `Fock.joint_replacement` |
| [`CellTrial.lean`](MaynardTaoAnalytic/CellTrial.lean) | 109 | 11 | `Empirical.Trial.energy_eq`, `Empirical.Trial.total` |
| [`CellScaling.lean`](MaynardTaoAnalytic/CellScaling.lean) | 83 | 3 | `Empirical.translated_bound` |
| [`CellSlice.lean`](MaynardTaoAnalytic/CellSlice.lean) | 139 | 11 | `Empirical.active_bound` |
| [`CellPartition.lean`](MaynardTaoAnalytic/CellPartition.lean) | 138 | 12 | `Empirical.partition_identity`, `Empirical.high_energy_bound` |
| [`LowCompletion.lean`](MaynardTaoAnalytic/LowCompletion.lean) | 111 | 4 | `Empirical.low_completion` |
| [`CellFiber.lean`](MaynardTaoAnalytic/CellFiber.lean) | 105 | 5 | `Empirical.fiber_estimate` |
| [`CellEnergy.lean`](MaynardTaoAnalytic/CellEnergy.lean) | 102 | 4 | `Empirical.cell_energy`, `Empirical.bill_formula` |
| [`CellPenalty.lean`](MaynardTaoAnalytic/CellPenalty.lean) | 147 | 6 | `Empirical.count_penalty`, `Empirical.bill_penalty` |
| [`CellDeficit.lean`](MaynardTaoAnalytic/CellDeficit.lean) | 112 | 7 | `Empirical.cell_deficit`, `Empirical.near_top_estimate` |
| [`NearQuantiles.lean`](MaynardTaoAnalytic/NearQuantiles.lean) | 126 | 4 | `Empirical.Near.variance`, `Empirical.empirical_uniform_all` |
| [`ProductTail.lean`](MaynardTaoAnalytic/ProductTail.lean) | 169 | 6 | `Empirical.pMass_factor`, `Empirical.low_residue`, `Empirical.dist_bound` |
| [`MeanProduct.lean`](MaynardTaoAnalytic/MeanProduct.lean) | 104 | 3 | `Empirical.meanDist_bound`, `Empirical.near_product_limit` |
| [`CoordinateProjection.lean`](MaynardTaoAnalytic/CoordinateProjection.lean) | 96 | 5 | `Empirical.projection_best`, `Empirical.projection_integrable`, `Empirical.near_projection_limit` |
| [`SampledTests.lean`](MaynardTaoAnalytic/SampledTests.lean) | 165 | 5 | `Empirical.replacement_bound`, `Empirical.cost_sum`, `Empirical.sampled_bound`, `Empirical.sampled_quantile_tv` |
| [`SectorCross.lean`](MaynardTaoAnalytic/SectorCross.lean) | 95 | 6 | `Empirical.Trial.short_support`, `Empirical.short_cross` |
| [`SectorLayer.lean`](MaynardTaoAnalytic/SectorLayer.lean) | 121 | 7 | `Empirical.score_update`, `Empirical.form_layer` |
| [`SectorBarrier.lean`](MaynardTaoAnalytic/SectorBarrier.lean) | 80 | 2 | `Empirical.barrier_eventually`, `Empirical.eigen_projection` |
| [`SectorDecay.lean`](MaynardTaoAnalytic/SectorDecay.lean) | 183 | 6 | `Empirical.layer_decay`, `Empirical.one_side`, `Empirical.empirical_exponential_tail` |
| [`TrialMoments.lean`](MaynardTaoAnalytic/TrialMoments.lean) | 163 | 6 | `Rates.all_axis_loss`, `Rates.near_second_moment`, `Rates.unweighted_moment` |
| [`RateWeights.lean`](MaynardTaoAnalytic/RateWeights.lean) | 103 | 6 | `Rates.short_integral`, `Rates.long_integral` |
| [`LineAlignment.lean`](MaynardTaoAnalytic/LineAlignment.lean) | 101 | 4 | `Rates.alignment_line` |
| [`MarginalBudget.lean`](MaynardTaoAnalytic/MarginalBudget.lean) | 141 | 5 | `Rates.loss_bound`, `Rates.marginal_budget` |
| [`RegularTrials.lean`](MaynardTaoAnalytic/RegularTrials.lean) | 133 | 11 | `Rates.ground_trial`, `Rates.Sym.insert` |
| [`RateDeletion.lean`](MaynardTaoAnalytic/RateDeletion.lean) | 144 | 13 | `Rates.Regular.V_marginal`, `Rates.Regular.line_swap` |
| [`MarginalAngle.lean`](MaynardTaoAnalytic/MarginalAngle.lean) | 169 | 14 | `Rates.marginal_error`, `Rates.marginal_alignment` |
| [`ChainQuality.lean`](MaynardTaoAnalytic/ChainQuality.lean) | 159 | 9 | `Rates.ground_step`, `Rates.Step.quality`, `Rates.propagate`, `Rates.Step.advance` |
| [`CountCells.lean`](MaynardTaoAnalytic/CountCells.lean) | 164 | 10 | `Rates.cell_integral`, `Rates.cell_regular`, `Rates.ordered_cell`, `Rates.cell_mass` |
| [`CountLines.lean`](MaynardTaoAnalytic/CountLines.lean) | 148 | 7 | `Rates.cell_energy_eq`, `Rates.low_line`, `Rates.cell_overlap` |
| [`CountLevels.lean`](MaynardTaoAnalytic/CountLevels.lean) | 92 | 9 | `Rates.level_norm`, `Rates.level_count` |
| [`PositiveForms.lean`](MaynardTaoAnalytic/PositiveForms.lean) | 69 | 7 | `Rates.form_sum_left`, `Rates.short_row` |
| [`NeighborCells.lean`](MaynardTaoAnalytic/NeighborCells.lean) | 70 | 3 | `Rates.level_diagonal`, `Rates.level_neighbor` |
| [`NormalizedLayer.lean`](MaynardTaoAnalytic/NormalizedLayer.lean) | 84 | 7 | `Rates.layer_energy`, `Rates.layer_transition` |
| [`LevelWindow.lean`](MaynardTaoAnalytic/LevelWindow.lean) | 113 | 7 | `Rates.bump_ratio`, `Rates.path_bound` |
| [`LayerPath.lean`](MaynardTaoAnalytic/LayerPath.lean) | 81 | 2 | `Rates.Path.lower` |
| [`CountPath.lean`](MaynardTaoAnalytic/CountPath.lean) | 143 | 6 | `Rates.Plan.advance`, `Rates.Plan.path_exists`, `Rates.Plan.lower` |
| [`LocalGrowth.lean`](MaynardTaoAnalytic/LocalGrowth.lean) | 78 | 2 | `Rates.local_comparison` |
| [`RateScales.lean`](MaynardTaoAnalytic/RateScales.lean) | 120 | 5 | `Rates.large_zone`, `Rates.growth_interval` |
| [`IncrementRate.lean`](MaynardTaoAnalytic/IncrementRate.lean) | 109 | 5 | `Rates.local_increments`, `Rates.increment_rate`, `Rates.increment_isBigO` |
| [`DyadicRate.lean`](MaynardTaoAnalytic/DyadicRate.lean) | 124 | 6 | `Rates.dyadic_rate`, `Rates.dyadic_isBigO`, `Rates.remainder_step` |
| [`NormRate.lean`](MaynardTaoAnalytic/NormRate.lean) | 91 | 6 | `Rates.compensation_step`, `Rates.norm_rate`, `Rates.norm_isBigO` |
| [`ImplicitRate.lean`](MaynardTaoAnalytic/ImplicitRate.lean) | 133 | 7 | `Rates.rounded_excess_rate`, `Rates.uniform_sharp_implicit`, `Rates.uniform_absolute_rate`, `Rates.energy_error_rate`, `Rates.entropy_rate` |
| [`CriticalRate.lean`](MaynardTaoAnalytic/CriticalRate.lean) | 117 | 3 | `Rates.root_rounding`, `Rates.critical_location_rate` |
| [`EnergyScale.lean`](MaynardTaoAnalytic/EnergyScale.lean) | 120 | 9 | `Rates.root_range`, `Rates.energy_box` |
| [`EnergyRate.lean`](MaynardTaoAnalytic/EnergyRate.lean) | 81 | 1 | `Rates.energy_marginal_rate` |

### Weighted coordinate moments and concentration

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`SimplexTests.lean`](MaynardTaoAnalytic/SimplexTests.lean) | 127 | 19 | `Moments.Test.ae`, `Moments.Test.sqrt_pair` |
| [`FiberTests.lean`](MaynardTaoAnalytic/FiberTests.lean) | 104 | 8 | `Moments.test_eq`, `Moments.test_localize`, `Moments.eigen_localize` |
| [`JointSize.lean`](MaynardTaoAnalytic/JointSize.lean) | 107 | 18 | `Moments.Ws_compare`, `Moments.Ws_fixed` |
| [`PowerSlopes.lean`](MaynardTaoAnalytic/PowerSlopes.lean) | 80 | 4 | `Moments.slack_slope`, `Moments.length_slope` |
| [`MomentForms.lean`](MaynardTaoAnalytic/MomentForms.lean) | 95 | 7 | `Moments.slack_young`, `Moments.cost_young` |
| [`LengthEstimate.lean`](MaynardTaoAnalytic/LengthEstimate.lean) | 102 | 3 | `Moments.length_identity`, `Moments.output_bound`, `Moments.slack_weighted` |
| [`TupleWeights.lean`](MaynardTaoAnalytic/TupleWeights.lean) | 96 | 9 | `Moments.sum_mono`, `Moments.sum_rest`, `Moments.sum_divided_bound` |
| [`TupleSlice.lean`](MaynardTaoAnalytic/TupleSlice.lean) | 94 | 3 | `Moments.tuple_commute`, `Moments.tuple_loss` |
| [`TupleSum.lean`](MaynardTaoAnalytic/TupleSum.lean) | 128 | 5 | `Moments.total_mixed`, `Moments.coordinate_weighted`, `Moments.joint_weighted` |
| [`MomentInduction.lean`](MaynardTaoAnalytic/MomentInduction.lean) | 169 | 9 | `Moments.moment_step`, `Moments.joint_moment`, `Moments.coordinate_moments` |
| [`UniformMoments.lean`](MaynardTaoAnalytic/UniformMoments.lean) | 100 | 5 | `Moments.uniform_window`, `Moments.uniform_moments` |
| [`SharpLocalization.lean`](MaynardTaoAnalytic/SharpLocalization.lean) | 110 | 7 | `Moments.local_cost`, `Moments.local_young`, `Moments.sharp_localization` |
| [`MeanBound.lean`](MaynardTaoAnalytic/MeanBound.lean) | 134 | 5 | `Moments.mean_unit`, `Moments.mean_bound` |
| [`BiasShift.lean`](MaynardTaoAnalytic/BiasShift.lean) | 102 | 6 | `Moments.bias_difference`, `Moments.variance_of_cost` |
| [`VarianceRate.lean`](MaynardTaoAnalytic/VarianceRate.lean) | 76 | 1 | `Moments.uniform_variance` |

### Uniform finite append and comparison of two additional weights

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`TailForms.lean`](MaynardTaoAnalytic/TailForms.lean) | 122 | 19 | `Append.Nice.comm` |
| [`TailCompare.lean`](MaynardTaoAnalytic/TailCompare.lean) | 124 | 4 | `Append.section_lower`, `Append.section_upper`, `Append.section_diag` |
| [`TailDual.lean`](MaynardTaoAnalytic/TailDual.lean) | 92 | 6 | `Append.section_control`, `Append.dual_loss` |
| [`TailLog.lean`](MaynardTaoAnalytic/TailLog.lean) | 85 | 6 | `Append.tilt_integral` |
| [`TailGain.lean`](MaynardTaoAnalytic/TailGain.lean) | 68 | 3 | `Append.tilt_cost` |
| [`TailStability.lean`](MaynardTaoAnalytic/TailStability.lean) | 106 | 3 | `Append.stability_pos` |
| [`TailUniform.lean`](MaynardTaoAnalytic/TailUniform.lean) | 82 | 3 | `Append.stability`, `Append.q_change` |
| [`TailPrefix.lean`](MaynardTaoAnalytic/TailPrefix.lean) | 100 | 9 | `Append.step_loss` |
| [`TailRecursion.lean`](MaynardTaoAnalytic/TailRecursion.lean) | 59 | 4 | `Append.gap_step` |
| [`FiniteAppend.lean`](MaynardTaoAnalytic/FiniteAppend.lean) | 92 | 3 | `Append.uniform_finite_append`, `Append.finite_offsets` |
| [`BoundedFunctions.lean`](MaynardTaoAnalytic/BoundedFunctions.lean) | 100 | 15 | `Relative.BFn.integrate` |
| [`RadialTrial.lean`](MaynardTaoAnalytic/RadialTrial.lean) | 121 | 13 | `Relative.qForm_bound` |
| [`TrialRows.lean`](MaynardTaoAnalytic/TrialRows.lean) | 110 | 13 | `Relative.Fit.q_rows` |
| [`RowPair.lean`](MaynardTaoAnalytic/RowPair.lean) | 92 | 8 | `Relative.Fit.energy_last` |
| [`WeightedGround.lean`](MaynardTaoAnalytic/WeightedGround.lean) | 123 | 4 | `Relative.weighted_model` |
| [`RowData.lean`](MaynardTaoAnalytic/RowData.lean) | 105 | 9 | `Relative.Model.row_identity`, `Relative.Model.corr_ge` |
| [`MarginalDual.lean`](MaynardTaoAnalytic/MarginalDual.lean) | 84 | 8 | `Relative.Fit.q_dual`, `Relative.Fit.dual_trial` |
| [`RowCopy.lean`](MaynardTaoAnalytic/RowCopy.lean) | 66 | 3 | `Relative.duplicate_integral` |
| [`BoundaryControl.lean`](MaynardTaoAnalytic/BoundaryControl.lean) | 55 | 2 | `Relative.Model.boundary` |
| [`RowEnvelope.lean`](MaynardTaoAnalytic/RowEnvelope.lean) | 77 | 7 | `Relative.Model.row_cap`, `Relative.Model.corr_cap` |
| [`SplitTrial.lean`](MaynardTaoAnalytic/SplitTrial.lean) | 67 | 4 | `Relative.Fit.split` |
| [`LayerDual.lean`](MaynardTaoAnalytic/LayerDual.lean) | 87 | 2 | `Relative.Model.layer_dual`, `Relative.Model.split_dual` |
| [`ShiftRows.lean`](MaynardTaoAnalytic/ShiftRows.lean) | 72 | 11 | `Relative.Model.p_shift` |
| [`LayerGain.lean`](MaynardTaoAnalytic/LayerGain.lean) | 75 | 4 | `Relative.Fit.gain_eq` |
| [`RowPrimitives.lean`](MaynardTaoAnalytic/RowPrimitives.lean) | 113 | 13 | `Relative.log_moment` |
| [`EdgeGain.lean`](MaynardTaoAnalytic/EdgeGain.lean) | 72 | 4 | `Relative.Model.short_gain` |
| [`RowMismatch.lean`](MaynardTaoAnalytic/RowMismatch.lean) | 78 | 5 | `Relative.Model.defect_total`, `Relative.Model.defect_shift` |
| [`PairMismatch.lean`](MaynardTaoAnalytic/PairMismatch.lean) | 74 | 3 | `Relative.Model.cross_estimate` |
| [`RowProduct.lean`](MaynardTaoAnalytic/RowProduct.lean) | 77 | 5 | `Relative.w_product` |
| [`MiddleIntegral.lean`](MaynardTaoAnalytic/MiddleIntegral.lean) | 81 | 7 | `Relative.kernel_int` |
| [`OuterIntegral.lean`](MaynardTaoAnalytic/OuterIntegral.lean) | 68 | 2 | `Relative.Model.outer_column` |
| [`OuterGain.lean`](MaynardTaoAnalytic/OuterGain.lean) | 63 | 2 | `Relative.Model.outer_lower` |
| [`MiddleGain.lean`](MaynardTaoAnalytic/MiddleGain.lean) | 71 | 4 | `Relative.Model.middle_gain` |
| [`ShiftPenalty.lean`](MaynardTaoAnalytic/ShiftPenalty.lean) | 71 | 6 | `Relative.Model.budget_bound` |
| [`TrialWindows.lean`](MaynardTaoAnalytic/TrialWindows.lean) | 91 | 3 | `Relative.Model.assembled_gain` |
| [`WindowEval.lean`](MaynardTaoAnalytic/WindowEval.lean) | 88 | 6 | `Relative.middle_int` |
| [`WindowCost.lean`](MaynardTaoAnalytic/WindowCost.lean) | 86 | 4 | `Relative.Model.window_cost` |
| [`Reappend.lean`](MaynardTaoAnalytic/Reappend.lean) | 94 | 4 | `Relative.reappend` |

### Relative estimates, growing classes and obstructions

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`WeightSlope.lean`](MaynardTaoAnalytic/WeightSlope.lean) | 94 | 7 | `Relative.logGain_deriv`, `Relative.logGain_mono` |
| [`RoughGain.lean`](MaynardTaoAnalytic/RoughGain.lean) | 78 | 5 | `Relative.rough_increment`, `Relative.rough_gain` |
| [`UpperDifferential.lean`](MaynardTaoAnalytic/UpperDifferential.lean) | 74 | 4 | `Relative.upper_differential` |
| [`HeavyUpper.lean`](MaynardTaoAnalytic/HeavyUpper.lean) | 76 | 2 | `Relative.uniform_increment_upper` |
| [`ConsecutiveUnits.lean`](MaynardTaoAnalytic/ConsecutiveUnits.lean) | 84 | 5 | `Relative.marked_excess`, `Relative.unit_heavy` |
| [`UniformUpperStep.lean`](MaynardTaoAnalytic/UniformUpperStep.lean) | 81 | 7 | `Relative.upper_at_marks` |
| [`LightRatio.lean`](MaynardTaoAnalytic/LightRatio.lean) | 83 | 4 | `Relative.tiny_increment_lower` |
| [`RelativeUpper.lean`](MaynardTaoAnalytic/RelativeUpper.lean) | 97 | 9 | `Relative.relative_upper` |
| [`SaturatedStep.lean`](MaynardTaoAnalytic/SaturatedStep.lean) | 104 | 3 | `Relative.saturated_step` |
| [`PrefixLoss.lean`](MaynardTaoAnalytic/PrefixLoss.lean) | 87 | 6 | `Relative.prefix_pair` |
| [`PrefixAccuracy.lean`](MaynardTaoAnalytic/PrefixAccuracy.lean) | 67 | 2 | `Relative.prefix_accuracy` |
| [`TailShift.lean`](MaynardTaoAnalytic/TailShift.lean) | 74 | 6 | `Relative.shifted_sum`, `Relative.sum_move` |
| [`BaseDrift.lean`](MaynardTaoAnalytic/BaseDrift.lean) | 91 | 3 | `Relative.regular_base`, `Relative.RegularBase.pull` |
| [`AverageLoss.lean`](MaynardTaoAnalytic/AverageLoss.lean) | 63 | 4 | `Relative.RegularBase.pair_sum` |
| [`PrefixAverage.lean`](MaynardTaoAnalytic/PrefixAverage.lean) | 95 | 3 | `Relative.lower_average` |
| [`AverageAppend.lean`](MaynardTaoAnalytic/AverageAppend.lean) | 117 | 3 | `Relative.WindowData.lower` |
| [`AverageScales.lean`](MaynardTaoAnalytic/AverageScales.lean) | 92 | 10 | `Relative.scale_limits` |
| [`WindowFraction.lean`](MaynardTaoAnalytic/WindowFraction.lean) | 56 | 2 | `Relative.frequency_arith` |
| [`WindowChoice.lean`](MaynardTaoAnalytic/WindowChoice.lean) | 68 | 1 | `Relative.choose_window` |
| [`RelativeAsymptotics.lean`](MaynardTaoAnalytic/RelativeAsymptotics.lean) | 82 | 4 | `Relative.unrestricted_upper`, `Relative.relative_lower`, `Relative.relative_asymptotics` |
| [`EqualTail.lean`](MaynardTaoAnalytic/EqualTail.lean) | 68 | 4 | `Relative.equal_ratio` |
| [`PowerFamily.lean`](MaynardTaoAnalytic/PowerFamily.lean) | 81 | 4 | `Relative.power_family` |
| [`SharpTransitions.lean`](MaynardTaoAnalytic/SharpTransitions.lean) | 68 | 4 | `Relative.subcritical_power`, `Relative.supercritical_power`, `Relative.five_half_leading` |
| [`WeightedFock.lean`](MaynardTaoAnalytic/WeightedFock.lean) | 60 | 5 | `Radial.weighted_upper` |
| [`RadiusStrip.lean`](MaynardTaoAnalytic/RadiusStrip.lean) | 72 | 5 | `Radial.strip_integral` |
| [`RadiusBox.lean`](MaynardTaoAnalytic/RadiusBox.lean) | 91 | 5 | `Radial.radius_pos` |
| [`RadiusLine.lean`](MaynardTaoAnalytic/RadiusLine.lean) | 92 | 5 | `Radial.line_test` |
| [`RadiusScore.lean`](MaynardTaoAnalytic/RadiusScore.lean) | 81 | 4 | `Radial.section_lower`, `Radial.radius_cost` |
| [`WeightedRadius.lean`](MaynardTaoAnalytic/WeightedRadius.lean) | 73 | 4 | `Radial.weighted_radius`, `Radial.radius_from_mass`, `Radial.weighted_radius_loss` |
| [`LightLog.lean`](MaynardTaoAnalytic/LightLog.lean) | 97 | 5 | `Relative.log_round`, `Relative.light_log_eventually`, `Relative.log_bound_light` |
| [`LogMass.lean`](MaynardTaoAnalytic/LogMass.lean) | 115 | 5 | `Relative.large_mass_lower`, `Relative.shifted_append_le` |
| [`GrowingMass.lean`](MaynardTaoAnalytic/GrowingMass.lean) | 84 | 4 | `Relative.reduce_mass`, `Relative.medium_mass` |
| [`GrowingList.lean`](MaynardTaoAnalytic/GrowingList.lean) | 97 | 6 | `Relative.growingConstant_pos`, `Relative.growing_list` |
| [`WeakClass.lean`](MaynardTaoAnalytic/WeakClass.lean) | 94 | 4 | `Relative.repeated_threshold`, `Relative.weak_scale`, `Relative.weak_decay` |
| [`WeakPerturbation.lean`](MaynardTaoAnalytic/WeakPerturbation.lean) | 66 | 4 | `Relative.weak_norm_limit`, `Relative.fixed_mass_failure` |
| [`WeakPrediction.lean`](MaynardTaoAnalytic/WeakPrediction.lean) | 84 | 5 | `Relative.predicted_eq`, `Relative.actual_bound` |
| [`LowerCutoff.lean`](MaynardTaoAnalytic/LowerCutoff.lean) | 58 | 1 | `Relative.lower_cutoff_obstruction` |

### High-dimensional spectral gap

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`SecondEigen.lean`](MaynardTaoAnalytic/SecondEigen.lean) | 119 | 5 | `Gap.boundary`, `Gap.second_attained`, `Gap.second_symmetric` |
| [`EigenParts.lean`](MaynardTaoAnalytic/EigenParts.lean) | 115 | 5 | `Gap.two_branches` |
| [`OmittedForm.lean`](MaynardTaoAnalytic/OmittedForm.lean) | 92 | 5 | `Gap.omit_le`, `Gap.omit_slice` |
| [`QuantileBand.lean`](MaynardTaoAnalytic/QuantileBand.lean) | 93 | 8 | `Gap.Band.line_cap` |
| [`BandTest.lean`](MaynardTaoAnalytic/BandTest.lean) | 78 | 4 | `Gap.Band.probe_lower`, `Gap.residual_ineq` |
| [`BandMean.lean`](MaynardTaoAnalytic/BandMean.lean) | 101 | 7 | `Gap.Params.coordinate`, `Gap.Params.average` |
| [`BranchLocalization.lean`](MaynardTaoAnalytic/BranchLocalization.lean) | 79 | 6 | `Gap.Branch.localize` |
| [`BandRamp.lean`](MaynardTaoAnalytic/BandRamp.lean) | 96 | 5 | `Gap.Band.ramp_fix` |
| [`SharpBand.lean`](MaynardTaoAnalytic/SharpBand.lean) | 92 | 8 | `Gap.Params.ramp_bound`, `Gap.Params.exceptional_bound` |
| [`QuantileEnds.lean`](MaynardTaoAnalytic/QuantileEnds.lean) | 82 | 5 | `Gap.guard_mean` |
| [`FineGrid.lean`](MaynardTaoAnalytic/FineGrid.lean) | 110 | 8 | `Gap.fine_grid` |
| [`QuantileScore.lean`](MaynardTaoAnalytic/QuantileScore.lean) | 90 | 6 | `Gap.Grid.typical` |
| [`ScoreBound.lean`](MaynardTaoAnalytic/ScoreBound.lean) | 110 | 8 | `Gap.Narrow.total_score` |
| [`ProductDensity.lean`](MaynardTaoAnalytic/ProductDensity.lean) | 93 | 12 | `Gap.Cut.prob` |
| [`SelectTypical.lean`](MaynardTaoAnalytic/SelectTypical.lean) | 71 | 2 | `Gap.Narrow.find_point` |
| [`ProductCovariance.lean`](MaynardTaoAnalytic/ProductCovariance.lean) | 95 | 7 | `Gap.Cut.second` |
| [`ProductVariance.lean`](MaynardTaoAnalytic/ProductVariance.lean) | 73 | 6 | `Gap.Cut.noise_bound` |
| [`QuantileLog.lean`](MaynardTaoAnalytic/QuantileLog.lean) | 88 | 6 | `Gap.cap_comparison` |
| [`QuantileOrder.lean`](MaynardTaoAnalytic/QuantileOrder.lean) | 59 | 3 | `Gap.Below.permutation`, `Gap.Down.dominates` |
| [`LogCost.lean`](MaynardTaoAnalytic/LogCost.lean) | 86 | 7 | `Gap.density_compare` |
| [`LowRanks.lean`](MaynardTaoAnalytic/LowRanks.lean) | 105 | 10 | `Gap.reserve_pair` |
| [`ReserveVolume.lean`](MaynardTaoAnalytic/ReserveVolume.lean) | 63 | 3 | `Gap.Reserve.volume_bound` |
| [`ReserveMean.lean`](MaynardTaoAnalytic/ReserveMean.lean) | 69 | 6 | `Gap.Reserve.center_eq` |
| [`CommonRegion.lean`](MaynardTaoAnalytic/CommonRegion.lean) | 60 | 2 | `Gap.Reserve.common` |
| [`PointOverlap.lean`](MaynardTaoAnalytic/PointOverlap.lean) | 72 | 3 | `Gap.Reserve.common_point` |
| [`BranchOverlap.lean`](MaynardTaoAnalytic/BranchOverlap.lean) | 79 | 3 | `Gap.Narrow.overlap_lower` |
| [`CompleteDecrease.lean`](MaynardTaoAnalytic/CompleteDecrease.lean) | 95 | 3 | `Gap.complete_anti` |
| [`SymmetricAverage.lean`](MaynardTaoAnalytic/SymmetricAverage.lean) | 99 | 6 | `Gap.sym_approx` |
| [`PowerControl.lean`](MaynardTaoAnalytic/PowerControl.lean) | 95 | 5 | `Gap.complete_bound` |
| [`OverlapGap.lean`](MaynardTaoAnalytic/OverlapGap.lean) | 61 | 5 | `Gap.Narrow.gap_comparison` |
| [`FiniteGap.lean`](MaynardTaoAnalytic/FiniteGap.lean) | 93 | 5 | `Gap.Narrow.finite_gap` |
| [`GapScales.lean`](MaynardTaoAnalytic/GapScales.lean) | 77 | 4 | `Gap.scale_eventually` |
| [`HighDimensionalGap.lean`](MaynardTaoAnalytic/HighDimensionalGap.lean) | 86 | 4 | `Gap.two_sided`, `Gap.high_dimensional_gap`, `Gap.subexponential_gap` |

### Upper spectral space and the planar comparison

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`UpperRegularity.lean`](MaynardTaoAnalytic/UpperRegularity.lean) | 149 | 1 | `Low.continuous_eigen` |
| [`UpperIsolate.lean`](MaynardTaoAnalytic/UpperIsolate.lean) | 120 | 7 | `Low.spectrum_upper`, `Low.exact_of_second` |
| [`SymmetricRaw.lean`](MaynardTaoAnalytic/SymmetricRaw.lean) | 94 | 7 | `Low.raw_eigen` |
| [`PairMarginal.lean`](MaynardTaoAnalytic/PairMarginal.lean) | 98 | 4 | `Low.trace_integral` |
| [`MarginalForm.lean`](MaynardTaoAnalytic/MarginalForm.lean) | 94 | 6 | `Low.symmetric_form` |
| [`MarginalRank.lean`](MaynardTaoAnalytic/MarginalRank.lean) | 106 | 5 | `Low.Cap.top`, `Low.Rank.second_le` |
| [`CornerForm.lean`](MaynardTaoAnalytic/CornerForm.lean) | 91 | 8 | `Low.corner_sym`, `Low.corner_reflect` |
| [`CornerBounds.lean`](MaynardTaoAnalytic/CornerBounds.lean) | 87 | 7 | `Low.D_bounds` |
| [`CornerAlgebra.lean`](MaynardTaoAnalytic/CornerAlgebra.lean) | 90 | 11 | `Low.form_cs` |
| [`PlaneProfile.lean`](MaynardTaoAnalytic/PlaneProfile.lean) | 116 | 5 | `Low.plane_range`, `Low.plane_profile` |
| [`ProfileOrder.lean`](MaynardTaoAnalytic/ProfileOrder.lean) | 107 | 11 | `Low.Profile.mirror` |
| [`ProfileTransfer.lean`](MaynardTaoAnalytic/ProfileTransfer.lean) | 99 | 8 | `Low.Profile.deviation` |
| [`RankOneLine.lean`](MaynardTaoAnalytic/RankOneLine.lean) | 117 | 9 | `Low.Profile.all_intervals`, `Low.plane_rank_one` |
| [`TensorCube.lean`](MaynardTaoAnalytic/TensorCube.lean) | 96 | 13 | `Low.cube_slice` |
| [`TensorProjection.lean`](MaynardTaoAnalytic/TensorProjection.lean) | 103 | 10 | `Low.proj_comm` |
| [`TensorLoss.lean`](MaynardTaoAnalytic/TensorLoss.lean) | 74 | 6 | `Low.successive` |
| [`TensorBound.lean`](MaynardTaoAnalytic/TensorBound.lean) | 87 | 6 | `Low.tensor_bound` |
| [`LineScaling.lean`](MaynardTaoAnalytic/LineScaling.lean) | 95 | 9 | `Low.line_comparison` |
| [`CubeFibers.lean`](MaynardTaoAnalytic/CubeFibers.lean) | 107 | 9 | `Low.interaction_along` |
| [`PlaneTensor.lean`](MaynardTaoAnalytic/PlaneTensor.lean) | 100 | 9 | `Low.fiber_rank`, `Low.plane_tensor`, `Low.second_three`, `Low.dimension_three` |

### Rational spectral bounds through dimension twelve

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`OneDirection.lean`](MaynardTaoAnalytic/OneDirection.lean) | 85 | 7 | `Low.direction` |
| [`TensorHypotheses.lean`](MaynardTaoAnalytic/TensorHypotheses.lean) | 123 | 8 | `Low.Data.Valid.direction`, `Low.Data.Valid.curve` |
| [`TensorCharge.lean`](MaynardTaoAnalytic/TensorCharge.lean) | 107 | 9 | `Low.Data.Valid.total_cost` |
| [`TensorFiber.lean`](MaynardTaoAnalytic/TensorFiber.lean) | 101 | 5 | `Low.Data.Valid.coordinate` |
| [`TensorComparison.lean`](MaynardTaoAnalytic/TensorComparison.lean) | 71 | 4 | `Low.Data.Valid.comparison` |
| [`IntegerPolynomial.lean`](MaynardTaoAnalytic/IntegerPolynomial.lean) | 156 | 10 | `Certificate.Z.certified` |
| [`RationalPolynomial.lean`](MaynardTaoAnalytic/RationalPolynomial.lean) | 111 | 8 | `Certificate.RP.eval_nonneg`, `Certificate.RP.eval_zero` |
| [`ParametricPolynomial.lean`](MaynardTaoAnalytic/ParametricPolynomial.lean) | 148 | 11 | `Certificate.Family.integrate`, `Certificate.Family.average_val` |
| [`ExponentialBarrier.lean`](MaynardTaoAnalytic/ExponentialBarrier.lean) | 92 | 5 | `Certificate.RP.majorant` |
| [`CornerDual.lean`](MaynardTaoAnalytic/CornerDual.lean) | 73 | 4 | `Certificate.continuous_dual` |
| [`InverseWitness.lean`](MaynardTaoAnalytic/InverseWitness.lean) | 72 | 5 | `Certificate.Family.covers` |
| [`CertificateData.lean`](MaynardTaoAnalytic/CertificateData.lean) | 101 | 3 | `Certificate.RP.average_val` |
| [`RowTransfer.lean`](MaynardTaoAnalytic/RowTransfer.lean) | 107 | 12 | `Certificate.Row.transfer_first`, `Certificate.Row.transfer_second`, `Certificate.Row.transfer_third` |
| [`TensorCertificate.lean`](MaynardTaoAnalytic/TensorCertificate.lean) | 69 | 5 | `Certificate.Row.checked`, `Certificate.Row.apply_row` |
| [`SpectralRow4.lean`](MaynardTaoAnalytic/SpectralRow4.lean) | 35 | 1 | `Certificate.valid4` |
| [`SpectralRow5.lean`](MaynardTaoAnalytic/SpectralRow5.lean) | 35 | 1 | `Certificate.valid5` |
| [`SpectralRow6.lean`](MaynardTaoAnalytic/SpectralRow6.lean) | 35 | 1 | `Certificate.valid6` |
| [`SpectralRow7.lean`](MaynardTaoAnalytic/SpectralRow7.lean) | 35 | 1 | `Certificate.valid7` |
| [`SpectralRow8.lean`](MaynardTaoAnalytic/SpectralRow8.lean) | 35 | 1 | `Certificate.valid8` |
| [`SpectralRow9.lean`](MaynardTaoAnalytic/SpectralRow9.lean) | 35 | 1 | `Certificate.valid9` |
| [`SpectralRow10.lean`](MaynardTaoAnalytic/SpectralRow10.lean) | 35 | 1 | `Certificate.valid10` |
| [`SpectralRow11.lean`](MaynardTaoAnalytic/SpectralRow11.lean) | 37 | 1 | `Certificate.valid11` |
| [`SpectralRow12.lean`](MaynardTaoAnalytic/SpectralRow12.lean) | 39 | 1 | `Certificate.valid12` |
| [`UpperTable.lean`](MaynardTaoAnalytic/UpperTable.lean) | 98 | 9 | `Certificate.upper4`, `Certificate.upper5`, `Certificate.upper6`, `Certificate.upper7`, `Certificate.upper8`, `Certificate.upper9`, `Certificate.upper10`, `Certificate.upper11`, `Certificate.upper12` |
| [`ExtraMomentTables.lean`](MaynardTaoAnalytic/ExtraMomentTables.lean) | 24 | 2 | `Krylov.eleven_table`, `Krylov.twelve_table` |
| [`CheckedMoments.lean`](MaynardTaoAnalytic/CheckedMoments.lean) | 108 | 6 | `Certificate.table_eq`, `Certificate.count_eq`, `Certificate.matrix_eq`, `Certificate.lower_exact` |
| [`LowerTable.lean`](MaynardTaoAnalytic/LowerTable.lean) | 93 | 10 | `Certificate.lower3`, `Certificate.lower4`, `Certificate.lower5`, `Certificate.lower6`, `Certificate.lower7`, `Certificate.lower8`, `Certificate.lower9`, `Certificate.lower10`, `Certificate.lower11`, `Certificate.lower12` |
| [`Temple.lean`](MaynardTaoAnalytic/Temple.lean) | 54 | 2 | `Certificate.temple`, `Certificate.lower_spectral_form` |
| [`ExactTemple.lean`](MaynardTaoAnalytic/ExactTemple.lean) | 50 | 1 | `Certificate.upper_exact` |
| [`TopTable.lean`](MaynardTaoAnalytic/TopTable.lean) | 100 | 11 | `Certificate.upper3`, `Certificate.top3`, `Certificate.top4`, `Certificate.top5`, `Certificate.top6`, `Certificate.top7`, `Certificate.top8`, `Certificate.top9`, `Certificate.top10`, `Certificate.top11`, `Certificate.top12` |
| [`QuantitativeGaps.lean`](MaynardTaoAnalytic/QuantitativeGaps.lean) | 72 | 11 | `Certificate.gap3`, `Certificate.gap4`, `Certificate.gap5`, `Certificate.gap6`, `Certificate.gap7`, `Certificate.gap8`, `Certificate.gap9`, `Certificate.gap10`, `Certificate.gap11`, `Certificate.gap12`, `Certificate.quantitative_gaps` |

### Dimension four — the three-dimensional profile and section estimates

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`ArrayBasis.lean`](MaynardTaoAnalytic/ArrayBasis.lean) | 166 | 16 | `Quartic.Grid.val_swap` |
| [`CosineBound.lean`](MaynardTaoAnalytic/CosineBound.lean) | 129 | 10 | `Quartic.Grid.cosine_bound` |
| [`ArrayShift.lean`](MaynardTaoAnalytic/ArrayShift.lean) | 112 | 9 | `Quartic.Grid.reflect_val`, `Quartic.Grid.hasDerivY` |
| [`ArrayPrimitive.lean`](MaynardTaoAnalytic/ArrayPrimitive.lean) | 58 | 2 | `Quartic.Grid.avg_val` |
| [`TriangleTrials.lean`](MaynardTaoAnalytic/TriangleTrials.lean) | 98 | 3 | `Quartic.target_range` |
| [`TriangleTransform.lean`](MaynardTaoAnalytic/TriangleTransform.lean) | 66 | 4 | `Quartic.Grid.on_triangle`, `Quartic.Grid.transform_val` |
| [`TriangleTests.lean`](MaynardTaoAnalytic/TriangleTests.lean) | 47 | 8 | `Quartic.fine_defect`, `Quartic.coarse_defect` |
| [`TriangleCorrect.lean`](MaynardTaoAnalytic/TriangleCorrect.lean) | 115 | 12 | `Quartic.small_max`, `Quartic.small_slope`, `Quartic.small_residual`, `Quartic.large_range`, `Quartic.large_residual`, `Quartic.table_close` |
| [`CompactIntegrals.lean`](MaynardTaoAnalytic/CompactIntegrals.lean) | 111 | 14 | `Quartic.swap_rect` |
| [`SymmetricTriple.lean`](MaynardTaoAnalytic/SymmetricTriple.lean) | 92 | 21 | `Quartic.opThree_nonneg` |
| [`GroundTriple.lean`](MaynardTaoAnalytic/GroundTriple.lean) | 101 | 7 | `Quartic.ground_exists` |
| [`ThirdCube.lean`](MaynardTaoAnalytic/ThirdCube.lean) | 87 | 4 | `Quartic.box_control` |
| [`ModelThree.lean`](MaynardTaoAnalytic/ModelThree.lean) | 106 | 14 | `Quartic.model_residual` |
| [`NormContact.lean`](MaynardTaoAnalytic/NormContact.lean) | 75 | 5 | `Quartic.contact`, `Quartic.norm_three` |
| [`BoxContact.lean`](MaynardTaoAnalytic/BoxContact.lean) | 102 | 6 | `Quartic.Contact.tight` |
| [`GroundAccuracy.lean`](MaynardTaoAnalytic/GroundAccuracy.lean) | 94 | 6 | `Quartic.close_ground`, `Quartic.profile_close` |
| [`CertifiedProfile.lean`](MaynardTaoAnalytic/CertifiedProfile.lean) | 47 | 3 | `Quartic.mean_equation`, `Quartic.certified_profile` |
| [`SignedDigits.lean`](MaynardTaoAnalytic/SignedDigits.lean) | 144 | 14 | `Quartic.Grid.decode_correct` |
| [`ArrayProduct.lean`](MaynardTaoAnalytic/ArrayProduct.lean) | 136 | 13 | `Quartic.Grid.times_val` |
| [`MovingIntegrals.lean`](MaynardTaoAnalytic/MovingIntegrals.lean) | 89 | 13 | `Quartic.bWedge`, `Quartic.bCone` |
| [`TriangleDomain.lean`](MaynardTaoAnalytic/TriangleDomain.lean) | 89 | 11 | `Quartic.wedge_swap` |
| [`SimplexBeta.lean`](MaynardTaoAnalytic/SimplexBeta.lean) | 58 | 3 | `Quartic.wedge_beta`, `Quartic.cone_beta` |
| [`Tetrahedron.lean`](MaynardTaoAnalytic/Tetrahedron.lean) | 92 | 13 | `Quartic.cone_flip`, `Quartic.cone_cycle` |
| [`RadialArray.lean`](MaynardTaoAnalytic/RadialArray.lean) | 97 | 5 | `Quartic.Grid.Linear2.compute` |
| [`ArrayMoments.lean`](MaynardTaoAnalytic/ArrayMoments.lean) | 78 | 5 | `Quartic.Grid.radial_eval` |
| [`MassCertificate.lean`](MaynardTaoAnalytic/MassCertificate.lean) | 62 | 8 | `Quartic.Test.lower_pass`, `Quartic.Test.upper_pass` |
| [`SectionMass.lean`](MaynardTaoAnalytic/SectionMass.lean) | 57 | 5 | `Quartic.Test.section_mass` |
| [`RationalLine.lean`](MaynardTaoAnalytic/RationalLine.lean) | 96 | 19 | `Quartic.factor1_mass`, `Quartic.line_cost` |
| [`ProjectionTest.lean`](MaynardTaoAnalytic/ProjectionTest.lean) | 54 | 5 | `Quartic.Test.edge_check` |
| [`WedgeSquare.lean`](MaynardTaoAnalytic/WedgeSquare.lean) | 84 | 15 | `Quartic.wedge_cs` |
| [`ProjectionMoment.lean`](MaynardTaoAnalytic/ProjectionMoment.lean) | 97 | 11 | `Quartic.total_cap`, `Quartic.Test.X2_val` |
| [`ProjectionLoss.lean`](MaynardTaoAnalytic/ProjectionLoss.lean) | 76 | 6 | `Quartic.section_loss` |
| [`SectionCheck.lean`](MaynardTaoAnalytic/SectionCheck.lean) | 99 | 3 | `Quartic.Section.degree_pass` |
| [`SectionFirst.lean`](MaynardTaoAnalytic/SectionFirst.lean) | 22 | 1 | `Quartic.Section.level0` |
| [`SectionEarly.lean`](MaynardTaoAnalytic/SectionEarly.lean) | 32 | 6 | `Quartic.Section.level6` |
| [`SectionMiddle.lean`](MaynardTaoAnalytic/SectionMiddle.lean) | 32 | 6 | `Quartic.Section.level12` |
| [`SectionLate.lean`](MaynardTaoAnalytic/SectionLate.lean) | 32 | 6 | `Quartic.Section.level18` |
| [`SectionLast.lean`](MaynardTaoAnalytic/SectionLast.lean) | 28 | 4 | `Quartic.Section.level22` |
| [`SectionCoefficients.lean`](MaynardTaoAnalytic/SectionCoefficients.lean) | 49 | 1 | `Quartic.Section.all_pass` |
| [`BernsteinRadius.lean`](MaynardTaoAnalytic/BernsteinRadius.lean) | 81 | 6 | `Quartic.Grid.bern_dilate` |
| [`BernsteinEnvelope.lean`](MaynardTaoAnalytic/BernsteinEnvelope.lean) | 65 | 4 | `Quartic.Section.envelope_bound` |
| [`SectionSquares.lean`](MaynardTaoAnalytic/SectionSquares.lean) | 57 | 4 | `Quartic.Section.component_bound` |
| [`ScaledResidual.lean`](MaynardTaoAnalytic/ScaledResidual.lean) | 97 | 5 | `Quartic.Section.displacement_eq` |
| [`RadiusDispersion.lean`](MaynardTaoAnalytic/RadiusDispersion.lean) | 82 | 6 | `Quartic.Section.dispersion` |
| [`ThinInterval.lean`](MaynardTaoAnalytic/ThinInterval.lean) | 66 | 7 | `Quartic.stretch_wedge`, `Quartic.wedge_short` |
| [`SectionFlux.lean`](MaynardTaoAnalytic/SectionFlux.lean) | 82 | 9 | `Quartic.rescale_residual`, `Quartic.Profile.flux_zero` |
| [`FluxChange.lean`](MaynardTaoAnalytic/FluxChange.lean) | 102 | 8 | `Quartic.flux_change` |
| [`FluxError.lean`](MaynardTaoAnalytic/FluxError.lean) | 84 | 14 | `Quartic.Profile.error_change`, `Quartic.Profile.flux_size` |
| [`ResidualChange.lean`](MaynardTaoAnalytic/ResidualChange.lean) | 78 | 3 | `Quartic.Profile.transfer` |
| [`ResidualBound.lean`](MaynardTaoAnalytic/ResidualBound.lean) | 60 | 3 | `Quartic.Profile.residual_norm` |
| [`GroundSquare.lean`](MaynardTaoAnalytic/GroundSquare.lean) | 98 | 9 | `Quartic.pair_nonnegative` |
| [`ChannelDiagonal.lean`](MaynardTaoAnalytic/ChannelDiagonal.lean) | 105 | 5 | `Quartic.Profile.section_range`, `Quartic.Profile.diagonal` |

### Dimension four — the marginal kernel and mixed terms

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`BiPolynomial.lean`](MaynardTaoAnalytic/BiPolynomial.lean) | 119 | 4 | `Quartic.Bi.eval_mul`, `Quartic.Bi.equal` |
| [`KernelTables.lean`](MaynardTaoAnalytic/KernelTables.lean) | 263 | 0 | Coefficient data used by subsequent proofs |
| [`ArrayArea.lean`](MaynardTaoAnalytic/ArrayArea.lean) | 73 | 5 | `Quartic.Bi.from0_eval`, `Quartic.Bi.area_eval` |
| [`KernelFactors.lean`](MaynardTaoAnalytic/KernelFactors.lean) | 41 | 6 | `Quartic.Witness.centered_core`, `Quartic.Witness.centered_rim`, `Quartic.Witness.gram_edge` |
| [`AreaTables.lean`](MaynardTaoAnalytic/AreaTables.lean) | 703 | 0 | Coefficient data used by subsequent proofs |
| [`KernelWeights.lean`](MaynardTaoAnalytic/KernelWeights.lean) | 35 | 0 | Coefficient data used by subsequent proofs |
| [`CoreTests.lean`](MaynardTaoAnalytic/CoreTests.lean) | 27 | 2 | `Quartic.Witness.left_test`, `Quartic.Witness.right_test` |
| [`RimTests.lean`](MaynardTaoAnalytic/RimTests.lean) | 29 | 3 | `Quartic.Witness.rim_top`, `Quartic.Witness.rim_left`, `Quartic.Witness.rim_right` |
| [`GramTests.lean`](MaynardTaoAnalytic/GramTests.lean) | 26 | 2 | `Quartic.Witness.gram_top`, `Quartic.Witness.gram_base` |
| [`HalfIntegral.lean`](MaynardTaoAnalytic/HalfIntegral.lean) | 99 | 5 | `Quartic.Witness.cuts_correct` |
| [`OuterIntegrals.lean`](MaynardTaoAnalytic/OuterIntegrals.lean) | 30 | 5 | `Quartic.Witness.gram_triangle` |
| [`ReciprocalWeights.lean`](MaynardTaoAnalytic/ReciprocalWeights.lean) | 81 | 15 | `Quartic.Witness.vg_val` |
| [`QuadraticTest.lean`](MaynardTaoAnalytic/QuadraticTest.lean) | 107 | 10 | `Quartic.UpperTest.pair` |
| [`KernelPartition.lean`](MaynardTaoAnalytic/KernelPartition.lean) | 96 | 7 | `Quartic.sheet_triangle`, `Quartic.cross_flip` |
| [`KernelCenter.lean`](MaynardTaoAnalytic/KernelCenter.lean) | 91 | 12 | `Quartic.center_lip`, `Quartic.Witness.core_fact`, `Quartic.Witness.rim_fact`, `Quartic.Witness.gram_fact` |
| [`AreaIdentities.lean`](MaynardTaoAnalytic/AreaIdentities.lean) | 68 | 5 | `Quartic.Witness.gram_short` |
| [`SquareBounds.lean`](MaynardTaoAnalytic/SquareBounds.lean) | 57 | 2 | `Quartic.sheet_bound` |
| [`KernelEstimate.lean`](MaynardTaoAnalytic/KernelEstimate.lean) | 111 | 7 | `Quartic.Witness.gram_inner` |
| [`KernelCaps.lean`](MaynardTaoAnalytic/KernelCaps.lean) | 97 | 3 | `Quartic.Witness.interaction_test`, `Quartic.Witness.gram_test` |
| [`InteractionFormula.lean`](MaynardTaoAnalytic/InteractionFormula.lean) | 118 | 9 | `Quartic.kernel_formula`, `Quartic.kernel_symmetric` |
| [`InteractionData.lean`](MaynardTaoAnalytic/InteractionData.lean) | 163 | 0 | Coefficient data used by subsequent proofs |
| [`InteractionArrays.lean`](MaynardTaoAnalytic/InteractionArrays.lean) | 65 | 0 | Coefficient data used by subsequent proofs |
| [`InteractionMixed.lean`](MaynardTaoAnalytic/InteractionMixed.lean) | 23 | 1 | `Quartic.Interaction.piece0_test` |
| [`InteractionMixedSecond.lean`](MaynardTaoAnalytic/InteractionMixedSecond.lean) | 23 | 1 | `Quartic.Interaction.piece1_test` |
| [`JointKernel.lean`](MaynardTaoAnalytic/JointKernel.lean) | 63 | 6 | `Quartic.Interaction.joined_val` |
| [`MixedColumns.lean`](MaynardTaoAnalytic/MixedColumns.lean) | 81 | 6 | `Quartic.Interaction.mixed_columns` |
| [`MixedValue.lean`](MaynardTaoAnalytic/MixedValue.lean) | 61 | 6 | `Quartic.Interaction.oriented` |
| [`LinkForm.lean`](MaynardTaoAnalytic/LinkForm.lean) | 78 | 6 | `Quartic.Interaction.shared_link` |
| [`LinkMoments.lean`](MaynardTaoAnalytic/LinkMoments.lean) | 66 | 3 | `Quartic.Interaction.link_power` |
| [`LinkHorner.lean`](MaynardTaoAnalytic/LinkHorner.lean) | 72 | 5 | `Quartic.Interaction.joint_identity` |
| [`LinkValue.lean`](MaynardTaoAnalytic/LinkValue.lean) | 37 | 1 | `Quartic.Interaction.link_value` |
| [`SectionShell.lean`](MaynardTaoAnalytic/SectionShell.lean) | 88 | 4 | `Quartic.change_wedge`, `Quartic.change_interval` |
| [`JointError.lean`](MaynardTaoAnalytic/JointError.lean) | 110 | 8 | `Quartic.Profile.joint_change` |
| [`RecoilError.lean`](MaynardTaoAnalytic/RecoilError.lean) | 102 | 7 | `Quartic.Profile.recoil_change` |
| [`CenteredError.lean`](MaynardTaoAnalytic/CenteredError.lean) | 92 | 6 | `Quartic.Profile.var_small` |
| [`InteractionError.lean`](MaynardTaoAnalytic/InteractionError.lean) | 75 | 7 | `Quartic.Profile.var_square`, `Quartic.Profile.var_pair` |
| [`PairCenter.lean`](MaynardTaoAnalytic/PairCenter.lean) | 63 | 4 | `Quartic.pairing_center`, `Quartic.Profile.pair_comparison` |
| [`PackedSlack.lean`](MaynardTaoAnalytic/PackedSlack.lean) | 96 | 9 | `Quartic.Grid.zero_at_pack`, `Quartic.Grid.pack_slack` |
| [`PackedLink.lean`](MaynardTaoAnalytic/PackedLink.lean) | 100 | 5 | `Quartic.Interaction.verified_eq` |
| [`BilinearIdentity.lean`](MaynardTaoAnalytic/BilinearIdentity.lean) | 27 | 2 | `Quartic.Interaction.link_identity` |
| [`RowReflection.lean`](MaynardTaoAnalytic/RowReflection.lean) | 126 | 9 | `Quartic.Grid.quick_val` |
| [`InteractionPieces.lean`](MaynardTaoAnalytic/InteractionPieces.lean) | 128 | 0 | Coefficient data used by subsequent proofs |
| [`InteractionCombine.lean`](MaynardTaoAnalytic/InteractionCombine.lean) | 36 | 4 | `Quartic.Interaction.combined_test` |
| [`InteractionLink.lean`](MaynardTaoAnalytic/InteractionLink.lean) | 52 | 2 | `Quartic.Interaction.polynomial_kernel`, `Quartic.Profile.pair_bound` |

### Dimension four — Gram integrals, projections and the final gap

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`AngularBeta.lean`](MaynardTaoAnalytic/AngularBeta.lean) | 74 | 3 | `Quartic.Angular.beta_single` |
| [`AngularConvolution.lean`](MaynardTaoAnalytic/AngularConvolution.lean) | 78 | 3 | `Quartic.Angular.full_convolution` |
| [`AlongSum.lean`](MaynardTaoAnalytic/AlongSum.lean) | 46 | 3 | `Quartic.wedge_total`, `Quartic.along_sum` |
| [`AngularMoments.lean`](MaynardTaoAnalytic/AngularMoments.lean) | 87 | 4 | `Quartic.Angular.size_angular` |
| [`AngularData.lean`](MaynardTaoAnalytic/AngularData.lean) | 877 | 0 | Coefficient data used by subsequent proofs |
| [`GramPair00.lean`](MaynardTaoAnalytic/GramPair00.lean) | 26 | 1 | `Quartic.Angular.checked00` |
| [`GramPair10.lean`](MaynardTaoAnalytic/GramPair10.lean) | 26 | 1 | `Quartic.Angular.checked10` |
| [`GramPair11.lean`](MaynardTaoAnalytic/GramPair11.lean) | 26 | 1 | `Quartic.Angular.checked11` |
| [`GramPair20.lean`](MaynardTaoAnalytic/GramPair20.lean) | 26 | 1 | `Quartic.Angular.checked20` |
| [`GramPair21.lean`](MaynardTaoAnalytic/GramPair21.lean) | 26 | 1 | `Quartic.Angular.checked21` |
| [`GramPair22.lean`](MaynardTaoAnalytic/GramPair22.lean) | 26 | 1 | `Quartic.Angular.checked22` |
| [`RadialIntegrals.lean`](MaynardTaoAnalytic/RadialIntegrals.lean) | 97 | 7 | `Quartic.Angular.single_integral`, `Quartic.Angular.cross_integral` |
| [`CyclicRows.lean`](MaynardTaoAnalytic/CyclicRows.lean) | 76 | 6 | `Quartic.cone_turns_pair`, `Quartic.cone_turns_both` |
| [`GramMoments.lean`](MaynardTaoAnalytic/GramMoments.lean) | 65 | 4 | `Quartic.Angular.moment_expansion`, `Quartic.Angular.combined_eval` |
| [`GramEntries.lean`](MaynardTaoAnalytic/GramEntries.lean) | 49 | 2 | `Quartic.Angular.entry_val` |
| [`GramCalculation.lean`](MaynardTaoAnalytic/GramCalculation.lean) | 75 | 0 | Coefficient data used by subsequent proofs |
| [`GramCalculationTest.lean`](MaynardTaoAnalytic/GramCalculationTest.lean) | 23 | 1 | `Quartic.Gram.check` |
| [`GramParts.lean`](MaynardTaoAnalytic/GramParts.lean) | 95 | 10 | `Quartic.Gram.part_eval` |
| [`GramSums.lean`](MaynardTaoAnalytic/GramSums.lean) | 56 | 3 | `Quartic.Gram.form_val` |
| [`ConeCut.lean`](MaynardTaoAnalytic/ConeCut.lean) | 74 | 6 | `Quartic.embed_cone`, `Quartic.cone_cut_pair` |
| [`ChannelLift.lean`](MaynardTaoAnalytic/ChannelLift.lean) | 88 | 11 | `Quartic.liftSym`, `Quartic.measurePair_reg` |
| [`GramSynthesis.lean`](MaynardTaoAnalytic/GramSynthesis.lean) | 57 | 5 | `Quartic.Gram.lead_eq`, `Quartic.Gram.remove_eq` |
| [`GramRecovery.lean`](MaynardTaoAnalytic/GramRecovery.lean) | 70 | 5 | `Quartic.Gram.gram_identity`, `Quartic.Gram.polynomial_gram` |
| [`WaveError.lean`](MaynardTaoAnalytic/WaveError.lean) | 99 | 8 | `Quartic.fitted_bound`, `Quartic.Profile.wave_variation` |
| [`WaveTransfer.lean`](MaynardTaoAnalytic/WaveTransfer.lean) | 108 | 6 | `Quartic.Profile.wave_integral` |
| [`TetrahedronForm.lean`](MaynardTaoAnalytic/TetrahedronForm.lean) | 89 | 18 | `Quartic.prod3_cs` |
| [`IntegratedFamily.lean`](MaynardTaoAnalytic/IntegratedFamily.lean) | 81 | 7 | `Quartic.exchange_cone`, `Quartic.sweep_square` |
| [`WaveBound.lean`](MaynardTaoAnalytic/WaveBound.lean) | 80 | 6 | `Quartic.Profile.wave_pair` |
| [`BoundaryForm.lean`](MaynardTaoAnalytic/BoundaryForm.lean) | 91 | 13 | `Quartic.deficit_sym`, `Quartic.deficit_sum` |
| [`LiftAction.lean`](MaynardTaoAnalytic/LiftAction.lean) | 79 | 6 | `Quartic.lift_action` |
| [`LiftDiagonal.lean`](MaynardTaoAnalytic/LiftDiagonal.lean) | 84 | 8 | `Quartic.main_lower`, `Quartic.lifted_flow` |
| [`LiftLower.lean`](MaynardTaoAnalytic/LiftLower.lean) | 103 | 7 | `Quartic.lifted_identity`, `Quartic.Profile.lift_lower` |
| [`RowSize.lean`](MaynardTaoAnalytic/RowSize.lean) | 95 | 7 | `Quartic.Profile.small_lift`, `Quartic.Profile.large_lift` |
| [`FitIntegral.lean`](MaynardTaoAnalytic/FitIntegral.lean) | 76 | 4 | `Quartic.integral_fitted`, `Quartic.Profile.refit_size` |
| [`NormalMix.lean`](MaynardTaoAnalytic/NormalMix.lean) | 77 | 3 | `Quartic.deficit_split`, `Quartic.Profile.mixed` |
| [`CubeTriples.lean`](MaynardTaoAnalytic/CubeTriples.lean) | 93 | 11 | `Quartic.cubed_cycle`, `Quartic.cubed_pair` |
| [`CubeDirections.lean`](MaynardTaoAnalytic/CubeDirections.lean) | 98 | 15 | `Quartic.Cube.rem_sym` |
| [`CubeRemainder.lean`](MaynardTaoAnalytic/CubeRemainder.lean) | 68 | 6 | `Quartic.Cube.a_rem`, `Quartic.Cube.b_rem` |
| [`TripleProjection.lean`](MaynardTaoAnalytic/TripleProjection.lean) | 92 | 6 | `Quartic.Cube.projection_bound` |
| [`TiltedCube.lean`](MaynardTaoAnalytic/TiltedCube.lean) | 114 | 11 | `Quartic.Cube.b_decomposition` |
| [`TraceBound.lean`](MaynardTaoAnalytic/TraceBound.lean) | 80 | 4 | `Quartic.Cube.trace_bound`, `Quartic.Cube.b_bound` |
| [`LineGain.lean`](MaynardTaoAnalytic/LineGain.lean) | 69 | 9 | `Quartic.deficit_value` |
| [`LineBound.lean`](MaynardTaoAnalytic/LineBound.lean) | 102 | 5 | `Quartic.Cube.gain_tri` |
| [`RemainderBound.lean`](MaynardTaoAnalytic/RemainderBound.lean) | 115 | 8 | `Quartic.Cube.weighted_sum`, `Quartic.Cube.remainder_coercive` |
| [`ApproximateProjection.lean`](MaynardTaoAnalytic/ApproximateProjection.lean) | 86 | 7 | `Quartic.near_normal`, `Quartic.Normal.mix` |
| [`CoerciveLift.lean`](MaynardTaoAnalytic/CoerciveLift.lean) | 64 | 4 | `Quartic.Profile.close_form`, `Quartic.approximate_rank` |
| [`ThreeRowRank.lean`](MaynardTaoAnalytic/ThreeRowRank.lean) | 60 | 4 | `Quartic.rank_three_rows` |
| [`ThreeCoordinates.lean`](MaynardTaoAnalytic/ThreeCoordinates.lean) | 67 | 6 | `Quartic.three_cube`, `Quartic.simplex_mass` |
| [`RankFour.lean`](MaynardTaoAnalytic/RankFour.lean) | 75 | 4 | `Quartic.marginal_eq`, `Quartic.marginal_rank_four` |
| [`DimensionFour.lean`](MaynardTaoAnalytic/DimensionFour.lean) | 52 | 4 | `Quartic.second_four`, `Quartic.dimension_four`, `Quartic.exact_upper_spectrum`, `Quartic.gap_four_range` |

### Variational characterization and forty-place enclosure

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`AllHyperplanes.lean`](MaynardTaoAnalytic/AllHyperplanes.lean) | 96 | 5 | `MinMax.every_constraint` |
| [`SecondMinMax.lean`](MaynardTaoAnalytic/SecondMinMax.lean) | 80 | 6 | `MinMax.ker_isCoatom`, `MinMax.best_constraint`, `MinMax.variational_identity`, `MinMax.lambda2_eq_infimum` |
| [`ExactTrialThree.lean`](MaynardTaoAnalytic/ExactTrialThree.lean) | 162 | 2 | `Enclosure.den_pos`, `Enclosure.mult_pos` |
| [`ExactImageThree.lean`](MaynardTaoAnalytic/ExactImageThree.lean) | 27 | 3 | `Enclosure.symmetry`, `Enclosure.actual_eq` |
| [`ExactMomentXX.lean`](MaynardTaoAnalytic/ExactMomentXX.lean) | 21 | 1 | `Enclosure.measured_xx` |
| [`ExactMomentXY.lean`](MaynardTaoAnalytic/ExactMomentXY.lean) | 21 | 1 | `Enclosure.measured_xy` |
| [`ExactMomentYY.lean`](MaynardTaoAnalytic/ExactMomentYY.lean) | 21 | 1 | `Enclosure.measured_yy` |
| [`ContinuousMoment.lean`](MaynardTaoAnalytic/ContinuousMoment.lean) | 89 | 5 | `Enclosure.inner_on`, `Enclosure.image_on` |
| [`SymmetricTrialForms.lean`](MaynardTaoAnalytic/SymmetricTrialForms.lean) | 90 | 6 | `Enclosure.lifted_pair`, `Enclosure.lift_bound` |
| [`TrialMomentBound.lean`](MaynardTaoAnalytic/TrialMomentBound.lean) | 84 | 3 | `Enclosure.trial_residual`, `Enclosure.from_moments` |
| [`ThreeMoments.lean`](MaynardTaoAnalytic/ThreeMoments.lean) | 91 | 11 | `Enclosure.eval_gram`, `Enclosure.integer_test` |
| [`FortyPlaces.lean`](MaynardTaoAnalytic/FortyPlaces.lean) | 55 | 3 | `Enclosure.norm_three_40` |

### Integral bound for every dimension from three on

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`PlaneDerivative.lean`](MaynardTaoAnalytic/PlaneDerivative.lean) | 99 | 8 | `Low.Profile.continuous_I`, `Low.Profile.conservation`, `Low.Profile.derivative` |
| [`PlaneRange.lean`](MaynardTaoAnalytic/PlaneRange.lean) | 63 | 4 | `Low.plane_enclosure`, `Low.plane_log` |
| [`PlaneMass.lean`](MaynardTaoAnalytic/PlaneMass.lean) | 72 | 4 | `Low.Profile.mass_exact` |
| [`SlopePolynomial.lean`](MaynardTaoAnalytic/SlopePolynomial.lean) | 85 | 8 | `Low.DerivBound.lower`, `Low.DerivBound.upper` |
| [`PlaneSlope.lean`](MaynardTaoAnalytic/PlaneSlope.lean) | 76 | 7 | `Low.Profile.nine_slope` |
| [`DisjointCorner.lean`](MaynardTaoAnalytic/DisjointCorner.lean) | 91 | 7 | `Low.disjoint_joint`, `Low.sign_contraction` |
| [`PowerChord.lean`](MaynardTaoAnalytic/PowerChord.lean) | 66 | 5 | `Low.Profile.power_chord` |
| [`DilationDecay.lean`](MaynardTaoAnalytic/DilationDecay.lean) | 91 | 4 | `Low.Profile.square_decay` |
| [`SharpLine.lean`](MaynardTaoAnalytic/SharpLine.lean) | 67 | 4 | `Low.Profile.sharp_line`, `Low.Profile.exponential_line` |
| [`DecayIntegral.lean`](MaynardTaoAnalytic/DecayIntegral.lean) | 84 | 7 | `Low.Decay.one_direction` |
| [`DecayFibers.lean`](MaynardTaoAnalytic/DecayFibers.lean) | 81 | 5 | `Low.Decay.coordinate`, `Low.Decay.controlled` |
| [`ExponentialSum.lean`](MaynardTaoAnalytic/ExponentialSum.lean) | 69 | 3 | `Low.Decay.exp_total`, `Low.Decay.general_sum` |
| [`UniversalTensor.lean`](MaynardTaoAnalytic/UniversalTensor.lean) | 66 | 3 | `Low.Decay.comparison`, `Low.Decay.universal`, `Low.Decay.exponent_fourteen` |

### Relative estimate for any vanishing mass under the backward mass hypothesis

| Module | Lines | Thms/Lemmas | Audited declarations |
|---|---:|---:|---|
| [`UnitSurplus.lean`](MaynardTaoAnalytic/UnitSurplus.lean) | 108 | 4 | `Relative.Adapt.threshold_increase`, `Relative.Adapt.choose_step` |
| [`SupportLine.lean`](MaynardTaoAnalytic/SupportLine.lean) | 88 | 3 | `Relative.Adapt.mark_identity`, `Relative.Adapt.mark_affine` |
| [`MarkedSupport.lean`](MaynardTaoAnalytic/MarkedSupport.lean) | 105 | 4 | `Relative.Adapt.point_exists`, `Relative.Adapt.marked_spec` |
| [`CoordinatedScale.lean`](MaynardTaoAnalytic/CoordinatedScale.lean) | 105 | 14 | `Relative.Adapt.support`, `Relative.Adapt.gain_anti`, `Relative.Adapt.tax_anti` |
| [`DimensionSupport.lean`](MaynardTaoAnalytic/DimensionSupport.lean) | 80 | 5 | `Relative.Adapt.shifted_step` |
| [`HorizontalLoss.lean`](MaynardTaoAnalytic/HorizontalLoss.lean) | 60 | 4 | `Relative.Adapt.horizontal` |
| [`VerticalMesh.lean`](MaynardTaoAnalytic/VerticalMesh.lean) | 75 | 12 | `Relative.Adapt.mesh_loss` |
| [`MeshPotential.lean`](MaynardTaoAnalytic/MeshPotential.lean) | 95 | 7 | `Relative.Adapt.Frame.initial_upper` |
| [`MeshTransfer.lean`](MaynardTaoAnalytic/MeshTransfer.lean) | 76 | 3 | `Relative.Adapt.Frame.transfer` |
| [`HarmonicSpan.lean`](MaynardTaoAnalytic/HarmonicSpan.lean) | 89 | 13 | `Relative.Adapt.norm_span`, `Relative.Adapt.span_choice` |
| [`MeshBudget.lean`](MaynardTaoAnalytic/MeshBudget.lean) | 77 | 5 | `Relative.Adapt.Frame.budget`, `Relative.Adapt.Frame.payoff` |
| [`ScaledCap.lean`](MaynardTaoAnalytic/ScaledCap.lean) | 79 | 3 | `Relative.Adapt.tail_mass`, `Relative.Adapt.Bounded.coarse`, `Relative.Adapt.Bounded.slope` |
| [`UnitShare.lean`](MaynardTaoAnalytic/UnitShare.lean) | 66 | 2 | `Relative.Adapt.share_lower`, `Relative.Adapt.good_unit` |
| [`ScaledAddition.lean`](MaynardTaoAnalytic/ScaledAddition.lean) | 77 | 3 | `Relative.Adapt.gain_snoc`, `Relative.Adapt.full_price`, `Relative.Adapt.charge_addition` |
| [`AppendZone.lean`](MaynardTaoAnalytic/AppendZone.lean) | 90 | 5 | `Relative.Adapt.Zone.start_upper`, `Relative.Adapt.Zone.point` |
| [`ZoneAppend.lean`](MaynardTaoAnalytic/ZoneAppend.lean) | 55 | 4 | `Relative.Adapt.Zone.debt_cap`, `Relative.Adapt.Zone.addition` |
| [`ZoneLower.lean`](MaynardTaoAnalytic/ZoneLower.lean) | 64 | 4 | `Relative.Adapt.Zone.accumulate`, `Relative.Adapt.Zone.lower` |
| [`WideSpan.lean`](MaynardTaoAnalytic/WideSpan.lean) | 72 | 3 | `Relative.Adapt.wide_eventually`, `Relative.Adapt.choose_span` |
| [`FineMesh.lean`](MaynardTaoAnalytic/FineMesh.lean) | 82 | 3 | `Relative.Adapt.fine_eventually` |
| [`FineZone.lean`](MaynardTaoAnalytic/FineZone.lean) | 88 | 7 | `Relative.Adapt.Fine.frame_exists`, `Relative.Adapt.Fine.drift_budget`, `Relative.Adapt.Fine.assemble` |
| [`ZoneChoice.lean`](MaynardTaoAnalytic/ZoneChoice.lean) | 57 | 2 | `Relative.Adapt.zone_exists`, `Relative.Adapt.medium_mass` |
| [`RelativeMassLower.lean`](MaynardTaoAnalytic/RelativeMassLower.lean) | 65 | 3 | `Relative.Adapt.controlled_lower` |
| [`UniformRelative.lean`](MaynardTaoAnalytic/UniformRelative.lean) | 78 | 4 | `Relative.controlled_relative`, `Relative.uniform_relative`, `Relative.controlled_ratio`, `Relative.polynomial_ratio` |

## Reproducing the build and axiom audit

```powershell
lake build MaynardTaoAnalytic AuditAnalyticAxioms
```

The [build record](BUILD_AND_AXIOM_AUDIT.log) lists successful module compilations and the complete output of the axiom audit. The [certificate log](PAPERS_III_IV_CERTIFICATES.log) records independent Python runs for the two papers.
