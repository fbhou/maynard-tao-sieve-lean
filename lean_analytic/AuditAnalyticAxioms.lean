module

public import MaynardTaoAnalytic

/-!
# Axiom Audit for Continuous-Analysis Formalization (`MaynardTaoAnalytic`)

Verifies that all 1104 audited theorems across the 533 Mathlib4 modules
depend exclusively on the standard Lean 4 / Mathlib4 kernel axioms
`{propext, Classical.choice, Quot.sound}` — with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

-- Module 1: AntiblockingBipolar (Paper II Thm. 1.3(b) & Prop. 4.9)
#print axioms MaynardTaoAnalytic.STAB_downward_closed
#print axioms MaynardTaoAnalytic.bipolar_stab_characterization
#print axioms MaynardTaoAnalytic.fulkerson_antiblocking_domination
#print axioms MaynardTaoAnalytic.antiblocking_variational_bound

-- Module 2: TwoDimCompleteSpectrum (Paper I Thm. 1.4)
#print axioms MaynardTaoAnalytic.two_dim_ode_first_integral
#print axioms MaynardTaoAnalytic.two_dim_ode_explicit_p
#print axioms MaynardTaoAnalytic.partial_fraction_integral
#print axioms MaynardTaoAnalytic.boundary_cond_iff_transFn_zero
#print axioms MaynardTaoAnalytic.transcendental_exists_unique_root
#print axioms MaynardTaoAnalytic.classical_A2_lambert_W_iff
#print axioms MaynardTaoAnalytic.two_dim_eigenvalue_must_solve_transcendental
#print axioms MaynardTaoAnalytic.two_dim_eigenfunction_constructive

-- Module 3: SimplexSlicing (Paper I Lem. 2.1(a) & Paper II Thm. 1.1(c), Lem. 3.1(a), Lem. 4.6(b))
#print axioms MaynardTaoAnalytic.bochner_cauchy_schwarz_Icc
#print axioms MaynardTaoAnalytic.continuous_fiber_cauchy_schwarz
#print axioms MaynardTaoAnalytic.continuous_minkowski_euclidean
#print axioms MaynardTaoAnalytic.single_coord_slicing_I
#print axioms MaynardTaoAnalytic.continuous_enlarged_simplex_rescaling
#print axioms MaynardTaoAnalytic.cantelli_one_sided

-- Module 4: ContinuousMainTheorems (Paper I Thm. 1.1(b) Step 1, Lem. 2.1(b)-(c) & Paper II Prop. 4.2)
#print axioms MaynardTaoAnalytic.last_coord_slicing_J
#print axioms MaynardTaoAnalytic.continuous_strict_slice_bound
#print axioms MaynardTaoAnalytic.continuous_L2_symmetrization_I
#print axioms MaynardTaoAnalytic.continuous_L2_symmetrization_J
#print axioms MaynardTaoAnalytic.logarithmic_dilation_strict_monotonicity
#print axioms MaynardTaoAnalytic.continuous_weighted_strict_separation

-- Module 5: OperatorFramework (Paper I §2 & §3 Step 1: L²(Δ_k) Hilbert space, A_u, M(u), weak compactness)
#print axioms MaynardTaoAnalytic.separableSpace_L2Simplex
#print axioms MaynardTaoAnalytic.hilbert_weak_seq_compact
#print axioms MaynardTaoAnalytic.A_u_isSymmetric
#print axioms MaynardTaoAnalytic.inner_A_u_nonneg
#print axioms MaynardTaoAnalytic.M_var_eq_iSup_rayleigh
#print axioms MaynardTaoAnalytic.M_var_perm
#print axioms MaynardTaoAnalytic.L2_strict_last_coord_slicing
#print axioms MaynardTaoAnalytic.M_var_snoc_zero
#print axioms MaynardTaoAnalytic.step1_maximizer_implies_strict_dim_mono

-- Module 6: MaximizerExistence (Paper I Thm. 1.1(a)-(c) Steps 2-3: all-dim existence, uniqueness, monotonicity, dichotomy)
#print axioms MaynardTaoAnalytic.A_u_pow_eq_C_add_R
#print axioms MaynardTaoAnalytic.R_op_norm_le
#print axioms MaynardTaoAnalytic.step2_exists_maximizer_of_strict_gap
#print axioms MaynardTaoAnalytic.maximizer_exists_all_dim
#print axioms MaynardTaoAnalytic.maximizer_ae_pos
#print axioms MaynardTaoAnalytic.maximizer_unique
#print axioms MaynardTaoAnalytic.maximizer_perm_invariant
#print axioms MaynardTaoAnalytic.strict_dim_mono_all
#print axioms MaynardTaoAnalytic.strict_coord_mono_all
#print axioms MaynardTaoAnalytic.Mk_strict_mono
#print axioms MaynardTaoAnalytic.attainability_dichotomy

-- Module 7: PositivityLipschitz (Paper I Thm. 1.1(a) Step 4, Thm. 1.3(b)-(c): Arzelà–Ascoli, closed-Δ positivity, Lipschitz, equality classifications)
#print axioms MaynardTaoAnalytic.wordMask_l1_diff_le
#print axioms MaynardTaoAnalytic.complete_wordRaw_bounds
#print axioms MaynardTaoAnalytic.isCompactOperator_wordOp_complete
#print axioms MaynardTaoAnalytic.isCompactOperator_C_op
#print axioms MaynardTaoAnalytic.T_del_C_pow_norm_le
#print axioms MaynardTaoAnalytic.maximizer_continuous_pos_lipschitz
#print axioms MaynardTaoAnalytic.strict_subadditivity_iff_proportional
#print axioms MaynardTaoAnalytic.abel_layer_cake_le
#print axioms MaynardTaoAnalytic.strict_abel_layer_cake_iff

-- Module 8: EssentialSpectrum (Paper I Thm. 1.2(a)-(b), Thm. 1.3(a), eq. (1.6)-(1.7), Cor. 5.1: exact essential spectrum, spectral gap, power iteration, M_k/k decay, strict convexity)
#print axioms MaynardTaoAnalytic.weylEssSpectrum_isClosed
#print axioms MaynardTaoAnalytic.isCompactOperator_tendsto_zero_of_weak_null
#print axioms MaynardTaoAnalytic.weylEssSpectrum_A_u
#print axioms MaynardTaoAnalytic.weylEssSpectrum_Ak
#print axioms MaynardTaoAnalytic.approx_eigen_is_eigen_above_B
#print axioms MaynardTaoAnalytic.eigenspace_finiteDim_above_B
#print axioms MaynardTaoAnalytic.B_const_le_lambda2
#print axioms MaynardTaoAnalytic.lambda2_lt_M_var
#print axioms MaynardTaoAnalytic.spectralGap_pos
#print axioms MaynardTaoAnalytic.power_iteration_exp_convergence
#print axioms MaynardTaoAnalytic.cor51_weighted_gap_upper
#print axioms MaynardTaoAnalytic.cor51_unweighted_Mk_decay
#print axioms MaynardTaoAnalytic.strict_convexity_on_weight_simplex

-- Module 9: SmoothnessDecrease (Paper I Thm. 1.1(a) Step 5 & Prop. 4.1: C^1/C^∞ smoothness, strict coordinatewise decrease, joint derivative operator)
#print axioms MaynardTaoAnalytic.maximizer_C1_and_strict_decrease
#print axioms MaynardTaoAnalytic.complete_word_P_word_fold_zero
#print axioms MaynardTaoAnalytic.T_dir_pow_opNorm_le_R_C
#print axioms MaynardTaoAnalytic.iterDir_hasSimplexGrad
#print axioms MaynardTaoAnalytic.maximizer_contDiffOn_interior

-- Module 10: RealAnalyticity (Paper I Thm. 1.1(a) Step 6 & eq. (1.2): uniform factorial Cauchy bounds, closed-simplex real analyticity, global holomorphic extension)
#print axioms MaynardTaoAnalytic.iterDir_norm_factorial_bound
#print axioms MaynardTaoAnalytic.maximizer_cauchy_factorial_bound
#print axioms MaynardTaoAnalytic.maximizer_real_analytic_and_holomorphic_extension

-- Module 11: AnalyticPerturbationHessian (Paper I Thm. 1.2(c), Cor. 5.1 derivative form, Thm. 1.3(a): real-analytic perturbation, Hellmann–Feynman, exact reduced-resolvent Hessian, kernel ℝ u, rank k - 1)
#print axioms MaynardTaoAnalytic.M_var_hasFPowerSeriesAt
#print axioms MaynardTaoAnalytic.M_var_real_analytic
#print axioms MaynardTaoAnalytic.Fhat_real_analytic
#print axioms MaynardTaoAnalytic.hellmann_feynman_fderiv
#print axioms MaynardTaoAnalytic.hellmann_feynman_partial
#print axioms MaynardTaoAnalytic.cor51_weighted_gap_upper_deriv
#print axioms MaynardTaoAnalytic.M_var_second_fderiv_formula
#print axioms MaynardTaoAnalytic.M_var_second_fderiv_coercive
#print axioms MaynardTaoAnalytic.M_var_second_deriv_along_ray
#print axioms MaynardTaoAnalytic.M_var_hessian_psd_ker_rank

-- Module 12: TopLevelBridges (Paper II strict fractional-chromatic & integer-clique theorems; Paper I real-to-complex Weyl essential spectrum, worst-case power-iteration rate optimality, and complete 2D operator spectrum)
#print axioms MaynardTaoAnalytic.strict_fractional_chromatic_bound
#print axioms MaynardTaoAnalytic.integer_fractional_chromatic_eq_iff_clique
#print axioms MaynardTaoAnalytic.weylEssSpectrum_complexification_iff
#print axioms MaynardTaoAnalytic.weylEssSpectrum_complex_A_u
#print axioms MaynardTaoAnalytic.power_iteration_rate_optimal
#print axioms MaynardTaoAnalytic.two_dim_complete_operator_spectrum
#print axioms MaynardTaoAnalytic.classical_A2_complete_spectrum

-- ============================================================================
-- Paper III: Clique Collapse, Weighted Deletion, Block Compression & Spectrum
-- ============================================================================

-- Module 13: FiberAndRadiusBounds (Paper III Fiber Block Norm, M_k Bounds, M_4 > 7/4)
#print axioms MaynardTaoAnalytic.fiber_weighted_cs_bound
#print axioms MaynardTaoAnalytic.fiber_block_norm_le
#print axioms MaynardTaoAnalytic.Mk_le_k_log_k_div
#print axioms MaynardTaoAnalytic.Mk_ge_two_k_div
#print axioms MaynardTaoAnalytic.M4_ge_384_div_217
#print axioms MaynardTaoAnalytic.M4_gt_seven_fourths

-- Module 14: RadiusAndIncrementLower (Paper III Radius Integration Lower Bound E(1/n))
#print axioms MaynardTaoAnalytic.Mk_ge_double_integral_div_radiusE
#print axioms MaynardTaoAnalytic.Mk_ge_radius_E
#print axioms MaynardTaoAnalytic.Mk_ge_log_sub_one

-- Module 15: WeightedDeletion (Paper III Weighted Deletion, Interpolation, M_n - M_{n-1} ≤ 1/n, γ_n ≤ 1/n)
#print axioms MaynardTaoAnalytic.weighted_deletion_ineq_pos
#print axioms MaynardTaoAnalytic.weighted_interpolation_le
#print axioms MaynardTaoAnalytic.threshold_interpolation_le
#print axioms MaynardTaoAnalytic.weighted_unit_addition_le
#print axioms MaynardTaoAnalytic.Mk_increment_le_inv
#print axioms MaynardTaoAnalytic.spectralGap_Mk_le_inv

-- Module 16: RamseyAndThresholdRounding (Paper III Binomial Ramsey, R(3,4) ≤ 9, Shearer & Linear Ramsey)
#print axioms MaynardTaoAnalytic.ramsey_binomial_bound
#print axioms MaynardTaoAnalytic.ramsey_R34_le_8
#print axioms MaynardTaoAnalytic.ramsey_R3_sharp
#print axioms MaynardTaoAnalytic.ramsey_omega3_bound
#print axioms MaynardTaoAnalytic.shearer_triangle_free_indep
#print axioms MaynardTaoAnalytic.ramsey_indep_two_shearer
#print axioms MaynardTaoAnalytic.linear_ramsey_bound

-- Module 17: BlockCompressionAndSymmetry (Paper III Operator Square Root & Grid Compression Isometry)
#print axioms MaynardTaoAnalytic.exists_symm_sqrt_one_sub
#print axioms MaynardTaoAnalytic.exists_grid_compression_isometry

-- Module 18: AsymptoticsAndIncrementLower (Paper III Convergent Limit c = lim (M_n - log n), Unconditional Increment Lower Bound)
#print axioms MaynardTaoAnalytic.M1_eq_one
#print axioms MaynardTaoAnalytic.summable_inv_sub_Mk_increment
#print axioms MaynardTaoAnalytic.exists_Mk_sub_log_limit
#print axioms MaynardTaoAnalytic.Mk_increment_lower_bound
#print axioms MaynardTaoAnalytic.Mk_ge_log_sub_seven_tenths
#print axioms MaynardTaoAnalytic.g_w_ge_one_div_w

-- Module 19: BlockCompressionMain (Paper III Block Compression Lemma, Transposition-Antisymmetric Sector Norm M_{k-1}, Symmetry Above M_{k-1})
#print axioms MaynardTaoAnalytic.block_compression_step_le
#print axioms MaynardTaoAnalytic.block_compression_le
#print axioms MaynardTaoAnalytic.transposition_antisymmetric_norm_le
#print axioms MaynardTaoAnalytic.eigenspace_above_Mk_prev_symmetric

-- Module 20: ThresholdRoundingAndCliqueCollapse (Paper III 5-Half Join, Threshold Rounding, Chernoff, ω ≤ 3 & ω ≤ 4 Collapse, Universal Reduction)
#print axioms MaynardTaoAnalytic.block_compression_any
#print axioms MaynardTaoAnalytic.five_halves_join_strict_collapse
#print axioms MaynardTaoAnalytic.bernoulli_expectation_threshold_bound
#print axioms MaynardTaoAnalytic.threshold_rounding_bernoulli_bound
#print axioms MaynardTaoAnalytic.bernoulli_chernoff_tail_bound
#print axioms MaynardTaoAnalytic.unit_norm_partition_le_three
#print axioms MaynardTaoAnalytic.uniform_comparison_clique_le_three
#print axioms MaynardTaoAnalytic.clique_collapse_omega_le_four
#print axioms MaynardTaoAnalytic.uniform_comparison_of_caps
#print axioms MaynardTaoAnalytic.universal_clique_collapse_of_caps
#print axioms MaynardTaoAnalytic.universal_stab_membership_of_caps

-- Module 21: LargeResidualCliqueBounds (Paper III Mixed-Weight Bound, Unconditional s ≥ 10000 Cap, Finite-Range Reduction, Uniform Stability & Maximizer Classification)
#print axioms MaynardTaoAnalytic.mixed_weight_mean_bound
#print axioms MaynardTaoAnalytic.residual_cap_ge_10000
#print axioms MaynardTaoAnalytic.uniform_comparison_of_finite_range
#print axioms MaynardTaoAnalytic.universal_clique_collapse_of_finite_range
#print axioms MaynardTaoAnalytic.universal_stab_membership_of_finite_range
#print axioms MaynardTaoAnalytic.residual_stability_one
#print axioms MaynardTaoAnalytic.uniform_stability_of_certs
#print axioms MaynardTaoAnalytic.maximizer_distance_to_max_clique
#print axioms MaynardTaoAnalytic.all_maximizing_detectors_eq_max_cliques

-- EssentialSpectrum (Papers III and IV)
#print axioms MaynardTaoAnalytic.exists_localized_weyl_sequence

-- WeightedDeletion (Papers III and IV)
#print axioms MaynardTaoAnalytic.weighted_deletion_strict_pos
#print axioms MaynardTaoAnalytic.weighted_unit_addition_lt_pos
#print axioms MaynardTaoAnalytic.Mk_increment_lt_inv
#print axioms MaynardTaoAnalytic.eq_zero_of_ae_scaled_norm_eq

-- ThresholdRoundingAndCliqueCollapse (Papers III and IV)
#print axioms MaynardTaoAnalytic.partition_with_light_margin
#print axioms MaynardTaoAnalytic.clique_four_with_light_bound
#print axioms MaynardTaoAnalytic.uniform_comparison_of_prefix_caps
#print axioms MaynardTaoAnalytic.universal_clique_collapse_of_prefix_caps
#print axioms MaynardTaoAnalytic.universal_stab_membership_of_prefix_caps

-- LargeResidualCliqueBounds (Papers III and IV)
#print axioms MaynardTaoAnalytic.residual_stability_ge_10000
#print axioms MaynardTaoAnalytic.uniform_stability_of_prefix_certs
#print axioms MaynardTaoAnalytic.maximizer_distance_of_prefix_certs
#print axioms MaynardTaoAnalytic.maximizing_detectors_of_prefix_certs
#print axioms MaynardTaoAnalytic.residual_stability_of_finite_range

-- SharpInterpolation (Papers III and IV)
#print axioms MaynardTaoAnalytic.weighted_relative_interpolation_le
#print axioms MaynardTaoAnalytic.weighted_harmonic_interpolation_le

-- RadiusCalculus (Papers III and IV)
#print axioms MaynardTaoAnalytic.radiusE_ge_neg_gamma_sub_log
#print axioms MaynardTaoAnalytic.Mk_ge_log_sub_gamma
#print axioms MaynardTaoAnalytic.exists_Mk_sub_log_limit_bounds
#print axioms MaynardTaoAnalytic.radiusE_hasDerivAt
#print axioms MaynardTaoAnalytic.roundingB_log_derivative
#print axioms MaynardTaoAnalytic.radiusE_double_bounds

-- RoundingLower (Papers III and IV)
#print axioms MaynardTaoAnalytic.Mk_ge_roundingB
#print axioms MaynardTaoAnalytic.g_w_ge_three_halves_div_w

-- RadiusEnclosures (Papers III and IV)
#print axioms MaynardTaoAnalytic.euler_constant_enclosure
#print axioms MaynardTaoAnalytic.radiusE_rounding_enclosures

-- SmallResidualStability (Papers III and IV)
#print axioms MaynardTaoAnalytic.residual_stability_two_three
#print axioms MaynardTaoAnalytic.stability_certificates_of_middle_range
#print axioms MaynardTaoAnalytic.uniform_stability_of_middle_range
#print axioms MaynardTaoAnalytic.maximizing_detectors_of_middle_range

-- CapEndpoints (Papers III and IV)
#print axioms MaynardTaoAnalytic.cap_endpoints_four_to_thirtysix

-- ResidualEndpoints (Papers III and IV)
#print axioms MaynardTaoAnalytic.residual_endpoint_of_log

-- MiddleCapTable (Papers III and IV)
#print axioms MaynardTaoAnalytic.cap_endpoints_four_to_9999

-- PrefixCertificates (Papers III and IV)
#print axioms MaynardTaoAnalytic.stability_from_packing_and_tail
#print axioms MaynardTaoAnalytic.uniform_comparison_from_packing_and_tail
#print axioms MaynardTaoAnalytic.clique_collapse_from_packing_and_tail
#print axioms MaynardTaoAnalytic.stab_membership_from_packing_and_tail
#print axioms MaynardTaoAnalytic.uniform_stability_from_packing_and_tail
#print axioms MaynardTaoAnalytic.maximizing_detectors_from_packing_and_tail

-- AppendedWeights (Papers III and IV)
#print axioms MaynardTaoAnalytic.appended_weights_le
#print axioms MaynardTaoAnalytic.five_halves_join_bounds

-- OddSpectrum (Papers III and IV)
#print axioms MaynardTaoAnalytic.odd_weyl_interior
#print axioms MaynardTaoAnalytic.transposition_odd_complete_spectrum
#print axioms MaynardTaoAnalytic.spectralGap_Mk_lt_inv
#print axioms MaynardTaoAnalytic.weyl_subset_spectrum

-- IncrementLimits (Papers III and IV)
#print axioms MaynardTaoAnalytic.summable_slow_rise
#print axioms MaynardTaoAnalytic.pointwise_increment_of_one_step
#print axioms MaynardTaoAnalytic.five_halves_deficit_of_one_step

-- WeightRounding (Papers III and IV)
#print axioms MaynardTaoAnalytic.scaled_threshold_interpolation
#print axioms MaynardTaoAnalytic.two_class_rounding

-- CriticalTransition (Papers III and IV)
#print axioms MaynardTaoAnalytic.exists_Mk_val_limit
#print axioms MaynardTaoAnalytic.critical_root_exists_unique
#print axioms MaynardTaoAnalytic.critical_root_strict
#print axioms MaynardTaoAnalytic.critical_two_class_transition
#print axioms MaynardTaoAnalytic.critical_transition_exists

-- AdaptiveRounding (Papers III and IV)
#print axioms MaynardTaoAnalytic.adaptive_half_rounding
#print axioms MaynardTaoAnalytic.excess_step

-- ImplicitLower (Papers III and IV)
#print axioms MaynardTaoAnalytic.implicit_lower

-- ImplicitFormula (Papers III and IV)
#print axioms MaynardTaoAnalytic.implicit_upper_of_le
#print axioms MaynardTaoAnalytic.implicit_upper
#print axioms MaynardTaoAnalytic.relative_light_upper
#print axioms MaynardTaoAnalytic.sieveConstant_spec
#print axioms MaynardTaoAnalytic.implicit_root_exists_unique
#print axioms MaynardTaoAnalytic.implicit_two_sided
#print axioms MaynardTaoAnalytic.uniform_implicit_formula

-- EnergyEntropy (Papers III and IV)
#print axioms MaynardTaoAnalytic.energyError_tendsto
#print axioms MaynardTaoAnalytic.entropy_l1_sq_le
#print axioms MaynardTaoAnalytic.energy_relative_entropy

-- EnergyMarginals (Papers III and IV)
#print axioms MaynardTaoAnalytic.energy_marginal_bound

-- CriticalEnergy (Papers III and IV)
#print axioms MaynardTaoAnalytic.critical_energy_share

-- Unconditional results for Paper III and additional Paper IV proofs.

-- OperatorFramework
#print axioms MaynardTaoAnalytic.L2_last_slicing_with_moment

-- PackingTiers
#print axioms MaynardTaoAnalytic.Packing.second_tier_count
#print axioms MaynardTaoAnalytic.Packing.tier_cost
#print axioms MaynardTaoAnalytic.Packing.total_cost

-- PackingTable
#print axioms MaynardTaoAnalytic.Packing.valid_all
#print axioms MaynardTaoAnalytic.Packing.level_le

-- PackingWitnesses
#print axioms MaynardTaoAnalytic.Packing.sizes
#print axioms MaynardTaoAnalytic.subcap_packing

-- KrylovNumbers
#print axioms MaynardTaoAnalytic.Krylov.moment_table_twenty
#print axioms MaynardTaoAnalytic.Krylov.moment_table_thirtytwo
#print axioms MaynardTaoAnalytic.Krylov.moment_table_thirtysix
#print axioms MaynardTaoAnalytic.Krylov.moment_table_fortysix

-- KrylovMonomials
#print axioms MaynardTaoAnalytic.Krylov.dp_beta
#print axioms MaynardTaoAnalytic.Krylov.mono_integral
#print axioms MaynardTaoAnalytic.Krylov.A_mono

-- LowMomentNumbers
#print axioms MaynardTaoAnalytic.Krylov.small_moment_tables

-- KrylovCounting
#print axioms MaynardTaoAnalytic.Krylov.scan_correct
#print axioms MaynardTaoAnalytic.Krylov.ways_packed
#print axioms MaynardTaoAnalytic.Krylov.count_exact

-- KrylovMoments
#print axioms MaynardTaoAnalytic.Krylov.operator_moment
#print axioms MaynardTaoAnalytic.Krylov.gain_formula
#print axioms MaynardTaoAnalytic.Krylov.lower_of_gain

-- KrylovBounds
#print axioms MaynardTaoAnalytic.Krylov.gains_positive
#print axioms MaynardTaoAnalytic.Krylov.extra_gain
#print axioms MaynardTaoAnalytic.krylov_strict_lower
#print axioms MaynardTaoAnalytic.krylov_bounds
#print axioms MaynardTaoAnalytic.M46_lower
#print axioms MaynardTaoAnalytic.residual_stability_through_36

-- LowDimensionTrials
#print axioms MaynardTaoAnalytic.Krylov.low_gains
#print axioms MaynardTaoAnalytic.low_dimension_strict_lower

-- TierRamsey
#print axioms MaynardTaoAnalytic.Tail.shearer_linear
#print axioms MaynardTaoAnalytic.Tail.tier_two
#print axioms MaynardTaoAnalytic.Tail.tier_three
#print axioms MaynardTaoAnalytic.Tail.tier_four

-- TierCharge
#print axioms MaynardTaoAnalytic.Tail.charge_count
#print axioms MaynardTaoAnalytic.Tail.deep_cost

-- TailEnvelope
#print axioms MaynardTaoAnalytic.Tail.Envelope.mean_le

-- TailThreshold
#print axioms MaynardTaoAnalytic.Tail.BaseTest.lower
#print axioms MaynardTaoAnalytic.Tail.rounding_growth
#print axioms MaynardTaoAnalytic.Tail.threshold_lower

-- TailChernoff
#print axioms MaynardTaoAnalytic.Tail.RateTest.weighted_tail
#print axioms MaynardTaoAnalytic.Tail.Window.bound

-- TailArithmetic
#print axioms MaynardTaoAnalytic.Tail.Fr.negExp_sound
#print axioms MaynardTaoAnalytic.Tail.Fr.rate_sound

-- TailWindows
#print axioms MaynardTaoAnalytic.Tail.Row.sound

-- TailCover
#print axioms MaynardTaoAnalytic.Tail.window_cover
#print axioms MaynardTaoAnalytic.subcap_tail

-- CliqueCollapse
#print axioms MaynardTaoAnalytic.residual_stability_all
#print axioms MaynardTaoAnalytic.uniform_prefix_comparison
#print axioms MaynardTaoAnalytic.universal_clique_collapse
#print axioms MaynardTaoAnalytic.universal_stab_membership
#print axioms MaynardTaoAnalytic.detectorRank_spec
#print axioms MaynardTaoAnalytic.uniform_stability
#print axioms MaynardTaoAnalytic.prefix_max_clique_distance
#print axioms MaynardTaoAnalytic.maximizing_prefix_detectors
#print axioms MaynardTaoAnalytic.maximizing_detectors

-- DeletionSequences
#print axioms MaynardTaoAnalytic.deletion_secant
#print axioms MaynardTaoAnalytic.weighted_deletion_liminf

-- SlackControl
#print axioms MaynardTaoAnalytic.coord_add_slack
#print axioms MaynardTaoAnalytic.slack_upper
#print axioms MaynardTaoAnalytic.slack_near_threshold
#print axioms MaynardTaoAnalytic.slack_excess_step

-- FifthRounding
#print axioms MaynardTaoAnalytic.adaptive_variance_bound

-- SharpImplicitLower
#print axioms MaynardTaoAnalytic.implicit_lower_sharp

-- DeficitCoordinates
#print axioms MaynardTaoAnalytic.Deficit.means_change
#print axioms MaynardTaoAnalytic.Deficit.loads_change

-- DeficitScores
#print axioms MaynardTaoAnalytic.Deficit.main_gain

-- DeficitGain
#print axioms MaynardTaoAnalytic.Deficit.score_gain

-- DeficitIntegrals
#print axioms MaynardTaoAnalytic.Deficit.density_moment
#print axioms MaynardTaoAnalytic.Deficit.density_centered
#print axioms MaynardTaoAnalytic.Deficit.density_bump

-- DeficitWeight
#print axioms MaynardTaoAnalytic.Deficit.profile_control

-- DeficitProfile
#print axioms MaynardTaoAnalytic.Deficit.profile_integral

-- FiberComparison
#print axioms MaynardTaoAnalytic.Deficit.general_fiber_bound

-- DeficitSimplex
#print axioms MaynardTaoAnalytic.Deficit.defect_bound
#print axioms MaynardTaoAnalytic.Deficit.double_slack_bound

-- StrictNegativity
#print axioms MaynardTaoAnalytic.Deficit.Mk_log_defect
#print axioms MaynardTaoAnalytic.Deficit.eventually_log_defect
#print axioms MaynardTaoAnalytic.sieveConstant_negative
#print axioms MaynardTaoAnalytic.exists_Mk_limit_strict

-- BoundedAppend
#print axioms MaynardTaoAnalytic.bounded_append_cost
#print axioms MaynardTaoAnalytic.growing_tail_small_mass
#print axioms MaynardTaoAnalytic.finite_bounded_append
#print axioms MaynardTaoAnalytic.subcritical_two_class
#print axioms MaynardTaoAnalytic.supercritical_two_class

-- SpectralSubspace
#print axioms MaynardTaoAnalytic.invariant_subspaces_orthogonal
#print axioms MaynardTaoAnalytic.upper_spectral_subspace_symmetric

-- CoordinateMultipliers
#print axioms MaynardTaoAnalytic.axis_comm
#print axioms MaynardTaoAnalytic.groupAxis_ae
#print axioms MaynardTaoAnalytic.groupAxis_norm

-- FiberMoments
#print axioms MaynardTaoAnalytic.fiber_twice
#print axioms MaynardTaoAnalytic.fiber_norm_identity
#print axioms MaynardTaoAnalytic.slice_away
#print axioms MaynardTaoAnalytic.eigen_axis_loss

-- EigenLocalization
#print axioms MaynardTaoAnalytic.fiberEnergy_identity
#print axioms MaynardTaoAnalytic.eigen_second_moment
#print axioms MaynardTaoAnalytic.groupAxis_localization

-- CriticalMass
#print axioms MaynardTaoAnalytic.group_mass_energy
#print axioms MaynardTaoAnalytic.norm_tendsto_of_units
#print axioms MaynardTaoAnalytic.critical_mass_share

-- CriticalVariance
#print axioms MaynardTaoAnalytic.groupAxis_variance
#print axioms MaynardTaoAnalytic.critical_mean_square
#print axioms MaynardTaoAnalytic.critical_mean_square_log_window

-- CliqueJoin
#print axioms MaynardTaoAnalytic.cliqueJoin_simple
#print axioms MaynardTaoAnalytic.halfJoin_feasible
#print axioms MaynardTaoAnalytic.join_shearer
#print axioms MaynardTaoAnalytic.effectiveSize_spec
#print axioms MaynardTaoAnalytic.halfJoin_root

-- JoinDeficit
#print axioms MaynardTaoAnalytic.effectiveSize_tendsto
#print axioms MaynardTaoAnalytic.join_deficit_additive
#print axioms MaynardTaoAnalytic.join_order_negligible
#print axioms MaynardTaoAnalytic.effectiveSize_ratio
#print axioms MaynardTaoAnalytic.join_deficit_limit
#print axioms MaynardTaoAnalytic.join_deficit_diverges

-- JoinRelative
#print axioms MaynardTaoAnalytic.halfJoin_cost
#print axioms MaynardTaoAnalytic.join_relative_upper
#print axioms MaynardTaoAnalytic.join_relative_of_pointwise

-- ShortFiberDual
#print axioms MaynardTaoAnalytic.ShortFiber.invTail_integral
#print axioms MaynardTaoAnalytic.ShortFiber.short_axis_bound
#print axioms MaynardTaoAnalytic.ShortFiber.short_mass
#print axioms MaynardTaoAnalytic.ShortFiber.short_fiber_mass

-- FockDomain
#print axioms MaynardTaoAnalytic.Fock.Good.int
#print axioms MaynardTaoAnalytic.Fock.pair_sum

-- FockKernel
#print axioms MaynardTaoAnalytic.Fock.rad_move
#print axioms MaynardTaoAnalytic.Fock.Good.K
#print axioms MaynardTaoAnalytic.Fock.pair_H

-- FockRadius
#print axioms MaynardTaoAnalytic.Fock.Good.by_radius
#print axioms MaynardTaoAnalytic.Fock.pair_radius

-- FockSlice
#print axioms MaynardTaoAnalytic.Fock.Good.K_sec
#print axioms MaynardTaoAnalytic.Fock.H_symm
#print axioms MaynardTaoAnalytic.Fock.H_upper
#print axioms MaynardTaoAnalytic.Fock.H_eigen

-- FockCreation
#print axioms MaynardTaoAnalytic.Fock.create_adjoint
#print axioms MaynardTaoAnalytic.Fock.DC_diag

-- FockCommute
#print axioms MaynardTaoAnalytic.Fock.K_create
#print axioms MaynardTaoAnalytic.Fock.H_create
#print axioms MaynardTaoAnalytic.Fock.R_create
#print axioms MaynardTaoAnalytic.Fock.D_create

-- FockCross
#print axioms MaynardTaoAnalytic.Fock.HC_loss
#print axioms MaynardTaoAnalytic.Fock.cross_gain
#print axioms MaynardTaoAnalytic.Fock.cross_radius

-- FockBalance
#print axioms MaynardTaoAnalytic.Fock.diagonal_balance
#print axioms MaynardTaoAnalytic.Fock.off_diag_balance
#print axioms MaynardTaoAnalytic.Fock.neighboring_sectors

-- FockGround
#print axioms MaynardTaoAnalytic.Fock.ground_exists

-- FockLift
#print axioms MaynardTaoAnalytic.Fock.Ground.lift_top
#print axioms MaynardTaoAnalytic.Fock.Ground.lift_norm
#print axioms MaynardTaoAnalytic.Fock.Ground.D_symm

-- FockOverlap
#print axioms MaynardTaoAnalytic.Fock.Ground.part_mass
#print axioms MaynardTaoAnalytic.Fock.Ground.contract_point

-- FockContraction
#print axioms MaynardTaoAnalytic.Fock.Ground.contraction_bound

-- FockStep
#print axioms MaynardTaoAnalytic.Fock.sector_step
#print axioms MaynardTaoAnalytic.Fock.one_step_eventually

-- PointwiseIncrement
#print axioms MaynardTaoAnalytic.pointwise_increment
#print axioms MaynardTaoAnalytic.five_halves_deficit
#print axioms MaynardTaoAnalytic.clique_join_relative

-- SectionTest
#print axioms MaynardTaoAnalytic.Fock.last_section_test
#print axioms MaynardTaoAnalytic.Fock.section_correlation

-- SectionProfile
#print axioms MaynardTaoAnalytic.Fock.profile_sq
#print axioms MaynardTaoAnalytic.Fock.profile_error

-- SectionLimit
#print axioms MaynardTaoAnalytic.Fock.section_L2
#print axioms MaynardTaoAnalytic.Fock.section_L2_limit

-- WindowBalance
#print axioms MaynardTaoAnalytic.Fock.weighted_diag
#print axioms MaynardTaoAnalytic.Fock.weighted_first
#print axioms MaynardTaoAnalytic.Fock.weighted_sectors

-- WindowMoments
#print axioms MaynardTaoAnalytic.Fock.gain_limit
#print axioms MaynardTaoAnalytic.Fock.taper_integral
#print axioms MaynardTaoAnalytic.Fock.taper_mass

-- TaperFiber
#print axioms MaynardTaoAnalytic.Fock.fiber_taper

-- TaperMarginal
#print axioms MaynardTaoAnalytic.Fock.Ground.trim_bound

-- ThinLift
#print axioms MaynardTaoAnalytic.Fock.Ground.thin_top
#print axioms MaynardTaoAnalytic.Fock.Ground.thin_norm

-- TaperLower
#print axioms MaynardTaoAnalytic.Fock.Ground.thin_contract

-- TaperNorm
#print axioms MaynardTaoAnalytic.Fock.Ground.taper_contraction

-- RefinedBudget
#print axioms MaynardTaoAnalytic.Fock.marginal_gain
#print axioms MaynardTaoAnalytic.Fock.sector_budget
#print axioms MaynardTaoAnalytic.Fock.combine_budget

-- RefinedStep
#print axioms MaynardTaoAnalytic.Fock.refined_step

-- RefinedLimit
#print axioms MaynardTaoAnalytic.Fock.refined_eventually
#print axioms MaynardTaoAnalytic.Fock.second_difference_limsup

-- QuantileShape
#print axioms MaynardTaoAnalytic.Fock.quantile_formula
#print axioms MaynardTaoAnalytic.Fock.shape_norm
#print axioms MaynardTaoAnalytic.Fock.product_sq

-- ProductDistance
#print axioms MaynardTaoAnalytic.Fock.product_overlap
#print axioms MaynardTaoAnalytic.Fock.product_distance

-- TopProduct
#print axioms MaynardTaoAnalytic.Fock.productLoss_limit
#print axioms MaynardTaoAnalytic.Fock.maximizing_product
#print axioms MaynardTaoAnalytic.Fock.maximizing_product_limit

-- QuantileIntegral
#print axioms MaynardTaoAnalytic.Fock.quantile_integral
#print axioms MaynardTaoAnalytic.Fock.centered_zero

-- QuantileCovariance
#print axioms MaynardTaoAnalytic.Fock.top_test
#print axioms MaynardTaoAnalytic.Fock.product_center
#print axioms MaynardTaoAnalytic.Fock.covariance_bound

-- QuantileVariance
#print axioms MaynardTaoAnalytic.Fock.variance_formula
#print axioms MaynardTaoAnalytic.Fock.variance_bound
#print axioms MaynardTaoAnalytic.Fock.maximizing_empirical_variance

-- QuantileGrid
#print axioms MaynardTaoAnalytic.Fock.empirical_uniform_probability

-- QuantileChange
#print axioms MaynardTaoAnalytic.Fock.quantile_change
#print axioms MaynardTaoAnalytic.Fock.factor_zero
#print axioms MaynardTaoAnalytic.Fock.coordinate_test
#print axioms MaynardTaoAnalytic.Fock.factor_zero_integrable

-- CubeTests
#print axioms MaynardTaoAnalytic.Fock.cube_reduce

-- JointQuantiles
#print axioms MaynardTaoAnalytic.Fock.avg_zero
#print axioms MaynardTaoAnalytic.Fock.joint_bound
#print axioms MaynardTaoAnalytic.Fock.joint_quantile_tv
#print axioms MaynardTaoAnalytic.Fock.joint_replacement

-- CellTrial
#print axioms MaynardTaoAnalytic.Empirical.Trial.energy_eq
#print axioms MaynardTaoAnalytic.Empirical.Trial.total

-- CellScaling
#print axioms MaynardTaoAnalytic.Empirical.translated_bound

-- CellSlice
#print axioms MaynardTaoAnalytic.Empirical.active_bound

-- CellPartition
#print axioms MaynardTaoAnalytic.Empirical.partition_identity
#print axioms MaynardTaoAnalytic.Empirical.high_energy_bound

-- LowCompletion
#print axioms MaynardTaoAnalytic.Empirical.low_completion

-- CellFiber
#print axioms MaynardTaoAnalytic.Empirical.fiber_estimate

-- CellEnergy
#print axioms MaynardTaoAnalytic.Empirical.cell_energy
#print axioms MaynardTaoAnalytic.Empirical.bill_formula

-- CellPenalty
#print axioms MaynardTaoAnalytic.Empirical.count_penalty
#print axioms MaynardTaoAnalytic.Empirical.bill_penalty

-- CellDeficit
#print axioms MaynardTaoAnalytic.Empirical.cell_deficit
#print axioms MaynardTaoAnalytic.Empirical.near_top_estimate

-- NearQuantiles
#print axioms MaynardTaoAnalytic.Empirical.Near.variance
#print axioms MaynardTaoAnalytic.Empirical.empirical_uniform_all

-- ProductTail
#print axioms MaynardTaoAnalytic.Empirical.pMass_factor
#print axioms MaynardTaoAnalytic.Empirical.low_residue
#print axioms MaynardTaoAnalytic.Empirical.dist_bound

-- MeanProduct
#print axioms MaynardTaoAnalytic.Empirical.meanDist_bound
#print axioms MaynardTaoAnalytic.Empirical.near_product_limit

-- CoordinateProjection
#print axioms MaynardTaoAnalytic.Empirical.projection_best
#print axioms MaynardTaoAnalytic.Empirical.projection_integrable
#print axioms MaynardTaoAnalytic.Empirical.near_projection_limit

-- SampledTests
#print axioms MaynardTaoAnalytic.Empirical.replacement_bound
#print axioms MaynardTaoAnalytic.Empirical.cost_sum
#print axioms MaynardTaoAnalytic.Empirical.sampled_bound
#print axioms MaynardTaoAnalytic.Empirical.sampled_quantile_tv

-- SectorCross
#print axioms MaynardTaoAnalytic.Empirical.Trial.short_support
#print axioms MaynardTaoAnalytic.Empirical.short_cross

-- SectorLayer
#print axioms MaynardTaoAnalytic.Empirical.score_update
#print axioms MaynardTaoAnalytic.Empirical.form_layer

-- SectorBarrier
#print axioms MaynardTaoAnalytic.Empirical.barrier_eventually
#print axioms MaynardTaoAnalytic.Empirical.eigen_projection

-- SectorDecay
#print axioms MaynardTaoAnalytic.Empirical.layer_decay
#print axioms MaynardTaoAnalytic.Empirical.one_side
#print axioms MaynardTaoAnalytic.Empirical.empirical_exponential_tail

-- TrialMoments
#print axioms MaynardTaoAnalytic.Rates.all_axis_loss
#print axioms MaynardTaoAnalytic.Rates.near_second_moment
#print axioms MaynardTaoAnalytic.Rates.unweighted_moment

-- RateWeights
#print axioms MaynardTaoAnalytic.Rates.short_integral
#print axioms MaynardTaoAnalytic.Rates.long_integral

-- LineAlignment
#print axioms MaynardTaoAnalytic.Rates.alignment_line

-- MarginalBudget
#print axioms MaynardTaoAnalytic.Rates.loss_bound
#print axioms MaynardTaoAnalytic.Rates.marginal_budget

-- RegularTrials
#print axioms MaynardTaoAnalytic.Rates.ground_trial
#print axioms MaynardTaoAnalytic.Rates.Sym.insert

-- RateDeletion
#print axioms MaynardTaoAnalytic.Rates.Regular.V_marginal
#print axioms MaynardTaoAnalytic.Rates.Regular.line_swap

-- MarginalAngle
#print axioms MaynardTaoAnalytic.Rates.marginal_error
#print axioms MaynardTaoAnalytic.Rates.marginal_alignment

-- ChainQuality
#print axioms MaynardTaoAnalytic.Rates.ground_step
#print axioms MaynardTaoAnalytic.Rates.Step.quality
#print axioms MaynardTaoAnalytic.Rates.propagate
#print axioms MaynardTaoAnalytic.Rates.Step.advance

-- CountCells
#print axioms MaynardTaoAnalytic.Rates.cell_integral
#print axioms MaynardTaoAnalytic.Rates.cell_regular
#print axioms MaynardTaoAnalytic.Rates.ordered_cell
#print axioms MaynardTaoAnalytic.Rates.cell_mass

-- CountLines
#print axioms MaynardTaoAnalytic.Rates.cell_energy_eq
#print axioms MaynardTaoAnalytic.Rates.low_line
#print axioms MaynardTaoAnalytic.Rates.cell_overlap

-- CountLevels
#print axioms MaynardTaoAnalytic.Rates.level_norm
#print axioms MaynardTaoAnalytic.Rates.level_count

-- PositiveForms
#print axioms MaynardTaoAnalytic.Rates.form_sum_left
#print axioms MaynardTaoAnalytic.Rates.short_row

-- NeighborCells
#print axioms MaynardTaoAnalytic.Rates.level_diagonal
#print axioms MaynardTaoAnalytic.Rates.level_neighbor

-- NormalizedLayer
#print axioms MaynardTaoAnalytic.Rates.layer_energy
#print axioms MaynardTaoAnalytic.Rates.layer_transition

-- LevelWindow
#print axioms MaynardTaoAnalytic.Rates.bump_ratio
#print axioms MaynardTaoAnalytic.Rates.path_bound

-- LayerPath
#print axioms MaynardTaoAnalytic.Rates.Path.lower

-- CountPath
#print axioms MaynardTaoAnalytic.Rates.Plan.advance
#print axioms MaynardTaoAnalytic.Rates.Plan.path_exists
#print axioms MaynardTaoAnalytic.Rates.Plan.lower

-- LocalGrowth
#print axioms MaynardTaoAnalytic.Rates.local_comparison

-- RateScales
#print axioms MaynardTaoAnalytic.Rates.large_zone
#print axioms MaynardTaoAnalytic.Rates.growth_interval

-- IncrementRate
#print axioms MaynardTaoAnalytic.Rates.local_increments
#print axioms MaynardTaoAnalytic.Rates.increment_rate
#print axioms MaynardTaoAnalytic.Rates.increment_isBigO

-- DyadicRate
#print axioms MaynardTaoAnalytic.Rates.dyadic_rate
#print axioms MaynardTaoAnalytic.Rates.dyadic_isBigO
#print axioms MaynardTaoAnalytic.Rates.remainder_step

-- NormRate
#print axioms MaynardTaoAnalytic.Rates.compensation_step
#print axioms MaynardTaoAnalytic.Rates.norm_rate
#print axioms MaynardTaoAnalytic.Rates.norm_isBigO

-- ImplicitRate
#print axioms MaynardTaoAnalytic.Rates.rounded_excess_rate
#print axioms MaynardTaoAnalytic.Rates.uniform_sharp_implicit
#print axioms MaynardTaoAnalytic.Rates.uniform_absolute_rate
#print axioms MaynardTaoAnalytic.Rates.energy_error_rate
#print axioms MaynardTaoAnalytic.Rates.entropy_rate

-- CriticalRate
#print axioms MaynardTaoAnalytic.Rates.root_rounding
#print axioms MaynardTaoAnalytic.Rates.critical_location_rate

-- EnergyScale
#print axioms MaynardTaoAnalytic.Rates.root_range
#print axioms MaynardTaoAnalytic.Rates.energy_box

-- EnergyRate
#print axioms MaynardTaoAnalytic.Rates.energy_marginal_rate

-- Further operator estimates for Paper IV.

-- SimplexTests
#print axioms MaynardTaoAnalytic.Moments.Test.ae
#print axioms MaynardTaoAnalytic.Moments.Test.sqrt_pair

-- FiberTests
#print axioms MaynardTaoAnalytic.Moments.test_eq
#print axioms MaynardTaoAnalytic.Moments.test_localize
#print axioms MaynardTaoAnalytic.Moments.eigen_localize

-- JointSize
#print axioms MaynardTaoAnalytic.Moments.Ws_compare
#print axioms MaynardTaoAnalytic.Moments.Ws_fixed

-- PowerSlopes
#print axioms MaynardTaoAnalytic.Moments.slack_slope
#print axioms MaynardTaoAnalytic.Moments.length_slope

-- MomentForms
#print axioms MaynardTaoAnalytic.Moments.slack_young
#print axioms MaynardTaoAnalytic.Moments.cost_young

-- LengthEstimate
#print axioms MaynardTaoAnalytic.Moments.length_identity
#print axioms MaynardTaoAnalytic.Moments.output_bound
#print axioms MaynardTaoAnalytic.Moments.slack_weighted

-- TupleWeights
#print axioms MaynardTaoAnalytic.Moments.sum_mono
#print axioms MaynardTaoAnalytic.Moments.sum_rest
#print axioms MaynardTaoAnalytic.Moments.sum_divided_bound

-- TupleSlice
#print axioms MaynardTaoAnalytic.Moments.tuple_commute
#print axioms MaynardTaoAnalytic.Moments.tuple_loss

-- TupleSum
#print axioms MaynardTaoAnalytic.Moments.total_mixed
#print axioms MaynardTaoAnalytic.Moments.coordinate_weighted
#print axioms MaynardTaoAnalytic.Moments.joint_weighted

-- MomentInduction
#print axioms MaynardTaoAnalytic.Moments.moment_step
#print axioms MaynardTaoAnalytic.Moments.joint_moment
#print axioms MaynardTaoAnalytic.Moments.coordinate_moments

-- UniformMoments
#print axioms MaynardTaoAnalytic.Moments.uniform_window
#print axioms MaynardTaoAnalytic.Moments.uniform_moments

-- SharpLocalization
#print axioms MaynardTaoAnalytic.Moments.local_cost
#print axioms MaynardTaoAnalytic.Moments.local_young
#print axioms MaynardTaoAnalytic.Moments.sharp_localization

-- MeanBound
#print axioms MaynardTaoAnalytic.Moments.mean_unit
#print axioms MaynardTaoAnalytic.Moments.mean_bound

-- BiasShift
#print axioms MaynardTaoAnalytic.Moments.bias_difference
#print axioms MaynardTaoAnalytic.Moments.variance_of_cost

-- VarianceRate
#print axioms MaynardTaoAnalytic.Moments.uniform_variance

-- TailForms
#print axioms MaynardTaoAnalytic.Append.Nice.comm

-- TailCompare
#print axioms MaynardTaoAnalytic.Append.section_lower
#print axioms MaynardTaoAnalytic.Append.section_upper
#print axioms MaynardTaoAnalytic.Append.section_diag

-- TailDual
#print axioms MaynardTaoAnalytic.Append.section_control
#print axioms MaynardTaoAnalytic.Append.dual_loss

-- TailLog
#print axioms MaynardTaoAnalytic.Append.tilt_integral

-- TailGain
#print axioms MaynardTaoAnalytic.Append.tilt_cost

-- TailStability
#print axioms MaynardTaoAnalytic.Append.stability_pos

-- TailUniform
#print axioms MaynardTaoAnalytic.Append.stability
#print axioms MaynardTaoAnalytic.Append.q_change

-- TailPrefix
#print axioms MaynardTaoAnalytic.Append.step_loss

-- TailRecursion
#print axioms MaynardTaoAnalytic.Append.gap_step

-- FiniteAppend
#print axioms MaynardTaoAnalytic.Append.uniform_finite_append
#print axioms MaynardTaoAnalytic.Append.finite_offsets

-- BoundedFunctions
#print axioms MaynardTaoAnalytic.Relative.BFn.integrate

-- RadialTrial
#print axioms MaynardTaoAnalytic.Relative.qForm_bound

-- TrialRows
#print axioms MaynardTaoAnalytic.Relative.Fit.q_rows

-- RowPair
#print axioms MaynardTaoAnalytic.Relative.Fit.energy_last

-- WeightedGround
#print axioms MaynardTaoAnalytic.Relative.weighted_model

-- RowData
#print axioms MaynardTaoAnalytic.Relative.Model.row_identity
#print axioms MaynardTaoAnalytic.Relative.Model.corr_ge

-- MarginalDual
#print axioms MaynardTaoAnalytic.Relative.Fit.q_dual
#print axioms MaynardTaoAnalytic.Relative.Fit.dual_trial

-- RowCopy
#print axioms MaynardTaoAnalytic.Relative.duplicate_integral

-- BoundaryControl
#print axioms MaynardTaoAnalytic.Relative.Model.boundary

-- RowEnvelope
#print axioms MaynardTaoAnalytic.Relative.Model.row_cap
#print axioms MaynardTaoAnalytic.Relative.Model.corr_cap

-- SplitTrial
#print axioms MaynardTaoAnalytic.Relative.Fit.split

-- LayerDual
#print axioms MaynardTaoAnalytic.Relative.Model.layer_dual
#print axioms MaynardTaoAnalytic.Relative.Model.split_dual

-- ShiftRows
#print axioms MaynardTaoAnalytic.Relative.Model.p_shift

-- LayerGain
#print axioms MaynardTaoAnalytic.Relative.Fit.gain_eq

-- RowPrimitives
#print axioms MaynardTaoAnalytic.Relative.log_moment

-- EdgeGain
#print axioms MaynardTaoAnalytic.Relative.Model.short_gain

-- RowMismatch
#print axioms MaynardTaoAnalytic.Relative.Model.defect_total
#print axioms MaynardTaoAnalytic.Relative.Model.defect_shift

-- PairMismatch
#print axioms MaynardTaoAnalytic.Relative.Model.cross_estimate

-- RowProduct
#print axioms MaynardTaoAnalytic.Relative.w_product

-- MiddleIntegral
#print axioms MaynardTaoAnalytic.Relative.kernel_int

-- OuterIntegral
#print axioms MaynardTaoAnalytic.Relative.Model.outer_column

-- OuterGain
#print axioms MaynardTaoAnalytic.Relative.Model.outer_lower

-- MiddleGain
#print axioms MaynardTaoAnalytic.Relative.Model.middle_gain

-- ShiftPenalty
#print axioms MaynardTaoAnalytic.Relative.Model.budget_bound

-- TrialWindows
#print axioms MaynardTaoAnalytic.Relative.Model.assembled_gain

-- WindowEval
#print axioms MaynardTaoAnalytic.Relative.middle_int

-- WindowCost
#print axioms MaynardTaoAnalytic.Relative.Model.window_cost

-- Reappend
#print axioms MaynardTaoAnalytic.Relative.reappend

-- WeightSlope
#print axioms MaynardTaoAnalytic.Relative.logGain_deriv
#print axioms MaynardTaoAnalytic.Relative.logGain_mono

-- RoughGain
#print axioms MaynardTaoAnalytic.Relative.rough_increment
#print axioms MaynardTaoAnalytic.Relative.rough_gain

-- UpperDifferential
#print axioms MaynardTaoAnalytic.Relative.upper_differential

-- HeavyUpper
#print axioms MaynardTaoAnalytic.Relative.uniform_increment_upper

-- ConsecutiveUnits
#print axioms MaynardTaoAnalytic.Relative.marked_excess
#print axioms MaynardTaoAnalytic.Relative.unit_heavy

-- UniformUpperStep
#print axioms MaynardTaoAnalytic.Relative.upper_at_marks

-- LightRatio
#print axioms MaynardTaoAnalytic.Relative.tiny_increment_lower

-- RelativeUpper
#print axioms MaynardTaoAnalytic.Relative.relative_upper

-- SaturatedStep
#print axioms MaynardTaoAnalytic.Relative.saturated_step

-- PrefixLoss
#print axioms MaynardTaoAnalytic.Relative.prefix_pair

-- PrefixAccuracy
#print axioms MaynardTaoAnalytic.Relative.prefix_accuracy

-- TailShift
#print axioms MaynardTaoAnalytic.Relative.shifted_sum
#print axioms MaynardTaoAnalytic.Relative.sum_move

-- BaseDrift
#print axioms MaynardTaoAnalytic.Relative.regular_base
#print axioms MaynardTaoAnalytic.Relative.RegularBase.pull

-- AverageLoss
#print axioms MaynardTaoAnalytic.Relative.RegularBase.pair_sum

-- PrefixAverage
#print axioms MaynardTaoAnalytic.Relative.lower_average

-- AverageAppend
#print axioms MaynardTaoAnalytic.Relative.WindowData.lower

-- AverageScales
#print axioms MaynardTaoAnalytic.Relative.scale_limits

-- WindowFraction
#print axioms MaynardTaoAnalytic.Relative.frequency_arith

-- WindowChoice
#print axioms MaynardTaoAnalytic.Relative.choose_window

-- RelativeAsymptotics
#print axioms MaynardTaoAnalytic.Relative.unrestricted_upper
#print axioms MaynardTaoAnalytic.Relative.relative_lower
#print axioms MaynardTaoAnalytic.Relative.relative_asymptotics

-- EqualTail
#print axioms MaynardTaoAnalytic.Relative.equal_ratio

-- PowerFamily
#print axioms MaynardTaoAnalytic.Relative.power_family

-- SharpTransitions
#print axioms MaynardTaoAnalytic.Relative.subcritical_power
#print axioms MaynardTaoAnalytic.Relative.supercritical_power
#print axioms MaynardTaoAnalytic.Relative.five_half_leading

-- WeightedFock
#print axioms MaynardTaoAnalytic.Radial.weighted_upper

-- RadiusStrip
#print axioms MaynardTaoAnalytic.Radial.strip_integral

-- RadiusBox
#print axioms MaynardTaoAnalytic.Radial.radius_pos

-- RadiusLine
#print axioms MaynardTaoAnalytic.Radial.line_test

-- RadiusScore
#print axioms MaynardTaoAnalytic.Radial.section_lower
#print axioms MaynardTaoAnalytic.Radial.radius_cost

-- WeightedRadius
#print axioms MaynardTaoAnalytic.Radial.weighted_radius
#print axioms MaynardTaoAnalytic.Radial.radius_from_mass
#print axioms MaynardTaoAnalytic.Radial.weighted_radius_loss

-- LightLog
#print axioms MaynardTaoAnalytic.Relative.log_round
#print axioms MaynardTaoAnalytic.Relative.light_log_eventually
#print axioms MaynardTaoAnalytic.Relative.log_bound_light

-- LogMass
#print axioms MaynardTaoAnalytic.Relative.large_mass_lower
#print axioms MaynardTaoAnalytic.Relative.shifted_append_le

-- GrowingMass
#print axioms MaynardTaoAnalytic.Relative.reduce_mass
#print axioms MaynardTaoAnalytic.Relative.medium_mass

-- GrowingList
#print axioms MaynardTaoAnalytic.Relative.growingConstant_pos
#print axioms MaynardTaoAnalytic.Relative.growing_list

-- WeakClass
#print axioms MaynardTaoAnalytic.Relative.repeated_threshold
#print axioms MaynardTaoAnalytic.Relative.weak_scale
#print axioms MaynardTaoAnalytic.Relative.weak_decay

-- WeakPerturbation
#print axioms MaynardTaoAnalytic.Relative.weak_norm_limit
#print axioms MaynardTaoAnalytic.Relative.fixed_mass_failure

-- WeakPrediction
#print axioms MaynardTaoAnalytic.Relative.predicted_eq
#print axioms MaynardTaoAnalytic.Relative.actual_bound

-- LowerCutoff
#print axioms MaynardTaoAnalytic.Relative.lower_cutoff_obstruction

-- SecondEigen
#print axioms MaynardTaoAnalytic.Gap.boundary
#print axioms MaynardTaoAnalytic.Gap.second_attained
#print axioms MaynardTaoAnalytic.Gap.second_symmetric

-- EigenParts
#print axioms MaynardTaoAnalytic.Gap.two_branches

-- OmittedForm
#print axioms MaynardTaoAnalytic.Gap.omit_le
#print axioms MaynardTaoAnalytic.Gap.omit_slice

-- QuantileBand
#print axioms MaynardTaoAnalytic.Gap.Band.line_cap

-- BandTest
#print axioms MaynardTaoAnalytic.Gap.Band.probe_lower
#print axioms MaynardTaoAnalytic.Gap.residual_ineq

-- BandMean
#print axioms MaynardTaoAnalytic.Gap.Params.coordinate
#print axioms MaynardTaoAnalytic.Gap.Params.average

-- BranchLocalization
#print axioms MaynardTaoAnalytic.Gap.Branch.localize

-- BandRamp
#print axioms MaynardTaoAnalytic.Gap.Band.ramp_fix

-- SharpBand
#print axioms MaynardTaoAnalytic.Gap.Params.ramp_bound
#print axioms MaynardTaoAnalytic.Gap.Params.exceptional_bound

-- QuantileEnds
#print axioms MaynardTaoAnalytic.Gap.guard_mean

-- FineGrid
#print axioms MaynardTaoAnalytic.Gap.fine_grid

-- QuantileScore
#print axioms MaynardTaoAnalytic.Gap.Grid.typical

-- ScoreBound
#print axioms MaynardTaoAnalytic.Gap.Narrow.total_score

-- ProductDensity
#print axioms MaynardTaoAnalytic.Gap.Cut.prob

-- SelectTypical
#print axioms MaynardTaoAnalytic.Gap.Narrow.find_point

-- ProductCovariance
#print axioms MaynardTaoAnalytic.Gap.Cut.second

-- ProductVariance
#print axioms MaynardTaoAnalytic.Gap.Cut.noise_bound

-- QuantileLog
#print axioms MaynardTaoAnalytic.Gap.cap_comparison

-- QuantileOrder
#print axioms MaynardTaoAnalytic.Gap.Below.permutation
#print axioms MaynardTaoAnalytic.Gap.Down.dominates

-- LogCost
#print axioms MaynardTaoAnalytic.Gap.density_compare

-- LowRanks
#print axioms MaynardTaoAnalytic.Gap.reserve_pair

-- ReserveVolume
#print axioms MaynardTaoAnalytic.Gap.Reserve.volume_bound

-- ReserveMean
#print axioms MaynardTaoAnalytic.Gap.Reserve.center_eq

-- CommonRegion
#print axioms MaynardTaoAnalytic.Gap.Reserve.common

-- PointOverlap
#print axioms MaynardTaoAnalytic.Gap.Reserve.common_point

-- BranchOverlap
#print axioms MaynardTaoAnalytic.Gap.Narrow.overlap_lower

-- CompleteDecrease
#print axioms MaynardTaoAnalytic.Gap.complete_anti

-- SymmetricAverage
#print axioms MaynardTaoAnalytic.Gap.sym_approx

-- PowerControl
#print axioms MaynardTaoAnalytic.Gap.complete_bound

-- OverlapGap
#print axioms MaynardTaoAnalytic.Gap.Narrow.gap_comparison

-- FiniteGap
#print axioms MaynardTaoAnalytic.Gap.Narrow.finite_gap

-- GapScales
#print axioms MaynardTaoAnalytic.Gap.scale_eventually

-- HighDimensionalGap
#print axioms MaynardTaoAnalytic.Gap.two_sided
#print axioms MaynardTaoAnalytic.Gap.high_dimensional_gap
#print axioms MaynardTaoAnalytic.Gap.subexponential_gap

-- UpperRegularity
#print axioms MaynardTaoAnalytic.Low.continuous_eigen

-- UpperIsolate
#print axioms MaynardTaoAnalytic.Low.spectrum_upper
#print axioms MaynardTaoAnalytic.Low.exact_of_second

-- SymmetricRaw
#print axioms MaynardTaoAnalytic.Low.raw_eigen

-- PairMarginal
#print axioms MaynardTaoAnalytic.Low.trace_integral

-- MarginalForm
#print axioms MaynardTaoAnalytic.Low.symmetric_form

-- MarginalRank
#print axioms MaynardTaoAnalytic.Low.Cap.top
#print axioms MaynardTaoAnalytic.Low.Rank.second_le

-- CornerForm
#print axioms MaynardTaoAnalytic.Low.corner_sym
#print axioms MaynardTaoAnalytic.Low.corner_reflect

-- CornerBounds
#print axioms MaynardTaoAnalytic.Low.D_bounds

-- CornerAlgebra
#print axioms MaynardTaoAnalytic.Low.form_cs

-- PlaneProfile
#print axioms MaynardTaoAnalytic.Low.plane_range
#print axioms MaynardTaoAnalytic.Low.plane_profile

-- ProfileOrder
#print axioms MaynardTaoAnalytic.Low.Profile.mirror

-- ProfileTransfer
#print axioms MaynardTaoAnalytic.Low.Profile.deviation

-- RankOneLine
#print axioms MaynardTaoAnalytic.Low.Profile.all_intervals
#print axioms MaynardTaoAnalytic.Low.plane_rank_one

-- TensorCube
#print axioms MaynardTaoAnalytic.Low.cube_slice

-- TensorProjection
#print axioms MaynardTaoAnalytic.Low.proj_comm

-- TensorLoss
#print axioms MaynardTaoAnalytic.Low.successive

-- TensorBound
#print axioms MaynardTaoAnalytic.Low.tensor_bound

-- LineScaling
#print axioms MaynardTaoAnalytic.Low.line_comparison

-- CubeFibers
#print axioms MaynardTaoAnalytic.Low.interaction_along

-- PlaneTensor
#print axioms MaynardTaoAnalytic.Low.fiber_rank
#print axioms MaynardTaoAnalytic.Low.plane_tensor
#print axioms MaynardTaoAnalytic.Low.second_three
#print axioms MaynardTaoAnalytic.Low.dimension_three

-- OneDirection
#print axioms MaynardTaoAnalytic.Low.direction

-- TensorHypotheses
#print axioms MaynardTaoAnalytic.Low.Data.Valid.direction
#print axioms MaynardTaoAnalytic.Low.Data.Valid.curve

-- TensorCharge
#print axioms MaynardTaoAnalytic.Low.Data.Valid.total_cost

-- TensorFiber
#print axioms MaynardTaoAnalytic.Low.Data.Valid.coordinate

-- TensorComparison
#print axioms MaynardTaoAnalytic.Low.Data.Valid.comparison

-- IntegerPolynomial
#print axioms MaynardTaoAnalytic.Certificate.Z.certified

-- RationalPolynomial
#print axioms MaynardTaoAnalytic.Certificate.RP.eval_nonneg
#print axioms MaynardTaoAnalytic.Certificate.RP.eval_zero

-- ParametricPolynomial
#print axioms MaynardTaoAnalytic.Certificate.Family.integrate
#print axioms MaynardTaoAnalytic.Certificate.Family.average_val

-- ExponentialBarrier
#print axioms MaynardTaoAnalytic.Certificate.RP.majorant

-- CornerDual
#print axioms MaynardTaoAnalytic.Certificate.continuous_dual

-- InverseWitness
#print axioms MaynardTaoAnalytic.Certificate.Family.covers

-- CertificateData
#print axioms MaynardTaoAnalytic.Certificate.RP.average_val

-- RowTransfer
#print axioms MaynardTaoAnalytic.Certificate.Row.transfer_first
#print axioms MaynardTaoAnalytic.Certificate.Row.transfer_second
#print axioms MaynardTaoAnalytic.Certificate.Row.transfer_third

-- TensorCertificate
#print axioms MaynardTaoAnalytic.Certificate.Row.checked
#print axioms MaynardTaoAnalytic.Certificate.Row.apply_row

-- SpectralRow4
#print axioms MaynardTaoAnalytic.Certificate.valid4

-- SpectralRow5
#print axioms MaynardTaoAnalytic.Certificate.valid5

-- SpectralRow6
#print axioms MaynardTaoAnalytic.Certificate.valid6

-- SpectralRow7
#print axioms MaynardTaoAnalytic.Certificate.valid7

-- SpectralRow8
#print axioms MaynardTaoAnalytic.Certificate.valid8

-- SpectralRow9
#print axioms MaynardTaoAnalytic.Certificate.valid9

-- SpectralRow10
#print axioms MaynardTaoAnalytic.Certificate.valid10

-- SpectralRow11
#print axioms MaynardTaoAnalytic.Certificate.valid11

-- SpectralRow12
#print axioms MaynardTaoAnalytic.Certificate.valid12

-- UpperTable
#print axioms MaynardTaoAnalytic.Certificate.upper4
#print axioms MaynardTaoAnalytic.Certificate.upper5
#print axioms MaynardTaoAnalytic.Certificate.upper6
#print axioms MaynardTaoAnalytic.Certificate.upper7
#print axioms MaynardTaoAnalytic.Certificate.upper8
#print axioms MaynardTaoAnalytic.Certificate.upper9
#print axioms MaynardTaoAnalytic.Certificate.upper10
#print axioms MaynardTaoAnalytic.Certificate.upper11
#print axioms MaynardTaoAnalytic.Certificate.upper12

-- ExtraMomentTables
#print axioms MaynardTaoAnalytic.Krylov.eleven_table
#print axioms MaynardTaoAnalytic.Krylov.twelve_table

-- CheckedMoments
#print axioms MaynardTaoAnalytic.Certificate.table_eq
#print axioms MaynardTaoAnalytic.Certificate.count_eq
#print axioms MaynardTaoAnalytic.Certificate.matrix_eq
#print axioms MaynardTaoAnalytic.Certificate.lower_exact

-- LowerTable
#print axioms MaynardTaoAnalytic.Certificate.lower3
#print axioms MaynardTaoAnalytic.Certificate.lower4
#print axioms MaynardTaoAnalytic.Certificate.lower5
#print axioms MaynardTaoAnalytic.Certificate.lower6
#print axioms MaynardTaoAnalytic.Certificate.lower7
#print axioms MaynardTaoAnalytic.Certificate.lower8
#print axioms MaynardTaoAnalytic.Certificate.lower9
#print axioms MaynardTaoAnalytic.Certificate.lower10
#print axioms MaynardTaoAnalytic.Certificate.lower11
#print axioms MaynardTaoAnalytic.Certificate.lower12

-- Temple
#print axioms MaynardTaoAnalytic.Certificate.temple
#print axioms MaynardTaoAnalytic.Certificate.lower_spectral_form

-- ExactTemple
#print axioms MaynardTaoAnalytic.Certificate.upper_exact

-- TopTable
#print axioms MaynardTaoAnalytic.Certificate.upper3
#print axioms MaynardTaoAnalytic.Certificate.top3
#print axioms MaynardTaoAnalytic.Certificate.top4
#print axioms MaynardTaoAnalytic.Certificate.top5
#print axioms MaynardTaoAnalytic.Certificate.top6
#print axioms MaynardTaoAnalytic.Certificate.top7
#print axioms MaynardTaoAnalytic.Certificate.top8
#print axioms MaynardTaoAnalytic.Certificate.top9
#print axioms MaynardTaoAnalytic.Certificate.top10
#print axioms MaynardTaoAnalytic.Certificate.top11
#print axioms MaynardTaoAnalytic.Certificate.top12

-- QuantitativeGaps
#print axioms MaynardTaoAnalytic.Certificate.gap3
#print axioms MaynardTaoAnalytic.Certificate.gap4
#print axioms MaynardTaoAnalytic.Certificate.gap5
#print axioms MaynardTaoAnalytic.Certificate.gap6
#print axioms MaynardTaoAnalytic.Certificate.gap7
#print axioms MaynardTaoAnalytic.Certificate.gap8
#print axioms MaynardTaoAnalytic.Certificate.gap9
#print axioms MaynardTaoAnalytic.Certificate.gap10
#print axioms MaynardTaoAnalytic.Certificate.gap11
#print axioms MaynardTaoAnalytic.Certificate.gap12
#print axioms MaynardTaoAnalytic.Certificate.quantitative_gaps

-- ArrayBasis
#print axioms MaynardTaoAnalytic.Quartic.Grid.val_swap

-- CosineBound
#print axioms MaynardTaoAnalytic.Quartic.Grid.cosine_bound

-- ArrayShift
#print axioms MaynardTaoAnalytic.Quartic.Grid.reflect_val
#print axioms MaynardTaoAnalytic.Quartic.Grid.hasDerivY

-- ArrayPrimitive
#print axioms MaynardTaoAnalytic.Quartic.Grid.avg_val

-- TriangleTrials
#print axioms MaynardTaoAnalytic.Quartic.target_range

-- TriangleTransform
#print axioms MaynardTaoAnalytic.Quartic.Grid.on_triangle
#print axioms MaynardTaoAnalytic.Quartic.Grid.transform_val

-- TriangleTests
#print axioms MaynardTaoAnalytic.Quartic.fine_defect
#print axioms MaynardTaoAnalytic.Quartic.coarse_defect

-- TriangleCorrect
#print axioms MaynardTaoAnalytic.Quartic.small_max
#print axioms MaynardTaoAnalytic.Quartic.small_slope
#print axioms MaynardTaoAnalytic.Quartic.small_residual
#print axioms MaynardTaoAnalytic.Quartic.large_range
#print axioms MaynardTaoAnalytic.Quartic.large_residual
#print axioms MaynardTaoAnalytic.Quartic.table_close

-- CompactIntegrals
#print axioms MaynardTaoAnalytic.Quartic.swap_rect

-- SymmetricTriple
#print axioms MaynardTaoAnalytic.Quartic.opThree_nonneg

-- GroundTriple
#print axioms MaynardTaoAnalytic.Quartic.ground_exists

-- ThirdCube
#print axioms MaynardTaoAnalytic.Quartic.box_control

-- ModelThree
#print axioms MaynardTaoAnalytic.Quartic.model_residual

-- NormContact
#print axioms MaynardTaoAnalytic.Quartic.contact
#print axioms MaynardTaoAnalytic.Quartic.norm_three

-- BoxContact
#print axioms MaynardTaoAnalytic.Quartic.Contact.tight

-- GroundAccuracy
#print axioms MaynardTaoAnalytic.Quartic.close_ground
#print axioms MaynardTaoAnalytic.Quartic.profile_close

-- CertifiedProfile
#print axioms MaynardTaoAnalytic.Quartic.mean_equation
#print axioms MaynardTaoAnalytic.Quartic.certified_profile

-- SignedDigits
#print axioms MaynardTaoAnalytic.Quartic.Grid.decode_correct

-- ArrayProduct
#print axioms MaynardTaoAnalytic.Quartic.Grid.times_val

-- MovingIntegrals
#print axioms MaynardTaoAnalytic.Quartic.bWedge
#print axioms MaynardTaoAnalytic.Quartic.bCone

-- TriangleDomain
#print axioms MaynardTaoAnalytic.Quartic.wedge_swap

-- SimplexBeta
#print axioms MaynardTaoAnalytic.Quartic.wedge_beta
#print axioms MaynardTaoAnalytic.Quartic.cone_beta

-- Tetrahedron
#print axioms MaynardTaoAnalytic.Quartic.cone_flip
#print axioms MaynardTaoAnalytic.Quartic.cone_cycle

-- RadialArray
#print axioms MaynardTaoAnalytic.Quartic.Grid.Linear2.compute

-- ArrayMoments
#print axioms MaynardTaoAnalytic.Quartic.Grid.radial_eval

-- MassCertificate
#print axioms MaynardTaoAnalytic.Quartic.Test.lower_pass
#print axioms MaynardTaoAnalytic.Quartic.Test.upper_pass

-- SectionMass
#print axioms MaynardTaoAnalytic.Quartic.Test.section_mass

-- RationalLine
#print axioms MaynardTaoAnalytic.Quartic.factor1_mass
#print axioms MaynardTaoAnalytic.Quartic.line_cost

-- ProjectionTest
#print axioms MaynardTaoAnalytic.Quartic.Test.edge_check

-- WedgeSquare
#print axioms MaynardTaoAnalytic.Quartic.wedge_cs

-- ProjectionMoment
#print axioms MaynardTaoAnalytic.Quartic.total_cap
#print axioms MaynardTaoAnalytic.Quartic.Test.X2_val

-- ProjectionLoss
#print axioms MaynardTaoAnalytic.Quartic.section_loss

-- SectionCheck
#print axioms MaynardTaoAnalytic.Quartic.Section.degree_pass

-- SectionFirst
#print axioms MaynardTaoAnalytic.Quartic.Section.level0

-- SectionEarly
#print axioms MaynardTaoAnalytic.Quartic.Section.level6

-- SectionMiddle
#print axioms MaynardTaoAnalytic.Quartic.Section.level12

-- SectionLate
#print axioms MaynardTaoAnalytic.Quartic.Section.level18

-- SectionLast
#print axioms MaynardTaoAnalytic.Quartic.Section.level22

-- SectionCoefficients
#print axioms MaynardTaoAnalytic.Quartic.Section.all_pass

-- BernsteinRadius
#print axioms MaynardTaoAnalytic.Quartic.Grid.bern_dilate

-- BernsteinEnvelope
#print axioms MaynardTaoAnalytic.Quartic.Section.envelope_bound

-- SectionSquares
#print axioms MaynardTaoAnalytic.Quartic.Section.component_bound

-- ScaledResidual
#print axioms MaynardTaoAnalytic.Quartic.Section.displacement_eq

-- RadiusDispersion
#print axioms MaynardTaoAnalytic.Quartic.Section.dispersion

-- ThinInterval
#print axioms MaynardTaoAnalytic.Quartic.stretch_wedge
#print axioms MaynardTaoAnalytic.Quartic.wedge_short

-- SectionFlux
#print axioms MaynardTaoAnalytic.Quartic.rescale_residual
#print axioms MaynardTaoAnalytic.Quartic.Profile.flux_zero

-- FluxChange
#print axioms MaynardTaoAnalytic.Quartic.flux_change

-- FluxError
#print axioms MaynardTaoAnalytic.Quartic.Profile.error_change
#print axioms MaynardTaoAnalytic.Quartic.Profile.flux_size

-- ResidualChange
#print axioms MaynardTaoAnalytic.Quartic.Profile.transfer

-- ResidualBound
#print axioms MaynardTaoAnalytic.Quartic.Profile.residual_norm

-- GroundSquare
#print axioms MaynardTaoAnalytic.Quartic.pair_nonnegative

-- ChannelDiagonal
#print axioms MaynardTaoAnalytic.Quartic.Profile.section_range
#print axioms MaynardTaoAnalytic.Quartic.Profile.diagonal

-- BiPolynomial
#print axioms MaynardTaoAnalytic.Quartic.Bi.eval_mul
#print axioms MaynardTaoAnalytic.Quartic.Bi.equal

-- KernelTables

-- ArrayArea
#print axioms MaynardTaoAnalytic.Quartic.Bi.from0_eval
#print axioms MaynardTaoAnalytic.Quartic.Bi.area_eval

-- KernelFactors
#print axioms MaynardTaoAnalytic.Quartic.Witness.centered_core
#print axioms MaynardTaoAnalytic.Quartic.Witness.centered_rim
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_edge

-- AreaTables

-- KernelWeights

-- CoreTests
#print axioms MaynardTaoAnalytic.Quartic.Witness.left_test
#print axioms MaynardTaoAnalytic.Quartic.Witness.right_test

-- RimTests
#print axioms MaynardTaoAnalytic.Quartic.Witness.rim_top
#print axioms MaynardTaoAnalytic.Quartic.Witness.rim_left
#print axioms MaynardTaoAnalytic.Quartic.Witness.rim_right

-- GramTests
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_top
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_base

-- HalfIntegral
#print axioms MaynardTaoAnalytic.Quartic.Witness.cuts_correct

-- OuterIntegrals
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_triangle

-- ReciprocalWeights
#print axioms MaynardTaoAnalytic.Quartic.Witness.vg_val

-- QuadraticTest
#print axioms MaynardTaoAnalytic.Quartic.UpperTest.pair

-- KernelPartition
#print axioms MaynardTaoAnalytic.Quartic.sheet_triangle
#print axioms MaynardTaoAnalytic.Quartic.cross_flip

-- KernelCenter
#print axioms MaynardTaoAnalytic.Quartic.center_lip
#print axioms MaynardTaoAnalytic.Quartic.Witness.core_fact
#print axioms MaynardTaoAnalytic.Quartic.Witness.rim_fact
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_fact

-- AreaIdentities
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_short

-- SquareBounds
#print axioms MaynardTaoAnalytic.Quartic.sheet_bound

-- KernelEstimate
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_inner

-- KernelCaps
#print axioms MaynardTaoAnalytic.Quartic.Witness.interaction_test
#print axioms MaynardTaoAnalytic.Quartic.Witness.gram_test

-- InteractionFormula
#print axioms MaynardTaoAnalytic.Quartic.kernel_formula
#print axioms MaynardTaoAnalytic.Quartic.kernel_symmetric

-- InteractionData

-- InteractionArrays

-- InteractionMixed
#print axioms MaynardTaoAnalytic.Quartic.Interaction.piece0_test

-- InteractionMixedSecond
#print axioms MaynardTaoAnalytic.Quartic.Interaction.piece1_test

-- JointKernel
#print axioms MaynardTaoAnalytic.Quartic.Interaction.joined_val

-- MixedColumns
#print axioms MaynardTaoAnalytic.Quartic.Interaction.mixed_columns

-- MixedValue
#print axioms MaynardTaoAnalytic.Quartic.Interaction.oriented

-- LinkForm
#print axioms MaynardTaoAnalytic.Quartic.Interaction.shared_link

-- LinkMoments
#print axioms MaynardTaoAnalytic.Quartic.Interaction.link_power

-- LinkHorner
#print axioms MaynardTaoAnalytic.Quartic.Interaction.joint_identity

-- LinkValue
#print axioms MaynardTaoAnalytic.Quartic.Interaction.link_value

-- SectionShell
#print axioms MaynardTaoAnalytic.Quartic.change_wedge
#print axioms MaynardTaoAnalytic.Quartic.change_interval

-- JointError
#print axioms MaynardTaoAnalytic.Quartic.Profile.joint_change

-- RecoilError
#print axioms MaynardTaoAnalytic.Quartic.Profile.recoil_change

-- CenteredError
#print axioms MaynardTaoAnalytic.Quartic.Profile.var_small

-- InteractionError
#print axioms MaynardTaoAnalytic.Quartic.Profile.var_square
#print axioms MaynardTaoAnalytic.Quartic.Profile.var_pair

-- PairCenter
#print axioms MaynardTaoAnalytic.Quartic.pairing_center
#print axioms MaynardTaoAnalytic.Quartic.Profile.pair_comparison

-- PackedSlack
#print axioms MaynardTaoAnalytic.Quartic.Grid.zero_at_pack
#print axioms MaynardTaoAnalytic.Quartic.Grid.pack_slack

-- PackedLink
#print axioms MaynardTaoAnalytic.Quartic.Interaction.verified_eq

-- BilinearIdentity
#print axioms MaynardTaoAnalytic.Quartic.Interaction.link_identity

-- RowReflection
#print axioms MaynardTaoAnalytic.Quartic.Grid.quick_val

-- InteractionPieces

-- InteractionCombine
#print axioms MaynardTaoAnalytic.Quartic.Interaction.combined_test

-- InteractionLink
#print axioms MaynardTaoAnalytic.Quartic.Interaction.polynomial_kernel
#print axioms MaynardTaoAnalytic.Quartic.Profile.pair_bound

-- AngularBeta
#print axioms MaynardTaoAnalytic.Quartic.Angular.beta_single

-- AngularConvolution
#print axioms MaynardTaoAnalytic.Quartic.Angular.full_convolution

-- AlongSum
#print axioms MaynardTaoAnalytic.Quartic.wedge_total
#print axioms MaynardTaoAnalytic.Quartic.along_sum

-- AngularMoments
#print axioms MaynardTaoAnalytic.Quartic.Angular.size_angular

-- AngularData

-- GramPair00
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked00

-- GramPair10
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked10

-- GramPair11
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked11

-- GramPair20
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked20

-- GramPair21
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked21

-- GramPair22
#print axioms MaynardTaoAnalytic.Quartic.Angular.checked22

-- RadialIntegrals
#print axioms MaynardTaoAnalytic.Quartic.Angular.single_integral
#print axioms MaynardTaoAnalytic.Quartic.Angular.cross_integral

-- CyclicRows
#print axioms MaynardTaoAnalytic.Quartic.cone_turns_pair
#print axioms MaynardTaoAnalytic.Quartic.cone_turns_both

-- GramMoments
#print axioms MaynardTaoAnalytic.Quartic.Angular.moment_expansion
#print axioms MaynardTaoAnalytic.Quartic.Angular.combined_eval

-- GramEntries
#print axioms MaynardTaoAnalytic.Quartic.Angular.entry_val

-- GramCalculation

-- GramCalculationTest
#print axioms MaynardTaoAnalytic.Quartic.Gram.check

-- GramParts
#print axioms MaynardTaoAnalytic.Quartic.Gram.part_eval

-- GramSums
#print axioms MaynardTaoAnalytic.Quartic.Gram.form_val

-- ConeCut
#print axioms MaynardTaoAnalytic.Quartic.embed_cone
#print axioms MaynardTaoAnalytic.Quartic.cone_cut_pair

-- ChannelLift
#print axioms MaynardTaoAnalytic.Quartic.liftSym
#print axioms MaynardTaoAnalytic.Quartic.measurePair_reg

-- GramSynthesis
#print axioms MaynardTaoAnalytic.Quartic.Gram.lead_eq
#print axioms MaynardTaoAnalytic.Quartic.Gram.remove_eq

-- GramRecovery
#print axioms MaynardTaoAnalytic.Quartic.Gram.gram_identity
#print axioms MaynardTaoAnalytic.Quartic.Gram.polynomial_gram

-- WaveError
#print axioms MaynardTaoAnalytic.Quartic.fitted_bound
#print axioms MaynardTaoAnalytic.Quartic.Profile.wave_variation

-- WaveTransfer
#print axioms MaynardTaoAnalytic.Quartic.Profile.wave_integral

-- TetrahedronForm
#print axioms MaynardTaoAnalytic.Quartic.prod3_cs

-- IntegratedFamily
#print axioms MaynardTaoAnalytic.Quartic.exchange_cone
#print axioms MaynardTaoAnalytic.Quartic.sweep_square

-- WaveBound
#print axioms MaynardTaoAnalytic.Quartic.Profile.wave_pair

-- BoundaryForm
#print axioms MaynardTaoAnalytic.Quartic.deficit_sym
#print axioms MaynardTaoAnalytic.Quartic.deficit_sum

-- LiftAction
#print axioms MaynardTaoAnalytic.Quartic.lift_action

-- LiftDiagonal
#print axioms MaynardTaoAnalytic.Quartic.main_lower
#print axioms MaynardTaoAnalytic.Quartic.lifted_flow

-- LiftLower
#print axioms MaynardTaoAnalytic.Quartic.lifted_identity
#print axioms MaynardTaoAnalytic.Quartic.Profile.lift_lower

-- RowSize
#print axioms MaynardTaoAnalytic.Quartic.Profile.small_lift
#print axioms MaynardTaoAnalytic.Quartic.Profile.large_lift

-- FitIntegral
#print axioms MaynardTaoAnalytic.Quartic.integral_fitted
#print axioms MaynardTaoAnalytic.Quartic.Profile.refit_size

-- NormalMix
#print axioms MaynardTaoAnalytic.Quartic.deficit_split
#print axioms MaynardTaoAnalytic.Quartic.Profile.mixed

-- CubeTriples
#print axioms MaynardTaoAnalytic.Quartic.cubed_cycle
#print axioms MaynardTaoAnalytic.Quartic.cubed_pair

-- CubeDirections
#print axioms MaynardTaoAnalytic.Quartic.Cube.rem_sym

-- CubeRemainder
#print axioms MaynardTaoAnalytic.Quartic.Cube.a_rem
#print axioms MaynardTaoAnalytic.Quartic.Cube.b_rem

-- TripleProjection
#print axioms MaynardTaoAnalytic.Quartic.Cube.projection_bound

-- TiltedCube
#print axioms MaynardTaoAnalytic.Quartic.Cube.b_decomposition

-- TraceBound
#print axioms MaynardTaoAnalytic.Quartic.Cube.trace_bound
#print axioms MaynardTaoAnalytic.Quartic.Cube.b_bound

-- LineGain
#print axioms MaynardTaoAnalytic.Quartic.deficit_value

-- LineBound
#print axioms MaynardTaoAnalytic.Quartic.Cube.gain_tri

-- RemainderBound
#print axioms MaynardTaoAnalytic.Quartic.Cube.weighted_sum
#print axioms MaynardTaoAnalytic.Quartic.Cube.remainder_coercive

-- ApproximateProjection
#print axioms MaynardTaoAnalytic.Quartic.near_normal
#print axioms MaynardTaoAnalytic.Quartic.Normal.mix

-- CoerciveLift
#print axioms MaynardTaoAnalytic.Quartic.Profile.close_form
#print axioms MaynardTaoAnalytic.Quartic.approximate_rank

-- ThreeRowRank
#print axioms MaynardTaoAnalytic.Quartic.rank_three_rows

-- ThreeCoordinates
#print axioms MaynardTaoAnalytic.Quartic.three_cube
#print axioms MaynardTaoAnalytic.Quartic.simplex_mass

-- RankFour
#print axioms MaynardTaoAnalytic.Quartic.marginal_eq
#print axioms MaynardTaoAnalytic.Quartic.marginal_rank_four

-- DimensionFour
#print axioms MaynardTaoAnalytic.Quartic.second_four
#print axioms MaynardTaoAnalytic.Quartic.dimension_four
#print axioms MaynardTaoAnalytic.Quartic.exact_upper_spectrum
#print axioms MaynardTaoAnalytic.Quartic.gap_four_range

-- AllHyperplanes
#print axioms MaynardTaoAnalytic.MinMax.every_constraint

-- SecondMinMax
#print axioms MaynardTaoAnalytic.MinMax.ker_isCoatom
#print axioms MaynardTaoAnalytic.MinMax.best_constraint
#print axioms MaynardTaoAnalytic.MinMax.variational_identity
#print axioms MaynardTaoAnalytic.MinMax.lambda2_eq_infimum

-- ExactTrialThree
#print axioms MaynardTaoAnalytic.Enclosure.den_pos
#print axioms MaynardTaoAnalytic.Enclosure.mult_pos

-- ExactImageThree
#print axioms MaynardTaoAnalytic.Enclosure.symmetry
#print axioms MaynardTaoAnalytic.Enclosure.actual_eq

-- ExactMomentXX
#print axioms MaynardTaoAnalytic.Enclosure.measured_xx

-- ExactMomentXY
#print axioms MaynardTaoAnalytic.Enclosure.measured_xy

-- ExactMomentYY
#print axioms MaynardTaoAnalytic.Enclosure.measured_yy

-- ContinuousMoment
#print axioms MaynardTaoAnalytic.Enclosure.inner_on
#print axioms MaynardTaoAnalytic.Enclosure.image_on

-- SymmetricTrialForms
#print axioms MaynardTaoAnalytic.Enclosure.lifted_pair
#print axioms MaynardTaoAnalytic.Enclosure.lift_bound

-- TrialMomentBound
#print axioms MaynardTaoAnalytic.Enclosure.trial_residual
#print axioms MaynardTaoAnalytic.Enclosure.from_moments

-- ThreeMoments
#print axioms MaynardTaoAnalytic.Enclosure.eval_gram
#print axioms MaynardTaoAnalytic.Enclosure.integer_test

-- FortyPlaces
#print axioms MaynardTaoAnalytic.Enclosure.norm_three_40

-- PlaneDerivative
#print axioms MaynardTaoAnalytic.Low.Profile.continuous_I
#print axioms MaynardTaoAnalytic.Low.Profile.conservation
#print axioms MaynardTaoAnalytic.Low.Profile.derivative

-- PlaneRange
#print axioms MaynardTaoAnalytic.Low.plane_enclosure
#print axioms MaynardTaoAnalytic.Low.plane_log

-- PlaneMass
#print axioms MaynardTaoAnalytic.Low.Profile.mass_exact

-- SlopePolynomial
#print axioms MaynardTaoAnalytic.Low.DerivBound.lower
#print axioms MaynardTaoAnalytic.Low.DerivBound.upper

-- PlaneSlope
#print axioms MaynardTaoAnalytic.Low.Profile.nine_slope

-- DisjointCorner
#print axioms MaynardTaoAnalytic.Low.disjoint_joint
#print axioms MaynardTaoAnalytic.Low.sign_contraction

-- PowerChord
#print axioms MaynardTaoAnalytic.Low.Profile.power_chord

-- DilationDecay
#print axioms MaynardTaoAnalytic.Low.Profile.square_decay

-- SharpLine
#print axioms MaynardTaoAnalytic.Low.Profile.sharp_line
#print axioms MaynardTaoAnalytic.Low.Profile.exponential_line

-- DecayIntegral
#print axioms MaynardTaoAnalytic.Low.Decay.one_direction

-- DecayFibers
#print axioms MaynardTaoAnalytic.Low.Decay.coordinate
#print axioms MaynardTaoAnalytic.Low.Decay.controlled

-- ExponentialSum
#print axioms MaynardTaoAnalytic.Low.Decay.exp_total
#print axioms MaynardTaoAnalytic.Low.Decay.general_sum

-- UniversalTensor
#print axioms MaynardTaoAnalytic.Low.Decay.comparison
#print axioms MaynardTaoAnalytic.Low.Decay.universal
#print axioms MaynardTaoAnalytic.Low.Decay.exponent_fourteen

-- UnitSurplus
#print axioms MaynardTaoAnalytic.Relative.Adapt.threshold_increase
#print axioms MaynardTaoAnalytic.Relative.Adapt.choose_step

-- SupportLine
#print axioms MaynardTaoAnalytic.Relative.Adapt.mark_identity
#print axioms MaynardTaoAnalytic.Relative.Adapt.mark_affine

-- MarkedSupport
#print axioms MaynardTaoAnalytic.Relative.Adapt.point_exists
#print axioms MaynardTaoAnalytic.Relative.Adapt.marked_spec

-- CoordinatedScale
#print axioms MaynardTaoAnalytic.Relative.Adapt.support
#print axioms MaynardTaoAnalytic.Relative.Adapt.gain_anti
#print axioms MaynardTaoAnalytic.Relative.Adapt.tax_anti

-- DimensionSupport
#print axioms MaynardTaoAnalytic.Relative.Adapt.shifted_step

-- HorizontalLoss
#print axioms MaynardTaoAnalytic.Relative.Adapt.horizontal

-- VerticalMesh
#print axioms MaynardTaoAnalytic.Relative.Adapt.mesh_loss

-- MeshPotential
#print axioms MaynardTaoAnalytic.Relative.Adapt.Frame.initial_upper

-- MeshTransfer
#print axioms MaynardTaoAnalytic.Relative.Adapt.Frame.transfer

-- HarmonicSpan
#print axioms MaynardTaoAnalytic.Relative.Adapt.norm_span
#print axioms MaynardTaoAnalytic.Relative.Adapt.span_choice

-- MeshBudget
#print axioms MaynardTaoAnalytic.Relative.Adapt.Frame.budget
#print axioms MaynardTaoAnalytic.Relative.Adapt.Frame.payoff

-- ScaledCap
#print axioms MaynardTaoAnalytic.Relative.Adapt.tail_mass
#print axioms MaynardTaoAnalytic.Relative.Adapt.Bounded.coarse
#print axioms MaynardTaoAnalytic.Relative.Adapt.Bounded.slope

-- UnitShare
#print axioms MaynardTaoAnalytic.Relative.Adapt.share_lower
#print axioms MaynardTaoAnalytic.Relative.Adapt.good_unit

-- ScaledAddition
#print axioms MaynardTaoAnalytic.Relative.Adapt.gain_snoc
#print axioms MaynardTaoAnalytic.Relative.Adapt.full_price
#print axioms MaynardTaoAnalytic.Relative.Adapt.charge_addition

-- AppendZone
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.start_upper
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.point

-- ZoneAppend
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.debt_cap
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.addition

-- ZoneLower
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.accumulate
#print axioms MaynardTaoAnalytic.Relative.Adapt.Zone.lower

-- WideSpan
#print axioms MaynardTaoAnalytic.Relative.Adapt.wide_eventually
#print axioms MaynardTaoAnalytic.Relative.Adapt.choose_span

-- FineMesh
#print axioms MaynardTaoAnalytic.Relative.Adapt.fine_eventually

-- FineZone
#print axioms MaynardTaoAnalytic.Relative.Adapt.Fine.frame_exists
#print axioms MaynardTaoAnalytic.Relative.Adapt.Fine.drift_budget
#print axioms MaynardTaoAnalytic.Relative.Adapt.Fine.assemble

-- ZoneChoice
#print axioms MaynardTaoAnalytic.Relative.Adapt.zone_exists
#print axioms MaynardTaoAnalytic.Relative.Adapt.medium_mass

-- RelativeMassLower
#print axioms MaynardTaoAnalytic.Relative.Adapt.controlled_lower

-- UniformRelative
#print axioms MaynardTaoAnalytic.Relative.controlled_relative
#print axioms MaynardTaoAnalytic.Relative.uniform_relative
#print axioms MaynardTaoAnalytic.Relative.controlled_ratio
#print axioms MaynardTaoAnalytic.Relative.polynomial_ratio
