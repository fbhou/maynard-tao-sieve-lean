module

public import MaynardTaoAnalytic

/-!
# Axiom Audit for Continuous-Analysis Formalization (`MaynardTaoAnalytic`)

Verifies that all 145 headline continuous-analysis theorems across the 21 Mathlib4 modules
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
