module

public import MaynardTaoAnalytic

/-!
# Axiom Audit for Continuous-Analysis Formalization (`MaynardTaoAnalytic`)

Verifies that all 91 headline continuous-analysis theorems across the 12 Mathlib4 modules
depend exclusively on the standard Lean 4 / Mathlib4 kernel axioms
`{propext, Classical.choice, Quot.sound}` — with zero `sorryAx`, zero `Lean.ofReduceBool`,
and zero custom axioms.
-/

-- Module 1: AntiblockingBipolar (Paper II Thm. 1.3(b) & Prop. 4.8)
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

-- Module 3: SimplexSlicing (Paper I Lem. 2.1(a) & Paper II Thm. 1.1(c), Lem. 3.1(a), Lem. 4.5(b))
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
