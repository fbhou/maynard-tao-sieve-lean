import WcntSmoothGaps

/-!
# Comprehensive Kernel Axiom Audit

Prints the exact axioms used by EVERY main theorem across `WcntSmoothGaps`.
Expected output: ONLY standard Lean 4 core axioms (`propext`, `Quot.sound`, `Classical.choice` if any)
or NO axioms at all — strictly ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms.
-/

open WcntSmoothGaps

#print axioms dhl_implies_infinite_smooth_prime_gaps
#print axioms H50_admissible
#print axioms H50_smooth47
#print axioms wcnt_96_12_unconditional_from_DHL50
#print axioms H49_prefix_of_H50
#print axioms H49_admissible
#print axioms H49_smooth47
#print axioms wcnt_96_12_from_DHL49
#print axioms H40_palindromic
#print axioms H40_admissible
#print axioms H40_smooth37
#print axioms wcnt_96_12_from_DHL40
#print axioms H39_admissible
#print axioms H39_smooth37
#print axioms wcnt_96_12_from_DHL39
#print axioms H38_prefix_of_H39
#print axioms H38_admissible
#print axioms H38_smooth37
#print axioms wcnt_96_12_from_DHL38
#print axioms H36_admissible
#print axioms H36_smooth31
#print axioms wcnt_96_12_next_from_DHL36
#print axioms wcnt_96_12_EH_from_DHL5
#print axioms wcnt_96_12_GEH_from_DHL3
#print axioms method_independent_linear_sieve_sharpness
#print axioms isAdmissible_of_subset
#print axioms primorialAP_admissible_and_smooth
#print axioms smooth_admissible_tuple_requires_all_primes_le_len
#print axioms mod_p_proper_coloring
#print axioms mod_3_dyadic_strictly_bipartite
#print axioms linear_detector_capacity_bound
#print axioms twoWbip_nonneg
#print axioms twoWbip_zero_on_prime_edge
#print axioms twoWbip_multilinear_expansion
#print axioms maynard_tao_M5_exact_values
#print axioms maynard_tao_M5_gt_two_certificate
#print axioms qnr_w_trick_coprimality
#print axioms qnr_even_power_coprimality
#print axioms kummer_galois_complex_conj_noncentral
#print axioms fractional_chromatic_le_two_iff_balanced_dist
#print axioms signed_chromatic_selection_bound
#print axioms cauchy_schwarz_int
#print axioms discrete_fiber_cauchy_schwarz
#print axioms discrete_minkowski_l2_bound
#print axioms fractional_chromatic_capacity_bound
#print axioms greedy_fractional_linear_bound
#print axioms abel_layer_cake_variational_bound
#print axioms nemhauser_trotter_half_integrality
#print axioms odd_anticycle_extreme_point_classification
#print axioms C7_positive_extreme_point_unique
#print axioms path_dp_interval_disjointness
#print axioms maynard_tao_M3_ge_51_32_certificate
#print axioms two_term_lower_bound_strict_mono
#print axioms antiblocking_convex_domination_bound
#print axioms maynard_tao_M2_ge_4_3_certificate
#print axioms clique_cutset_independent_union
#print axioms clique_cutset_clique_in_side
#print axioms clique_cutset_stab_coupling
#print axioms clique_cutset_variational_closure
#print axioms intermediate_fractional_sandwich_bound
#print axioms stab_bipolar_variational_bound
#print axioms weighted_fractional_strict_separation_core
#print axioms graph_homomorphism_pushforward_bound
#print axioms admissible_graph_realization_core
#print axioms incomplete_words_union_bound
#print axioms simplex_kernel_origin_bridge
#print axioms induced_subgraph_detector_restriction
#print axioms analytic_direction_set_closure
#print axioms complete_word_projection_annihilates
#print axioms GapReview.published_input
#print axioms GapReview.data48
#print axioms GapReview.use48
#print axioms GapReview.data45
#print axioms GapReview.use45
#print axioms GapReview.data37
#print axioms GapReview.use37
#print axioms GapReview.data36
#print axioms GapReview.use36
#print axioms GapReview.data35
#print axioms GapReview.use35
#print axioms GapReview.single35
#print axioms GapReview.only_exception
#print axioms GapReview.dichotomy37
#print axioms GapReview.exception_iff
#print axioms GapReview.avoid_exception
#print axioms GapReview.select_gap
#print axioms GapReview.from_hits
#print axioms GapReview.transfer
