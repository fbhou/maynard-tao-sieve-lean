import RankKernel
import AllLevels
import Tilt
import Charge
import FiniteSpectrum
import MarkedQuotient
import WeightedAll
import BridgeSpectrum
import VaryGap
import SignedCritical
import BetaLower
import BetaArrival
import PeriodShift
import PriceLimit
import LadderLimit
import RootNumeric
import KyGap
import LapCertified
import SharpUpper
import MeshResult

open XorOpenProblems XorOpenProblems.Face

#print axioms Directions.finite_rank_lower
#print axioms Directions.penalty_lower
#print axioms Directions.close_comparison
#print axioms compression
#print axioms threshold_of_comparison
#print axioms trace_pair
#print axioms section_equation
#print axioms marginal_above
#print axioms adjacent_excess
#print axioms adjacent_gap
#check adjacent_gap
#print axioms squares
#print axioms window
#print axioms window_lower
#print axioms forward_control
#print axioms short_window
#print axioms saturation_transfers
#print axioms all_upper_levels
#check all_upper_levels
#check saturation_transfers
#print axioms Tilt.weighted_lower
#print axioms Tilt.unweighted_lower
#print axioms Tilt.gamma_upper
#print axioms Tilt.constant_lower
#print axioms Tilt.constant_numeric
#print axioms Tilt.all_dimensions
#check Tilt.constant_numeric
#check Tilt.all_dimensions
#print axioms Charge.spike_weak
#print axioms Charge.nonneg_iterated_limit
#print axioms Charge.trial_form
#print axioms Charge.diagonal_bound
#print axioms Charge.charge_corner
#print axioms Charge.charge_necessary
#print axioms Charge.charge_sufficient
#print axioms Charge.charge_iff
#print axioms Charge.threshold_iff
#print axioms Charge.canonical_test
#print axioms Charge.overlap_test
#print axioms Charge.extra_of_overlap
#check Charge.canonical_test
#check Charge.overlap_test

#print axioms Count.compact_net
#print axioms Count.power_test
#print axioms Count.threshold_control
#print axioms Count.free_control
#print axioms Count.edge_bound
#print axioms Count.wave_diag
#print axioms Count.lift_lower
#print axioms Count.wave_cross
#print axioms Count.total_nonneg
#print axioms Count.finite_complement
#print axioms Count.finite_defect
#print axioms Count.negative_family
#print axioms Count.finite_family
#print axioms Count.upper_point
#print axioms Count.finite_upper_spectrum
#check Count.finite_family
#check Count.finite_upper_spectrum
#print axioms Marked.reciprocal_integral
#print axioms Marked.row_price
#print axioms Marked.integral_price
#print axioms Marked.price_test
#print axioms Marked.isolated_bound
#print axioms Marked.small_spectrum
#print axioms Marked.spike_limit
#print axioms Marked.spike_bounded
#print axioms Marked.test_iff
#print axioms Marked.critical_weight
#print axioms Marked.ratio_characterization
#print axioms Marked.sharp_threshold
#check Marked.small_spectrum
#check Marked.sharp_threshold

#print axioms Weighted.core_slice
#print axioms Weighted.power_separation
#print axioms Weighted.threshold_control
#print axioms Weighted.free_control
#print axioms Weighted.frozen_zero
#print axioms Weighted.wave_cross
#print axioms Weighted.total_nonneg
#print axioms Weighted.finite_defect
#print axioms Weighted.finite_family
#print axioms Weighted.finite_upper_spectrum
#print axioms Weighted.family_finite
#print axioms Weighted.spectrum_finite
#check Weighted.finite_defect
#check Weighted.spectrum_finite
#check Weighted.family_finite

#print axioms Bridge.dual_bound
#print axioms Bridge.ordered_change
#print axioms Bridge.signed_pair
#print axioms Bridge.dilation_overlap
#print axioms Bridge.integrated_score
#print axioms Bridge.finite_test
#print axioms Bridge.scale_limit
#print axioms Bridge.scale_bound
#print axioms Bridge.critical_spec
#print axioms Bridge.fixed_weight
#print axioms Bridge.polynomial_iff
#print axioms Bridge.second_mem
#print axioms Bridge.marked_spectrum_iff
#print axioms Bridge.isolated_iff
#print axioms Bridge.polynomial_iff_isolated
#print axioms Bridge.second_above
#check Bridge.fixed_weight
#check Bridge.polynomial_iff_isolated
#check Bridge.second_above

#print axioms Variation.bounded_slope
#print axioms Variation.mk_curvature
#print axioms Variation.first_limit
#print axioms Variation.one_step
#print axioms Variation.finite_window
#print axioms Variation.variation_bound
#print axioms Variation.gap_change
#print axioms Variation.dyadic
#check Variation.variation_bound
#check Variation.dyadic

#print axioms Signed.E_lower
#print axioms Signed.Above.layer_eq
#print axioms Signed.Above.change_nonpos
#print axioms Signed.advance_cost
#print axioms Signed.geometric
#print axioms Signed.radial_integral
#print axioms Signed.one_position
#print axioms Signed.many_positions
#print axioms Signed.scaled_L2
#print axioms Signed.all_dilations
#print axioms Bridge.universal_integral
#print axioms Bridge.reciprocal_bound
#print axioms Bridge.every_dimension
#print axioms Bridge.critical_bounds
#check Signed.scaled_L2
#check Bridge.every_dimension
#check Bridge.critical_bounds

#print axioms Coefficient.cross_cancel
#print axioms Coefficient.edge_square
#print axioms Coefficient.second_moment_point
#print axioms Coefficient.upper_limit
#print axioms Coefficient.lower_limit
#check Coefficient.upper_limit
#check Coefficient.lower_limit

#print axioms Coefficient.small_substitution
#print axioms Coefficient.reciprocal_budget
#print axioms Coefficient.arrival
#print axioms Coefficient.mixed_sign
#print axioms Coefficient.cutoff_weight
#check Coefficient.arrival

#print axioms Coefficient.alias_coefficient
#print axioms Coefficient.aliases
#print axioms Coefficient.fourier_factor
#print axioms Coefficient.fourier_term
#print axioms Coefficient.fourier_tail
#print axioms Coefficient.shift_tail
#print axioms Coefficient.shift_term
#print axioms Coefficient.shift_series

#print axioms DirectUpper.criterion
#print axioms DirectUpper.fee_error
#print axioms DirectUpper.bare_integral
#print axioms DirectUpper.uniform_price
#print axioms DirectUpper.normalized_budget
#print axioms DirectUpper.part_sum
#print axioms DirectUpper.part_bound
#print axioms DirectUpper.motion_of_lipschitz
#print axioms DirectUpper.finite_upper
#print axioms DirectUpper.direct_upper
#check DirectUpper.finite_upper
#check DirectUpper.direct_upper

#print axioms Ladder.dilate_top
#print axioms Ladder.select_window
#print axioms Ladder.radius_test
#print axioms Ladder.divide
#print axioms Ladder.parts_size
#print axioms Ladder.soft_total
#print axioms Ladder.marginal_length
#print axioms Ladder.paid_hard
#print axioms Ladder.collapse
#print axioms Ladder.fill_pack
#print axioms Ladder.mult_unit
#print axioms Ladder.paid_fill
#print axioms Ladder.dressed_part
#print axioms Ladder.dressing
#print axioms Ladder.leaf_gain
#print axioms Ladder.leaf_mean
#print axioms Ladder.remove_estimate
#print axioms Ladder.return_unit
#print axioms Ladder.return_full
#print axioms Ladder.pressure
#print axioms Ladder.pick_profile
#print axioms Ladder.Data.radius
#print axioms Ladder.Data.sharp
#print axioms Ladder.get_witness
#print axioms Ladder.compare
#print axioms Ladder.eventual_comparison
#print axioms Ladder.coefficient_limit
#print axioms Ladder.coefficient_floor
#print axioms Ladder.expansion
#check Ladder.compare
#check Ladder.coefficient_limit
#check Ladder.expansion

#print axioms Ladder.slope_integral
#print axioms Ladder.curve_integral
#print axioms Ladder.dual_bound
#print axioms Ladder.covariance
#print axioms Ladder.vertex_variation
#print axioms Ladder.edge_sum
#print axioms Ladder.profile_balance
#print axioms Ladder.variance_test
#print axioms Ladder.remote
#print axioms Ladder.scaled_dual
#print axioms Ladder.beta_dual
#print axioms Ladder.beta_lower
#print axioms Ladder.beta_lower_of_trial
#print axioms Ladder.inverse_logarithm
#print axioms Ladder.beta_unique
#check Ladder.inverse_logarithm
#check Ladder.beta_lower_of_trial
#check Ladder.beta_unique

#print axioms Ky.Block.tr_projection
#print axioms Ky.ky_lower
#print axioms Ky.Tests.trace_upper
#print axioms Ky.Tests.trace_lower
#print axioms Ky.Tests.bound
#print axioms Ky.Approx.cost
#print axioms Ky.active_bend
#print axioms Ky.curvature_from_active
#print axioms Ky.total_price
#print axioms Ky.choose_window
#print axioms Ky.assemble
#print axioms Ky.Wave.err_limit
#print axioms Ky.drift_bound
#print axioms Ky.defect_limit
#print axioms Ky.small_pair_limit
#print axioms Ky.fee_int
#print axioms Ky.smaller_form
#print axioms Ky.change_square
#print axioms Ky.kernel_diff
#print axioms Ky.mass_kernel
#print axioms Ky.form_kernel
#print axioms Ky.larger_energy
#print axioms Ky.seed_balance
#print axioms Ky.diagonal_form
#print axioms Ky.normalized_equation
#print axioms Ky.adjusted_config
#print axioms Ky.crossing_mass
#print axioms Ky.crossing_form
#print axioms Ky.cross_scaled
#print axioms Ky.estimates_of_pair
#print axioms Ky.upper_pair
#print axioms Ky.comparison
#print axioms Ky.two_level
#print axioms Ky.curvature
#print axioms Ky.gap_change
#print axioms Ky.variation
#print axioms Ky.dyadic
#check Ky.curvature
#check Ky.variation
#check Ky.dyadic

#print axioms Laplace.moment_eq
#print axioms Laplace.total_log
#print axioms Laplace.normalizer_limit
#print axioms Laplace.Evaluates.shear
#print axioms Laplace.mark_eval
#print axioms Laplace.bucket_sum
#print axioms Laplace.cost_sum
#print axioms Laplace.mass_eval
#print axioms Laplace.radius_eval
#print axioms Laplace.mixed_eval
#print axioms Laplace.Pencil.pressure_bound
#print axioms Laplace.Pencil.raw_limit
#print axioms Laplace.Pencil.mixed_finite
#print axioms Laplace.Pencil.test
#print axioms Laplace.formula
#print axioms Laplace.exponential
#print axioms Laplace.log_bounds
#print axioms Laplace.root_bounds
#print axioms Laplace.node_low
#print axioms Laplace.mix_eq
#print axioms Laplace.lower_test
#print axioms Laplace.endpoint_certificate
#print axioms Laplace.floor_certificate
#print axioms Laplace.real_lower
#print axioms Laplace.beta_real_lower
#check Laplace.Pencil.test
#check Laplace.real_lower
#check Laplace.beta_real_lower

#print axioms Transition.relative_count
#print axioms Transition.fine_bill
#print axioms Transition.fine_profile
#print axioms Transition.contraction_error
#print axioms Transition.small_limit
#print axioms Transition.prev_pair
#print axioms Transition.gap_near
#print axioms Transition.saturated
#print axioms Transition.saturation_limit
#print axioms Transition.transfer
#print axioms Transition.distance_control
#print axioms Transition.trial_limit
#print axioms Transition.projected_price
#print axioms Transition.short_upper
#print axioms Transition.short_lower
#print axioms Transition.front_le
#print axioms Transition.front_ge
#print axioms Transition.appendix
#print axioms Transition.back_le
#print axioms Transition.bound_critical
#print axioms Transition.active_lower
#print axioms Transition.lower
#print axioms Transition.upper_finite
#print axioms Transition.upper
#print axioms Transition.sharp_bridge
#check Transition.fine_profile
#check Transition.sharp_bridge

#print axioms PriceTable.bounds_ok
#print axioms PriceTable.regular_table
#print axioms PriceTable.tangent_data
#print axioms PriceTable.tangent_check
#print axioms PriceTable.regular
#print axioms PriceTable.price_far
#print axioms PriceTable.price_wide
#print axioms PriceTable.tables_upper
#print axioms PriceTable.total_bound
#print axioms PriceTable.pieces_ok
#print axioms PriceTable.affine
#print axioms PriceTable.tile_mass
#print axioms PriceTable.tile_first
#print axioms PriceTable.parcels_lower
#print axioms PriceTable.pay_le
#print axioms PriceTable.rule_lower
#print axioms PriceTable.row_bound
#print axioms PriceTable.upper_of_checked
#print axioms PriceTable.nodal_checks
#print axioms PriceTable.real_upper
#print axioms PriceTable.constant_interval
#print axioms PriceTable.two_decimals
#check PriceTable.constant_interval
#check PriceTable.two_decimals

