module

public import LapCut

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The logarithmic and linear divergences cancel before the
numerical test. Euler's constant enters only as an additive scalar. -/
variable {a z : ℝ}

lemma log_int : IntegrableOn (fun x : ℝ => log x * exp (-x)) (Ioi 0) volume := by
  by_contra h
  have hc := Real.eulerMascheroniConstant_eq_neg_integral_log
  rw [integral_undef h] at hc
  linarith only [hc,Real.one_half_lt_eulerMascheroniConstant]

lemma log_vanish : Tendsto (fun x : ℝ => log x * exp (-x)) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  simp only [pow_one] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop 1] with x hx
    exact mul_nonneg (log_nonneg hx) (exp_pos _).le
  filter_upwards [eventually_gt_atTop 0] with x hx
  exact mul_le_mul_of_nonneg_right ((log_le_sub_one_of_pos hx).trans
    (sub_le_self _ zero_le_one)) (exp_pos _).le

lemma part_identity (ha : 0 < a) :
    mu a 1 1 = (∫ x in Ioi a,log x * exp (-x))-log a*exp (-a) := by
  have hi : IntegrableOn (fun x => exp (-x)/x) (Ioi a) := by
    refine (atom_int ha one_pos 1).integrableOn.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [atom,pow_one,mul_assoc,cell_id ha,cell_at hx,fall,one_mul,div_eq_mul_inv]

  have hj := log_int.mono_set (Ioi_subset_Ioi ha.le)
  have hd (x : ℝ) (hx : x ∈ Ici a) : HasDerivAt (fun t => log t*exp (-t))
      (exp (-x)/x-log x*exp (-x)) x := by
    have hp := ha.trans_le (show a ≤ x from hx)
    convert (Real.hasDerivAt_log hp.ne').mul (hasDerivAt_id' x).neg.exp using 1
    simp only [Pi.neg_apply,div_eq_mul_inv];ring
  have ht := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hi.integrable.sub hj) log_vanish
  rw [integral_sub hi hj] at ht
  rw [mu_one ha]
  simp only [fall,one_mul]
  linarith only [ht]

lemma exp_slope (z : ℝ) :
    Tendsto (fun a => (exp (-(z*a))-1)/a) (𝓝[>] (0:ℝ)) (𝓝 (-z)) := by
  have h : HasDerivAt (fun x => exp (-(z*x))) (-z) 0 := by
    simpa using! ((hasDerivAt_id' (0:ℝ)).const_mul z).neg.exp
  have hv := h.tendsto_slope_zero.mono_left
    (show (𝓝[>] (0:ℝ)) ≤ 𝓝[≠] 0 from nhdsWithin_mono _ (fun x hx => (show 0 < x from hx).ne'))
  simpa only [mul_zero,neg_zero,exp_zero,zero_add,smul_eq_mul,div_eq_inv_mul] using hv

lemma first_log :
    Tendsto (fun a => logTerm a 1) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  have ht : Tendsto (fun x : ℝ => log x*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := (cut_limit log_int).sub ((exp_slope 1).mul ht)
  rw [←neg_eq_iff_eq_neg.mpr Real.eulerMascheroniConstant_eq_neg_integral_log,mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  rw [logTerm,part_identity hp,one_mul]
  field_simp
  ring

lemma total_log (hz : 0 < z) :
    Tendsto (fun a => logTerm a z) (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant-log z)) := by
  have ht : Tendsto (fun x : ℝ => z*x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun x:ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul z
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_pos hz hx
  refine ((first_log.comp ht).sub_const (log z)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  simp only [Function.comp_apply,logTerm,one_scale hp hz,log_mul hz.ne' hp.ne']
  ring

end
end XorOpenProblems.Laplace
