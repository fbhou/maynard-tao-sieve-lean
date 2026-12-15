module

public import RootKernel

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounds down to the cutoff; s includes one extra a so even the
last available fiber has s ≥ a. -/
variable {s η t x : ℝ}

lemma slope_lower (he : 0 < η) (hs : η^2 ≤ s) :
    613705/1000000*√s-η ≤ ∫ x in Icc (η^2) s,slope s x := by
  have hp := (pow_pos he 2).trans_le hs
  have hh : η ≤ √s := (le_sqrt he.le hp.le).mpr hs
  have hu : (∫ x in Icc 0 (η^2),slope s x) ≤ η := by
    have h := setIntegral_mono_on ((slope_cont hp).continuousOn.integrableOn_Icc (μ:=volume))
      (integrableOn_const (C:=η⁻¹) isCompact_Icc.measure_lt_top.ne)
      (measurableSet_Icc (a:=0) (b:=η^2)) (by
        intro x _
        rw [slope,←one_div,←one_div η]
        exact one_div_le_one_div_of_le he (hh.trans (le_add_of_nonneg_right (sqrt_nonneg (s-x)))))
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal (sq_nonneg _),sq,mul_assoc,mul_inv_cancel₀ he.ne',mul_one] at h
    simpa only [sq] using h

  have hb : BFn (slope s) := by
    refine ⟨(slope_cont hp).measurable,η⁻¹,by positivity,fun x => ?_⟩
    rw [slope,abs_of_nonneg (by positivity),←one_div,←one_div η]
    exact one_div_le_one_div_of_le he (hh.trans (le_add_of_nonneg_right (sqrt_nonneg (s-x))))
  have h := slope_integral hp
  rw [hb.join (sq_nonneg η) hs] at h
  linarith only [h,hu,sqrt_nonneg s,
    mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le (sqrt_nonneg s)]

lemma curve_upper (he : 0 < η) (hs : η^2 ≤ s) :
    (∫ x in Icc (η^2) s,curve s x) ≤ 227412/1000000*s := by
  have hp := (pow_pos he 2).trans_le hs
  have hx : Icc (η^2) s ⊆ Icc 0 s := Icc_subset_Icc (sq_nonneg η) le_rfl
  have h := integral_mono_measure (Measure.restrict_mono hx le_rfl)
    ((ae_restrict_mem measurableSet_Icc).mono (fun x hx => curve_nn hp
      hx.1))
    ((curve_cont hp).continuousOn.integrableOn_Icc (μ:=volume))
  rw [curve_integral hp] at h
  linarith only [h,hp,mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le hp.le]

def dual (s t x : ℝ) := (1-t*rise s x)^2/x

lemma dual_cont (ha : 0 < η) (s t : ℝ) : ContinuousOn (dual s t) (Icc (η^2) s) := by
  unfold dual rise
  exact ContinuousOn.div (by fun_prop) continuousOn_id
    (fun _ hx => ((pow_pos ha 2).trans_le hx.1).ne')

lemma dual_decomp (hp : 0 < s) (hx : 0 < x) (hx' : x ≤ s) (t : ℝ) :
    dual s t x = x⁻¹-2*t*slope s x+t^2*curve s x := by
  rw [dual,div_eq_iff hx.ne']
  linear_combination 2*t*(slope_eq hp hx')-t^2*(curve_eq hp hx') -
    inv_mul_cancel₀ hx.ne'

lemma reciprocal_int {a : ℝ} (ha : 0 < a) (hs : a ≤ s) :
    (∫ x in Icc a s,x⁻¹) = log s-log a := by
  have hd (t : ℝ) (ht : t ∈ uIcc a s) : HasDerivAt log t⁻¹ t := by
    rw [uIcc_of_le hs] at ht
    exact Real.hasDerivAt_log (ha.trans_le ht.1).ne'
  have hc : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a s) :=
    continuousOn_id.inv₀ (fun _ ht => (ha.trans_le ht.1).ne')
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hs,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr hc.integrableOn_Icc)]

end
end XorOpenProblems.Ladder
