module

public import MaynardTaoAnalytic.TrialWindows

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scalar integral bounds for the three intervals. -/
open Set
variable {m D T K d r s E : ℝ}

lemma assemble_int {f g h : ℝ → ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1)
    (hf : IntegrableOn f (Icc 0 r)) (hg : IntegrableOn g (Icc r 1))
    (hh : IntegrableOn h (Icc r s)) :
    IntegrableOn (assemble r s f g h) (Icc 0 1) ∧
      (∫ y in Icc (0:ℝ) 1,assemble r s f g h y) =
        (∫ y in Icc (0:ℝ) r,f y) + (∫ y in Icc r 1,g y) + ∫ y in Icc r s,h y := by
  have h₁ := (hf.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico
  have h₂ := hg.integrable_indicator measurableSet_Icc
  have h₃ := hh.integrable_indicator measurableSet_Icc
  have ha : Ico (0:ℝ) r ⊆ Icc 0 1 := fun _ ht => ⟨ht.1,ht.2.le.trans (hrs.trans hs)⟩
  have hb : Icc r 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hr
  have hc : Icc r s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hr hs
  refine ⟨(plusInt (plusInt h₁ h₂) h₃).integrableOn,?_⟩
  unfold assemble
  rw [integral_add (plusInt h₁.integrableOn h₂.integrableOn) h₃.integrableOn,
    integral_add h₁.integrableOn h₂.integrableOn,setIntegral_indicator measurableSet_Ico,
    setIntegral_indicator measurableSet_Icc,setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr ha,inter_eq_right.mpr hb,inter_eq_right.mpr hc,
    setIntegral_congr_set Ico_ae_eq_Icc]

lemma inner_int (ht : 0 < T) (hd : 0 < d) (D r : ℝ) :
    IntegrableOn (innerFn T D d) (Icc 0 r) :=
  minusInt (w_cont ht hd le_rfl).integrableOn_Icc
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

lemma inner_lower (hm : 0 < m) (hD : 0 < D) (ht : T = m+D) (hd : 0 < d) (hk : 0 < K) :
    (log (D/d)-log K)/T - 2/(m*K) ≤ ∫ y in Icc (0:ℝ) (lo m D K),innerFn T D d y := by
  have ht0 : 0 < T := by linarith
  have hr := lo_pos hm hD hk
  have he : log (D/d)-log K ≤ ell T d (lo m D K) := by
    rw [← log_div (by positivity) hk.ne',ell]
    apply log_le_log (by positivity)
    unfold lo
    field_simp
    nlinarith [mul_pos hm hd,mul_pos (mul_pos hm hd) hk]
  unfold innerFn
  rw [integral_sub (w_cont ht0 hd le_rfl).integrableOn_Icc
    (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    w_int_zero ht0 hd hr.le,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal hr.le]
  apply sub_le_sub (div_le_div_of_nonneg_right he ht0.le)
  unfold lo
  apply le_of_eq;field_simp

lemma mid_int (hm : 0 < m) (hD : 0 < D) (hr : 0 < r) (s E : ℝ) :
    IntegrableOn (midFn m D E) (Icc r s) :=
  minusInt ((kernel_cont hm hD hr).integrableOn_Icc.integrable.div_const _)
    (((rec_cont hm hr).integrableOn_Icc.integrable.const_mul _).mul_const _)

lemma rec_int (m : ℝ) (hr : 0 < r) (hrs : r ≤ s) :
    (∫ t in Icc r s,1/(m*t)) = (log s - log r)/m := by
  have he : (fun t : ℝ => 1/(m*t)) = fun t => t⁻¹/m := by ext t;ring
  rw [he,integral_div,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hrs,
    integral_inv_of_pos hr (hr.trans_le hrs),Real.log_div (hr.trans_le hrs).ne' hr.ne']

lemma middle_int (hm : 0 < m) (hD : 0 < D) (hk : 1 ≤ K) (E : ℝ) :
    (∫ y in Icc (lo m D K) (hi m D K),midFn m D E y) =
      (midVal K - 4*log K*E)/m := by
  have hk0 : 0 < K := by linarith
  have hl := lo_pos hm hD hk0
  have hu := lo_hi hm hD hk
  have h : log (hi m D K)-log (lo m D K) = 2*log K := by
    rw [← Real.log_div (hl.trans_le hu).ne' hl.ne',show hi m D K/lo m D K = K^2 by
      unfold hi lo;field_simp,Real.log_pow];norm_num
  unfold midFn
  rw [integral_sub ((kernel_cont hm hD hl).integrableOn_Icc.integrable.div_const _)
    (((rec_cont hm hl).integrableOn_Icc.integrable.const_mul _).mul_const _),integral_div,
    kernel_int hm hD hk,integral_mul_const,integral_const_mul,rec_int m hl hu,h]
  ring

end
end MaynardTaoAnalytic.Relative

