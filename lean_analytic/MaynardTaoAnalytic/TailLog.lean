module

public import MaynardTaoAnalytic.TailDual

@[expose] public section

namespace MaynardTaoAnalytic.Append
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact scalar evaluation of the section comparison. -/
open Set
variable {m T L α C : ℝ}

lemma int_den (hm : 0 < m) (ht : m < T) :
    (∫ t in Icc (0:ℝ) 1, (denom T m t)⁻¹) = (log T - log (T-m)) / m := by
  have hd := sub_pos.mpr ht
  have hT := hm.trans ht
  have he : denom T m = fun t => T-m+m*t := by ext;unfold denom;ring
  rw [he,integral_Icc_eq_integral_Ioc,← setIntegral_congr_set Ioo_ae_eq_Ioc,
    integral_inv_add_mul_Ioo hd hm,show 1+m/(T-m) = T/(T-m) by field_simp;ring,
    Real.log_div hT.ne' hd.ne']

lemma int_den_sq (hm : 0 ≤ m) (ht : m < T) :
    (∫ t in Icc (0:ℝ) 1, (denom T m t)⁻¹ ^ 2) = (T*(T-m))⁻¹ := by
  rw [← (coeff_sq hm ht).2,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases h : t ∈ Icc (0:ℝ) 1 <;> simp [coeff,h]

lemma den_int (hm : 0 ≤ m) (ht : m < T) :
    IntegrableOn (fun t => (denom T m t)⁻¹) (Icc 0 1) :=
  ((nice_den _ _).cont.inv₀ fun _ h => (den_pos hm ht h).ne').integrableOn_Icc

def tilt (T m L t : ℝ) := denom T m t / denom L m t

lemma tilt_le (hm : 0 ≤ m) (ht : m < T) (ha : 0 < α) (ha1 : α ≤ 1)
    (hl : L = m + α*(T-m)) {t : ℝ} (hx : t ∈ Icc (0:ℝ) 1) :
    tilt T m L t ^ 2 ≤ (1/α)^2 := by
  have hlm : m < L := by rw [hl]; linarith [mul_pos ha (sub_pos.mpr ht)]
  have hl0 := den_pos hm hlm hx
  refine pow_le_pow_left₀ (div_nonneg (den_pos hm ht hx).le hl0.le) ?_ _
  rw [div_le_div_iff₀ hl0 ha]
  unfold denom
  rw [hl]
  nlinarith only [mul_nonneg (mul_nonneg hm hx.1) (sub_nonneg.mpr ha1)]

lemma tilt_integral (hm : 0 < m) (ht : m < T) (hl : m < L) :
    (∫ t in Icc (0:ℝ) 1, ((T-L)*(C - tilt T m L t ^ 2) / denom T m t +
      (tilt T m L t - 1)^2) / denom T m t) =
      (T-L)*C*(T*(T-m))⁻¹ - ((log L-log (L-m))/m - (log T-log (T-m))/m) := by
  have he : EqOn (fun t => ((T-L)*(C - tilt T m L t ^ 2) / denom T m t +
      (tilt T m L t - 1)^2) / denom T m t)
      (fun t => (T-L)*C*((denom T m t)⁻¹ ^ 2) - ((denom L m t)⁻¹-(denom T m t)⁻¹)) (Icc 0 1) := by
    intro t hx
    have ht' := den_pos hm.le ht hx
    have hl' := den_pos hm.le hl hx
    dsimp only [tilt]
    field_simp
    unfold denom;ring
  have hd : IntegrableOn (fun t => (denom L m t)⁻¹ - (denom T m t)⁻¹) (Icc 0 1) :=
    (den_int hm.le hl).sub (den_int hm.le ht)
  have hs : ContinuousOn (fun t => (denom T m t)⁻¹ ^ 2) (Icc 0 1) := ((nice_den _ _).cont.inv₀ fun _ h => (den_pos hm.le ht h).ne').pow 2
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_sub (hs.integrableOn_Icc.integrable.const_mul _)
    hd,integral_const_mul,int_den_sq hm.le ht,
    integral_sub (den_int hm.le hl) (den_int hm.le ht),int_den hm hl,int_den hm ht]

lemma tilt_log (hm : 0 < m) (ht : m < T) (ha : 0 < α)
    (hl : L = m + α*(T-m)) :
    - log α - (T-m)/m ≤ m * ((log L-log (L-m))/m - (log T-log (T-m))/m) := by
  have hd := sub_pos.mpr ht
  have hlm : m < L := by rw [hl]; linarith [mul_pos ha hd]
  have hl' := hm.trans hlm
  have ht' := hm.trans ht
  have hs := Real.log_le_sub_one_of_pos (div_pos ht' hl')
  rw [Real.log_div ht'.ne' hl'.ne'] at hs
  have hq : T/L ≤ T/m := div_le_div_of_nonneg_left ht'.le hm hlm.le
  rw [show L-m = α*(T-m) by linarith, Real.log_mul ha.ne' hd.ne',mul_sub,mul_div_cancel₀ _ hm.ne',
    mul_div_cancel₀ _ hm.ne',sub_div,div_self hm.ne']
  linarith

end
end MaynardTaoAnalytic.Append

