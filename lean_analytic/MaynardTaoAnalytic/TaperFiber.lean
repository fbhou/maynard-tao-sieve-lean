module

public import MaynardTaoAnalytic.SectionLimit

public import MaynardTaoAnalytic.WindowMoments

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A scalar inequality for the tapered marginal on one fiber. -/
open Set
variable {N T m k α : ℝ}

lemma gain_minorant (hN : 0 < N) (hT : 0 < T) (hm : 0 ≤ m) (ht : m < T)
    (hd : T-m ≤ 1/N) {t : ℝ} (ht0 : 0 ≤ t) :
    N * (1+N*T*t)⁻¹ ^ 3 ≤ (taper (N*T)).val t * (denom T m t)⁻¹ := by
  have hp := (sub_pos.mpr ht).trans_le (denom_lower hm ht0)
  have hu : denom T m t ≤ 1/N+T*t := by unfold denom; nlinarith
  rw [taper_eq (by positivity) ht0]
  have hr : N*denom T m t ≤ 1+N*T*t := by
    have h := mul_le_mul_of_nonneg_left hu hN.le
    rw [mul_add,mul_one_div,div_self hN.ne'] at h;linarith
  have ha : 0 < 1+N*T*t := by positivity
  field_simp
  linarith

lemma fiber_taper (hN : 0 < N) (hT : 0 < T) (hm : 0 ≤ m) (ht : m < T)
    (hd : T-m ≤ 1/N) (hk : 0 < k) (ha : 0 < α)
    {H : ℝ} (hH : 0 ≤ H) (F : ℝ → ℝ)
    (hF : IntegrableOn (fun t => (taper (N*T)).val t * F t) (Icc 0 (k/(N*T))) volume)
    (hE : IntegrableOn (fun t => (F t - (denom T m t)⁻¹ * H)^2)
      (Icc 0 (k/(N*T))) volume) :
    (1-α) * ((gain k/T)*H)^2 ≤
      (∫ t in Icc 0 (k/(N*T)), (taper (N*T)).val t * F t)^2 +
        (k/(N*T))/α * ∫ t in Icc 0 (k/(N*T)), (F t - (denom T m t)⁻¹ * H)^2 := by
  let b := N*T
  let d := k/b
  let z := gain k/T*H
  have hb : 0 < b := mul_pos hN hT
  have hd0 : 0 < d := div_pos hk hb
  have hz : 0 ≤ z := mul_nonneg (div_nonneg (gain_nonneg hk.le) hT.le) hH
  let A (t : ℝ) := (1+b*t)⁻¹ ^ 3
  have hi : IntegrableOn A (Icc 0 d) volume := by
    apply ContinuousOn.integrableOn_Icc
    unfold A
    exact ((show ContinuousOn (fun t => 1+b*t) (Icc 0 d) by fun_prop).inv₀
      (fun t ht => by have h := ht.1;positivity)).pow 3
  let W (t) := (taper b).val t * F t
  let E (t) := (F t - (denom T m t)⁻¹ * H)^2
  have hw : IntegrableOn W (Icc 0 d) volume := hF
  have he : IntegrableOn E (Icc 0 d) volume := hE
  have hc : IntegrableOn (fun _ => (α/d)*z^2) (Icc 0 d) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hsum : IntegrableOn (fun t => 2*z*W t + (α/d)*z^2) (Icc 0 d) volume :=
    (hw.const_mul _).add hc
  have hineq : (2*z*N*H)*(∫ t in Icc 0 d, A t) ≤
      2*z*(∫ t in Icc 0 d, W t) + (∫ _ in Icc 0 d, (α/d)*z^2) +
      (d/α)*(∫ t in Icc 0 d,E t) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (hw.const_mul _) hc,← integral_add hsum (he.const_mul _)]
    refine setIntegral_mono_on (hi.const_mul _) (hsum.add (he.const_mul _)) measurableSet_Icc
      fun t ht' => ?_
    let w := (taper b).val t
    let v := (denom T m t)⁻¹ * H
    have hs : (2*z*N*H)*A t ≤ 2*z*w*v := by
      have h : N*A t ≤ w*(denom T m t)⁻¹ := gain_minorant hN hT hm ht hd ht'.1
      unfold v;linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2*z*H by positivity)]
    have hwle : w^2 ≤ 1 := pow_le_one₀ ((taper b).pos t) ((taper b).le t)
    have hyp : 2*z*w*(v-F t) ≤ (α/d)*z^2 + (d/α)*(F t-v)^2 := by
      have hsq := sq_nonneg (α*z - d*w*(v-F t))
      have h₁ := mul_le_mul_of_nonneg_left hwle (show 0 ≤ d^2*(F t-v)^2 by positivity)
      field_simp
      linarith
    change _ ≤ 2*z*(w*F t) + (α/d)*z^2 + d/α*(F t-v)^2
    linarith
  have hmain : (2*z*N*H)*(∫ t in Icc 0 d,A t) = 2*z^2 := by
    unfold d A
    rw [taper_integral hb hk.le]
    unfold z b;field_simp
  have hv : (∫ _ in Icc 0 d, α/d*z^2) = α*z^2 := by
    rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hd0.le]
    field_simp
  rw [hmain,hv] at hineq
  change (1-α)*z^2 ≤ (∫ t in Icc 0 d, W t)^2 + d/α * ∫ t in Icc 0 d,E t
  linarith [sq_nonneg (z - ∫ t in Icc 0 d, W t)]

end
end MaynardTaoAnalytic.Fock
