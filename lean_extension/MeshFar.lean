module

public import MeshWide

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The unbounded tail in the slack. The interval t ≤ 1 is harmless
because every active value in the last part of the table is nonnegative. -/
variable {h b c : Tab} {s p t : ℝ}

lemma tail_fee (g : Guard h b c) (hp : 0 ≤ p) (s : ℝ) (ht : 1 ≤ t) :
    -(14/11)/t^3 ≤ term (test h) s p t := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hh := pow_pos ht' 3
  let z := test h (s-t^2) (p+t^3)
  have hz : -(56/100) ≤ (p+t^3)*z := (test_product g _ (add_nonneg hp hh.le)).1
  have hi : -(56/100) ≤ t^3*z := by
    rcases le_total z 0 with ha|ha
    · exact hz.trans (mul_le_mul_of_nonpos_right (le_add_of_nonneg_left hp) ha)
    linarith only [mul_nonneg hh.le ha]
  have hv : 11/25 ≤ 1+t*z := by
    rcases le_total z 0 with ha|ha
    · have hx := mul_le_mul_of_nonpos_right (le_self_pow₀ ht (by decide : (3:ℕ)≠0)) ha
      linarith only [hx,hi]
    linarith only [mul_nonneg ht'.le ha]
  change -(14/11)/t^3 ≤ z/(1+t*z)
  rw [div_le_div_iff₀ hh (by linarith only [hv])]
  linarith only [hv,hi]

lemma split_Icc {a b c : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : ContinuousOn f (Icc a c)) :
    (∫ t in Icc a c,f t) = (∫ t in Icc a b,f t)+∫ t in Icc b c,f t := by
  have h₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((hf.mono (Icc_subset_Icc le_rfl hbc)).integrableOn_Icc (μ:=volume))
  have h₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr
    ((hf.mono (Icc_subset_Icc hab le_rfl)).integrableOn_Icc (μ:=volume))
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (hab.trans hbc),←intervalIntegral.integral_of_le hab,
    ←intervalIntegral.integral_of_le hbc,intervalIntegral.integral_add_adjacent_intervals h₁ h₂]

lemma tail_integrated (ht : 1 ≤ t) :
    -(7/11) ≤ ∫ z in Icc 1 t,-(14/11)/z^3 := by
  let f (z : ℝ) := (7/11)/z^2
  have hd (z : ℝ) (hz : z ∈ uIcc 1 t) : HasDerivAt f (-(14/11)/z^3) z := by
    rw [uIcc_of_le ht] at hz
    have hp := zero_lt_one.trans_le hz.1
    convert (hasDerivAt_const z (7/11:ℝ)).div (hasDerivAt_pow 2 z)
      (by change z^2 ≠ 0;positivity) using 1
    norm_num
    field_simp
    ring
  have hc : ContinuousOn (fun z => -(14/11)/z^3) (Icc 1 t) :=
    continuousOn_const.div (by fun_prop)
      (fun _ hx => pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne')
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr hc.integrableOn_Icc)]
  have hh : 0 ≤ f t := by unfold f;positivity
  rw [show f 1 = 7/11 by unfold f;norm_num]
  linarith only [hh]

lemma price_far (g : Guard h b c) (hs : 4 ≤ s) (hp : 0 ≤ p) :
    p*test h s p ≤ base s + integralPrice h s p := by
  have hs' : 0 ≤ s := by linarith
  have hh : 1 ≤ √s := (Real.le_sqrt zero_le_one hs').mpr (by linarith)
  have hf := (regular g).term_cont hs' hp
  have h₀ : 0 ≤ ∫ t in Icc (0:ℝ) 1,term (test h) s p t := by
    refine setIntegral_nonneg measurableSet_Icc (fun t ht => ?_)
    have hz := test_tail_nn g
      (show 3 ≤ s-t^2 by linarith only [hs,pow_le_one₀ ht.1 ht.2 (n:=2)]) (p+t^3)
    unfold term F
    exact div_nonneg hz (add_nonneg zero_le_one (mul_nonneg ht.1 hz))
  have hc : ContinuousOn (fun z => -(14/11)/z^3) (Icc 1 (√s)) :=
    continuousOn_const.div (by fun_prop)
      (fun _ hx => pow_ne_zero _ (zero_lt_one.trans_le hx.1).ne')
  have h₁ := (tail_integrated hh).trans (setIntegral_mono_on hc.integrableOn_Icc
    (hf.mono (Icc_subset_Icc zero_le_one le_rfl)).integrableOn_Icc measurableSet_Icc
      (fun _ ht => tail_fee g hp s ht.1))
  rw [test_end g hs,mul_zero,integralPrice,split_Icc zero_le_one hh hf]
  linarith only [h₀,h₁,base_large hs]

end
end XorOpenProblems.PriceTable
