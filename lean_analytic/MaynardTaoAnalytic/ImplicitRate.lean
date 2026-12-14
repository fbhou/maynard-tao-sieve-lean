module

public import MaynardTaoAnalytic.NormRate
public import MaynardTaoAnalytic.EnergyMarginals
public import MaynardTaoAnalytic.SharpImplicitLower

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The upper half of the implicit formula with the paper's
dimension-free error. There is no lower bound on a positive weight. -/
open Topology Asymptotics

lemma remainder_compare {x y : ℝ} (hy : 1 ≤ log y) (hy0 : 0 < y)
    (hx : y/2 ≤ x) (hx' : x ≤ 2*y) : remainder x ≤ 4*remainder y := by
  have hx0 : 0 < x := (half_pos hy0).trans_le hx
  have h₁ := log_le_log hx0 hx'
  rw [log_mul (by norm_num) hy0.ne'] at h₁
  have hb : log x ≤ 2*log y := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  unfold remainder
  refine (div_le_div₀ (show 0 ≤ 2*log y by linarith) hb (half_pos hy0) hx).trans_eq ?_
  ring

lemma rounded_excess_rate :
    ∀ᶠ τ : ℝ in atTop, roundingExcess τ ≤ 704006 * remainder τ := by
  let N (τ : ℝ) := ⌊exp (τ-sieveConstant)⌋₊
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp
    (tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-sieveConstant) tendsto_id))
  filter_upwards [hn.eventually norm_rate,hn.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (10^6:ℝ)] with τ h hN ht
  have hτ : 0 < τ := by linarith
  have h₀ : 1 ≤ (N τ:ℝ) := by exact_mod_cast hN
  have h₁ := Nat.floor_le (exp_pos (τ-sieveConstant)).le
  have h₂ := Nat.lt_floor_add_one (exp (τ-sieveConstant))
  change (N τ : ℝ) ≤ exp (τ-sieveConstant) at h₁
  change exp (τ-sieveConstant) < (N τ:ℝ)+1 at h₂
  have hc₁ := sieveConstant_spec.1.2
  have hc₂ : -1 ≤ sieveConstant := by
    linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds]
  have hx0 : 0 < (N τ:ℝ) := by linarith
  have hlow : τ/2 ≤ log (N τ) := by
    have hx := log_le_log (exp_pos (τ-sieveConstant))
      (show exp (τ-sieveConstant) ≤ 2*(N τ:ℝ) by linarith)
    rw [log_exp,log_mul (by norm_num) hx0.ne'] at hx
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hhigh := log_le_log hx0 h₁
  rw [log_exp] at hhigh
  have hlog := (log_small ht).1
  have hcomp := remainder_compare hlog hτ hlow (by linarith)
  have hm : 0 ≤ remainder τ := div_nonneg (by linarith) hτ.le
  have hNorm : max 0 (Mk_val (N τ)-τ) ≤ 704004 * remainder τ := by
    exact max_le (by positivity) (by linarith [h.2])
  have hs : τ ≤ √((N τ:ℝ)+1) := by
    refine le_sqrt_of_sq_le ?_
    have hpow := pow_le_pow_right₀ (show 1 ≤ τ by linarith) (show 2 ≤ 7 by norm_num)
    exact (hpow.trans (large_zone ht).2.1).trans ((exp_le_exp.mpr (by linarith)).trans h₂.le)
  have hu : 2/√((N τ:ℝ)+1) ≤ 2*remainder τ := by
    unfold remainder;rw [← mul_div_assoc]
    exact div_le_div₀ (by linarith) (by linarith) hτ hs
  change max 0 (Mk_val (N τ)-τ) + 2/√((N τ:ℝ)+1) ≤ _
  linarith

lemma exponential_remainder {τ : ℝ} (ht : 10^6 ≤ τ) :
    exp (-τ/4) ≤ 4*remainder τ := by
  have hτ : 0 < τ := by linarith
  rw [neg_div,exp_neg,remainder,← mul_div_assoc,← one_div]
  refine le_trans (b := 1/(τ/4)) (one_div_le_one_div_of_le (by positivity) ?_) ?_
  · linarith [add_one_le_exp (τ/4)]
  rw [div_le_div_iff₀ (by positivity) hτ]
  linarith [mul_le_mul_of_nonneg_left (log_small ht).1 hτ.le]

theorem uniform_sharp_implicit :
    ∀ᶠ τ : ℝ in atTop, ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, 0 < u i) → (∀ i, u i ≤ 1) →
      (∃ i,u i = 1) → (∑ i, exp (-τ/u i)) = exp (-sieveConstant) →
      τ - 2000 * √(∑ i, exp (-(2*τ)/u i)) ≤ M_var_any u ∧
      M_var_any u ≤ τ + 704006*log τ/τ := by
  filter_upwards [eventually_ge_atTop (256:ℝ),rounded_excess_rate] with τ hτ h
  intro k u hu hu1 hm he
  have h' : M_var_any u - τ ≤ roundingExcess τ := (implicit_two_sided hu hu1 hτ he).2
  refine ⟨implicit_lower_sharp hu hu1 hm hτ he,?_⟩
  unfold remainder at h
  rw [mul_div_assoc];linarith

theorem uniform_absolute_rate :
    ∀ᶠ τ : ℝ in atTop, ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, 0 < u i) → (∀ i, u i ≤ 1) →
      (∑ i, exp (-τ/u i)) = exp (-sieveConstant) →
      |M_var_any u - τ| ≤ 704006 * remainder τ := by
  filter_upwards [eventually_ge_atTop (10^6:ℝ),rounded_excess_rate] with τ hτ h
  intro k u hu hu1 he
  obtain ⟨hl,hu'⟩ := implicit_two_sided hu hu1 (by linarith : 256 ≤ τ) he
  have ha := exponential_remainder hτ
  exact abs_le.mpr ⟨by linarith [exp_pos (-τ/4)],hu'.trans h⟩

theorem energy_error_rate :
    ∀ᶠ τ : ℝ in atTop, energyError τ ≤ 6400000 * remainder τ := by
  filter_upwards [eventually_ge_atTop (10^6:ℝ), (tendsto_id.atTop_div_const
    (by norm_num : (0:ℝ)<3)).eventually rounded_excess_rate] with τ ht hh
  have ht0 : 0 < τ := by linarith
  have hl := log_le_log (by positivity : 0 < τ/3) (by linarith : τ/3 ≤ τ)
  have h₁ : remainder (τ/3) ≤ 3*remainder τ := by
    unfold remainder
    refine (div_le_div_of_nonneg_right hl (by positivity : 0 ≤ τ/3)).trans_eq ?_
    ring
  have h₂ : 0 ≤ remainder τ := div_nonneg (log_nonneg (by linarith)) ht0.le
  change roundingExcess (τ/3) ≤ 704006 * remainder (τ/3) at hh
  unfold energyError
  linarith [exponential_remainder ht]

theorem entropy_rate :
    ∀ᶠ τ : ℝ in atTop, ∀ {k : ℕ} {u : Fin (k+1) → ℝ},
      (∀ i, 0 < u i) → (∀ i, u i ≤ 1) →
      (∑ i, exp (-τ/u i)) = exp (-sieveConstant) →
      ∀ f : L2Simplex (k+1), ‖f‖ = 1 → 0 < ⟪f,A_u u f⟫ →
      let ε := M_var u - ⟪f,A_u u f⟫
      let a := fun i => exp (sieveConstant-τ/u i)
      let r := fun i => u i^2*J_func i f/τ
      let m := ∑ i,r i
      let p := fun i => r i/m
      0 < m ∧ (∑ i,a i) = 1 ∧ (∑ i,p i) = 1 ∧
      m*(∑ i,p i * log (p i/a i)) ≤ 2*ε + 12800000*remainder τ ∧
      (∑ i,|r i-m*a i|)^2 ≤ 8*m*(ε+6400000*remainder τ) := by
  filter_upwards [eventually_ge_atTop (256:ℝ),energy_error_rate] with τ ht he
  intro k u hu hu1 hm f hf hq ε a r m p
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := energy_relative_entropy hu hu1 ht hm hf hq
  refine ⟨h₁,h₂,h₃,h₄.trans (by unfold ε;linarith),h₅.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_right he _) (mul_nonneg (by norm_num) h₁.le)

end
end MaynardTaoAnalytic.Rates
