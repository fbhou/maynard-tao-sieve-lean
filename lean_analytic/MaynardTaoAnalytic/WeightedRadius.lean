module

public import MaynardTaoAnalytic.RadiusScore

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common allocation principle for all positive weights. The
nonlinear equation in the paper is only one choice of allocation. -/
open Set Topology
variable {n : ℕ} {a u : Vec (n+1)} {L H T : ℝ}

lemma box_bound (hu : ∀ i,0 ≤ u i) (ha : ∀ i,0 < a i) (hs : ∑ i,a i = 1)
    (hL : 0 < L) (ht : 0 ≤ T) (hb : ∀ i,T ≤ u i*((1-exp (-L))*truncE (a i) L)) :
    T ≤ M_var u := by
  apply bound_by_sections (trial_good ha L) u (radius_pos ha hL)
  intro x
  by_cases hx : x ∈ box (n+1) L
  · have he : 1+∑ i,x i = ∑ i,(a i+x i) := by rw [Finset.sum_add_distrib,hs]
    refine (mul_le_mul_of_nonneg_left (radius_cost a hx) ht).trans ?_
    rw [he,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (hb i)
      (mul_nonneg (weight_nonneg a x) (add_nonneg (ha i).le (hx.1 i)))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (section_lower ha hx i) (hu i))
    linarith only [h]
  simp only [section_off a hx,mul_zero,Finset.sum_const_zero,le_refl]

theorem weighted_radius (hu : ∀ i,0 ≤ u i) (ha : ∀ i,0 < a i) (hs : ∑ i,a i = 1)
    (ht : ∀ i,T ≤ u i*radiusE (a i)) : T ≤ M_var u := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := exists_between h
  have hh : ∀ᶠ L : ℝ in atTop,∀ i,v < u i*((1-exp (-L))*truncE (a i) L) := by
    rw [eventually_all]
    exact fun i => ((trunc_limit (ha i)).const_mul (u i)).eventually
      (Ioi_mem_nhds (hv'.trans_le (ht i)))
  obtain ⟨L,hL,hl⟩ := ((eventually_gt_atTop 0).and hh).exists
  exact hv.not_ge (box_bound hu ha hs hL ((M_var_nonneg u).trans hv.le) (fun i => (hl i).le))

/-- Weighted radius bound with Euler's constant as the loss. Total
exponential mass at least one is enough. -/
theorem radius_from_mass (hu : ∀ i,0 < u i) (huH : ∀ i,u i ≤ H)
    (ht : 1 ≤ ∑ i,exp (-T/u i)) :
    T-eulerMascheroniConstant*H ≤ M_var u := by
  let S := ∑ i,exp (-T/u i)
  let a := fun i => exp (-T/u i)/S
  have hS : 0 < S := zero_lt_one.trans_le ht
  have ha : ∀ i,0 < a i := fun i => div_pos (exp_pos _) hS
  have hs : ∑ i,a i = 1 := by
    unfold a;rw [← Finset.sum_div];exact div_self hS.ne'
  refine weighted_radius (fun i => (hu i).le) ha hs fun i => ?_
  have h := radiusE_ge_neg_gamma_sub_log (ha i)
  have he : log (a i) ≤ -T/u i :=
    (log_le_log (ha i) (div_le_self (exp_pos _).le ht)).trans_eq (log_exp _)
  have h₁ := mul_le_mul_of_nonneg_left he (hu i).le
  rw [mul_div_cancel₀ _ (hu i).ne'] at h₁
  linarith only [h₁,mul_le_mul_of_nonneg_left h (hu i).le,mul_le_mul_of_nonneg_left (huH i)
    (by linarith [Real.one_half_lt_eulerMascheroniConstant] : 0 ≤ eulerMascheroniConstant)]

theorem weighted_radius_loss (hu : ∀ i,0 < u i) (huH : ∀ i,u i ≤ H)
    (ht : 1 ≤ ∑ i,exp (-T/u i)) : T-H ≤ M_var u := by
  have hp := (hu 0).trans_le (huH 0)
  refine le_trans ?_ (radius_from_mass hu huH ht)
  linarith [mul_le_mul_of_nonneg_right Real.eulerMascheroniConstant_lt_two_thirds.le hp.le]

end
end MaynardTaoAnalytic.Radial

