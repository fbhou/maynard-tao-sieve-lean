module

public import MaynardTaoAnalytic.CapEndpoints

@[expose] public section

/-! Paper III, Certificate C. A cubic exponential minorant is enough to give
the first fiber a strict margin over the entire range of reciprocal caps. -/
namespace MaynardTaoAnalytic
open Real Finset

private lemma log_residual_bound {y : ℝ} (hy : 0 < y) (hy' : y ≤ 3/4) :
    (1 - 2*y/3) * (log (1 / (1-y)) / y) ≤ 1-y/100 := by
  let D := 1 - 2*y/3
  let x := y*(1-y/100)/D
  have hD : 0 < D := by unfold D; linarith
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hy.le (by linarith)) hD.le
  have hpoly : 0 ≤ 9*y^5 - 909*y^4 + 148200*y^3 + 672700*y^2 - 11280000*y + 8460000 := by
    linarith [show 0 ≤ 9*y^5 by positivity, sq_nonneg y,
      mul_nonneg (show 0 ≤ 148200-909*y by linarith) (show 0 ≤ y^3 by positivity)]
  have he : ((1-y) * (1+x+x^2/2+x^3/6) - 1) * D^3 =
      y^2*(9*y^5-909*y^4+148200*y^3+672700*y^2-11280000*y+8460000)/54000000 := by
    unfold x
    field_simp
    unfold D
    ring
  have hle : 1/(1-y) ≤ exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have hp : 0 ≤ ((1-y) * (1+x+x^2/2+x^3/6) - 1) * D^3 := by rw [he]; positivity
    have h₁ := nonneg_of_mul_nonneg_left hp (pow_pos hD 3)
    rw [div_le_iff₀ (by linarith : 0 < 1-y)]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-y by linarith)]
  have h := (log_le_iff_le_exp (by exact div_pos one_pos (by linarith : 0 < 1-y))).mpr hle
  unfold x at h
  rw [le_div_iff₀ hD] at h
  rw [← mul_div_assoc, div_le_iff₀ hy]
  unfold D at h; linarith

/-- The sole numerical endpoint test left for m is the second logarithmic
coefficient. It uses an upper bound U for the s-dimensional norm. -/
theorem residual_endpoint_of_log {m U : ℝ} (hm : 8 ≤ m)
    (s : ℕ) (hU : Mk_val s ≤ U)
    (he : 4*U*log (m/6) ≤ (m-6)*(1 - (1/10^6)*(4/m))) :
    M_var ![1-4/m, (4/m)*Mk_val s] ≤ 1 - (1/10^6)*(4/m) := by
  have hm0 : 0 < m := by linarith
  have hy : 0 < 6/m := by positivity
  have hy' : 6/m ≤ 3/4 := by rw [div_le_iff₀ hm0]; linarith
  have hd : 4/m ≤ 1/2 := by rw [div_le_iff₀ hm0]; linarith
  refine M_var_two_le_of_fiber (s := 1-6/m) (by linarith)
    (mul_nonneg (by positivity) (Mk_val_nonneg s)) (by linarith)
    (by linarith) (by linarith) ?_ ?_
  · rw [sub_sub_cancel, show 1-4/m = 1-2*(6/m)/3 by ring]
    exact (log_residual_bound hy hy').trans (by field_simp; linarith)
  · rw [sub_sub_cancel, one_div, inv_div]
    have hh : 4 * Mk_val s * log (m/6) ≤ (m-6)*(1-(1/10^6)*(4/m)) := by
      refine le_trans ?_ he
      exact mul_le_mul_of_nonneg_right (by linarith)
        (log_nonneg (by rw [one_le_div (by norm_num : (0:ℝ)<6)]; linarith))
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1-6/m)]
    apply le_of_mul_le_mul_right _ hm0
    rw [show 4/m * Mk_val s * log (m/6) * m = 4 * Mk_val s * log (m/6) by field_simp,
      mul_assoc (1 - (1/10^6)*(4/m)), show (1-6/m)*m = m-6 by field_simp, mul_comm (1 - (1/10^6)*(4/m))]
    exact hh

end MaynardTaoAnalytic
