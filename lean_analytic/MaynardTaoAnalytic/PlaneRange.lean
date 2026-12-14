module

public import MaynardTaoAnalytic.PlaneTensor
public import MaynardTaoAnalytic.LargeResidualCliqueBounds

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Small rational bounds for the planar eigenvalue and its
logarithmic decay rate. -/
open Set

lemma exp_lin_278 : Real.exp ((278:ℝ)/1000) < 1321/1000 := by
  refine exp_lt_of_bound (by norm_num) (by norm_num) 6 (by norm_num) ?_
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma exp_lin_279 : 1321/1000 < Real.exp ((279:ℝ)/1000) := by
  have h := Real.exp_bound (x:=(279:ℝ)/1000) (by norm_num) (by decide : 0 < 6)
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 279/1000)] at h
  have hh := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  linarith only [hh]

lemma plane_enclosure : 385/1000 ≤ plane ∧ plane ≤ 387/1000 := by
  have h := classical_A2_complete_spectrum
  let w := 1-1/Mk_val 2
  have hp : 1 < Mk_val 2 := h.2.2.1
  have he : w * exp w = exp (-1) := h.2.2.2.2.2.2.2.2
  have hw : w*exp w*exp 1=1 := by rw [he,← exp_add,neg_add_cancel,exp_zero]
  have hx : 278/1000 < w := by
    by_contra! hu
    have h₁ := (exp_le_exp.mpr hu).trans exp_lin_278.le
    have h₂ := mul_le_mul hu h₁ (exp_pos _).le (by norm_num)
    have h₃ := mul_le_mul h₂ Real.exp_one_lt_d9.le (exp_pos _).le (by norm_num)
    linarith only [hw,h₃]
  have hy : w < 279/1000 := by
    by_contra! hu
    have h₁ := exp_lin_279.le.trans (exp_le_exp.mpr hu)
    have h₂ := mul_le_mul hu h₁ (by norm_num) (by linarith)
    have h₄ := mul_le_mul h₂ Real.exp_one_gt_d9.le (by norm_num) (by linarith)
    linarith only [hw,h₄]
  unfold w at hx hy
  have hl : (721:ℝ)/1000 < 1/Mk_val 2 := by linarith
  have hu : 1/Mk_val 2 < (722:ℝ)/1000 := by linarith
  rw [lt_div_iff₀ (by linarith : 0 < Mk_val 2)] at hl
  rw [div_lt_iff₀ (by linarith : 0 < Mk_val 2)] at hu
  unfold plane
  constructor <;> linarith

theorem plane_log : 14/25 ≤ log (1+2*plane) := by
  have h : exp ((14:ℝ)/25) < 176/100 := by
    refine exp_lt_of_bound (by norm_num) (by norm_num) 6 (by norm_num) ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [le_log_iff_exp_le (by linarith [plane_enclosure.1])]
  linarith [plane_enclosure.1]

end
end MaynardTaoAnalytic.Low

