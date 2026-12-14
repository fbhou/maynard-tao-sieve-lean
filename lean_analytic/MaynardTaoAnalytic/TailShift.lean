module

public import MaynardTaoAnalytic.RelativeUpper

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Moving the threshold of an entire tail. A single comparison at
one unit below M controls both the derivative and the preceding dimension. -/
open Finset
variable {n h : ℕ} {b : Fin h → ℝ} {A M L x t s : ℝ}

def sumAt (T : ℝ) (b : Fin h → ℝ) := ∑ i, exp (-T/b i)
def multiplier (A : ℝ) := exp (2*(A+2))

lemma sumAt_mono (hb : ∀ i,0 < b i) (hst : s ≤ t) :
    sumAt t b ≤ sumAt s b := sum_le_sum fun i _ =>
  exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hst) (hb i).le)

lemma sumAt_nonneg (T : ℝ) (b : Fin h → ℝ) : 0 ≤ sumAt T b :=
  sum_nonneg fun _ _ => (exp_pos _).le

lemma shifted_term (ht : 0 < t) (hL : 0 ≤ L) (hM : L/2 ≤ M-1) :
    exp (-(M-1)/t) ≤ multiplier A*exp (-M/t) + exp (-L*(A+2)) := by
  rcases le_total (1/t) (2*(A+2)) with h|h
  · refine le_add_of_le_of_nonneg ?_ (exp_pos _).le
    rw [multiplier,← exp_add,exp_le_exp]
    simp only [div_eq_mul_inv] at *;linarith
  refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (exp_pos _).le) ?_
  apply exp_le_exp.mpr
  have hc := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ L/2)
  have hx := div_le_div_of_nonneg_right hM ht.le
  simp only [div_eq_mul_inv] at *
  linarith

lemma shifted_sum (hn : 0 < n) (hL : 4 ≤ log n) (hh : (h:ℝ) ≤ (n:ℝ)^A)
    (hb : ∀ i,0 < b i) :
    sumAt (Mk_val n - 1) b ≤ multiplier A * Q n b + 1/(n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by positivity
  have hc : log n/2 ≤ Mk_val n-1 := by linarith [log_prefix hn]
  have hw : (h:ℝ) * exp (-log n*(A+2)) ≤ 1/(n:ℝ)^2 := by
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    rw [Real.rpow_def_of_pos hn',← exp_add,show log n*A + -log n*(A+2) = -(2*log n) by ring,
      exp_neg,two_mul,exp_add,exp_log hn',one_div,pow_two]
  refine (sum_le_sum (s:=univ) (fun i _ => shifted_term (A:=A) (hb i) (by linarith : 0 ≤ log n) hc)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add le_rfl hw

lemma sum_move (b : Fin h → ℝ) (hx : 0 ≤ x) (M : ℝ) :
    sumAt M b - sumAt (M+x) b ≤ x * sumAt (M-1) b := by
  rw [sumAt,sumAt,sumAt,← sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have h₁ := mul_le_mul_of_nonneg_right (add_one_le_exp (-x/b i)) (exp_pos (-M/b i)).le
  rw [← exp_add,show -x/b i + -M/b i = -(M+x)/b i by ring] at h₁
  have h₂ : (1/b i)*exp (-M/b i) ≤ exp (-(M-1)/b i) := by
    rw [show -(M-1)/b i = 1/b i + -M/b i by ring,exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (1/b i)]) (exp_pos _).le
  have h₃ := mul_le_mul_of_nonneg_left h₂ hx
  simp only [div_eq_mul_inv] at *
  linarith

lemma prev_threshold (n : ℕ) : Mk_val (n+1)-1 ≤ Mk_val n := by
  have h := Mk_val_increment_le_inv n
  have hp : (1:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]
  linarith [div_le_self zero_le_one hp]

end
end MaynardTaoAnalytic.Relative

