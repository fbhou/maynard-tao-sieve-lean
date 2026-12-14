module

public import MaynardTaoAnalytic.PowerSlopes

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Weighted energies for powers of the joint size. The estimates are
valid for signed eigenvectors and do not depend on the number of weights. -/
open Finset
variable {n : ℕ}

def moment (p : ℕ) (f : L2Simplex n) := E f (fun x => W x^p)
def slackMix (p : ℕ) (f : L2Simplex n) := E f (fun x => slack x * W x^p)
def cost (p : ℕ) (u : Fin (n+1) → ℝ) (f : L2Simplex (n+1)) :=
  ∑ i,u i * ab f (A_op i f) (fun x => x i * W x^p)
def output (p : ℕ) (u : Fin (n+1) → ℝ) (f : L2Simplex (n+1)) :=
  ∑ i,u i * moment p (A_op i f)

lemma moment_pos (p : ℕ) (f : L2Simplex n) : 0 ≤ moment p f := (W_test.pow p).pos f
lemma slackMix_pos (p : ℕ) (f : L2Simplex n) : 0 ≤ slackMix p f :=
  (slack_test.mul (W_test.pow p)).pos f

lemma moment_zero (f : L2Simplex n) : moment 0 f = ‖f‖^2 := by
  rw [moment,E,← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [pow_zero,one_mul,Real.inner_apply,sq]

lemma slack_young (p : ℕ) (t : ℝ) (f : L2Simplex n) :
    2*t*slackMix p f ≤ moment p f + t^2 * moment (p+1) f := by
  have h₁ := (W_test.pow p).ev_int f
  have h₂ := (W_test.pow (p+1)).ev_int f
  have h₃ := (slack_test.mul (W_test.pow p)).ev_int f
  unfold slackMix moment E
  rw [← integral_const_mul,← integral_const_mul,← integral_add h₁ (h₂.const_mul _)]
  refine integral_mono_ae (h₃.const_mul _) (h₁.add (h₂.const_mul _)) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
  have hw := (W_test.range x hx).1
  have he : 2*t*slack x ≤ 1+t^2*W x := by
    linarith [sq_nonneg (1-t*slack x),mul_le_mul_of_nonneg_left (sq_slack x) (sq_nonneg t)]
  rw [pow_succ (W x) p]
  linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ W x^p * (f x)^2 by positivity)]

variable {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q : ℝ}

lemma cost_pos (hu : ∀ i,0 ≤ u i) (p : ℕ) (f : L2Simplex (n+1)) : 0 ≤ cost p u f :=
  sum_nonneg fun i _ => mul_nonneg (hu i) (((coord_test i).mul (W_test.pow p)).ab_pos f (A_op i f))

lemma output_pos (hu : ∀ i,0 ≤ u i) (p : ℕ) (f : L2Simplex (n+1)) : 0 ≤ output p u f :=
  sum_nonneg fun i _ => mul_nonneg (hu i) (moment_pos _ _)

lemma cost_young (hu : ∀ i,0 ≤ u i) (hu1 : ∀ i,u i ≤ 1) (p : ℕ) (t : ℝ)
    (f : L2Simplex (n+1)) :
    2*t*cost p u f ≤ t^2*moment (p+1) f + output p u f := by
  let V (i : Fin (n+1)) (x : Vec (n+1)) := (x i)^2*W x^p
  have hV (i) : Test (V i) := ((coord_test i).pow 2).mul (W_test.pow p)
  have hi (i : Fin (n+1)) :
      2*t*(u i * ab f (A_op i f) (fun x => x i * W x^p)) ≤
        t^2 * E f (V i) + u i * moment p (A_op i f) := by
    let g := A_op i f
    have h₁ := ((coord_test i).mul (W_test.pow p)).ab_int f g
    have h₂ := (hV i).ev_int f
    have h₃ := (W_test.pow p).ev_int g
    rw [mul_left_comm,ab,moment,E,E,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_const_mul,← integral_add (h₂.const_mul _) (h₃.const_mul _)]
    refine integral_mono_ae ((h₁.const_mul _).const_mul _) ((h₂.const_mul _).add
      (h₃.const_mul _)) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    have hw := (W_test.range x hx).1
    have hs := mul_nonneg (show 0 ≤ u i*W x^p from mul_nonneg (hu i) (by positivity))
      (sq_nonneg (t*x i * |f x| - |g x|))
    have h' := mul_le_of_le_one_left (show 0 ≤ t^2 * (x i)^2*W x^p*(f x)^2 by positivity) (hu1 i)
    change u i*(2*t*(x i*W x^p * |f x*g x|)) ≤ t^2*(V i x*(f x)^2)+u i*(W x^p*(g x)^2)
    simp only [sub_sq,mul_pow,sq_abs] at hs
    rw [abs_mul];unfold V
    linarith
  have ht : ∑ i,E f (V i) ≤ moment (p+1) f := by
    have h (i) (_ : i ∈ univ) := (hV i).ev_int f
    unfold moment E
    rw [← integral_finsetSum _ h]
    refine integral_mono_ae (integrable_finsetSum _ h) ((W_test.pow (p+1)).ev_int f) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    have hw := (W_test.range x hx).1
    simp only [V,← Finset.sum_mul,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (z_W x) (pow_nonneg hw p)).trans_eq (mul_comm _ _)) (sq_nonneg _)
  have hb := sum_le_sum (s:=univ) (fun i _ => hi i)
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum] at hb
  exact hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) _)

end
end MaynardTaoAnalytic.Moments
