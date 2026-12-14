module

public import MaynardTaoAnalytic.RowPrimitives
public import MaynardTaoAnalytic.ShiftRows

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integration of two shifted reciprocal profiles. -/
open Set
variable {m D T y K : ℝ}

lemma ell_le (hm : 0 < m) (hd : 0 < D) (hy : 0 ≤ y) :
    ell m D y ≤ m*y/D := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (D+m*y)/D by positivity)
  rw [add_div,div_self hd.ne'] at h
  rw [ell,add_div,div_self hd.ne'];linarith

lemma ell_shift (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) (hy : 0 ≤ y) :
    ell m D (1+y) - ell m D 1 = ell m T y := by
  have ht0 : 0 < T := by linarith
  unfold ell
  rw [← log_div (by positivity) (by positivity)]
  congr 1
  rw [ht];field_simp;ring

lemma w_product (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) (hy : 0 < y) :
    (∫ t in Icc (0:ℝ) 1,w m D t*w m D (t+y)) =
      (ell m D y - ell m T y)/(m^2*y) := by
  have he : EqOn (fun t => w m D t*w m D (t+y))
      (fun t => (w m D t-w m D (t+y))/(m*y)) (Icc 0 1) := by
    intro t h
    have h₀ := h.1
    unfold w;field_simp;ring
  have hc : ContinuousOn (fun t => w m D (t+y)) (Icc (0:ℝ) 1) :=
    (w_cont hm hd hy.le (b:=1+y)).comp (f:=fun t => t+y) (by fun_prop)
      (fun _ h => ⟨le_add_of_nonneg_left h.1,add_le_add_left h.2 _⟩)
  rw [setIntegral_congr_fun measurableSet_Icc he,integral_div,
    integral_sub (w_cont hm hd le_rfl).integrableOn_Icc hc.integrableOn_Icc,
    trans_int _ zero_le_one,zero_add,w_int_zero hm hd zero_le_one,
    w_int hm hd hy.le (by linarith : y ≤ 1+y),← ell_shift hm hd ht hy.le]
  ring

lemma ell_add_le (hm : 0 < m) (hd : 0 < D) (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    ell m D (t+y) ≤ ell m D t + m*y/D := by
  refine le_trans ?_ (add_le_add (le_refl _) (ell_le hm hd hy))
  unfold ell
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (by positivity)
  field_simp; nlinarith only [mul_nonneg (sq_nonneg m) (mul_nonneg ht hy)]

lemma w_sq_short (hm : 0 < m) (hy : 0 < y) (hy1 : y ≤ 1) :
    (∫ t in Icc y 1,(1/(m*t))^2) ≤ 1/(m^2*y) := by
  have hi (t : ℝ) (h : t ∈ Icc y 1) :
      HasDerivAt (fun x => -(1/(m^2*x))) ((1/(m*t))^2) t := by
    have ht := hy.trans_le h.1
    have hd' : HasDerivAt (fun x => m^2*x) (m^2) t := by
      simpa using (hasDerivAt_id t).const_mul (m^2)
    convert (hd'.inv (by positivity)).neg using 1
    · ext; simp
    · field_simp
  have hc : ContinuousOn (fun t => (1/(m*t))^2) (Icc y 1) := by
    have h : ContinuousOn (fun t => 1/(m*t)) (Icc y 1) :=
      continuousOn_const.div (continuousOn_const.mul continuousOn_id)
        (fun t h => (mul_pos hm (hy.trans_le h.1)).ne')
    exact h.pow _
  rw [primitive hy1 hi hc]
  have h : 0 ≤ 1/(m^2*1) := by positivity
  linarith

end
end MaynardTaoAnalytic.Relative

