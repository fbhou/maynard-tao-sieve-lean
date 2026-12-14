module

public import MaynardTaoAnalytic.RowEnvelope

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Three primitives for reciprocal profiles on nonnegative intervals. -/
open Set
variable {m D T a b : ℝ}

def ell (m D t : ℝ) := log ((D+m*t)/D)
def shape (m D : ℝ) := (Icc (0:ℝ) 1).indicator (w m D)

lemma shape_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : shape m D t = w m D t :=
  indicator_of_mem ht _

lemma w_cont (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) :
    ContinuousOn (w m D) (Icc a b) := by
  apply ContinuousOn.inv₀ (f:=fun t => D+m*t) (by fun_prop)
  intro t ht
  have h := ha.trans ht.1
  positivity

lemma shape_fn (hm : 0 < m) (hd : 0 < D) : BFn (shape m D) := by
  apply BFn.nice
  exact ⟨by unfold w;fun_prop,w_cont hm hd le_rfl⟩

lemma ell_nonneg (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) : 0 ≤ ell m D a := by
  apply log_nonneg
  rw [le_div_iff₀ hd];nlinarith

lemma ell_cont (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) :
    ContinuousOn (ell m D) (Icc a b) := by
  apply ContinuousOn.log (f:=fun t => (D+m*t)/D) (by fun_prop)
  intro t ht
  have h := ha.trans ht.1
  positivity

lemma w_deriv (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) :
    HasDerivAt (w m D) (-m * w m D a ^ 2) a := by
  have hx : D+m*a ≠ 0 := by positivity
  have h : HasDerivAt (fun t => D+m*t) m a := by
    simpa using ((hasDerivAt_id a).const_mul m).const_add D
  convert h.inv hx using 1
  · rfl
  · unfold w;field_simp

lemma ell_deriv (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) :
    HasDerivAt (ell m D) (m * w m D a) a := by
  have hx : (D+m*a)/D ≠ 0 := by positivity
  have h : HasDerivAt (fun t => D+m*t) m a := by
    simpa using ((hasDerivAt_id a).const_mul m).const_add D
  convert ((h.div_const D).log hx) using 1
  · rfl
  · unfold w;field_simp

lemma primitive {u v : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b,HasDerivAt u (v t) t)
    (hc : ContinuousOn v (Icc a b)) :
    (∫ t in Icc a b,v t) = u b-u a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rwa [uIcc_of_le hab]
  exact (show ContinuousOn v (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable

lemma w_int (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in Icc a b,w m D t) = (ell m D b - ell m D a)/m := by
  have h := primitive (u:=ell m D) (v:=fun t => m*w m D t) hab
    (fun _ ht => ell_deriv hm hd (ha.trans ht.1)) (continuousOn_const.mul (w_cont hm hd ha))
  rw [integral_const_mul] at h
  rw [eq_div_iff hm.ne',mul_comm];exact h

lemma w_int_zero (hm : 0 < m) (hd : 0 < D) (hb : 0 ≤ b) :
    (∫ t in Icc (0:ℝ) b,w m D t) = ell m D b/m := by
  rw [w_int hm hd le_rfl hb];simp [ell,hd.ne']

lemma w_sq_int (hm : 0 < m) (hd : 0 < D) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ t in Icc a b,w m D t ^ 2) = (w m D a - w m D b)/m := by
  have h := primitive (u:=w m D) (v:=fun t => -m*w m D t^2) hab
    (fun _ ht => w_deriv hm hd (ha.trans ht.1))
    (continuousOn_const.mul ((w_cont hm hd ha).pow _))
  rw [integral_const_mul] at h
  rw [eq_div_iff hm.ne'];linarith

lemma w_sq_unit (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) :
    (∫ t in Icc (0:ℝ) 1,w m D t ^ 2) = 1/(T*D) := by
  rw [w_sq_int hm hd le_rfl zero_le_one,ht]
  simp only [w,mul_zero,add_zero,mul_one,add_comm D m]
  field_simp;ring

lemma log_moment (hm : 0 < m) (hd : 0 < D) (ht : T = m+D) :
    (∫ t in Icc (0:ℝ) 1,w m D t ^ 2 * ell m D t) ≤ 1/(T*D) := by
  have hd' (t : ℝ) (h : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => -(1+ell m D x)*w m D x)
        (m*(w m D t^2 * ell m D t)) t := by
    convert (((ell_deriv hm hd h.1).const_add 1).neg.mul (w_deriv hm hd h.1)) using 1
    simp only [Pi.neg_apply];ring
  have hc := (w_cont (b:=1) hm hd le_rfl).pow 2
  have h := primitive zero_le_one hd' (continuousOn_const.mul (hc.mul (ell_cont hm hd le_rfl)))
  rw [integral_const_mul] at h
  have h₀ : ell m D 0 = 0 := by simp [ell,hd.ne']
  rw [h₀] at h
  rw [← w_sq_unit hm hd ht,w_sq_int hm hd le_rfl zero_le_one,le_div_iff₀ hm]
  linarith only [h,mul_nonneg (ell_nonneg hm hd zero_le_one) (w_pos hm hd zero_le_one).le]

end
end MaynardTaoAnalytic.Relative

