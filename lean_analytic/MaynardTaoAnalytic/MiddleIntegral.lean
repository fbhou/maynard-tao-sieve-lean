module

public import MaynardTaoAnalytic.RowPrimitives

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The middle interval in scaled variables, from D/(mK) to KD/m. -/
open Set
variable {m D K a b y : ℝ}

def lo (m D K : ℝ) := D/(m*K)
def hi (m D K : ℝ) := K*D/m
def kernel (m D y : ℝ) := (D/m)*(ell m D y / y^2)
def midVal (K : ℝ) := K*log (1+1/K)+log K-log (1+K)/K
def anti (m D y : ℝ) := log y-ell m D y-(D/m)*(ell m D y/y)

lemma lo_pos (hm : 0 < m) (hd : 0 < D) (hk : 0 < K) : 0 < lo m D K := by
  unfold lo;positivity

lemma lo_hi (hm : 0 < m) (hd : 0 < D) (hk : 1 ≤ K) : lo m D K ≤ hi m D K := by
  have hk' : 0 < K := by linarith
  unfold lo hi;field_simp
  nlinarith

lemma kernel_cont (hm : 0 < m) (hd : 0 < D) (ha : 0 < a) : ContinuousOn (kernel m D) (Icc a b) := by
  exact continuousOn_const.mul ((ell_cont hm hd ha.le).div (continuousOn_id.pow _) fun _ h =>
    (pow_pos (ha.trans_le h.1) 2).ne')

lemma kernel_nonneg (hm : 0 < m) (hd : 0 < D) (hy : 0 < y) : 0 ≤ kernel m D y :=
  mul_nonneg (div_nonneg hd.le hm.le) (div_nonneg (ell_nonneg hm hd hy.le) (sq_nonneg _))

lemma kernel_deriv (hm : 0 < m) (hd : 0 < D) (hy : 0 < y) :
    HasDerivAt (anti m D) (kernel m D y) y := by
  have he := ell_deriv hm hd hy.le
  have hz := ((Real.hasDerivAt_log hy.ne').sub he).sub
    ((he.div (hasDerivAt_id y) hy.ne').const_mul (D/m))
  convert hz using 1
  · rfl
  · simp only [kernel,w,id_eq];field_simp;ring

lemma kernel_int (hm : 0 < m) (hd : 0 < D) (hk : 1 ≤ K) :
    (∫ y in Icc (lo m D K) (hi m D K),kernel m D y) = midVal K := by
  have hk0 : 0 < K := by linarith
  have hl := lo_pos hm hd hk0
  have hu : 0 < hi m D K := by unfold hi;positivity
  rw [primitive (lo_hi hm hd hk) (fun _ h => kernel_deriv hm hd (hl.trans_le h.1))
    (kernel_cont hm hd hl)]
  have h₁ : ell m D (hi m D K) = log (1+K) := by
    unfold ell hi;congr 1;field_simp
  have h₂ : ell m D (lo m D K) = log (1+1/K) := by
    unfold ell lo;congr 1;field_simp
  have h₃ : log (hi m D K)-log (lo m D K) = 2*log K := by
    rw [← Real.log_div hu.ne' hl.ne',show hi m D K/lo m D K = K^2 by
      unfold hi lo;field_simp,Real.log_pow];norm_num
  have h₄ : log (1+1/K) = log (1+K)-log K := by
    rw [← Real.log_div (by positivity) hk0.ne',show 1+1/K = (1+K)/K by field_simp;ring]
  have h₅ : D/m * (ell m D (hi m D K)/hi m D K) = log (1+K)/K := by
    rw [h₁];unfold hi;field_simp
  have h₆ : D/m * (ell m D (lo m D K)/lo m D K) = K*log (1+1/K) := by
    rw [h₂];unfold lo;field_simp
  unfold anti midVal;linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

lemma midVal_le_error (hk : 1 ≤ K) :
    1+log K-(1/K+log (1+K)/K) ≤ midVal K := by
  have hp : 0 < K := by linarith
  have h : 1/(K+1) ≤ log (1+1/K) := by
    have he := Real.log_le_sub_one_of_pos (show 0 < (1+1/K)⁻¹ by positivity)
    rw [Real.log_inv,show (1+1/K)⁻¹=1-1/(K+1) by field_simp;ring] at he
    linarith
  have h' : 1-1/K ≤ K*(1/(K+1)) := by field_simp;nlinarith
  unfold midVal
  linarith [mul_le_mul_of_nonneg_left h hp.le]

end
end MaynardTaoAnalytic.Relative

