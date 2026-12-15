module

public import MeshTail

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The price inequality on the unbounded part of the marked statistic. -/
variable {h b c : Tab} {s p : ℝ}

def base (s : ℝ) := target+s-1-log s
def integralPrice (h : Tab) (s p : ℝ) :=
  2*(∫ t in Icc 0 (√s),term (test h) s p t)

lemma log_three : log 3 ≤ 11/10 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

lemma tangent {A : ℝ} (hs : 0 < s) (ha : 0 < A) :
    target+log A+(1-A)*s ≤ base s := by
  have h := Real.log_le_sub_one_of_pos (mul_pos ha hs)
  rw [log_mul ha.ne' hs.ne'] at h
  unfold base
  linarith only [h]

lemma base_near (hs : 0 < s) (hu : s ≤ 1/100) :
    1+24/100*√s ≤ base s := by
  have hv : s ≤ (1/((2:ℝ)^6)) := hu.trans (by norm_num)
  have h₁ := Real.log_le_log hs hv
  rw [one_div,log_inv,log_pow] at h₁
  have h₂ := Real.sqrt_le_sqrt (hu.trans (by norm_num : (1:ℝ)/100 ≤ 1))
  rw [sqrt_one] at h₂
  unfold base target
  push_cast at h₁
  linarith only [h₁,h₂,log_two_gt_d9,hs]

lemma base_global (hs : 0 < s) :
    -(54/100)+24/100*√s ≤ base s := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hs)
  rw [Real.log_sqrt hs.le] at h
  unfold base target
  linarith only [h,sq_nonneg (√s-112/100),sq_sqrt hs.le]

lemma base_late (hs : 299/100 ≤ s) :
    24/100*√s ≤ base s := by
  have h₀ : 0 < s := by linarith
  have h := tangent h₀ (show (0:ℝ)<1/3 by norm_num)
  rw [one_div,log_inv] at h
  unfold target at h
  linarith only [h,hs,sq_nonneg (√s-3/2),sq_sqrt h₀.le,log_three]

lemma price_wide (g : Guard h b c) (hs : 0 < s) (hp : 5 ≤ p) :
    p*test h s p ≤ base s+integralPrice h s p := by
  have hi : -(24/100)*√s ≤ integralPrice h s p := by
    rw [integralPrice]
    linarith only [outer_integral g hp hs.le]
  rcases le_total s (1/100) with h₁|h₁
  · linarith only [tail_high g s hp,base_near hs h₁,hi]
  rcases le_total s (299/100) with h₂|h₂
  · rw [tail_main g hp h₁ h₂]
    linarith only [base_global hs,hi]
  linarith only [tail_late g hp h₂,base_late h₂,hi]

lemma base_large (hs : 4 ≤ s) : 14/11 ≤ base s := by
  have h₀ : 0 < s := by linarith
  have h := tangent h₀ (show (0:ℝ)<1/4 by norm_num)
  rw [one_div,log_inv,show (4:ℝ)=2^2 by norm_num,log_pow] at h
  unfold target at h
  push_cast at h
  linarith only [h,hs,log_two_lt_d9]

end
end XorOpenProblems.PriceTable
