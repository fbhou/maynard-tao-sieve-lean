module

public import MeshLogData

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lower supports for d+s−1−log s. Both endpoints of each affine
comparison are checked against the same tangent. -/

variable {a b l i r : ℕ}

lemma q_pos : (0:ℝ) < Q := by norm_num [Q]
lemma log4 : log 4 ≤ 138629436112/Q := by
  have ht : log 2 ≤ 69314718056/100000000000 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 17)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]
  norm_num [Q]
  linarith only [ht]

lemma checkLog_sound (h : checkLog a b l = true) :
    0 < b ∧ 0 < (a:ℝ)/b ∧ ((l:ℝ)-138629436112)/Q ≤ log ((a:ℝ)/b) := by
  simp only [checkLog,decide_eq_true_eq] at h
  obtain ⟨ha,hb,hl,hx⟩ := h
  have hp : 0 < (a:ℝ)/b := by positivity
  have hs := Laplace.base_pos
  have he := pow_le_pow_left₀ (by positivity) (Laplace.exponential hl).2 8
  have hv : (b:ℝ)*(Laplace.taylor (logArg l)+8101:ℝ)^8 ≤
      4*a*Laplace.base10^8 := by exact_mod_cast hx
  rw [mul_pow,← Real.exp_nat_mul] at he
  have hm : (↑(8:ℕ):ℝ)*Laplace.unitLog (logArg l) = (l:ℝ)/Q := by
    unfold Q logArg Laplace.unitLog Laplace.base10
    push_cast
    ring
  rw [hm] at he
  have hh : (l:ℝ)/Q ≤ log (4*((a:ℝ)/b)) := by
    rw [Real.le_log_iff_exp_le (by positivity),←mul_div_assoc,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ (pow_pos hs 8)).mp
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) b),hv]
  rw [log_mul (by norm_num) hp.ne'] at hh
  rw [sub_div]
  exact ⟨hb,hp,by linarith only [hh,log4]⟩

def lower (i : ℕ) := (lowerInt i:ℝ)/Q + 2*√(nodeS i)
def support (A s : ℝ) := target+log A+(1-A)*s

lemma checkEnd_sound (ht : checkLog a b l = true) (h : checkEnd a b l i r = true) :
    lower i ≤ support ((a:ℝ)/b) (nodeS i) := by
  obtain ⟨hb,_,hg⟩ := checkLog_sound ht
  simp only [checkEnd,decide_eq_true_eq] at h
  have hr : (i:ℝ)*Q^2 ≤ 100*(r:ℝ)^2 := by exact_mod_cast h.1
  have hu : (b:ℝ)*100*((lowerInt i:ℝ)+2*r+25501000000+138629436112-l) ≤
      (Q:ℝ)*(b-(a:ℝ))*i := by exact_mod_cast h.2
  have hp := q_pos
  have hs : √(nodeS i) ≤ r/(Q:ℝ) := by
    rw [sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [nodeS,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hr]
  unfold support lower
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2))
    _).trans ?_
  refine le_trans ?_ (add_le_add_left (add_le_add_right hg _) _)
  unfold target nodeS
  have hb' : 0 < (b:ℝ) := by positivity
  field_simp
  norm_num [Q] at hu ⊢
  linarith only [hu]

theorem tangent_check : Tangents lower := by
  intro i hi w hw hs
  let e := tangents[i]?.getD (0,0,0)
  have h := checkN_all tangent_data i hi
  change (checkLog (top i) (bottom i) e.1 && checkEnd (top i) (bottom i) e.1 i e.2.1 &&
    checkEnd (top i) (bottom i) e.1 (i+1) e.2.2) = true at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  have hh := mix_mono hw (checkEnd_sound h.1.1 h.1.2) (checkEnd_sound h.1.1 h.2)
  refine hh.trans (le_trans (le_of_eq ?_) (tangent hs (checkLog_sound h.1.1).2.1))
  unfold support mix nodeS
  push_cast
  ring

end
end XorOpenProblems.PriceTable
