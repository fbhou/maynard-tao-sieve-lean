module

public import MaynardTaoAnalytic.LowRanks

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Logarithmic volume of the common lower box in quantile space. -/
open Finset
variable {n : ℕ} {a r N : ℝ} {u v : Vec n} {S : Finset (Fin n)}

lemma reserve_log (hr : 0 < r) (hr' : r ≤ 1/2) : -2*r ≤ log (1-r) := by
  have hp : 0 < 1-r := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at h
  have hc : (1-r)⁻¹ ≤ 1+2*r := by
    rw [← one_div,div_le_iff₀ hp];nlinarith
  linarith

lemma Reserve.log_sum (hs : Reserve S a r) (u v : Vec n) :
    (S.card:ℝ)*log a - ∑ i,endCost a (u i) - ∑ i,endCost a (v i) - (n:ℝ)*(2*r) ≤
      ∑ i,log (squeeze S a r u v i) := by
  have ha := hs.small
  have he (i : Fin n) :
      (if i ∈ S then log a else 0) - endCost a (u i) - endCost a (v i) - 2*r ≤
        log (squeeze S a r u v i) := by
    unfold squeeze;split
    · rw [log_mul ha.ne' (exp_pos _).ne',log_exp]
      linarith [hs.rpos]
    have h₁ : 0 ≤ endCost a (u i) := le_max_right _ _
    have h₂ : 0 ≤ endCost a (v i) := le_max_right _ _
    linarith [reserve_log hs.rpos hs.rsmall]
  have h := sum_le_sum (s:=univ) fun i _ => he i
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib,← sum_filter,
    show univ.filter (fun i => i ∈ S) = S by ext;simp,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  exact h

theorem Reserve.volume_bound (hs : Reserve S a r) (hu : Typical u a) (hv : Typical v a)
    (hn : N = n) :
    exp (-283*price N a) ≤ ∏ i,squeeze S a r u v i := by
  have h₀ : (S.card:ℝ) ≤ 9*((n:ℝ)*a) := by
    rw [hs.card];linarith [mul_le_mul_of_nonneg_left hs.width hs.big.le]
  have h₁ := mul_le_mul_of_nonneg_right h₀
    (show 0 ≤ -log a by linarith [log_size hs.small hs.upper])
  have h₂ := hs.log_sum u v
  rw [hs.card] at h₁
  rw [hs.card] at h₂
  have h₃ := price_ge hs.big.le hs.small hs.upper
  have h : -283*price N a ≤ ∑ i,log (squeeze S a r u v i) := by
    rw [hn];unfold price at *
    linarith only [h₁,h₂,h₃,hu.left,hv.left,mul_le_mul_of_nonneg_left hs.width hs.big.le]
  refine (exp_le_exp.mpr h).trans_eq ?_
  rw [Real.exp_sum]
  exact prod_congr rfl fun i _ => exp_log ((hs.cut u v).pos i)

end
end MaynardTaoAnalytic.Gap

