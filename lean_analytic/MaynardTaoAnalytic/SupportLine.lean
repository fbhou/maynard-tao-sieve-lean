module

public import MaynardTaoAnalytic.UnitSurplus

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Supporting lines from the true marginal mass of the unit
coordinates. The mask has value one on the marked coordinates and
zero on the remaining list. -/
open Finset

variable {k : ℕ} {a p w : Fin (k+1) → ℝ} {N z : ℝ}

lemma mark_identity (ha : ∀ i,0 < a i) {i : Fin (k+1)} (hi : a i=1) :
    J_func i.castSucc (Fhat (positive_snoc ha zero_lt_one)) =
      lastJ ha zero_lt_one := by
  let u : Fin (k+2) → ℝ := Fin.snoc a 1
  let j := Fin.last (k+1)
  have h := positive_snoc ha zero_lt_one
  have hs : u j=1 := by simp [u,j]
  have ht : u i.castSucc=1 := by simp [u,hi]
  have hp : u ∘ Equiv.swap j i.castSucc = u := by
    funext l
    by_cases hl : l = i.castSucc
    · simp [hl,hs,ht]
    by_cases hl' : l=j
    · simp [hl',hs,ht]
    simp [Equiv.swap_apply_of_ne_of_ne hl' hl]
  have hf := Fhat_spec h
  have hv := maximizer_perm_invariant h hp (by
    intro hh;have hr := hf.1;rw [hh,norm_zero] at hr;linarith) hf.2.1 hf.2.2
  have he := J_func_permL2 i.castSucc (Equiv.swap j i.castSucc) (Fhat h)
  rw [hv,Equiv.symm_swap,Equiv.swap_apply_right] at he
  simpa only [lastJ,one_pow,one_mul] using he

lemma mark_affine (ha : ∀ i,0 < a i) (hN : N = (∑ i,p i)+1)
    (hp : ∀ i,p i=0 ∨ a i=1)
    (hw : ∀ i,w i=z*a i+(1-z)*p i) :
    z*M_var (Fin.snoc a 1)+(1-z)*N*lastJ ha zero_lt_one ≤ M_var (Fin.snoc w 1) := by
  let u : Fin (k+2) → ℝ := Fin.snoc a 1
  let r : Fin (k+2) → ℝ := Fin.snoc p 1
  let v : Fin (k+2) → ℝ := Fin.snoc w 1
  let F := Fhat (positive_snoc ha zero_lt_one)
  have he (i : Fin (k+2)) : v i=z*u i+(1-z)*r i := by
    refine Fin.lastCases ?_ ?_ i
    · simp [v,u,r]
    intro j;simp [v,u,r,hw]
  have hr : ∑ i,r i*J_func i F = N*lastJ ha zero_lt_one := by
    rw [Fin.sum_univ_castSucc]
    have hj (i : Fin (k+1)) : r i.castSucc*J_func i.castSucc F = p i*lastJ ha zero_lt_one := by
      rw [show r i.castSucc=p i by simp [r]]
      rcases hp i with h|h
      · rw [h,zero_mul,zero_mul]
      rw [show J_func i.castSucc F = _ from mark_identity ha h]
    have hl : r (Fin.last (k+1))*J_func (Fin.last (k+1)) F = lastJ ha zero_lt_one := by
      simp [r,F,lastJ]
    simp_rw [hj,hl,← sum_mul,hN];ring
  have hs := Fhat_spec (positive_snoc ha zero_lt_one)
  have h₀ : ∑ i,u i*J_func i F = M_var u := by
    rw [← inner_A_u_self]
    have hf : A_u u F = M_var u • F := hs.2.2
    have hh : ‖F‖=1 := hs.1
    rw [hf,inner_smul_right,real_inner_self_eq_norm_sq,hh,one_pow,mul_one]
  have ht := sum_J_le_M_var_I v F
  rw [L2Simplex.I_func_eq_norm_sq,show ‖F‖=1 from hs.1,one_pow,mul_one] at ht
  simp only [he,add_mul,mul_assoc,sum_add_distrib,← mul_sum] at ht
  rw [h₀,hr] at ht
  rw [mul_assoc (1-z)];exact ht

lemma step_cap (ha : ∀ i,0 < a i) (hN : 1 ≤ N)
    (hj : N*lastJ ha zero_lt_one ≤ M_var (Fin.snoc a 1)) :
    N*inc a 1 ≤ 1 ∧
    0 ≤ N*lastJ ha zero_lt_one / M_var (Fin.snoc a 1)-N*inc a 1 := by
  have ht : 0 < M_var (Fin.snoc a 1) :=
    (M_var_nonneg _).trans_lt (sub_pos.mp (inc_pos ha zero_lt_one))
  have hd := mul_le_mul_of_nonneg_left (lastJ_lower ha zero_lt_one) (by linarith : 0 ≤ N)
  have hu : N*inc a 1 ≤ N*lastJ ha zero_lt_one / M_var (Fin.snoc a 1) :=
    (le_div_iff₀ ht).mpr (by linarith only [hd])
  exact ⟨hu.trans ((div_le_one ht).mpr hj),sub_nonneg.mpr hu⟩

end
end MaynardTaoAnalytic.Relative.Adapt

