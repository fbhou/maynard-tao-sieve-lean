module

public import MaynardTaoAnalytic.Temple

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer Temple test with two shifts of a Krylov moment matrix. -/
open Krylov Gap

lemma upper_exact {n : ℕ} (h : 3 ≤ n+2) (h' : n+2 ≤ 12) (c : ℕ → ℤ) (a b L S : ℕ)
    (hb : 0 < b) (hs : 0 < S) (ha : second n ≤ (a:ℝ)/b) (hab : (a:ℝ)/b ≤ L/(S:ℝ))
    (h₁ : (a:ℤ)*matrix (n+2) 11 0 c < (b:ℤ)*matrix (n+2) 11 1 c)
    (h₂ : (S:ℤ)*((b:ℤ)*matrix (n+2) 11 2 c - (a:ℤ)*matrix (n+2) 11 1 c) <
      (L:ℤ)*((b:ℤ)*matrix (n+2) 11 1 c - (a:ℤ)*matrix (n+2) 11 0 c)) :
    Mk_val (n+2) < (L:ℝ)/S := by
  have h₃ : (a:ℝ)*(matrix (n+2) 11 0 c:ℝ) < (b:ℝ)*(matrix (n+2) 11 1 c:ℝ) := by
    exact_mod_cast h₁
  have h₄ : (S:ℝ)*((b:ℝ)*(matrix (n+2) 11 2 c:ℝ) - (a:ℝ)*(matrix (n+2) 11 1 c:ℝ)) <
      (L:ℝ)*((b:ℝ)*(matrix (n+2) 11 1 c:ℝ) - (a:ℝ)*(matrix (n+2) 11 0 c:ℝ)) := by
    exact_mod_cast h₂
  let f := vector (n+1) 11 c
  have he : ⟪f,(op (n+1) ^ 2) f⟫ = ‖op (n+1) f‖^2 := by
    rw [pow_two,mul_apply_eq_comp,← real_inner_self_eq_norm_sq]
    exact (A_u_isSymmetric (fun _ => 1) f (op (n+1) f)).symm
  rw [matrix_eq h h' (by decide),matrix_eq h h' (by decide),pow_zero,pow_one,one_apply_eq_self,
    real_inner_self_eq_norm_sq] at h₃
  rw [matrix_eq h h' (by decide),matrix_eq h h' (by decide),matrix_eq h h' (by decide),he,
    pow_zero,pow_one,one_apply_eq_self,real_inner_self_eq_norm_sq] at h₄
  have hp : 0 < (↑(n+2+23).factorial:ℝ) := by positivity
  refine temple (units_pos _) f ha hab ?_ ?_
  · change (a:ℝ)/b*‖f‖^2 < ⟪f,op (n+1) f⟫
    field_simp
    apply lt_of_mul_lt_mul_left _ hp.le
    unfold f
    linarith only [h₃]
  change ‖op (n+1) f‖^2-(a:ℝ)/b*⟪f,op (n+1) f⟫ <
    (L:ℝ)/S*(⟪f,op (n+1) f⟫ - (a:ℝ)/b*‖f‖^2)
  field_simp
  apply lt_of_mul_lt_mul_left _ hp.le
  unfold f at *
  linarith only [h₄]

end
end MaynardTaoAnalytic.Certificate

