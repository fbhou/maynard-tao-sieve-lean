module

public import MaynardTaoAnalytic.AverageAppend

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Arithmetic of an interval of integer length k+1. In particular
the proof remains valid for k = 0. -/
variable {H L N q C W P ε δ μ ρ : ℝ}

lemma small_width {H L q C : ℝ} (hL : 1 ≤ L) (hH : 0 < H) (hC : 0 < C)
    (hq : 0 ≤ q) (hw : q ≤ 1/L^4) (hu : (54*H+C)/L^3 ≤ 1) :
    C*L*q ≤ (54*H+C)*L*q ∧ (54*H+C)*L*q ≤ 1 ∧ L*(C*L*q) ≤ C/L^2 := by
  have hp : 0 < L := by linarith
  refine ⟨mul_le_mul_of_nonneg_right (by nlinarith) hq,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (54*H+C)*L)).trans
      (le_trans (by apply le_of_eq;field_simp) hu)
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ L*(C*L))).trans_eq (by field_simp)

lemma frequency_arith (hN : 0 < N) (hL : 1 ≤ L) (hH : 0 < H) (hC : 0 < C)
    (hε : 0 < ε) (hδ : 0 < δ)
    (hc : 432*H*μ ≤ ε*δ*C) (hp : 0 ≤ P) (hw : W = P+1)
    (h₁ : P ≤ N*(C*L*q)) (h₂ : N*(C*L*q) ≤ W) (h₃ : L*(C*L*q) ≤ C/L^2)
    (hz : 4*(L*ρ+C/L^2+L/N)+216*H*(L/N) ≤ ε*δ/2) :
    2*L*(2*(W*(ρ+W/N))+N*(108*H*(μ*q+1/N^2))) ≤ ε*δ*W := by
  have hl : 0 < L := by linarith
  have hW : 1 ≤ W := by linarith
  have hW' : 0 < W := by linarith
  have hq : 0 ≤ N*(C*L*q) := hp.trans h₁
  have h₄ : L*(W/N) ≤ C/L^2 + L/N := by
    have h : P/N ≤ C*L*q := (div_le_iff₀ hN).mpr (by linarith)
    rw [hw,add_div,mul_add,mul_one_div]
    exact add_le_add ((mul_le_mul_of_nonneg_left h hl.le).trans h₃) le_rfl
  have h₅ : 216*H*(L/N) ≤ 216*H*(L/N)*W :=
    le_mul_of_one_le_right (by positivity) hW
  have h₆ : 216*H*μ*(N*(L*q)) ≤ ε*δ/2*W := by
    have hn : 0 ≤ N*(L*q) := nonneg_of_mul_nonneg_right
      (by linarith only [hq] : 0 ≤ C*(N*(L*q))) hC
    linarith only [mul_le_mul_of_nonneg_right hc hn,
      mul_le_mul_of_nonneg_left h₂ (mul_pos hε hδ).le]
  have he : 2*L*(2*(W*(ρ+W/N))+N*(108*H*(μ*q+1/N^2))) =
      4*W*(L*ρ+L*(W/N)) + 216*H*(L/N) + 216*H*μ*(N*(L*q)) := by
    field_simp;ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hz hW'.le,
    mul_le_mul_of_nonneg_left h₄ hW'.le,h₅,h₆]

end
end MaynardTaoAnalytic.Relative

