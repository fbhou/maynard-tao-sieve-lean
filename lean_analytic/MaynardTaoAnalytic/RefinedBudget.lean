module

public import MaynardTaoAnalytic.TaperNorm

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Separation of the scale estimates from the operator argument. -/
open Set

def lowerGain (k α : ℝ) := (1-α)*(gain k)^2-α

lemma marginal_gain {N T k α J E : ℝ} (hN : 0 < N) (hT : 0 < T) (hk : 0 < k) (ha : 0 < α)
    (hE : E ≤ α^2/k) (h : (1-α)*(gain k/T)^2*(T/N) ≤ J + (k/(N*T))/α*E) :
    lowerGain k α ≤ (N*T)*J := by
  have hl := h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hE
    (show 0 ≤ (k/(N*T))/α by positivity)) _)
  unfold lowerGain
  field_simp at hl
  linarith

lemma sector_budget {N T α δ d m₀ m₁ x P : ℝ}
    (hN : 0 < N) (hT : 0 < T) (ha : 0 < α) (hδ : 0 ≤ δ)
    (hδ₁ : δ ≤ α^2) (hδ₂ : δ ≤ α) (hδ₃ : N*δ ≤ α) (hd : N*d ≤ 1) (hd' : 0 ≤ d)
    (ht : 1 ≤ α*(N*T)) (hm₀ : 0 ≤ m₀) (hm₁ : 0 ≤ m₁)
    (hg : m₀ + N*T*m₁ ≤ (1/2)/(N*T))
    (h : N*x*P ≤ d*((1+α+δ-1)*m₁ + m₀*((1+α+δ)*(1+α+δ-1))) +
        T*((1+α+δ-1)*m₁) + N*2*δ*((1+α+δ-1)*m₀)*d) :
    2*(N*T)*N^2*x*P ≤ α*(1+α)*(1+4*α) := by
  have h₁ : N*d+N*T ≤ (1+4*α)*(N*T) := by linarith
  have h₂ : N*d*(1+α+δ+2*N*δ) ≤ 1+4*α :=
    (mul_le_of_le_one_left (by positivity) hd).trans (by linarith)
  have h₃ : N^2*x*P ≤ (α+δ)*((N*d+N*T)*m₁ + N*d*(1+α+δ+2*N*δ)*m₀) := by
    linarith [mul_le_mul_of_nonneg_left h hN.le]
  have h₄ : (N*d+N*T)*m₁ + N*d*(1+α+δ+2*N*δ)*m₀ ≤
      (1+4*α)*((1/2)/(N*T)) := by
    linarith [mul_le_mul_of_nonneg_left hg (show 0 ≤ 1+4*α by positivity),
      mul_le_mul_of_nonneg_right h₁ hm₁,mul_le_mul_of_nonneg_right h₂ hm₀]
  have h₅ := h₃.trans (mul_le_mul (show α+δ ≤ α*(1+α) by linarith)
    h₄ (by positivity) (by positivity))
  have h₆ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ 2*(N*T) by positivity)
  rw [show 2*(N*T)*(α*(1+α)*((1+4*α)*((1/2)/(N*T)))) = α*(1+α)*(1+4*α) by field_simp] at h₆
  linarith

lemma combine_budget {N T α J k P x C : ℝ} (hN : 0 < N) (hT : 0 < T) (ha : 0 < α)
    (hC : 0 < C) (hc : factor α ^ 2 * (1+α)*(1+4*α) < 2*C*lowerGain k α)
    (hm : lowerGain k α ≤ (N*T)*J) (hp : α * (J/(factor α)^2) ≤ P)
    (h : 2*(N*T)*N^2*x*P ≤ α*(1+α)*(1+4*α)) : N^2*x ≤ C := by
  by_contra! hbad
  have hx := hC.trans hbad
  have hf := factor_positive ha.le
  have hg : 0 < lowerGain k α := pos_of_mul_pos_right (lt_trans (by positivity) hc)
    (by positivity)
  have h₁ : α*J ≤ P*(factor α)^2 := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hp
    exact hp
  have h₂ : α * lowerGain k α ≤ (N*T) * P * (factor α)^2 := by
    linarith [mul_le_mul_of_nonneg_left hm ha.le,
      mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N*T by positivity)]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*(N^2*x) by positivity)
  have h₄ := mul_lt_mul_of_pos_right hbad (show 0 < 2*α*lowerGain k α by positivity)
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg (factor α)),mul_lt_mul_of_pos_left hc ha]

end
end MaynardTaoAnalytic.Fock
