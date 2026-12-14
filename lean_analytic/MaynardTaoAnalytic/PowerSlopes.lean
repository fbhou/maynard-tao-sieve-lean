module

public import MaynardTaoAnalytic.JointSize

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two elementary power comparisons controlling the errors in the
fiber estimates. -/
variable {n : ℕ} {x : Vec n}

def lip (p : ℕ) : ℝ := (2*p+1)*(2:ℝ)^p
lemma lip_pos (p : ℕ) : 0 < lip p := by unfold lip;positivity

lemma power_slope {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (p : ℕ) :
    b^(p+1)-a^(p+1) ≤ ((p:ℝ)+1)*(b-a)*b^p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hb := ha.trans hab
    have h₁ := mul_le_mul_of_nonneg_right ih hb
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab (p+1)) (sub_nonneg.mpr hab)
    rw [Nat.cast_succ,pow_succ b (p+1),pow_succ a (p+1)]
    simp only [pow_succ] at h₁ h₂ ⊢
    linarith

lemma slack_slope (i : Fin n) (p : ℕ) (hx : x ∈ simplex n) :
    (√(slack x ^ (2*p+1)) - √(len i x ^ (2*p+1)))^2 ≤ lip p * (x i * W x^p) := by
  have hs := (slack_test.range x hx).1
  have hl : slack x ≤ len i x := by rw [len_eq];exact le_add_of_nonneg_right (hx.1 i)
  have hn := hs.trans hl
  have he : (√(slack x ^ (2*p+1)) - √(len i x ^ (2*p+1)))^2 ≤
      len i x^(2*p+1)-slack x^(2*p+1) := by
    have h := Real.sqrt_le_sqrt (pow_le_pow_left₀ hs hl (2*p+1))
    nlinarith [Real.sq_sqrt (pow_nonneg hs (2*p+1)), Real.sq_sqrt (pow_nonneg hn (2*p+1)),
      mul_le_mul_of_nonneg_left h (sqrt_nonneg (slack x ^ (2*p+1)))]
  refine (he.trans (power_slope hs hl (2*p))).trans ?_
  have hb : len i x ^2 ≤ 2*W x := (sq_slack (erase i x)).trans (Ws_compare i hx).2
  have hpow := pow_le_pow_left₀ (sq_nonneg (len i x)) hb p
  rw [← pow_mul, mul_pow] at hpow
  rw [show len i x - slack x = x i by rw [len_eq];ring,lip]
  push_cast
  linarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg
    (show 0 ≤ 2*(p:ℝ)+1 by positivity) (hx.1 i))]

lemma length_slope (i : Fin n) (p : ℕ) (hx : x ∈ simplex n) :
    0 ≤ len i x * Ws i x ^ p - slack x * W x ^ p ∧
    len i x * Ws i x ^ p - slack x * W x ^ p ≤ lip p * (x i * W x^p) := by
  have hs := (slack_test.range x hx).1
  have hi := hx.1 i
  have hw := (W_test.range x hx).1
  obtain ⟨h₁,h₂⟩ := Ws_compare i hx
  rw [len_eq]
  refine ⟨sub_nonneg.mpr (mul_le_mul (le_add_of_nonneg_right hi)
    (pow_le_pow_left₀ hw h₁ p) (by positivity) (by positivity)),?_⟩
  cases p with
  | zero => simp [lip]
  | succ p =>
    have hp := power_slope hw h₁ p
    have hpow := pow_le_pow_left₀ (hw.trans h₁) h₂ p
    rw [mul_pow] at hpow
    have hdiff : Ws i x - W x = 2*slack x*x i := by rw [Ws_eq];ring
    rw [hdiff] at hp
    have h₃ := mul_le_mul_of_nonneg_left hp hs
    have h₄ := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ ((p:ℝ)+1)*2*slack x^2*x i by positivity)
    have h₅ := mul_le_mul_of_nonneg_right (sq_slack x)
      (show 0 ≤ ((p:ℝ)+1)*2*x i*2^p*W x^p by positivity)
    have h₆ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hw.trans h₁) h₂ (p+1)) hi
    rw [mul_pow] at h₆
    unfold lip;rw [Nat.cast_succ]
    simp only [pow_succ] at h₃ h₄ h₅ h₆ ⊢
    linarith [show 0 ≤ ((p:ℝ)+1)*x i*2^p*W x^p*W x by positivity]

end
end MaynardTaoAnalytic.Moments
