module

public import MaynardTaoAnalytic.GrowingMass
public import MaynardTaoAnalytic.LogMass

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform logarithmic comparisons for an unbounded number of
appended coordinates, with explicit constants. -/
open Topology
variable {n h : ℕ} {b : Fin h → ℝ} {a H q r : ℝ}

def growingConstant (a H : ℝ) := min (a/4) (1/(6*exp (2*H/a)))

lemma growingConstant_pos (ha : 0 < a) (H : ℝ) : 0 < growingConstant a H := by
  unfold growingConstant;positivity

lemma log_ge_half (hq : 0 ≤ q) (hq' : q ≤ 1) : q/2 ≤ log (1+q) := by
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (1+q)⁻¹)
  rw [Real.log_inv] at h
  have he : 1/(1+q) ≤ 1-q/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [one_div] at he
  linarith

lemma growing_upper (hn : 1 ≤ n) (hH : 1 ≤ H) (hm : 2*H ≤ Mk_val n)
    (hb : ∀ i,0 < b i) (hbH : ∀ i,b i ≤ H) :
    extra n b ≤ 108*H*log (1+Q n b) := by
  have hx := Q_nonneg n b
  rcases le_total (Q n b) 1 with h|h
  · exact (extra_le hn hH hm hb hbH (by linarith)).trans (by
      linarith [mul_le_mul_of_nonneg_left (log_ge_half hx h) (by linarith : 0 ≤ H)])
  have he := (log_ge_half zero_le_one le_rfl).trans (log_le_log (by norm_num)
    (add_le_add le_rfl h))
  have h₀ : 0 ≤ H := by linarith
  exact (shifted_append_le hn hb hbH hH hm).trans (by
    linarith [mul_le_mul_of_nonneg_left he h₀])

lemma medium_log (ha : 0 < a) (hH : 1 ≤ H) (hq : 0 ≤ q) (hq' : q ≤ exp (2*H/a)) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    growingConstant a H * r * log (1+q) ≤ min q r / 6 := by
  have hh := log_nonneg (show 1 ≤ 1+q by linarith)
  have hl : log (1+q) ≤ q := by linarith [log_le_sub_one_of_pos (show 0 < 1+q by linarith)]
  have h₁ : r*log (1+q) ≤ min q r * exp (2*H/a) := by
    rcases le_total q r with h|h
    · rw [min_eq_left h,mul_comm r];exact mul_le_mul hl (hr'.trans (one_le_exp_iff.mpr (by positivity))) hr hq
    rw [min_eq_right h];exact mul_le_mul_of_nonneg_left (hl.trans hq') hr
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show growingConstant a H ≤ 1/(6*exp (2*H/a))
    from min_le_right _ _) (mul_nonneg hr hh)).trans ?_
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1/(6*exp (2*H/a)))).trans_eq ?_
  field_simp

lemma large_log (ha : 0 < a) (haH : a ≤ H) (hq : exp (2*H/a) ≤ q) (hr : r ≤ 1) (hr0 : 0 ≤ r) :
    growingConstant a H * r * log (1+q) ≤ a*log q-eulerMascheroniConstant*H := by
  have hH := ha.trans_le haH
  have hq0 := (exp_pos _).trans_le hq
  have h₁ := (le_log_iff_exp_le hq0).mpr hq
  have h₂ : 2 ≤ log q := by
    exact le_trans ((le_div_iff₀ ha).mpr (by linarith)) h₁
  have h₃ : 1 ≤ q := (one_le_exp_iff.mpr (by positivity)).trans hq
  have h₄ := log_le_log (by positivity : 0 < 1+q) (by linarith : 1+q ≤ 2*q)
  rw [log_mul (by norm_num) hq0.ne'] at h₄
  have h₅ : log (1+q) ≤ 2*log q := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₆ := (div_le_iff₀ ha).mp h₁
  have h₇ := mul_le_mul (show growingConstant a H ≤ a/4 from min_le_left _ _) hr hr0
    (show 0 ≤ a/4 by positivity)
  refine (mul_le_mul_of_nonneg_right h₇ (log_nonneg (by linarith))).trans ?_
  linarith [mul_le_mul_of_nonneg_left h₅ ha.le,
    mul_le_mul_of_nonneg_right Real.eulerMascheroniConstant_lt_two_thirds.le hH.le]

theorem growing_list (a H : ℝ) (ha : 0 < a) (haH : a ≤ H) (hH : 1 ≤ H) :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ), (∀ i,a ≤ b i) → (∀ i,b i ≤ H) →
      growingConstant a H * (1/(log n)^4)*log (1+Q n b) ≤ extra n b ∧
      extra n b ≤ 108*H*log (1+Q n b) := by
  filter_upwards [medium_mass H (2/a),base_upper,eventually_ge_atTop 1,
    Mk_val_tendsto_atTop.eventually (eventually_ge_atTop (2*H)),
    log_grows.eventually (eventually_ge_atTop (2*H+1))] with n hs hM hn hm hL k b hb hb'
  change 2*H+1 ≤ log n at hL
  have hv (i) := ha.trans_le (hb i)
  have hr : 1/(log n)^4 ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by linarith))
  have hr0 : 0 ≤ 1/(log n)^4 := by positivity
  refine ⟨?_,growing_upper hn hH hm hv hb'⟩
  rcases le_total (Q n b) (exp (2*H/a)) with h|h
  · exact (medium_log ha hH (Q_nonneg n b) h hr0 hr).trans (hs b hv hb'
      (count_bound ha hM hn hL hb h))
  exact (large_log ha haH h hr hr0).trans (large_mass_lower n hv hb hb' hH
    ((one_le_exp_iff.mpr (by positivity)).trans h))

end
end MaynardTaoAnalytic.Relative

