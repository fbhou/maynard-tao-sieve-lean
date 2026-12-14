module

public import MaynardTaoAnalytic.AverageAppend

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dimension thresholds for the averaging proof. No tail parameters
vary in these limits except through the parent dimension n. -/
open Topology
variable {ε δ H C : ℝ}

def smallTail (n : ℕ) : ℝ := 1/(log n)^4
def shiftedCap (n : ℕ) (A : ℝ) := multiplier A*smallTail n+1/(n:ℝ)^2
def shortWidth (n : ℕ) (C q : ℝ) := ⌊(n:ℝ)*(C*log n*q)⌋₊
def shiftSize (n : ℕ) (H C q : ℝ) := (54*H+C)*log n*q

lemma log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma log_over_n : Tendsto (fun n : ℕ => log n/n) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma drift_limit : Tendsto (fun n : ℕ => log n*rho n) atTop (𝓝 0) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp log_grows).const_mul (176000:ℝ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [log_grows.eventually (eventually_gt_atTop 0)] with n hn
  change 0 < log n at hn
  change 176000*(log (log n)/log n) = _
  unfold rho;field_simp

lemma log_neg_pow (p : ℕ) (hp : p ≠ 0) (C : ℝ) :
    Tendsto (fun n : ℕ => C/(log n)^p) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (log_grows.atTop_pow₀ hp)

lemma smallTail_limit : Tendsto smallTail atTop (𝓝 0) :=
  log_neg_pow 4 (by norm_num) 1

lemma shifted_limit (A : ℝ) : Tendsto (fun n => shiftedCap n A) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_pow₀ (by norm_num : (2:ℕ) ≠ 0))
  simpa only [shiftedCap,mul_zero,add_zero] using (smallTail_limit.const_mul (multiplier A)).add h

lemma log_shifted_limit (A : ℝ) :
    Tendsto (fun n : ℕ => log n*shiftedCap n A) atTop (𝓝 0) := by
  have h := (log_neg_pow 3 (by norm_num) (multiplier A)).add
    (log_over_n.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [log_grows.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n hn hn'
  change 0 < log n at hn
  have hpos : 0 < (n:ℝ) := by positivity
  unfold shiftedCap smallTail
  field_simp

lemma width_limit (H C : ℝ) :
    Tendsto (fun n : ℕ => 4*(log n*rho n+C/(log n)^2+log n/n)+216*H*(log n/n))
      atTop (𝓝 0) := by
  have h := (((drift_limit.add (log_neg_pow 2 (by norm_num) C)).add log_over_n).const_mul 4).add
    (log_over_n.const_mul (216*H))
  simpa only [add_zero,mul_zero] using h

lemma base_upper : ∀ᶠ n : ℕ in atTop, Mk_val n ≤ log n + 1 := by
  filter_upwards [sieveConstant_spec.2.1.eventually (Iio_mem_nhds
    (show sieveConstant < 1 by linarith [sieveConstant_spec.1.2]))] with n h
  change Mk_val n-log n < 1 at h;linarith

lemma scale_limits (H C A : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      4 ≤ log n ∧ Mk_val n ≤ log n + 1 ∧ (54*H+C)/(log n)^3 ≤ 1 ∧
      shiftedCap n A ≤ 1 ∧ (54*H+C)*(log n*shiftedCap n A) ≤ ε ∧
      C*(log n*rho n) ≤ ε ∧
      4*(log n*rho n+C/(log n)^2+log n/n)+216*H*(log n/n) ≤ ε*δ/2 := by
  have h₁ := (log_shifted_limit A).const_mul (54*H+C)
  have h₂ := drift_limit.const_mul C
  rw [mul_zero] at h₁ h₂
  filter_upwards [log_grows.eventually (eventually_ge_atTop 4),base_upper,
    (log_neg_pow 3 (by norm_num) (54*H+C)).eventually (Iio_mem_nhds zero_lt_one),
    (shifted_limit A).eventually (Iio_mem_nhds zero_lt_one),h₁.eventually (Iio_mem_nhds hε),
    h₂.eventually (Iio_mem_nhds hε),(width_limit H C).eventually (Iio_mem_nhds
      (by positivity : 0 < ε*δ/2))] with n hL hM h₃ h₄ h₅ h₆ h₇
  exact ⟨hL,hM,le_of_lt h₃,le_of_lt h₄,le_of_lt h₅,le_of_lt h₆,le_of_lt h₇⟩

end
end MaynardTaoAnalytic.Relative

