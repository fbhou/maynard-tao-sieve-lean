module

public import MaynardTaoAnalytic.IncrementRate

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Summing the pointwise deficit over the last half of the
coordinates and over the whole tail. -/

open Topology Asymptotics

def decay (L : ℝ) := log L / L^2
def remainder (L : ℝ) := log L / L

lemma increment_defect :
    ∀ᶠ n : ℕ in atTop,
                       let x := (↑(n+1:ℕ):ℝ)
                       0 ≤ 1/x - delta n ∧
                       1/x - delta n ≤ 88000 * decay (log x)/x := by
  filter_upwards [increment_rate] with n h
  let x := (↑(n+1:ℕ):ℝ)
  have hx : 0 < x := by unfold x;positivity
  intro y
  obtain ⟨h₁,h₂⟩ := h
  constructor
  · exact sub_nonneg.mpr ((le_div_iff₀ hx).mpr (by unfold x;linarith))
  · rw [le_div_iff₀ hx,sub_mul,div_mul_cancel₀ _ hx.ne',mul_comm (delta n),decay,
      ← mul_div_assoc]
    exact h₂

lemma log_pair {x y : ℝ} (hx : 0 < x) (hxy : y ≤ 2*x) (hy : 2 ≤ log y) (hy' : 0 < y) :
    0 < log x ∧ log y ≤ 2*log x := by
  have h := log_le_log hy' hxy
  rw [log_mul (by norm_num) hx.ne'] at h
  have hl := log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  constructor <;> linarith

lemma scaled_decay {x y : ℝ} (hx : 0 < x) (hxy : y ≤ 2*x) (hxy' : x ≤ y)
    (hy : 2 ≤ log y) :
    decay (log x)/x ≤ 8*decay (log y)/y := by
  have hy' := hx.trans_le hxy'
  obtain ⟨hl,hl'⟩ := log_pair hx hxy hy hy'
  have hy0 : 0 < log y := by linarith
  have hlg := log_le_log hl (log_le_log hx hxy')
  unfold decay
  refine le_trans (b:=log (log y)/(log x)^2/x) ?_ ?_
  · exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hlg (sq_nonneg _)) hx.le
  have hn := log_nonneg (show 1 ≤ log y by linarith)
  have h := mul_le_mul (pow_le_pow_left₀ hy0.le hl' 2) hxy hy'.le (sq_nonneg _)
  field_simp
  linarith [mul_le_mul_of_nonneg_left h hn]

theorem dyadic_rate :
    ∀ᶠ n : ℕ in atTop,
      0 ≤ harmonicSum n - harmonicSum (n/2) - (Mk_val n-Mk_val (n/2)) ∧
      harmonicSum n - harmonicSum (n/2) - (Mk_val n-Mk_val (n/2)) ≤
        704000 * decay (log n) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 increment_defect
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2*J+2),ht.eventually (eventually_ge_atTop 2)] with n hn hl
  change 2 ≤ log n at hl
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hd : 0 ≤ decay (log n) := div_nonneg (log_nonneg (by linarith)) (sq_nonneg _)
  let g (m : ℕ) := harmonicSum m - Mk_val m
  have he (j : ℕ) (hj : n/2 ≤ j) (hjn : j < n) :
      0 ≤ g (j+1)-g j ∧ g (j+1)-g j ≤ 704000*decay (log n)/n := by
    have h : g (j+1)-g j = 1/(↑(j+1:ℕ):ℝ)-delta j := by
      unfold g delta;rw [harmonicSum_succ];ring
    have hb := scaled_decay (by positivity : 0 < (↑(j+1:ℕ):ℝ))
      (show (n:ℝ) ≤ 2*(↑(j+1:ℕ):ℝ) by exact_mod_cast (show n ≤ 2*(j+1) by omega))
      (Nat.cast_le.mpr hjn) hl
    obtain ⟨h₁,h₂⟩ := hJ j (by omega)
    rw [h];refine ⟨h₁,h₂.trans ?_⟩
    rw [mul_div_assoc,mul_div_assoc]
    rw [mul_div_assoc] at hb
    linarith
  have h₁ := telescope_bound (g:=fun m => -g m) (B:=0) (Nat.div_le_self n 2)
    (fun i hi hi' => by linarith [(he i hi hi').1])
  have h₂ := telescope_bound (g:=g) (Nat.div_le_self n 2) (fun i hi hi' => (he i hi hi').2)
  have hu := h₂.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n (n/2)))
    (by positivity))
  rw [mul_div_cancel₀ _ hn0.ne'] at hu
  unfold g at *
  constructor <;> linarith

theorem dyadic_isBigO :
    (fun n : ℕ => harmonicSum n - harmonicSum (n/2) - (Mk_val n-Mk_val (n/2))) =O[atTop]
      (fun n : ℕ => log (log n)/(log n)^2) := by
  refine IsBigO.of_bound 704000 ?_
  filter_upwards [dyadic_rate] with n hn
  rw [Real.norm_of_nonneg hn.1,Real.norm_eq_abs]
  exact hn.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

lemma remainder_step {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2*a) (hl : 4 ≤ log b) :
    (b-a)*decay b ≤ 2*(remainder a - remainder b) := by
  have hb0 := ha.trans_le hab
  have h₁ := log_le_sub_one_of_pos (div_pos hb0 ha)
  rw [log_div hb0.ne' ha.ne'] at h₁
  have h₂ : 2 ≤ log a - 1 := by
    have h := log_le_log hb0 hb
    rw [log_mul (by norm_num) ha.ne'] at h
    linarith [log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)]
  have h₃ : 0 ≤ b*log a - a*log b := by
    have hstep := (le_div_iff₀ ha).mp (show log b - log a + 1 ≤ b/a by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h₂)]
  have h₄ : (b-a)*log b ≤ 2*(b*log a-a*log b) := by
    have h₅ : log b-log a ≤ 1 := by linarith [(div_le_iff₀ ha).mpr hb]
    have h₆ : a*(log b-log a) ≤ b-a := by
      have hstep := (le_div_iff₀ ha).mp (show log b - log a + 1 ≤ b/a by linarith)
      linarith
    linarith [mul_le_mul_of_nonneg_left h₅ (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hab)]
  unfold decay remainder
  field_simp
  linarith [mul_le_mul_of_nonneg_right hab h₃,mul_le_mul_of_nonneg_left h₄ ha.le]

end
end MaynardTaoAnalytic.Rates
