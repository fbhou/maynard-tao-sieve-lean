module

public import MaynardTaoAnalytic.PrefixLoss
public import MaynardTaoAnalytic.IncrementRate

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The cost of shifting the unit prefix inside a short interval.
All estimates use the actual error of the unweighted increment. -/
open MaynardTaoAnalytic.Append (step total)
open Finset Topology
variable {n k h i : ℕ} {b : Fin h → ℝ}

def rho (n : ℕ) : ℝ := 176000*log (log n)/(log n)^2
def drift (n k : ℕ) := rho n + ((k:ℝ)+1)/n
def RegularBase (n k : ℕ) : Prop :=
  0 < n ∧ 0 ≤ rho n ∧ ∀ j : ℕ,n ≤ j+1 → j ≤ n+k →
    1-((j:ℝ)+1)*(Mk_val (j+1)-Mk_val j) ≤ rho n

theorem regular_base : ∀ᶠ n : ℕ in atTop,∀ k : ℕ,k ≤ n → RegularBase n k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp Rates.increment_rate
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (N+3),ht.eventually (eventually_ge_atTop 2)]
    with n hn hL k hk
  change 2 ≤ log n at hL
  have hn0 : 0 < n := by omega
  have hlog := log_nonneg (by linarith : 1 ≤ log n)
  refine ⟨hn0,by unfold rho;positivity,fun j hj hj' => ?_⟩
  have h := (hN j (by omega)).2
  have hn' : (0:ℝ) < n := by positivity
  have h₁ := log_le_log hn' (Nat.cast_le (α:=ℝ) |>.mpr hj)
  have he : j+1 ≤ n^2 := by nlinarith
  have h₂ := log_le_log (by positivity : (0:ℝ) < (↑(j+1:ℕ):ℝ)) (Nat.cast_le.mpr he)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₂
  have h₃ := log_le_log (by linarith : 0 < log (↑(j+1:ℕ):ℝ)) h₂
  rw [Real.log_mul (by norm_num) (by linarith)] at h₃
  have h₄ := log_le_log (by norm_num : (0:ℝ) < 2) hL
  have hz : 0 ≤ log (log (↑(j+1:ℕ):ℝ)) := log_nonneg (by linarith)
  rw [← Nat.cast_succ]
  unfold rho
  have hp : 0 < log n := by linarith
  refine h.trans ?_
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    (pow_le_pow_left₀ (by linarith) h₁ _)

lemma RegularBase.shift (hr : RegularBase n k) (hj : n ≤ i+1) (hi : i ≤ n+k) :
    1-(n:ℝ)*(Mk_val (i+1)-Mk_val i) ≤ drift n k := by
  have hn0 := hr.1
  have hn : (0:ℝ) < n := by positivity
  have hv := hr.2.2 i hj hi
  have hc := Mk_val_increment_le_inv i
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hj
  have hp := Nat.cast_le (α:=ℝ) |>.mpr hi
  rw [Nat.cast_succ] at hc hh
  rw [Nat.cast_add] at hp
  have hs := mul_le_mul_of_nonneg_left (hc.trans (one_div_le_one_div_of_le hn hh))
    (sub_nonneg.mpr hh)
  have hq : (((i:ℝ)+1)-n)*(1/n) ≤ ((k:ℝ)+1)/n := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith) hn.le
  unfold drift;linarith

lemma RegularBase.pull (hr : RegularBase n k) (hb : ∀ i,0 < b i) (hi : i ≤ k) :
    extra (n+i) b ≤ extra n b + rho n*((k:ℝ)/n) := by
  have hn0 := hr.1
  have hn : (0:ℝ) < n := by positivity
  have hh (j) (hj : n ≤ j) (hj' : j < n+i) :
      extra (j+1) b-extra j b ≤ rho n/n := by
    have hs := (Append.step_bound j (fun l => (hb l).le)).2
    rw [le_div_iff₀ (by positivity)] at hs
    have hd := hr.2.2 j (by omega) (by omega)
    have h₁ : extra (j+1) b-extra j b ≤ rho n/((j:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      unfold extra step at *;linarith
    exact h₁.trans (div_le_div_of_nonneg_left hr.2.1 hn
      ((Nat.cast_le.mpr hj).trans (by linarith)))
  have h := Rates.telescope_bound (g:=fun j => extra j b) (Nat.le_add_right n i) hh
  rw [Nat.add_sub_cancel_left] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
    (div_nonneg hr.2.1 hn.le))
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

end
end MaynardTaoAnalytic.Relative

