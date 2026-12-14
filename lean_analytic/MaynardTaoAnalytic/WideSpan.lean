module

public import MaynardTaoAnalytic.ZoneLower

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The harmonic span up to n² exceeds (log n)-2. Throughout this
larger window the increment estimate has the same order as at n. -/
variable {n k : ℕ} {q K ε : ℝ}

def Wide (n : ℕ) : Prop := 0 ≤ rho n ∧ ∀ N,n < N → N ≤ n^2 → baseLoss N ≤ rho n

theorem wide_eventually : ∀ᶠ n : ℕ in atTop,Wide n := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp Rates.increment_rate
  filter_upwards [eventually_ge_atTop (a+3),log_grows.eventually (eventually_ge_atTop 2)]
    with n hn hL
  change 2 ≤ log n at hL
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog := log_nonneg (by linarith : 1 ≤ log n)
  refine ⟨by unfold rho;positivity,fun N hi hi' => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  have h := (ha j (by omega)).2
  have h₁ := log_le_log hn0 (Nat.cast_le (α:=ℝ) |>.mpr hi.le)
  have h₂ := log_le_log (by positivity : (0:ℝ) < (↑(j+1:ℕ):ℝ)) (Nat.cast_le.mpr hi')
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at h₂
  have h₃ := log_le_log (by linarith : 0 < log (↑(j+1:ℕ):ℝ)) h₂
  rw [Real.log_mul (by norm_num) (by linarith)] at h₃
  have h₄ := log_le_log (by norm_num : (0:ℝ) < 2) hL
  have hz : 0 ≤ log (log (↑(j+1:ℕ):ℝ)) := log_nonneg (by linarith)
  have hp : 0 < log n := by linarith
  rw [baseLoss,Nat.succ_sub_one,rho]
  refine h.trans ?_
  exact div_le_div₀ (by positivity) (by linarith) (by positivity)
    (pow_le_pow_left₀ (by linarith) h₁ _)

lemma wide_length (hn : 2 ≤ n) (hu : Mk_val n ≤ log n+1) :
    log n-2 ≤ span n (n^2-n) := by
  have he : n+(n^2-n)=n^2 := Nat.add_sub_of_le (by nlinarith)
  have hh := norm_span n (n^2-n)
  rw [he] at hh
  have hl := log_prefix (n:=n^2) (by nlinarith)
  rw [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] at hl
  linarith

lemma choose_span (hn : 2 ≤ n) (hl : 4 ≤ log n) (hu : Mk_val n ≤ log n+1)
    (hK : 1 ≤ K) (he : ε ≤ 1/8) (hs : 2*K*q ≤ ε)
    (hq : 1/(n:ℝ) ≤ q) :
    ∃ k : ℕ,n+k ≤ n^2 ∧ K*Mk_val n*q ≤ span n k ∧ span n k ≤ 2*(K*Mk_val n*q) ∧
      0 < span n k ∧ Mk_val (n+k) ≤ (1+ε)*Mk_val n := by
  have hq0 : 0 < q := (by positivity : (0:ℝ)<1/(n:ℝ)).trans_le hq
  have hp : 1 ≤ Mk_val n := by rw [← Mk_val_one];exact Mk_val_mono (by omega)
  have hp' : 0 < Mk_val n := by linarith
  have hm : 1/(n:ℝ) ≤ K*Mk_val n*q := hq.trans
    (le_mul_of_one_le_left hq0.le (one_le_mul_of_one_le_of_one_le hK hp))
  have hv : 2*(K*Mk_val n*q) ≤ ε*Mk_val n := by
    linarith only [mul_le_mul_of_nonneg_right hs hp'.le]
  have hw : K*Mk_val n*q ≤ span n (n^2-n) := by
    refine le_trans ?_ (wide_length hn hu)
    linarith only [hv,hl,hu,mul_le_mul_of_nonneg_right he hp'.le]
  obtain ⟨k,hk,hk',hk''⟩ := span_choice (by omega : 1 ≤ n) hw hm
  have hn' : n ≤ n^2 := by nlinarith
  exact ⟨k,by omega,hk',hk'',(by positivity : 0 < K*Mk_val n*q).trans_le hk',
    by linarith only [norm_span n k,hk'',hv]⟩

end
end MaynardTaoAnalytic.Relative.Adapt

