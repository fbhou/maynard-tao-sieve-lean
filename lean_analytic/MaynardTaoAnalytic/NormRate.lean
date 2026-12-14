module

public import MaynardTaoAnalytic.DyadicRate

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum the error using a telescoping logarithmic potential instead
of a dyadic series. -/
open Topology Asymptotics

lemma remainder_limit : Tendsto remainder atTop (𝓝 0) := by
  change Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0)
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

def compensated (n : ℕ) :=
  Mk_val n - log n - 1/(n:ℝ) - 176000 * remainder (log n)

lemma compensation_step : ∀ᶠ n : ℕ in atTop, compensated n ≤ compensated (n+1) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht' := tendsto_log_atTop.comp (ht.comp (tendsto_add_atTop_nat 1))
  filter_upwards [increment_defect,eventually_ge_atTop 1,ht.eventually (eventually_gt_atTop 1),
    ht'.eventually (eventually_ge_atTop 4)] with n hn hn0 h₁ h₂
  change 1 < log n at h₁
  change 4 ≤ log (log ((n+1:ℕ):ℝ)) at h₂
  have hp : (0:ℝ)<n := by exact_mod_cast hn0
  have hp' : (0:ℝ)<(↑(n+1:ℕ):ℝ) := by positivity
  have hm : log n ≤ log ((n+1:ℕ):ℝ) :=
    log_le_log hp (Nat.cast_le.mpr (Nat.le_succ _))
  have hi : 1/((n+1:ℕ):ℝ) ≤ log ((n+1:ℕ):ℝ) - log n ∧
      log ((n+1:ℕ):ℝ) - log n ≤ 1/(n:ℝ) := by
    rw [← log_div hp'.ne' hp.ne']
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact ⟨inv_succ_le_log_ratio m,log_ratio_le_inv m⟩
  have h₂' : log ((n+1:ℕ):ℝ) ≤ 2*log n := by
    have h : 1/(n:ℝ) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hn0)
    linarith [hi.2]
  have hu := remainder_step (by linarith : 0 < log n) hm h₂' h₂
  have hs := hi.1
  have h₃ := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ decay (log ((n+1:ℕ):ℝ)) from div_nonneg (by linarith) (sq_nonneg _))
  obtain ⟨_,h₄⟩ := hn
  rw [div_mul_eq_mul_div,one_mul] at h₃
  rw [mul_div_assoc,delta] at h₄
  unfold compensated
  linarith [hi.2]

lemma compensation_limit : Tendsto compensated atTop (𝓝 sieveConstant) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hz := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := (sieveConstant_spec.2.1.sub hz).sub ((remainder_limit.comp ht).const_mul 176000)
  rw [mul_zero,sub_zero,sub_zero] at h;exact h

theorem compensated_le : ∀ᶠ n : ℕ in atTop, compensated n ≤ sieveConstant := by
  obtain ⟨J,hJ⟩ := eventually_atTop.1 compensation_step
  filter_upwards [eventually_ge_atTop J] with n hn
  refine ge_of_tendsto compensation_limit ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m h ih => exact ih.trans (hJ m (by omega))

theorem norm_rate : ∀ᶠ n : ℕ in atTop,
    0 ≤ Mk_val n-log n-sieveConstant ∧
    Mk_val n-log n-sieveConstant ≤ 176001 * remainder (log n) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [compensated_le,eventually_gt_atTop (0:ℕ),ht.eventually
    (eventually_ge_atTop (10^6:ℝ))] with n hn hn0 hL
  have hN : 0 < (n:ℝ) := by positivity
  have he : 1/(n:ℝ) ≤ remainder (log n) := by
    unfold remainder
    obtain ⟨hl,_⟩ := log_small (show (10^6:ℝ) ≤ log n from hL)
    exact div_le_div₀ (by linarith) hl (by change (10^6:ℝ) ≤ log n at hL;linarith)
      (log_le_self hN.le)
  unfold compensated at hn
  constructor <;> linarith [sieveConstant_spec.2.2 n hn0]

theorem norm_isBigO :
    (fun n : ℕ => Mk_val n-log n-sieveConstant) =O[atTop]
      (fun n : ℕ => log (log n)/log n) := by
  refine IsBigO.of_bound 176001 ?_
  filter_upwards [norm_rate] with n hn
  rw [Real.norm_of_nonneg hn.1,Real.norm_eq_abs]
  exact hn.2.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))

end
end MaynardTaoAnalytic.Rates
