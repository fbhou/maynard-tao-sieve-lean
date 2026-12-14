module

public import MaynardTaoAnalytic.GapScales
public import MaynardTaoAnalytic.NormRate

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Paper IV, high-dimensional spectral gap. The index in gamma is
the actual dimension. The values in dimensions zero and one are unused. -/
open Topology
variable {n : ℕ} {N T L α : ℝ}

def gamma : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n+2 => gap n

lemma two_sided (n : ℕ) :
    0 < gamma (n+2) ∧ gamma (n+2) ≤ Mk_val (n+2)-Mk_val (n+1) ∧
    Mk_val (n+2)-Mk_val (n+1) < 1/(↑(n+2:ℕ):ℝ) := by
  have h := (spectralGap_pos (units_pos (n+2))).2
  rw [boundary] at h
  exact ⟨gap_pos n,h,(Mk_increment_lt_inv n).2⟩

lemma at_scale (hn : N = (↑(n+2:ℕ):ℝ)) (ht : T = Mk_val (n+2))
    (hl : L = log N) (hw : α = width L)
    (hL : 1000 ≤ L) (hn' : L^12 ≤ N) (ha : α ≤ 1/10000)
    (hs : 1000*(1760000*(log L/L)^2) ≤ 1)
    (ht1 : 1 ≤ T) (ht2 : T ≤ L+1) (hi : 1-N*(T-Mk_val (n+1)) ≤ α) :
    exp (-2112000000*N*(log L/L)^2) ≤ gamma (n+2) := by
  obtain ⟨hN,hN',hα,hP,hD⟩ := scales hL hn' hw
  have hN0 : 0 < N := by linarith
  have ht0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < α := lt_of_lt_of_le (by positivity) hα
  have hratio : (1-α)*T ≤ Mk_val (n+1) := by
    have hx : T-Mk_val (n+1) ≤ 1/N := by rw [hn,ht];exact (Mk_increment_lt_inv n).2.le
    have he : 1/N ≤ α := (div_le_iff₀ hN0).mpr (by linarith)
    nlinarith
  have hp : Narrow n N T α :=
    ⟨⟨hn,ht,ht0,ha0,by linarith,by linarith,hratio⟩,ha,by linarith⟩
  have hPU := price_upper hN0 hL hw hα
  have hPL := price_ge hN0.le (by positivity : 0 < 10*α) (by linarith)
  refine le_trans ?_ (hp.finite_gap hN ht1 (by linarith) (by linarith)
    (by linarith) (by linarith [mul_le_mul_of_nonneg_left hs hN0.le]))
  exact exp_le_exp.mpr (by linarith)

/-- The lower estimate uses a numerical absolute constant. -/
theorem high_dimensional_gap :
    ∀ᶠ n : ℕ in atTop,exp (-2112000000*n*(log (log n)/log n)^2) ≤ gamma n := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp Rates.increment_rate
  have hc := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually scale_eventually
  filter_upwards [eventually_ge_atTop (J+2),hc,Relative.base_upper,
    Mk_val_tendsto_atTop.eventually (eventually_ge_atTop 1)] with k hk he ht hh
  obtain ⟨n,rfl⟩ : ∃ n,k = n+2 := ⟨k-2,by omega⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := he
  exact at_scale rfl rfl rfl rfl h₁ h₂ h₃ h₄ hh ht (hJ (n+1) (by omega)).2

theorem subexponential_gap :
    Tendsto (fun n : ℕ => log (gamma n)/(n:ℝ)) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hl := ((h.comp Relative.log_grows).pow 2).const_mul (-2112000000:ℝ)
  norm_num at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (tendsto_const_nhds (x:=(0:ℝ))) ?_ ?_
  · filter_upwards [high_dimensional_gap,eventually_gt_atTop 0] with n hn hn'
    have hp := (exp_pos _).trans_le hn
    have hz := (Real.le_log_iff_exp_le hp).mpr hn
    rw [le_div_iff₀ (by positivity : (0:ℝ) < n)]
    exact le_trans (by apply le_of_eq;ring) hz
  filter_upwards [eventually_ge_atTop 2] with k hk
  obtain ⟨n,rfl⟩ : ∃ n,k = n+2 := ⟨k-2,by omega⟩
  have hp := two_sided n
  have hu := hp.2.1.trans hp.2.2.le
  have hz := hu.trans ((one_div_le_one_div_of_le zero_lt_one
    (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n])).trans_eq (one_div_one))
  exact div_nonpos_of_nonpos_of_nonneg (log_nonpos hp.1.le hz) (by positivity)

end
end MaynardTaoAnalytic.Gap

