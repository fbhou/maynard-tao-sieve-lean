module

public import MaynardTaoAnalytic.AverageScales
public import MaynardTaoAnalytic.WindowFraction

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Choose one short integer window for an entire appended list. -/
open Topology
variable {ε H A : ℝ}

theorem choose_window (H A : ℝ) (hH : 2 ≤ H) (hε : 0 < ε) (he : ε ≤ 1/8) :
    ∃ δ C : ℝ,∀ᶠ n : ℕ in atTop,∀ q : ℝ,0 ≤ q → q ≤ smallTail n →
      WindowData n (shortWidth n C q) ε δ H (2*log n) (shiftSize n H C q) q
        (multiplier A*q + 1/(n:ℝ)^2) := by
  obtain ⟨δ,hδ,_,ha⟩ := prefix_accuracy hε he
  let C := 432*H*multiplier A/(ε*δ)
  have hHp : 0 < H := by linarith
  have hμ : 0 < multiplier A := exp_pos _
  have hC : 0 < C := by unfold C;positivity
  have hc : 432*H*multiplier A ≤ ε*δ*C := by
    unfold C;rw [mul_div_cancel₀ _ (mul_pos hε hδ).ne']
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (Mk_val_tendsto_atTop.eventually
    (eventually_ge_atTop (max (2*H) (1/δ))))
  refine ⟨δ,C,?_⟩
  filter_upwards [eventually_ge_atTop (J+2),scale_limits H C A hε hδ,regular_base]
    with n hn hs hreg q hq hq'
  obtain ⟨hL,hM,h₁,h₂,h₃,h₄,h₅⟩ := hs
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL0 : 0 < log n := by linarith
  have hL1 : 1 ≤ log n := by linarith
  have hmn := hJ (n-1) (by omega)
  have hmp := (le_max_left _ _).trans hmn
  have hmk : 1/Mk_val (n-1) ≤ δ := by
    rw [div_le_iff₀ (by linarith : 0 < Mk_val (n-1)),mul_comm]
    exact (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hmn)
  let k := shortWidth n C q
  have hfl : (k:ℝ) ≤ (n:ℝ)*(C*log n*q) := Nat.floor_le (by positivity)
  have hfr : (n:ℝ)*(C*log n*q) ≤ k+1 := (Nat.lt_floor_add_one _).le
  obtain ⟨hw,hv,hw'⟩ := small_width hL1 hHp hC hq hq' h₁
  have hk : k ≤ n := Nat.cast_le (α:=ℝ) |>.mp
    (hfl.trans (mul_le_of_le_one_right hn0.le (hw.trans hv)))
  have hk' : (k:ℝ)/n ≤ C*log n*q := (div_le_iff₀ hn0).mpr (by linarith)
  have hr := hreg k hk
  have hu : multiplier A*q+1/(n:ℝ)^2 ≤ shiftedCap n A :=
    add_le_add (mul_le_mul_of_nonneg_left hq' hμ.le) le_rfl
  refine ⟨hr,ha,hε,he,hδ,hH,by omega,hmp,hmk,hu.trans h₂,?_,?_,by positivity,?_,?_,?_⟩
  · change 54*H*q+(k:ℝ)/n ≤ (54*H+C)*log n*q
    linarith only [hk',mul_le_mul_of_nonneg_right hL1 (by positivity : 0 ≤ 54*H*q)]
  · unfold shiftSize;linarith
  · exact frequency_arith hn0 hL1 hHp hC hε hδ hc (Nat.cast_nonneg (α:=ℝ) k)
      rfl hfl hfr hw' h₅
  · have h := (mul_le_mul_of_nonneg_left hu
      (by positivity : 0 ≤ (54*H+C)*log n)).trans (le_trans (by apply le_of_eq;ring) h₃)
    unfold shiftSize
    linarith only [mul_le_mul_of_nonneg_right h hq]
  · have hk'' := mul_le_mul_of_nonneg_left hk' hr.2.1
    change rho n*((k:ℝ)/n) ≤ ε*q
    linarith only [hk'',mul_le_mul_of_nonneg_right h₄ hq]

end
end MaynardTaoAnalytic.Relative

