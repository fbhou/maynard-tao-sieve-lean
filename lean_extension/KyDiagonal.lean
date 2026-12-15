module

public import KyWeights

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The diagonal mass and its first moment. -/
variable {n : ℕ} {B : ℝ}

lemma diag_cont (B : ℝ) (n : ℕ) :
    ContinuousOn (fun x => win B n x ^ 2 * (1-x)^(n+3)) (Icc 0 (width B n)) :=
  ((win_cont B n _).pow 2).mul (by fun_prop)

lemma diag_bounds (s : Large B n) :
    (1-dim n*width B n)*rho B ≤ diag B n ∧ diag B n ≤ rho B := by
  have hi := (diag_cont B n).integrableOn_Icc (μ:=volume)
  have hj := (win_bdd B n).sq.intervalInt 0 (width B n)
  rw [diag,←win_sq s,←integral_const_mul]
  constructor
  · refine setIntegral_mono_on (hj.integrable.const_mul _) hi measurableSet_Icc ?_
    intro x hx
    rw [mul_comm (win B n x ^ 2)]
    exact mul_le_mul_of_nonneg_right (by linarith only [shrink_power s hx le_rfl]) (sq_nonneg _)
  refine setIntegral_mono_on hi hj measurableSet_Icc ?_
  exact fun x hx => mul_le_of_le_one_right (sq_nonneg _) (power_range s hx le_rfl).2

lemma diag_pos (s : Large B n) : 0 ≤ diag B n :=
  le_trans (mul_nonneg (by linarith only [s.bound] : 0 ≤ 1-dim n*width B n)
    (rho_pos s.bpos).le) (diag_bounds s).1

lemma diag_limit (hb : 1 ≤ B) : Tendsto (diag B) atTop (𝓝 (rho B)) := by
  have hh := ((width_tiny B).const_sub 1).mul_const (rho B)
  rw [sub_zero,one_mul] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    ((large_eventually hb).mono fun _ hs => (diag_bounds hs).1)
    ((large_eventually hb).mono fun _ hs => (diag_bounds hs).2)

lemma extra_nn (s : Large B n) : 0 ≤ extra B n :=
  setIntegral_nonneg measurableSet_Icc (fun x hx =>
    mul_nonneg hx.1 (mul_nonneg (sq_nonneg _) (le_trans
      (by norm_num : (0:ℝ) ≤ 1/2) (power_range s hx le_rfl).1)))

lemma extra_bound (s : Large B n) :
    freq n*extra B n ≤ 1/2-rho B := by
  refine le_trans ?_ (le_sub_iff_add_le'.mpr (total_price s.bpos))
  rw [← win_first s,extra]
  apply mul_le_mul_of_nonneg_left _ (freq_pos n).le
  have h₁ : ContinuousOn (fun x => x*(win B n x ^ 2 * (1-x)^(n+3))) (Icc 0 (width B n)) :=
    continuousOn_id.mul (diag_cont _ _)
  have h₂ : ContinuousOn (fun x => x*win B n x^2) (Icc 0 (width B n)) :=
    continuousOn_id.mul ((win_cont _ _ _).pow _)
  refine setIntegral_mono_on h₁.integrableOn_Icc h₂.integrableOn_Icc measurableSet_Icc ?_
  intro x hx
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
    (power_range s hx le_rfl).2) hx.1

lemma diag_small (s : Large B n) : diag B n ≤ 1/2 := by
  linarith only [(diag_bounds s).2,first_nn B,total_price s.bpos]

lemma weight_limits (s : Large B n) {x : ℝ} (hx : x ∈ Icc 0 (width B n)) :
    0 ≤ weight B n x ∧ weight B n x ≤ win B n x :=
  ⟨mul_nonneg (le_trans (by norm_num : (0:ℝ) ≤ 1/2)
    (power_range s hx (by omega : n+2 ≤ n+3)).1) (win_limits _ _ _).1,
    mul_le_of_le_one_left (win_limits _ _ _).1 (power_range s hx (by omega : n+2 ≤ n+3)).2⟩

lemma weight_sq (s : Large B n) :
    (∫ x in Icc 0 (width B n),weight B n x ^ 2) ≤ 1 := by
  have h₁ := (weight_bdd s).sq.intervalInt 0 (width B n)
  have h₂ := (win_bdd B n).sq.intervalInt 0 (width B n)
  refine le_trans (setIntegral_mono_on h₁ h₂ measurableSet_Icc
    (fun x hx => pow_le_pow_left₀ (weight_limits s hx).1 (weight_limits s hx).2 _)) ?_
  rw [win_sq s]
  linarith only [first_nn B,total_price s.bpos]

end
end XorOpenProblems.Ky
