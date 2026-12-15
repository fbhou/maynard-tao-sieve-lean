module

public import KyProject

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Change a measurable integrand on the square by two successive
one-dimensional substitutions. The margins of the support allow the
two upper endpoints to move. -/
variable {q u v : ℝ}

lemma mobius_deriv (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (hv : v ∈ Icc 0 q) :
    HasDerivAt (fun y => ins y u) ((1-u)/(1-u*v)^2) v := by
  have hi := hasDerivAt_id' v
  have hp := denom_pos hq hu hv
  unfold ins
  convert (hi.mul_const (1-u)).div ((hi.mul_const u).const_sub 1)
    (by rw [mul_comm v];exact hp.ne' : 1-v*u ≠ 0) using 1
  rw [mul_comm v u]
  ring

lemma mobius_sub (hq : q ≤ 1/8) (hu : u ∈ Icc 0 q) (g : ℝ → ℝ) :
    (∫ y in Icc 0 (ins q u),g y) =
      ∫ v in Icc 0 q,g (ins v u)*((1-u)/(1-u*v)^2) := by
  have h₀ := hu.1.trans hu.2
  have hv : q ∈ Icc 0 q := ⟨h₀,le_rfl⟩
  have hc : ContinuousOn (fun v => ins v u) (uIcc 0 q) := by
    rw [uIcc_of_le h₀]
    exact fun v h => (mobius_deriv hq hu h).continuousAt.continuousWithinAt
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g:=g) (f':=fun v => (1-u)/(1-u*v)^2) hc
    (fun v h => mobius_deriv hq hu (by
      rw [min_eq_left h₀,max_eq_right h₀] at h;exact Ioo_subset_Icc_self h))
    (fun v _ => div_nonneg (by linarith only [hu.2,hq]) (sq_nonneg _))
  have he : ins 0 u = 0 := by simp [ins]
  rw [he,intervalIntegral.integral_of_le h₀,intervalIntegral.integral_of_le (ins_mem hq hv hu).1,
      ←integral_Icc_eq_integral_Ioc,←integral_Icc_eq_integral_Ioc] at h
  exact h.symm

end
end XorOpenProblems.Ky
