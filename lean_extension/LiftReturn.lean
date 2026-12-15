module

public import LiftInsert
public import LiftRow

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A one-sided pairing estimate. The lost factor of t after removing
the final coordinate costs at most twice the width. -/
variable {n : ℕ} {B t : ℝ}

lemma lost_factor (_s : Large B n) (u : Wave n) (ht : t ∈ Icc 0 (Ky.width B n)) :
    t*Ky.weight B n t*dot (pull u t) u.focus ≤
      Ky.width B n*(Ky.weight B n t^2+mass (pull u t))/2 := by
  have h₁ := scaled_dot ((pull_plane u).fit t) u.focus_fit 1 (Ky.weight B n t)
  have h₂ := mul_le_mul_of_nonneg_left u.focus_le (sq_nonneg (Ky.weight B n t))
  have h : Ky.weight B n t*dot (pull u t) u.focus ≤
      (Ky.weight B n t^2+mass (pull u t))/2 := by linarith only [h₁,h₂]
  rw [mul_assoc, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left h ht.1).trans (mul_le_mul_of_nonneg_right ht.2
    (div_nonneg (add_nonneg (sq_nonneg _) (mass_pos _)) (by norm_num)))

lemma mixed_lower (s : Large B n) (u : Wave n) :
    ⟪smaller B u,vector u.focus⟫-2*Ky.width B n ≤
    dim n/√(freq n)*⟪toL2 (Charge.column u.f),atPos B u (penult n)⟫ := by
  let I := Icc 0 (Ky.width B n)
  have hs : IntegrableOn (fun t => Ky.weight B n t * dot (pull u t) u.focus) I :=
    ((weight_bdd s).mul (((pull_plane u).dot2 (Plane.const u.focus_fit)).comp
      (u:=fun t : ℝ => (t,0)) (by fun_prop))).intervalInt _ _
  have ht : IntegrableOn (fun t => t*Ky.weight B n t * dot (pull u t) u.focus) I := by
    simp only [mul_assoc]
    exact IntegrableOn.continuousOn_mul (g:=fun t : ℝ => t) continuousOn_id hs isCompact_Icc
  have hw := (weight_bdd s).sq.intervalInt 0 (Ky.width B n)
  have hm := (pull_plane u).sq_int 0 (Ky.width B n)
  have hu := (hw.integrable.add hm.integrable).const_mul (Ky.width B n)
  have h := setIntegral_mono_on ht (hu.div_const 2) measurableSet_Icc
    (fun _ hv => lost_factor s u hv)
  simp only [Pi.add_apply] at h
  rw [integral_div,integral_const_mul,integral_add hw hm] at h
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add (weight_sq s) (pull_mass u s)) s.pos.le
  rw [other_column s,smaller,vector_dot (shrink_fit s u) u.focus_fit,shrink,foldIn,
    ((pull_plane u).mul (weight_bdd s)).average_dot _ u.focus_fit.toBFn]
  simp_rw [dot_scale,sub_mul,one_mul]
  rw [integral_sub hs ht]
  unfold I at *
  linarith only [h,h₁,s.pos]

lemma transfer (s : Large B n) (u : Wave n) :
    ⟪smaller B u,vector u.focus⟫-3*Ky.width B n ≤ dot (marginal (raised B u)) u.raw := by
  have hp := Real.sqrt_pos.mpr (freq_pos n)
  have h := mul_le_mul_of_nonneg_left (abs_le.mp (diag_column s u)).1 (inv_pos.mpr hp).le
  rw [mul_neg,mul_comm (Ky.width B n),inv_mul_cancel_left₀ hp.ne'] at h
  rw [raised_column s]
  linarith only [h,mixed_lower s u]

end
end XorOpenProblems.Transition
