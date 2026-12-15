module

public import LiftReturn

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

/-! Transfer the short-window error to the new marginal. -/
variable {n : ℕ} {B : ℝ}

def distance (B : ℝ) (u : Wave n) :=
  ‖vector (marginal (raised B u))-amplitude B n • u.vec‖^2

def leakage (B : ℝ) (u : Wave n) :=
  mid n*(massL B u-massS B u)+(Mk_val (n+4)-mid n)*massL B u+
    6*amplitude B n*(mid n*Ky.width B n)+amplitude B n^2*u.lost

lemma distance_control (s : Large B n) (u : Wave n) :
    mid n*distance B u ≤ mid n*‖smaller B u-expected B u‖^2+leakage B u := by
  have hp := mid_pos n
  have hq := amplitude_pos s
  have h := transfer s u
  have hh := mul_le_mul_of_nonneg_left h (mul_nonneg hp.le hq.le)
  have hv : dot (marginal (raised B u)) u.raw =
      ⟪vector (marginal (raised B u)),u.vec⟫ := by
    rw [←vector_dot (raised_fit s u).marg u.good,Wave.raw,vector_ext]
    rfl
  rw [hv] at hh
  have he : mid n*‖vector u.focus‖^2 = u.lam := by
    rw [vector_mass u.focus_fit,u.focus_mass,mul_div_cancel₀ _ hp.ne']
  rw [distance,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,u.unit,mul_one,sq_abs,
    vector_mass (raised_fit s u).marg,real_inner_smul_right,expected,norm_sub_sq_real,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_right,
    ←real_inner_self_eq_norm_sq (smaller B u)]
  rw [leakage,massS,Wave.lost]
  linarith only [marginal_cap s u,hh,congrArg (amplitude B n^2 * ·) he]

lemma width_zero (B : ℝ) :
    Tendsto (fun n => mid n*Ky.width B n) atTop (𝓝 0) := by
  refine ((tendsto_const_nhds (x:=2*B)).div_atTop dim_top).congr fun n => ?_
  have := dim_pos n
  have := mid_pos n
  unfold Ky.width freq;field_simp

lemma late_small :
    Tendsto (fun n => Mk_val (n+4)-mid n) atTop (𝓝 0) :=
  squeeze_zero (fun n => nonneg_of_mul_nonneg_right (step_sizes n).2.1 (dim_pos n))
    (fun n => (le_div_iff₀ (dim_pos n)).mpr (by rw [mul_comm];exact (step_sizes n).2.2))
    (tendsto_const_nhds.div_atTop dim_top)

lemma leakage_zero (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => leakage B (u n)) indices (𝓝 0) := by
  have h₀ : Tendsto (fun n => mid n*(massL B (u n)-massS B (u n))) atTop (𝓝 0) := by
    have h := mid_over_dim.mul (unit_gram hb u)
    rw [zero_mul] at h
    refine h.congr fun n => ?_
    rw [←mul_assoc,div_mul_cancel₀ _ (dim_pos n).ne']
    rfl
  have h₁ := (late_small.mono_left within).mul (large_norm hb u)
  have h₂ := ((amp_limit hb).const_mul 6).mul (width_zero B)
  have h₃ := ((amp_limit hb).pow 2).mul (Wave.loss_zero u)
  have h := (((h₀.mono_left within).add h₁).add
    (h₂.mono_left within)).add (h₃.mono_left within)
  simp only [zero_mul,mul_zero,zero_add] at h
  exact h

end
end XorOpenProblems.Transition
