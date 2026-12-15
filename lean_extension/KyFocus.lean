module

public import KyZoom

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

/-! First get a fixed-dilation estimate for the normalized marginal
by testing it against the leading short-coordinate profile. -/
variable {n : ℕ} {x t B : ℝ}

def drift (x : ℝ) (u : Wave n) := mass (rescaled (1-x) u.focus-u.focus)

lemma drift_point (u : Wave n) (s : Large B n) (hx : x ∈ Icc 0 (width B n)) (t : ℝ) :
    spike n t^2*drift x u ≤ 8*mass (u.remnant t)+4*mass (shifted x u t) := by
  have hf : Fit 1 (row u.raw t) := u.good.row_unit _
  have hg := u.target_ok.fit t
  let r := 1-x
  let f := row u.raw t
  let g := u.target t
  have hh : mass (rescaled r g-g) = spike n t^2 * drift x u := by
    exact last_mass (rescaled r u.focus) u.focus (spike n t)
  have h₁ := mass_triangle (scaled_fit_two s hx hg)
    (scaled_fit_two s hx hf) (hg.widen (by norm_num : (1:ℝ) ≤ 2))
  have h₂ := mass_triangle (scaled_fit_two s hx hf)
    (hf.widen (by norm_num : (1:ℝ) ≤ 2)) (hg.widen (by norm_num : (1:ℝ) ≤ 2))
  have h₃ : mass (rescaled r f-rescaled r g) ≤ 2*mass (f-g) :=
    scaled_two s hx (F:=f-g)
  change spike n t^2*drift x u ≤ 8*mass (f-g)+4*mass (rescaled r f-f)
  rw [←hh]
  change mass (rescaled r g-g) ≤ 2*(mass (rescaled r g-rescaled r f)+mass (rescaled r f-g)) at h₁
  rw [mass_swap (rescaled r g) (rescaled r f)] at h₁
  change mass (rescaled r f-g) ≤ 2*(mass (rescaled r f-f)+mass (f-g)) at h₂
  linarith only [h₁,h₂,h₃]

def modulus (B : ℝ) (u : Wave n) := 16*Wave.err 1 u+8256*(dim n*width B n)

lemma modulus_nn (u : Wave n) (s : Large B n) : 0 ≤ modulus B u :=
  add_nonneg (mul_nonneg (by norm_num) (u.err_nn 1))
    (mul_nonneg (by norm_num) (mul_nonneg (dim_pos n).le s.pos.le))

lemma drift_bound (u : Wave n) (s : Large B n) (hx : x ∈ Icc 0 (width B n)) :
    drift x u ≤ modulus B u := by
  have sr : Large 1 n := ⟨zero_lt_one,s.high,by simpa using s.high⟩
  have hi := u.remnant_ok.sq_int 0 (width 1 n)
  have hj := (shifted_plane u s hx).sq_int 0 (width 1 n)
  have hk : IntegrableOn
      (fun t => 8*mass (u.remnant t)+4*mass (shifted x u t)) (Icc 0 (width 1 n)) :=
    (hi.integrable.const_mul _).add (hj.integrable.const_mul _)
  have h := setIntegral_mono_on
    (((spike_bdd n).sq.intervalInt 0 (width 1 n)).integrable.mul_const (drift x u))
    hk measurableSet_Icc (fun t _ => drift_point u s hx t)
  rw [integral_mul_const,integral_add (hi.integrable.const_mul _) (hj.integrable.const_mul _),
    integral_const_mul,integral_const_mul] at h
  change concentration 1 n*drift x u ≤ 8*Wave.err 1 u+_ at h
  have hn : 0 ≤ drift x u := mass_pos _
  unfold modulus
  linarith only [h,shifted_integral u s hx (width 1 n),mul_le_mul_of_nonneg_right
    (concentration_bounds sr le_rfl).1 hn]

lemma modulus_limit (B : ℝ) (u : ∀ n,Wave n) :
    Tendsto (fun n => modulus B (u n)) atTop (𝓝 0) := by
  have h := ((Wave.err_limit (le_refl 1) u).const_mul 16).add ((width_tiny B).const_mul 8256)
  rw [mul_zero,mul_zero,add_zero] at h
  exact h

end
end XorOpenProblems.Ky
