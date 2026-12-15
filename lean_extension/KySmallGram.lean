module

public import KyVector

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

/-! The deletion Gram matrix tends to a scalar multiple of the input
Gram matrix on any sequence of normalized upper waves. -/
variable {n : ℕ} {B : ℝ}

def smaller (B : ℝ) (u : Wave n) := vector (shrink B u)
def expected (B : ℝ) (u : Wave n) := amplitude B n • vector u.focus

lemma smaller_bound (u : Wave n) (s : Large B n) : ‖smaller B u‖ ≤ 2 := by
  have h : ‖smaller B u‖^2 ≤ 2 := by rw [smaller,vector_mass (shrink_fit s u)];exact shrink_mass s u
  nlinarith only [h]

lemma expected_bound (u : Wave n) (B : ℝ) : ‖expected B u‖ ≤ |amplitude B n| := by
  have h := vector_mass u.focus_fit
  have h' : ‖vector u.focus‖ ≤ 1 := by nlinarith only [h,u.focus_le]
  rw [expected,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) h'

lemma error_bound (u : Wave n) (s : Large B n) :
    ‖smaller B u-expected B u‖ ≤ √(defect B u) := by
  rw [Real.le_sqrt (norm_nonneg _) (defect_nn _ _),smaller,expected,
    ←vector_scale u.focus_fit,←vector_sub (shrink_fit s u)
    (show Fit 1 (amplitude B n • u.focus) from u.focus_fit.scale _)]
  rw [vector_mass (fit_sub (shrink_fit s u)
    (show Fit 1 (amplitude B n • u.focus) from u.focus_fit.scale _))]
  exact shrink_error s u

lemma pair_error (s : Large B n) (u v : Wave n) :
    |⟪smaller B u,smaller B v⟫-⟪expected B u,expected B v⟫| ≤
      √(defect B u)*2+|amplitude B n| * √(defect B v) := by
  have h₁ := (abs_real_inner_le_norm (smaller B u-expected B u) (smaller B v)).trans
    (mul_le_mul (error_bound u s) (smaller_bound v s) (norm_nonneg _) (sqrt_nonneg _))
  have h₂ := (abs_real_inner_le_norm (expected B u) (smaller B v-expected B v)).trans
    (mul_le_mul (expected_bound u B) (error_bound v s) (norm_nonneg _) (abs_nonneg _))
  rw [inner_sub_left] at h₁
  rw [inner_sub_right] at h₂
  exact (abs_sub_le _ ⟪expected B u,smaller B v⟫ _).trans (add_le_add h₁ h₂)

lemma expected_pair (B : ℝ) (u v : Wave n) :
    ⟪expected B u,expected B v⟫ =
      (amplitude B n)^2*(u.lam/mid n)*⟪u.vec,v.vec⟫ := by
  rw [expected,expected,real_inner_smul_left,real_inner_smul_right,
    vector_dot u.focus_fit v.focus_fit,u.focus_pair]
  ring

lemma small_pair_limit (hb : 1 ≤ B) (u v : ∀ n,Wave n) {c : ℝ}
    (h : ∀ᶠ n in indices,⟪(u n).vec,(v n).vec⟫ = c) :
    Tendsto (fun n => ⟪smaller B (u n),smaller B (v n)⟫) indices
      (𝓝 ((overlap B)^2*c)) := by
  have hs := amplitude_limit hb
  have h₁ := (((hs.pow 2).mul (Wave.quotient_one u)).mul_const c).mono_left within
  rw [mul_one] at h₁
  have h₂ := (((defect_limit hb u).sqrt.mul_const 2).add
    (hs.abs.mul (defect_limit hb v).sqrt)).mono_left within
  rw [sqrt_zero,zero_mul,mul_zero,add_zero] at h₂
  have ha : Tendsto (fun n => ⟪smaller B (u n),smaller B (v n)⟫ -
      ⟪expected B (u n),expected B (v n)⟫) indices (𝓝 0) := by
    apply squeeze_zero_norm' _ h₂
    filter_upwards [(large_eventually hb).filter_mono within] with n hn
    rw [Real.norm_eq_abs]
    exact pair_error hn _ _
  have he := ha.add h₁
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [h] with n hn
  rw [expected_pair,hn,sub_add_cancel]

lemma small_diag_limit (hb : 1 ≤ B) (u : ∀ n,Wave n) :
    Tendsto (fun n => ⟪smaller B (u n),smaller B (u n)⟫) indices (𝓝 ((overlap B)^2)) := by
  simpa only [mul_one] using small_pair_limit hb u u (c:=1) (Eventually.of_forall fun n => by
    rw [real_inner_self_eq_norm_sq,(u n).unit,one_pow])

end
end XorOpenProblems.Ky
