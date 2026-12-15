module

public import FineContract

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

/-! Leading Gram limit for every fixed positive window and a
quantitative contraction error for taking the window to zero later. -/
variable {B ε : ℝ}

def rem (B : ℝ) (u : ∀ n,Wave n) (n : ℕ) :=
  4*overlap B*(mid n*Wave.err B (u n)) +
    2*(overlap B)^2*(16*(mid n*Wave.err 1 (u n))+16512*B)

lemma rem_limit (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (rem B u) atTop (𝓝 ((overlap B)^2*(33024*B))) := by
  have h := ((fine_profile hb u).const_mul (4*overlap B)).add
    ((((fine_profile zero_lt_one u).const_mul 16).add_const (16512*B)).const_mul
      (2*(overlap B)^2))
  convert h using 2
  · rfl
  ring

lemma amp_limit (hb : 0 < B) :
    Tendsto (amplitude B) atTop (𝓝 (overlap B)) := by
  have h := ((width_tiny B).const_sub 1).mul_const (overlap B)
  rw [sub_zero,one_mul] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    ((large_positive hb).mono fun _ s => (amplitude_bounds s).1)
    ((large_positive hb).mono fun _ s => (amplitude_bounds s).2)

lemma small_error (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => ‖smaller B (u n)-expected B (u n)‖) atTop (𝓝 0) := by
  have h := ((rem_limit hb u).div_atTop mid_top).sqrt
  rw [sqrt_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [large_positive hb] with n s
  refine Real.le_sqrt_of_sq_le ?_
  rw [le_div_iff₀ (mid_pos n),mul_comm]
  exact contraction_error s _

lemma small_limit (hb : 0 < B) (u v : ∀ n,Wave n) {c : ℝ}
    (h : ∀ᶠ n in indices,⟪(u n).vec,(v n).vec⟫ = c) :
    Tendsto (fun n => ⟪smaller B (u n),smaller B (v n)⟫) indices
      (𝓝 ((overlap B)^2*c)) := by
  have hs := amp_limit hb
  have h₁ := (((hs.pow 2).mul (Wave.quotient_one u)).mul_const c).mono_left within
  rw [mul_one] at h₁
  have h₂ := (((small_error hb u).mul_const 2).add (hs.abs.mul
    (small_error hb v))).mono_left within
  rw [zero_mul,mul_zero,add_zero] at h₂
  have ha : Tendsto (fun n => ⟪smaller B (u n),smaller B (v n)⟫ -
      ⟪expected B (u n),expected B (v n)⟫) indices (𝓝 0) := by
    apply squeeze_zero_norm' _ h₂
    filter_upwards [(large_positive hb).filter_mono within] with n hn
    rw [Real.norm_eq_abs]
    have h₃ := (abs_real_inner_le_norm (smaller B (u n)-expected B (u n)) (smaller B (v n))).trans
      (mul_le_mul_of_nonneg_left (smaller_bound _ hn) (norm_nonneg _))
    have h₄ := (abs_real_inner_le_norm (expected B (u n)) (smaller B (v n)-expected B (v n))).trans
      (mul_le_mul_of_nonneg_right (expected_bound _ B) (norm_nonneg _))
    rw [inner_sub_left] at h₃
    rw [inner_sub_right] at h₄
    exact (abs_sub_le _ ⟪expected B (u n),smaller B (v n)⟫ _).trans (add_le_add h₃ h₄)
  have he := ha.add h₁
  rw [zero_add] at he
  refine he.congr' ?_
  filter_upwards [h] with n hn
  rw [expected_pair,hn,sub_add_cancel]

lemma small_norm (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => ⟪smaller B (u n),smaller B (u n)⟫) indices (𝓝 ((overlap B)^2)) := by
  simpa only [mul_one] using small_limit hb u u (c:=1) (Eventually.of_forall fun n => by
    rw [real_inner_self_eq_norm_sq,(u n).unit,one_pow])

end
end XorOpenProblems.Transition
