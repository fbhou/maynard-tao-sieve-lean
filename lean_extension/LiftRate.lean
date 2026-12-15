module

public import LiftPair
public import KyGap
public import FineLimit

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

/-! The shift that keeps the second level close to the new
Rayleigh quotient. The gap can be arbitrarily small. -/
def sizeGap (n : ℕ) := dim n*gap (n+1)
def shiftLv (n : ℕ) := 1/dim n-gap (n+1)
def past (n : ℕ) := dim n*(mid n-Mk_val (n+2))

lemma sizeGap_pos (n : ℕ) : 0 < sizeGap n := mul_pos (dim_pos _) (gap_pos _)

lemma sizeGap_one (n : ℕ) : sizeGap n ≤ 1 :=
  (Variation.scaled_bounds (n+3)).2

lemma shiftLv_nonneg (n : ℕ) : 0 ≤ shiftLv n :=
  sub_nonneg.mpr (le_div_iff₀ (dim_pos n) |>.mpr (by rw [mul_comm];exact sizeGap_one n))

lemma shiftLv_eq (n : ℕ) : dim n*shiftLv n = 1-sizeGap n := by
  rw [shiftLv,mul_sub,mul_div_cancel₀ _ (dim_pos _).ne',sizeGap]

lemma past_limit : Tendsto past atTop (𝓝 1) := by
  refine (pointwise_increment.comp (tendsto_add_atTop_nat 1)).congr fun n => ?_
  simp only [past,mid,dim,Function.comp_apply,adjacentIncrement,Nat.cast_add,Nat.cast_ofNat]
  ring

lemma gap_small : Tendsto gap atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (↑(n+2:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  exact squeeze_zero (fun n => (gap_pos n).le)
    (fun n => (two_sided n).2.1.trans (two_sided n).2.2.le)
    (tendsto_const_nhds.div_atTop h)

lemma gap_near :
    Tendsto (fun n => sizeGap n-dim n*gap n) atTop (𝓝 0) := by
  have h := (Ky.gap_change.comp (tendsto_add_atTop_nat 2)).sub gap_small
  rw [sub_zero] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply,show ∀ n : ℕ,gamma (n+2)=gap n from fun _ => rfl,
    sizeGap,dim]
  push_cast;ring

lemma sizeGap_mul {f : ℕ → ℝ} (h : Tendsto f indices (𝓝 0)) :
    Tendsto (fun n => sizeGap n*f n) indices (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp h)
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (sizeGap_pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sizeGap_one _)

lemma unit_gram {B : ℝ} (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => dim n*(⟪larger B (u n),larger B (u n)⟫-
      ⟪smaller B (u n),smaller B (u n)⟫)) atTop (𝓝 (rho B)) := by
  have h := (width_tiny B).const_mul (2*cost B)
  rw [mul_zero] at h
  have hd : Tendsto (diag B) atTop (𝓝 (rho B)) := by
    have hh := ((width_tiny B).const_sub 1).mul_const (rho B)
    rw [sub_zero,one_mul] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
      ((large_positive hb).mono fun _ hs => (diag_bounds hs).1)
      ((large_positive hb).mono fun _ hs => (diag_bounds hs).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Tendsto _ atTop (𝓝 (rho B)) from sub_zero (rho B) ▸ hd.sub h)
    (show Tendsto _ atTop (𝓝 (rho B)) from add_zero (rho B) ▸ hd.add h) ?_ ?_
  all_goals
    filter_upwards [large_positive hb] with n hs
    have hx := gram_error hs (u n) (u n)
    rw [real_inner_self_eq_norm_sq (u n).vec,Wave.unit,one_pow,mul_one,abs_le] at hx
    linarith only [hx.1,hx.2]

lemma large_norm {B : ℝ} (hb : 0 < B) (u : ∀ n,Wave n) :
    Tendsto (fun n => ⟪larger B (u n),larger B (u n)⟫) indices (𝓝 (overlap B^2)) := by
  have h := (((unit_gram hb u).div_atTop dim_top).mono_left within).add (small_norm hb u)
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [mul_div_cancel_left₀ _ (dim_pos n).ne',sub_add_cancel]

end
end XorOpenProblems.Transition
