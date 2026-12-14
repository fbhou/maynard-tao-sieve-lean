module

public import MaynardTaoAnalytic.TriangleTests

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rational to real conversion of the uniform trial bounds. -/
open Set Grid

def tri (x y : ℝ) := 0 ≤ x ∧ 0 ≤ y ∧ x+y ≤ 1

lemma tri.flipped {x y : ℝ} (h : tri x y) : tri y x := by
  exact ⟨h.2.1,h.1,by rw [add_comm];exact h.2.2⟩

lemma good_means {p : Table} {B : ℤ} (hb : 0 < B)
    (hg : good p B = true) {x y : ℝ} (h : tri x y) :
    |step (trial p) x y - target * trial p x y| ≤ 1 / (B:ℝ) := by
  have hv := on_triangle hg hb.le h.1 h.2.1 h.2.2
  have hD : 0 < ((denom (slack p)):ℝ) := by unfold Grid.denom;positivity
  have hd := digits_pos
  have hb' : (0:ℝ) < B := by exact_mod_cast hb
  let K := (denom (slack p):ℝ)*digits*digits
  have he : val x y (defect p) = K*(step (trial p) x y - target * trial p x y) := by
    rw [defect,val_add,val_scale,val_scale,transform_val]
    unfold trial target K
    rw [step_div]
    push_cast;field_simp;ring
  rw [he,abs_mul,abs_of_pos (by unfold K;positivity : 0 < K)] at hv
  push_cast at hv
  rw [le_div_iff₀ hb']
  apply le_of_mul_le_mul_left _ (show 0 < K by unfold K;positivity)
  unfold K at *
  linarith only [hv]

lemma baseline_val (x y : ℝ) :
    val x y baseline = 80 + 172*(1-x-y)^3 + (105*y^2+72*x^2)*(1-x-y) +
      76*(x-y)^2 + 3*x^3 + 2*(x-(1-x-y))^2 := by
  norm_num [baseline,val,Certificate.Z.val]
  ring

lemma baseline_low {x y : ℝ} (h : tri x y) : 80 ≤ val x y baseline := by
  have hx := h.1
  have hl : 0 ≤ 1-x-y := by linarith [h.2.2]
  rw [baseline_val]
  linarith only [show 0 ≤ 172*(1-x-y)^3 + (105*y^2+72*x^2)*(1-x-y) +
      76*(x-y)^2 + 3*x^3 + 2*(x-(1-x-y))^2 by positivity]

def small := trial coarse
def large := trial fine

lemma small_flip (x y : ℝ) : small x y = small y x := by
  unfold small trial
  rw [identical coarse_swap x y,val_swap]
lemma large_flip (x y : ℝ) : large x y = large y x := by
  unfold large trial
  rw [identical fine_swap x y,val_swap]

lemma small_max {x y : ℝ} (h : tri x y) : |small x y| ≤ 69/10 := by
  have ha := on_triangle coarse_max (by decide) h.1 h.2.1 h.2.2
  push_cast at ha
  rw [small,trial,abs_div,abs_of_pos digits_pos,div_le_div_iff₀ digits_pos (by norm_num)]
  linarith only [ha]

lemma table_close {x y : ℝ} (h : tri x y) :
    |small x y-large x y| ≤ 3/1000000 := by
  have ha := on_triangle adjacent (by decide) h.1 h.2.1 h.2.2
  rw [val_add,val_scale] at ha
  push_cast at ha
  rw [small,large,trial,trial,← sub_div,abs_div,abs_of_pos digits_pos,
    div_le_div_iff₀ digits_pos (by norm_num)]
  simp only [neg_mul,one_mul,← sub_eq_add_neg] at ha
  linarith only [ha]

lemma large_range {x y : ℝ} (h : tri x y) : 1 ≤ large x y ∧ large x y ≤ 7 := by
  have ha := on_triangle fine_min (by decide) h.1 h.2.1 h.2.2
  rw [val_add,val_scale,val_scale] at ha
  push_cast at ha
  constructor
  · rw [large,trial,le_div_iff₀ digits_pos]
    linarith only [(abs_le.mp (show |(40:ℝ)*val x y fine + -(digits:ℝ)*val x y baseline| ≤
        40*digits by simpa using ha)).1,mul_le_mul_of_nonneg_left (baseline_low h) digits_pos.le]
  linarith only [(abs_le.mp (small_max h)).2,(abs_le.mp (table_close h)).1]

lemma small_slope {x y : ℝ} (h : tri x y) :
    |small x y-small x 0| ≤ 34*y := by
  let v := fun t => val x t coarse
  let d := fun t => val x t (derivY coarse)
  have hh (u : ℝ) (_hu : u ∈ Icc (0:ℝ) y) : HasDerivWithinAt v (d u) (Icc 0 y) u :=
    (hasDerivY x u coarse).hasDerivWithinAt
  have he (u : ℝ) (hu : u ∈ Ico (0:ℝ) y) : ‖d u‖ ≤ (34:ℝ)*digits := by
    have hu' : x+u ≤ 1 := by linarith [h.2.2,hu.2]
    rw [Real.norm_eq_abs]
    simpa [d] using on_triangle coarse_slope (by decide) h.1 hu.1 hu'
  have hm := norm_image_sub_le_of_norm_deriv_le_segment' hh he y (right_mem_Icc.mpr h.2.1)
  rw [Real.norm_eq_abs] at hm
  unfold small trial
  rw [← sub_div,abs_div,abs_of_pos digits_pos,div_le_iff₀ digits_pos]
  unfold v at hm;linarith only [hm]

lemma small_residual {x y : ℝ} (h : tri x y) :
    |step small x y-target*small x y| ≤ 1/1000000 := by
  simpa [small] using good_means (by decide) coarse_defect h

lemma large_residual {x y : ℝ} (h : tri x y) :
    |step large x y-target*large x y| ≤ 1/250000000000 := by
  simpa [large] using good_means (by decide) fine_defect h

end
end MaynardTaoAnalytic.Quartic

