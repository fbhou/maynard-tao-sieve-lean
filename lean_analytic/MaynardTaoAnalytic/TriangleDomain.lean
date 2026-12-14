module

public import MaynardTaoAnalytic.MovingIntegrals

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Linear and order rules and the symmetry of the triangle. -/
open Set Relative

variable {f g : Binary} {R : ℝ}

lemma wedge_congr (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → f x y = g x y) :
    wedge R f = wedge R g := by
  refine setIntegral_congr_fun measurableSet_Icc fun x hx =>
    setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  exact h x y hx.1 hy.1 (by linarith [hy.2])

lemma wedge_mono (hf : R2 f) (hg : R2 g)
    (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → f x y ≤ g x y) :
    wedge R f ≤ wedge R g := by
  refine setIntegral_mono_on (hf.outInt R) (hg.outInt R) measurableSet_Icc fun x hx =>
    setIntegral_mono_on (R1.int (hf.section₂ x) 0 (R-x))
      (R1.int (hg.section₂ x) 0 (R-x)) measurableSet_Icc fun y hy => ?_
  exact h x y hx.1 hy.1 (by linarith [hy.2])

lemma wedge_scale (f : Binary) (R c : ℝ) :
    wedge R (fun x y => c*f x y) = c*wedge R f := by
  simp only [wedge,integral_const_mul]

lemma wedge_right (f : Binary) (R c : ℝ) :
    wedge R (fun x y => f x y*c) = wedge R f*c := by
  simp only [wedge,integral_mul_const]

lemma wedge_add (hf : R2 f) (hg : R2 g) (R : ℝ) :
    wedge R (fun x y => f x y+g x y) = wedge R f+wedge R g := by
  unfold wedge
  rw [← integral_add (hf.outInt R) (hg.outInt R)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    integral_add (R1.int (hf.section₂ x) _ _) (R1.int (hg.section₂ x) _ _)

lemma wedge_sub (hf : R2 f) (hg : R2 g) (R : ℝ) :
    wedge R (fun x y => f x y-g x y) = wedge R f-wedge R g := by
  unfold wedge
  rw [← integral_sub (hf.outInt R) (hg.outInt R)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    integral_sub (R1.int (hf.section₂ x) _ _) (R1.int (hg.section₂ x) _ _)

@[simp] lemma wedge_zero (R : ℝ) : wedge R (fun _ _ => 0) = 0 := by simp [wedge]

lemma wedge_nonneg (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → 0 ≤ f x y) :
    0 ≤ wedge R f := by
  refine setIntegral_nonneg measurableSet_Icc fun x hx =>
    setIntegral_nonneg measurableSet_Icc fun y hy => h x y hx.1 hy.1 ?_
  linarith [hy.2]

lemma wedge_empty (f : Binary) (h : R ≤ 0) : wedge R f = 0 := by
  rcases h.eq_or_lt with rfl|h
  · simp [wedge]
  simp [wedge,Icc_eq_empty_of_lt h]

lemma cut_upper (f : Unary) {h R : ℝ} (hh : h ≤ R) :
    (∫ v in Icc 0 R,if v ≤ h then f v else 0) = ∫ v in Icc 0 h,f v := by
  have he : (fun v => if v ≤ h then f v else 0) = (Iic h).indicator f := by
    ext v;by_cases hv : v ≤ h <;> simp [hv]
  have hs : Icc 0 R ∩ Iic h = Icc 0 h := by ext v;simp;grind
  rw [he,setIntegral_indicator measurableSet_Iic,hs]

lemma wedge_rect (f : Binary) (R : ℝ) :
    wedge R f = ∫ x in Icc 0 R,∫ y in Icc 0 R,if x+y ≤ R then f x y else 0 := by
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [add_comm x _,← le_sub_iff_add_le]
  exact (cut_upper (f x) (sub_le_self R hx.1)).symm

lemma wedge_swap (hf : R2 f) (R : ℝ) :
    wedge R f = wedge R (fun x y => f y x) := by
  have h : R2 (fun x y => if x+y ≤ R then f x y else 0) :=
    fun hx hy => bIf (hf hx hy) (BFn.const 0) (measurableSet_le (hx.meas.add hy.meas) measurable_const)
  rw [wedge_rect,wedge_rect,swap_rect h]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    setIntegral_congr_fun measurableSet_Icc fun y _ => by rw [add_comm]

end
end MaynardTaoAnalytic.Quartic

