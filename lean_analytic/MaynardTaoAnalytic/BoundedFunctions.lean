module

public import MaynardTaoAnalytic.RegularTrials
public import MaynardTaoAnalytic.CellSlice
public import MaynardTaoAnalytic.TailForms

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded Borel tests. Section identities below use real integrals and
zero extensions, including the values at both endpoints of a line. -/
open Set

structure BFn {α : Type} [MeasurableSpace α] (f : α → ℝ) : Prop where
  meas : Measurable f
  bounded : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C

namespace BFn
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {f g : α → ℝ} {u : β → α} {μ : Measure α} {s : Set α}

lemma comp (hf : BFn f) (hu : Measurable u) : BFn (fun x => f (u x)) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  exact ⟨hf.meas.comp hu, C,hC,fun x => h _⟩

lemma const (c : ℝ) : BFn (fun _ : α => c) := ⟨measurable_const,|c|,abs_nonneg _,fun _ => le_rfl⟩

lemma mul (hf : BFn f) (hg : BFn g) : BFn (fun x => f x*g x) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  obtain ⟨D,hD,h'⟩ := hg.bounded
  refine ⟨hf.meas.mul hg.meas,C*D,mul_nonneg hC hD,fun x => ?_⟩
  rw [abs_mul];exact mul_le_mul (h x) (h' x) (abs_nonneg _) hC

lemma add (hf : BFn f) (hg : BFn g) : BFn (fun x => f x+g x) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  obtain ⟨D,hD,h'⟩ := hg.bounded
  exact ⟨hf.meas.add hg.meas,C+D,add_nonneg hC hD,
    fun x => (abs_add_le _ _).trans (add_le_add (h _) (h' _))⟩

lemma sub (hf : BFn f) (hg : BFn g) : BFn (fun x => f x-g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

lemma sq (hf : BFn f) : BFn (fun x => f x^2) := by simpa only [pow_two] using hf.mul hf

lemma cut (hf : BFn f) (hs : MeasurableSet s) : BFn (s.indicator f) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  refine ⟨hf.meas.indicator hs,C,hC,fun x => ?_⟩
  by_cases hx : x ∈ s <;> simp [hx,h,hC]

lemma piece (hf : BFn f) (hg : BFn g) (hs : MeasurableSet s) :
    BFn (fun x => if x ∈ s then f x else g x) := by
  convert (hf.cut hs).add (hg.cut hs.compl) using 1
  ext x;by_cases hx : x ∈ s <;> simp [hx]

lemma int (hf : BFn f) (μ : Measure α) [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  exact (integrable_const C).mono' hf.meas.aestronglyMeasurable (Eventually.of_forall fun x => h x)

lemma on (hf : BFn f) (hs : μ s ≠ ⊤) : IntegrableOn f s μ := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  exact (integrableOn_const (C:=C) hs).mono' hf.meas.aestronglyMeasurable
    (Eventually.of_forall fun x => h x)

lemma interval (hf : BFn f) {a b : ℝ}
    {v : ℝ → α} (hv : Measurable v) : IntegrableOn (fun t => f (v t)) (Icc a b) :=
  (hf.comp hv).on isCompact_Icc.measure_lt_top.ne

lemma intervalInt {f : ℝ → ℝ} (hf : BFn f) (a b : ℝ) :
    IntegrableOn f (Icc a b) := hf.on isCompact_Icc.measure_lt_top.ne

lemma integrate {F : β × α → ℝ} (hf : BFn F) (μ : Measure α) [IsFiniteMeasure μ] :
    BFn (fun x : β => ∫ y, F (x,y) ∂μ) := by
  obtain ⟨C,hC,h⟩ := hf.bounded
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right'.measurable, C*μ.real univ, by positivity, fun x => ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun y => h (x,y))

lemma extInt (hf : BFn f) (hs : MeasurableSet s) (hv : μ s ≠ ⊤)
    (hx : ∀ x,f x ≠ 0 → x ∈ s) : Integrable f μ := by
  have he : s.indicator f = f := by
    ext x;by_cases h : x ∈ s <;> simp [h]
    exact (not_ne_iff.mp (mt (hx x) h)).symm
  exact he ▸ (hf.on hv).integrable_indicator hs

lemma nice {w : ℝ → ℝ} (hw : Append.Nice w) : BFn ((Icc (0:ℝ) 1).indicator w) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.cont
  refine ⟨hw.meas.indicator measurableSet_Icc,|C|,abs_nonneg _,fun x => ?_⟩
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · rw [indicator_of_mem hx];exact (hC _ hx).trans (le_abs_self C)
  simp [hx]

end BFn

end
end MaynardTaoAnalytic.Relative

