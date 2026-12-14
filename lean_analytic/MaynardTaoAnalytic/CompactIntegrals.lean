module

public import MaynardTaoAnalytic.TriangleCorrect
public import MaynardTaoAnalytic.PlaneTensor

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Local boundedness and measurability, stable under substitution.
The domains of integration are compact. These rules allow polynomial
formulas off the domains and arbitrary bounded Borel functions on them. -/
open Relative Set

abbrev Unary := ℝ → ℝ
abbrev Binary := ℝ → ℝ → ℝ
abbrev Ternary := ℝ → ℝ → ℝ → ℝ

def R1 (f : Unary) := ∀ {α : Type} [MeasurableSpace α] {x : α → ℝ},
  BFn x → BFn (fun a => f (x a))
def R2 (f : Binary) := ∀ {α : Type} [MeasurableSpace α] {x y : α → ℝ},
  BFn x → BFn y → BFn (fun a => f (x a) (y a))
def R3 (f : Ternary) := ∀ {α : Type} [MeasurableSpace α] {x y z : α → ℝ},
  BFn x → BFn y → BFn z → BFn (fun a => f (x a) (y a) (z a))
def R4 (f : ℝ → Ternary) := ∀ {α : Type} [MeasurableSpace α] {x y z t : α → ℝ},
  BFn x → BFn y → BFn z → BFn t → BFn (fun a => f (x a) (y a) (z a) (t a))

def cutId (l r : ℝ) := (Icc l r).indicator (id : ℝ → ℝ)
lemma cutId_mem {l r t : ℝ} (ht : t ∈ Icc l r) : cutId l r t = t :=
  indicator_of_mem ht _

lemma bCut (l r : ℝ) : BFn (cutId l r) := by
  refine ⟨measurable_id.indicator measurableSet_Icc,|l|+|r|,by positivity,fun x => ?_⟩
  by_cases hx : x ∈ Icc l r
  · rw [cutId_mem hx];exact abs_le.mpr
      ⟨by linarith [hx.1,neg_le_abs l,abs_nonneg r],by linarith [hx.2,le_abs_self r,abs_nonneg l]⟩
  rw [cutId,indicator_of_notMem hx,abs_zero];positivity

lemma R1.bdd {f : Unary} (hf : BFn f) : R1 f := fun h => hf.comp h.meas

lemma R1.cont {f : Unary} (hf : Continuous f) : R1 f := by
  intro α _ x hx
  obtain ⟨C,_,h⟩ := hx.bounded
  obtain ⟨M,hM⟩ := isCompact_Icc (a:=-C) (b:=C) |>.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable.comp hx.meas,|M|,abs_nonneg _,fun a =>
    (hM _ (abs_le.mp (h a))).trans (le_abs_self M)⟩

lemma R2.cont {f : Binary} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) :
    R2 f := by
  intro α _ x y hx hy
  obtain ⟨C,_,h⟩ := hx.bounded
  obtain ⟨D,_,h'⟩ := hy.bounded
  have hc : IsCompact ((Icc (-C) C) ×ˢ (Icc (-D) D)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable.comp (hx.meas.prodMk hy.meas),|M|,abs_nonneg _,fun a =>
    (hM (x a,y a) ⟨abs_le.mp (h a),abs_le.mp (h' a)⟩).trans (le_abs_self M)⟩

lemma R1.int {f : Unary} (hf : R1 f) (l r : ℝ) : IntegrableOn f (Icc l r) := by
  refine ((hf (bCut l r)).intervalInt l r).congr_fun (fun t ht => ?_) measurableSet_Icc
  exact congrArg f (cutId_mem ht)

lemma R1.cut {f : Unary} (hf : R1 f) (l r : ℝ) : BFn ((Icc l r).indicator f) := by
  have he : (Icc l r).indicator f = (Icc l r).indicator (fun x => f (cutId l r x)) :=
    indicator_congr fun _ hx => by rw [cutId_mem hx]
  rw [he];exact (hf (bCut l r)).cut measurableSet_Icc

lemma R2.section₁ {f : Binary} (hf : R2 f) (y : ℝ) : R1 (fun x => f x y) :=
  fun hx => hf hx (BFn.const y)
lemma R2.section₂ {f : Binary} (hf : R2 f) (x : ℝ) : R1 (f x) :=
  fun hy => hf (BFn.const x) hy
lemma R3.section₃ {f : Ternary} (hf : R3 f) (x y : ℝ) : R1 (f x y) :=
  fun hz => hf (BFn.const x) (BFn.const y) hz

lemma bInt {α : Type} [MeasurableSpace α] {f : α → ℝ → ℝ} (l r : ℝ)
    (hf : ∀ {x : α × ℝ → ℝ},BFn x → BFn (fun u : α × ℝ => f u.1 (x u))) :
    BFn (fun a => ∫ x in Icc l r,f a x) := by
  have hb := hf ((bCut l r).comp (u:=Prod.snd) measurable_snd)
  have hh := hb.integrate (volume.restrict (Icc l r))
  suffices he : (fun a => ∫ x in Icc l r,f a x) =
      (fun a => ∫ x in Icc l r,f a (cutId l r x)) by rw [he];exact hh
  ext a;exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [cutId_mem hx]

lemma R2.int {f : Binary} (hf : R2 f) (l r : ℝ) :
    R1 (fun x => ∫ y in Icc l r,f x y) := by
  intro α _ x hx
  exact bInt l r fun hy => hf (hx.comp measurable_fst) hy

lemma R3.int {f : Ternary} (hf : R3 f) (l r : ℝ) :
    R2 (fun x y => ∫ z in Icc l r,f x y z) := by
  intro α _ x y hx hy
  exact bInt l r fun hz => hf (hx.comp measurable_fst) (hy.comp measurable_fst) hz

lemma swap_rect {f : Binary} (hf : R2 f) (a b c d : ℝ) :
    (∫ x in Icc a b,∫ y in Icc c d,f x y) = ∫ y in Icc c d,∫ x in Icc a b,f x y := by
  let F := fun x y => f (cutId a b x) (cutId c d y)
  have h : BFn (Function.uncurry F) :=
    hf ((bCut a b).comp measurable_fst) ((bCut c d).comp measurable_snd)
  have hh := integral_integral_swap (f:=F)
    (h.int ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))))
  refine Eq.trans ?_ (Eq.trans hh ?_)
  · exact setIntegral_congr_fun measurableSet_Icc fun x hx =>
      setIntegral_congr_fun measurableSet_Icc fun y hy => by simp only [F,cutId_mem hx,cutId_mem hy]
  exact setIntegral_congr_fun measurableSet_Icc fun y hy =>
    setIntegral_congr_fun measurableSet_Icc fun x hx => by simp only [F,cutId_mem hx,cutId_mem hy]

end
end MaynardTaoAnalytic.Quartic

