module

public import MaynardTaoAnalytic.NormalMix

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Linear and permutation identities for unweighted integration
on the cube. -/
open Set Relative

variable {f g : Ternary} {a b : Binary}

lemma cube_int1 (hf : R3 f) :
    IntegrableOn (fun x => ∫ y in Icc (0:ℝ) 1,∫ z in Icc (0:ℝ) 1,f x y z) (Icc 0 1) :=
  inner_int (h:=fun x y => ∫ z in Icc (0:ℝ) 1,f x y z) (hf.int 0 1) _ _ _ _

lemma cubed_sub (hf : R3 f) (hg : R3 g) :
    cubed (fun x y z => f x y z-g x y z) = cubed f-cubed g := by
  unfold cubed
  rw [← integral_sub (cube_int1 hf) (cube_int1 hg)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    sheet_sub (f:=f x) (g:=g x) (hf.slice x) (hg.slice x)

lemma sheet_plus (ha : R2 a) (hb : R2 b) :
    sheet (fun x y => a x y+b x y) = sheet a+sheet b := by
  unfold sheet
  rw [← integral_add (inner_int ha _ _ _ _) (inner_int hb _ _ _ _)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    integral_add (R1.int (ha.section₂ x) _ _) (R1.int (hb.section₂ x) _ _)

lemma cubed_add (hf : R3 f) (hg : R3 g) :
    cubed (fun x y z => f x y z+g x y z) = cubed f+cubed g := by
  unfold cubed
  rw [← integral_add (cube_int1 hf) (cube_int1 hg)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    sheet_plus (a:=f x) (b:=g x) (hf.slice x) (hg.slice x)

lemma cubed_scale (f : Ternary) (c : ℝ) :
    cubed (fun x y z => c*f x y z) = c*cubed f := by
  simp only [cubed,integral_const_mul]

lemma cubed_congr (h : ∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,∀ z ∈ Icc (0:ℝ) 1,
    f x y z=g x y z) : cubed f=cubed g :=
  setIntegral_congr_fun measurableSet_Icc fun x hx => setIntegral_congr_fun measurableSet_Icc
    fun y hy => setIntegral_congr_fun measurableSet_Icc fun z hz => h x hx y hy z hz

lemma cubed_mono (hf : R3 f) (hg : R3 g)
    (h : ∀ x ∈ Icc (0:ℝ) 1,∀ y ∈ Icc (0:ℝ) 1,∀ z ∈ Icc (0:ℝ) 1,
      f x y z ≤ g x y z) : cubed f ≤ cubed g := by
  refine setIntegral_mono_on (cube_int1 hf) (cube_int1 hg) measurableSet_Icc fun x hx =>
    setIntegral_mono_on (inner_int (h:=f x) (hf.slice x) _ _ _ _)
      (inner_int (h:=g x) (hg.slice x) _ _ _ _) measurableSet_Icc fun y hy => ?_
  exact setIntegral_mono_on (R1.int (hf.section₃ x y) _ _) (R1.int (hg.section₃ x y) _ _)
    measurableSet_Icc (h x hx y hy)

lemma cubed_nn (h : ∀ x y z,0 ≤ f x y z) : 0 ≤ cubed f :=
  setIntegral_nonneg measurableSet_Icc fun x _ => setIntegral_nonneg measurableSet_Icc
    fun y _ => setIntegral_nonneg measurableSet_Icc fun z _ => h x y z

lemma cubed_cycle (hf : R3 f) :
    cubed f=cubed (fun x y z => f y z x) := by
  have hr : R2 (fun y z => ∫ x in Icc (0:ℝ) 1,f y x z) := by
    intro α _ y z hy hz
    exact bInt 0 1 fun hx => hf (hy.comp measurable_fst) hx (hz.comp measurable_fst)
  refine Eq.trans ?_ (swap_rect hr 0 1 0 1)
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => swap_rect (f:=f x) (hf.slice x) _ _ _ _

lemma cubed_turns (hf : R3 f) : cubed (turns f) = 3*cubed f := by
  have ha : R3 (fun x y z => f y z x) := fun hx hy hz => hf hy hz hx
  have hb : R3 (fun x y z => f z x y) := fun hx hy hz => hf hz hx hy
  have hc : R3 (fun x y z => f x y z+f y z x) := fun hx hy hz => (hf hx hy hz).add (ha hx hy hz)
  change cubed (fun x y z => f x y z+f y z x+f z x y) = _
  rw [cubed_add hc hb,cubed_add hf ha,← cubed_cycle (f:=fun x y z => f y z x) ha,
    ← cubed_cycle hf];ring

lemma cubed_pair (hf : S3 f) (hg : R3 g) :
    cubed (fun x y z => f x y z*turns g x y z) =
    3*cubed (fun x y z => f x y z*g x y z) := by
  have hi : R3 (fun x y z => f x y z*g x y z) := fun hx hy hz => (hf.reg hx hy hz).mul (hg hx hy hz)
  rw [← cubed_turns hi]
  apply cubed_congr
  intro x _ y _ z _
  simp only [turns]
  rw [← hf.cycle x y z,hf.cycle z x y];ring

end
end MaynardTaoAnalytic.Quartic

