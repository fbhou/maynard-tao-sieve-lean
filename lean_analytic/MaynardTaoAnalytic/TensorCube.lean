module

public import MaynardTaoAnalytic.RankOneLine

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Fubini and elementary algebra on the full cube. No regularity
beyond global boundedness and Borel measurability is required. -/
open Set Relative
variable {n : ℕ} {f g : Vec n → ℝ} {z : ℝ → ℝ}

def cube (f : Vec n → ℝ) := ∫ x in unitCube n,f x
def square (f : Vec n → ℝ) := cube (fun x => f x^2)

lemma cube_int (hf : BFn f) : IntegrableOn f (unitCube n) :=
  hf.on (unitCube_isCompact _).measure_lt_top.ne

lemma cube_add (hf : BFn f) (hg : BFn g) : cube (fun x => f x+g x) = cube f+cube g :=
  integral_add (cube_int hf) (cube_int hg)

lemma cube_sub (hf : BFn f) (hg : BFn g) : cube (fun x => f x-g x) = cube f-cube g :=
  integral_sub (cube_int hf) (cube_int hg)

lemma cube_scal (c : ℝ) (f : Vec n → ℝ) : cube (fun x => c*f x) = c*cube f :=
  integral_const_mul _ _

lemma cube_mono (hf : BFn f) (hg : BFn g) (h : ∀ x ∈ unitCube n,f x ≤ g x) :
    cube f ≤ cube g :=
  setIntegral_mono_on (cube_int hf) (cube_int hg) (unitCube_isCompact _).measurableSet h

lemma cube_congr (h : EqOn f g (unitCube n)) : cube f = cube g :=
  setIntegral_congr_fun (unitCube_isCompact _).measurableSet h

lemma cube_zero (n : ℕ) : cube (fun _ : Vec n => (0:ℝ)) = 0 := by simp [cube]

lemma cube_ext (hf : Fit 1 f) (g : Vec n → ℝ) (h : ∀ x,f x = 0 → g x = 0) :
    (∫ x,g x) = cube g :=
  zero_extend_int (unitCube_isCompact _).measurableSet
    (fun x hx => h x (not_ne_iff.mp (fun hne => hx (simplex_subset_unitCube n (hf.supp x hne)))))

lemma cube_mass (hf : Fit 1 f) : mass f = square f := cube_ext hf _ fun _ h => by simp [h]

lemma insert_cube (i : Fin (n+1)) (y : Vec n) (t : ℝ) :
    i.insertNth t y ∈ unitCube (n+1) ↔ t ∈ I ∧ y ∈ unitCube n := by
  constructor
  · intro h
    exact ⟨by simpa using h i trivial,fun l _ => by
      simpa only [Fin.insertNth_apply_succAbove] using h (i.succAbove l) trivial⟩
  rintro ⟨ht,hx⟩ j _
  refine i.succAboveCases ?_ ?_ j
  · simpa only [Fin.insertNth_apply_same] using ht
  · intro l;rw [Fin.insertNth_apply_succAbove];exact hx l trivial

lemma cube_slice {f : Vec (n+1) → ℝ} (hf : BFn f) (i : Fin (n+1)) :
    cube f = ∫ y in unitCube n,∫ t in I,f (i.insertNth t y) := by
  let F := (unitCube (n+1)).indicator f
  have hi : Integrable F := (cube_int hf).integrable_indicator (unitCube_isCompact _).measurableSet
  rw [cube,← integral_indicator (unitCube_isCompact _).measurableSet,slice_integral i hi,
    integral_integral_swap (slice_integrable i hi),
    ← integral_indicator (unitCube_isCompact _).measurableSet]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ unitCube n
  · rw [indicator_of_mem hy,← integral_indicator measurableSet_Icc]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [F,indicator,insert_cube,hy,and_true,I])
  rw [indicator_of_notMem hy]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun t => indicator_of_notMem
    (show i.insertNth t y ∉ unitCube (n+1) from fun h => hy ((insert_cube i y t).mp h).2) _)

lemma slice_bdd {f : Vec (n+1) → ℝ} (hf : BFn f) (i : Fin (n+1)) (x : Vec n) :
    BFn (fun t => f (i.insertNth t x)) :=
  hf.comp (((volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable).comp
    (measurable_id.prodMk measurable_const))

lemma cube_fiber {f : Vec (n+1) → ℝ} (hf : BFn f) (i : Fin (n+1)) :
    cube f = cube (fun x => ∫ t in I,f (Function.update x i t)) := by
  have hu : BFn (fun p : Vec (n+1) × ℝ => f (Function.update p.1 i p.2)) :=
    hf.comp (by fun_prop)
  rw [cube_slice hf i,cube_slice (hu.integrate uni) i]
  refine setIntegral_congr_fun (unitCube_isCompact _).measurableSet fun y _ => ?_
  have he (s t : ℝ) : Function.update (i.insertNth (α:=fun _ => ℝ) s y) i t = i.insertNth t y := by
    ext j;refine i.succAboveCases ?_ ?_ j
    · simp
    intro l;rw [Function.update_of_ne (i.succAbove_ne l),Fin.insertNth_apply_succAbove,
      Fin.insertNth_apply_succAbove]
  simp only [he,setIntegral_const,Measure.real,I,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,one_mul]

end
end MaynardTaoAnalytic.Low

