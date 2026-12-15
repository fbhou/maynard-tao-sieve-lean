module

public import LapNorm

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integration and algebra on separated terms. Keep integrability
and the value together so no rearrangement uses an improper integral. -/
structure Evaluates {α : Type} [MeasureSpace α] (f : α → ℝ) (v : ℝ) : Prop where
  int : Integrable f
  eq : (∫ x,f x) = v

namespace Evaluates
variable {α β : Type} [MeasureSpace α] [MeasureSpace β] {f g : α → ℝ} {u v : ℝ}

lemma refl (h : Integrable f) : Evaluates f (∫ x,f x) := ⟨h,rfl⟩
lemma zero : Evaluates (fun _ : α => (0:ℝ)) 0 := ⟨integrable_zero _ _ _,integral_zero _ _⟩

lemma congr (h : Evaluates f u) (hf : ∀ x,f x = g x) (hu : u=v) :
    Evaluates g v := by rwa [←funext hf,←hu]

lemma add (hf : Evaluates f u) (hg : Evaluates g v) :
    Evaluates (fun x => f x+g x) (u+v) := by
  refine ⟨hf.int.add hg.int,?_⟩
  rw [integral_add hf.int hg.int,hf.eq,hg.eq]

lemma sub (hf : Evaluates f u) (hg : Evaluates g v) :
    Evaluates (fun x => f x-g x) (u-v) := by
  refine ⟨hf.int.sub hg.int,?_⟩
  rw [integral_sub hf.int hg.int,hf.eq,hg.eq]

lemma scale (hf : Evaluates f u) (c : ℝ) :
    Evaluates (fun x => c*f x) (c*u) := by
  refine ⟨hf.int.const_mul _,?_⟩
  rw [integral_const_mul,hf.eq]

lemma fin {ι : Type} {F : ι → α → ℝ} {w : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s,Evaluates (F i) (w i)) :
    Evaluates (fun x => ∑ i ∈ s,F i x) (∑ i ∈ s,w i) :=
  ⟨integrable_finsetSum s (fun i hi => (h i hi).int),
    (integral_finsetSum s (fun i hi => (h i hi).int)).trans
      (Finset.sum_congr rfl fun i hi => (h i hi).eq)⟩

variable [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
    {F : α × β → ℝ}

lemma tensor {g : β → ℝ} (hf : Evaluates f u) (hg : Evaluates g v) :
    Evaluates (fun x : α × β => f x.1*g x.2) (u*v) := by
  constructor
  · rw [Measure.volume_eq_prod];exact hf.int.mul_prod hg.int
  rw [Measure.volume_eq_prod,integral_prod_mul,hf.eq,hg.eq]

lemma integrate (h : Evaluates F u) :
    Evaluates (fun x => ∫ y,F (x,y)) u := by
  have hi := h.int
  have he := h.eq
  rw [Measure.volume_eq_prod] at hi he
  exact ⟨hi.integral_prod_left,(integral_prod F hi).symm.trans he⟩

lemma shear {H : ℝ × α → ℝ} {S : α → ℝ}
    (hm : Measurable H)
    (h : Evaluates (fun p : ℝ × α => H (p.1+S p.2,p.2)) u) :
    Evaluates H u := by
  let F := fun p : ℝ × α => H (p.1+S p.2,p.2)
  have hi : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod];exact h.int
  have hk := (integrable_prod_iff' hi.aestronglyMeasurable).mp hi
  have hi' : Integrable H (volume.prod volume) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · filter_upwards [hk.1] with x hx
      have he := (measurePreserving_add_right (volume : Measure ℝ) (-S x)).integrable_comp_of_integrable hx
      simpa only [Function.comp_def,F,neg_add_cancel_right,add_neg_cancel_right] using he
    have hz : (fun x => ∫ t,‖F (t,x)‖) = fun x => ∫ t,‖H (t,x)‖ :=
      funext fun x => integral_add_right_eq_self (fun t => ‖H (t,x)‖) (S x)
    exact hz ▸ hk.2
  have he : (∫ x,F x ∂(volume.prod volume)) = u := by
    rw [←Measure.volume_eq_prod];exact h.eq
  refine ⟨by rw [Measure.volume_eq_prod];exact hi',?_⟩
  rw [Measure.volume_eq_prod,integral_prod_symm _ hi']
  rw [integral_prod_symm _ hi] at he
  refine Eq.trans ?_ he
  exact integral_congr_ae (Eventually.of_forall fun x =>
    (integral_add_right_eq_self (fun t => H (t,x)) (S x)).symm)
end Evaluates

end
end XorOpenProblems.Laplace
