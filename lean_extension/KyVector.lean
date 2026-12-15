module

public import KyContract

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

/-! Relating bounded Borel representatives to the original L² spaces.
Only representatives proved to be supported on the simplex are used. -/

variable {j n : ℕ} {F G : Vec j → ℝ}

def vector (F : Vec j → ℝ) : L2Simplex j :=
  if h : Fit 1 F then h.trial.lift else 0

lemma vector_eq (hf : Fit 1 F) : vector F = hf.trial.lift := dite_eq_left hf

lemma vector_ext (f : CSimplex j) : vector (extSimplex f) = toL2 f := by
  rw [vector_eq (ext_fit f),ext_lift]

lemma vector_mass (hf : Fit 1 F) : ‖vector F‖^2 = mass F := by
  rw [vector_eq hf,hf.trial.norm];rfl

lemma vector_dot (hf : Fit 1 F) (hg : Fit 1 G) :
    ⟪vector F,vector G⟫ = dot F G := by
  rw [vector_eq hf,vector_eq hg,L2Simplex.inner_eq_integral_onSimplex]
  exact integral_congr_ae ((Count.trial_raw_ae hf.trial).mul (Count.trial_raw_ae hg.trial))

lemma vector_energy {F G : Vec (j+1) → ℝ} (hf : Fit 1 F) (hg : Fit 1 G) (T : ℝ) :
    formVal T (vector F) (vector G) = E T F G := by
  rw [formVal,vector_dot hf hg,E_formula T hf hg,hf.trial.form_eq hg.trial,
    vector_eq hf,vector_eq hg]
  rfl

lemma vector_add (hf : Fit 1 F) (hg : Fit 1 G) : vector (F+G) = vector F + vector G := by
  rw [vector_eq (fit_add hf hg),vector_eq hf,vector_eq hg]
  apply Lp.ext
  filter_upwards [(fit_add hf hg).trial.ae,hf.trial.ae,hg.trial.ae,
    Lp.coeFn_add hf.trial.lift hg.trial.lift] with X h h₁ h₂ he
  simp only [he,h,Pi.add_apply,h₁,h₂]

lemma vector_scale (hf : Fit 1 F) (r : ℝ) : vector (r • F) = r • vector F := by
  have hr : Fit 1 (r • F) := hf.scale r
  rw [vector_eq hr,vector_eq hf]
  apply Lp.ext
  filter_upwards [hr.trial.ae,hf.trial.ae,Lp.coeFn_smul r hf.trial.lift] with X hh h₁ he
  simp only [he,hh,Pi.smul_apply,h₁]

lemma vector_sub (hf : Fit 1 F) (hg : Fit 1 G) : vector (F-G) = vector F - vector G := by
  rw [sub_eq_add_neg,←neg_one_smul ℝ G,vector_add hf (show Fit 1 ((-1:ℝ) • G) from hg.scale _),
    vector_scale hg,neg_one_smul,sub_eq_add_neg]

lemma vector_sum {ι : Type} {H : ι → Vec j → ℝ} (I : Finset ι)
    (h : ∀ i,Fit 1 (H i)) :
    Fit 1 (∑ i ∈ I,H i) ∧ vector (∑ i ∈ I,H i) = ∑ i ∈ I,vector (H i) := by
  induction I using Finset.induction with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    have hz : Fit 1 (0 : Vec j → ℝ) := ⟨BFn.const _,fun _ h => (h rfl).elim⟩
    refine ⟨hz,?_⟩
    simpa using vector_scale hz 0
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨fit_add (h i) ih.1,by rw [vector_add (h i) ih.1,ih.2]⟩

lemma vector_cs (hf : Fit 1 F) (hg : Fit 1 G) :
    |dot F G| ≤ √(mass F)*√(mass G) :=
  bochner_L2_cauchy_schwarz hf.square hg.square (hf.prod hg.toBFn)

lemma energy_cs {F G : Vec (j+1) → ℝ} {T : ℝ} (ht : Mk_val (j+1) ≤ T)
    (hf : Fit 1 F) (hg : Fit 1 G) :
    |E T F G| ≤ (E T F F+E T G G)/2 := by
  have h (r : ℝ) : 0 ≤ E T (F+r • G) (F+r • G) := by
    have hp := E_lower ht (by norm_num : (0:ℝ)<1)
      (show Fit (1-0) (F+r • G) from by rw [sub_zero];exact fit_add hf (hg.scale _))
    simpa using hp
  have h₁ := h 1
  have h₂ := h (-1)
  rw [E_add_scaled _ hf hg,E_sym _ hg hf] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

end
end XorOpenProblems.Ky
