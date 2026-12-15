module

public import LadderFill

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pointwise symmetry and the radius of the product trial. -/
variable {n : ℕ} {a R : ℝ} {U : Profile} {φ : ℝ → ℝ}

lemma split_nn (a : ℝ) {x : Vec n} (hx : ∀ i,0 ≤ x i) :
    ∃ (j k : ℕ) (e : Layout j k n) (X : Vec j) (Z : Vec k),
        X ∈ hard j a ∧ Z ∈ soft k a ∧ x = pack e X Z := by
  obtain ⟨e,he⟩ := exists_layout (S:=selected a x) rfl
    (Nat.add_sub_of_le (selected_card a x))
  obtain ⟨p,hp⟩ := (combine e).surjective x
  rw [combine_eq] at hp
  have h := selected_cell a hx
  have hh := (pack_cell he p.1 p.2).mp (show pack e p.1 p.2 ∈ cell a (selected a x) from by rwa [hp])
  exact ⟨_,_,e,p.1,p.2,hh.1,hh.2,hp.symm⟩

lemma fill_nn (ha : 0 ≤ a) {x : Vec n} (hx : fill n a φ U x ≠ 0) : ∀ i,0 ≤ x i := by
  by_contra h
  have hv (S : Finset (Fin n)) : x ∉ cell a S := fun hz => h (cell_nn ha hz)
  apply hx
  simp [fill,hv]

lemma fill_sym (hu : Sectors a R U) (n : ℕ) (φ : ℝ → ℝ) : Sym (fill n a φ U) := by
  intro x σ
  by_cases hx : ∀ i,0 ≤ x i
  · obtain ⟨j,k,e,X,Z,hX,hZ,rfl⟩ := split_nn a hx
    have hv : pack e X Z ∘ σ = pack (e.trans σ.symm) X Z := by
      ext i;simp [pack]
    rw [hv,fill_pack hu _ hX hZ,fill_pack hu _ hX hZ]
  have he : ¬∀ i,0 ≤ (x ∘ σ) i := fun h => hx fun i => by simpa using h (σ.symm i)
  rw [not_ne_iff.mp (mt (fill_nn hu.cutoff.le) hx),not_ne_iff.mp (mt (fill_nn hu.cutoff.le) he)]

lemma fill_radius (hu : Sectors a R U) {x : Vec n} (hx : fill n a φ U x ≠ 0) :
    (∑ i,x i) ≤ R+spent a x := by
  obtain ⟨j,k,e,X,Z,hX,hZ,rfl⟩ := split_nn a (fill_nn hu.cutoff.le hx)
  rw [fill_pack hu _ hX hZ] at hx
  have he : U j X ≠ 0 := fun h => hx (by simp [h])
  rw [pack_total,spent_pack e hX hZ]
  exact add_le_add_left ((hu.level _).supp _ he).2 _

lemma fill_pos (hu : Sectors a R U) (hp : ∀ t ∈ Ico 0 a,0 ≤ φ t) (x : Vec n) :
    0 ≤ fill n a φ U x := by
  by_cases hx : fill n a φ U x = 0
  · rw [hx]
  obtain ⟨j,k,e,X,Z,hX,hZ,rfl⟩ := split_nn a (fill_nn hu.cutoff.le hx)
  rw [fill_pack hu _ hX hZ]
  exact mul_nonneg (div_nonneg ((hu.level _).pos X) (sqrt_nonneg _))
    (Finset.prod_nonneg fun i _ => hp _ (hZ i))

lemma mult_bdd (hp : BFn φ) (n : ℕ) : BFn (mult (k:=n) φ) := by
  have h (s : Finset (Fin n)) : BFn (fun x : Vec n => ∏ i ∈ s,φ (x i)) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty];exact BFn.const _
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hp.comp (u:=fun x : Vec n => x i) (measurable_pi_apply i)).mul ih
  exact h _

lemma fill_bdd (hu : Sectors a R U) (hp : BFn φ) (n : ℕ) : BFn (fill n a φ U) := by
  have hf : BFn (factor a φ) :=
    (BFn.const 1).piece hp (s:=Ici a) measurableSet_Ici
  have h (s : Finset (Finset (Fin n))) :
      BFn (fun x => ∑ S ∈ s,(cell a S).indicator (field U S) x) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty];exact BFn.const _
    | @insert S s hi ih =>
      simp only [Finset.sum_insert hi]
      have hb := (hu.level S.card).toBFn.comp (sample_meas (listed S))
      have hv : BFn (field U S) := by
        unfold field
        simp only [div_eq_mul_inv]
        exact hb.mul (BFn.const _)
      exact (hv.cut (cell_meas _ _)).add ih
  exact (h _).mul (mult_bdd hf _)

lemma fill_test (hu : Sectors a R U) (hb : BFn φ)
    (hp : ∀ t ∈ Ico 0 a,0 ≤ φ t) (n : ℕ) :
    Test (R+n*a) (fill n a φ U) := by
  refine ⟨⟨fill_bdd hu hb n,fun x hx => ⟨fill_nn hu.cutoff.le hx,?_⟩⟩,
    fill_sym hu n φ,fill_pos hu hp⟩
  refine (fill_radius hu hx).trans (add_le_add_right ?_ _)
  simpa only [spent,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small_cap hu.cutoff.le (x i))

end
end XorOpenProblems.Ladder
