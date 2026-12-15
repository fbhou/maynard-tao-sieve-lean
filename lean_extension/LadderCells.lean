module

public import LadderLayout

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Partition by the exact set of positions at least a. -/

open Finset
variable {n j k : ℕ} {a : ℝ} {S : Finset (Fin n)} {x : Vec n}

def cell (a : ℝ) (S : Finset (Fin n)) : Set (Vec n) :=
  {x | (∀ i ∈ S,a ≤ x i) ∧ ∀ i ∉ S,x i ∈ Ico 0 a}

def selected (a : ℝ) (x : Vec n) := univ.filter (fun i => a ≤ x i)

lemma selected_mem (a : ℝ) (x : Vec n) (i : Fin n) : i ∈ selected a x ↔ a ≤ x i := by
  simp [selected]

lemma selected_card (a : ℝ) (x : Vec n) : (selected a x).card ≤ n := by
  simpa using card_le_univ (selected a x)

lemma cell_meas (a : ℝ) (S : Finset (Fin n)) : MeasurableSet (cell a S) := by
  have h : cell a S =
      (⋂ i ∈ S,{x : Vec n | a ≤ x i}) ∩
      (⋂ i : Fin n,⋂ _ : i ∉ S,{x : Vec n | x i ∈ Ico 0 a}) := by
    ext;simp [cell]
  rw [h]
  exact (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_Ici.preimage (measurable_pi_apply i)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_Ico.preimage (measurable_pi_apply i))

lemma cell_unique (hx : x ∈ cell a S) : selected a x = S := by
  ext i
  rw [selected_mem]
  exact ⟨fun h => by_contra fun he => h.not_gt (hx.2 i he).2,hx.1 i⟩

lemma selected_cell (a : ℝ) (hx : ∀ i,0 ≤ x i) : x ∈ cell a (selected a x) :=
  ⟨fun i => (selected_mem _ _ i).mp,fun i hi => ⟨hx i,lt_of_not_ge (mt
    (selected_mem _ _ i).mpr hi)⟩⟩

lemma cell_nn (ha : 0 ≤ a) (hx : x ∈ cell a S) : ∀ i,0 ≤ x i := by
  intro i
  by_cases hi : i ∈ S
  · exact ha.trans (hx.1 i hi)
  exact (hx.2 i hi).1

structure Lists (e : Layout j k n) (S : Finset (Fin n)) : Prop where
  large : ∀ i,e (.inl i) ∈ S
  small : ∀ i,e (.inr i) ∉ S

def layOut (s : Rates.Listing S j) (z : Rates.Listing Sᶜ k) : Layout j k n :=
  (Equiv.sumCongr s (z.trans (Equiv.subtypeEquivRight
    (show ∀ i : Fin n,i ∈ Sᶜ ↔ i ∉ S from fun _ => mem_compl)))).trans
      (Equiv.sumCompl (fun i => i ∈ S))

lemma layOut_lists (s : Rates.Listing S j) (z : Rates.Listing Sᶜ k) :
    Lists (layOut s z) S :=
  ⟨fun i => (s i).property,fun i => mem_compl.mp (z i).property⟩

lemma exists_layout (hs : S.card = j) (h : j+k=n) : ∃ e : Layout j k n, Lists e S := by
  have hh := card_add_card_compl S
  rw [Fintype.card_fin] at hh
  obtain ⟨s⟩ := Rates.listing_exists hs
  obtain ⟨z⟩ := Rates.listing_exists (show Sᶜ.card = k by omega)
  exact ⟨layOut s z,layOut_lists s z⟩

lemma pack_cell {e : Layout j k n} (he : Lists e S) (X : Vec j) (Z : Vec k) :
    pack e X Z ∈ cell a S ↔ X ∈ hard j a ∧ Z ∈ soft k a := by
  constructor
  · intro h
    exact ⟨fun i => by simpa using h.1 _ (he.large i),fun i => by simpa using h.2 _ (he.small i)⟩
  rintro ⟨hx,hz⟩
  constructor
  · intro i hi
    obtain ⟨u,rfl⟩ := e.surjective i
    rcases u with t|t
    · simpa using hx t
    · exact (he.small t hi).elim
  intro i hi
  obtain ⟨u,rfl⟩ := e.surjective i
  rcases u with t|t
  · exact (hi (he.large t)).elim
  simpa using hz t

lemma pack_index (e : Layout j k n) :
    ∃ S : Finset (Fin n), S.card = j ∧ Lists e S := by
  let f := fun i : Fin j => e (.inl i)
  have hi : Function.Injective f := fun i l h => Sum.inl.inj (e.injective h)
  refine ⟨univ.image f,by rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin],
    fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
  intro i h
  obtain ⟨r,_,he⟩ := mem_image.mp h
  exact Sum.inl_ne_inr (e.injective he)

end
end XorOpenProblems.Ladder
