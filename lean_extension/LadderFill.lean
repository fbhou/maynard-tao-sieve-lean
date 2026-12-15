module

public import LadderCollapse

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

/-! Insert a product of short-coordinate factors. Each position of
the large variables is counted once. -/

open Finset
variable {n j k : ℕ} {a R : ℝ} {U : Profile} {S : Finset (Fin n)} {φ : ℝ → ℝ}

def sample (s : Rates.Listing S j) (x : Vec n) : Vec j := fun i => x (s i)
def listed (S : Finset (Fin n)) : Rates.Listing S S.card := (Rates.listing_exists rfl).some
def field (U : Profile) (S : Finset (Fin n)) (x : Vec n) :=
  U S.card (sample (listed S) x) / √(n.choose S.card:ℝ)
def factor (a : ℝ) (φ : ℝ → ℝ) (x : ℝ) := if a ≤ x then 1 else φ x
def mult (φ : ℝ → ℝ) (Z : Vec k) := ∏ i,φ (Z i)
def fill (n : ℕ) (a : ℝ) (φ : ℝ → ℝ) (U : Profile) (x : Vec n) :=
  (∑ S : Finset (Fin n),(cell a S).indicator (field U S) x) * mult (factor a φ) x

lemma sample_meas (s : Rates.Listing S j) : Measurable (sample s) :=
  Measurable.of_eval (fun i => measurable_pi_apply (s i).val)

lemma field_eq (hu : Sectors a R U) (s : Rates.Listing S j) (x : Vec n) :
    field U S x = U j (sample s x) / √(n.choose j:ℝ) := by
  have h := Rates.order_card s
  subst j
  have he := (hu.level S.card).sym (sample s x) ((listed S).trans s.symm)
  have hx : sample s x ∘ ⇑((listed S).trans s.symm) = sample (listed S) x := by
    ext i;simp [sample]
  rw [hx] at he
  rw [field,he]

lemma Lists.listing {e : Layout j k n} (he : Lists e S) :
    ∃ s : Rates.Listing S j,∀ i,(s i).val = e (.inl i) := by
  let f : Fin j → ↥S := fun i => ⟨e (.inl i),he.large i⟩
  have hi : Function.Injective f := fun i l h =>
    Sum.inl.inj (e.injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := e.surjective v
    rcases u with i|i
    · exact ⟨i,rfl⟩
    exact (he.small i hv).elim
  exact ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun i => rfl⟩

lemma field_pack (hu : Sectors a R U) {e : Layout j k n} (he : Lists e S) (X : Vec j) (Z : Vec k) :
    field U S (pack e X Z) = U j X / √(n.choose j:ℝ) := by
  obtain ⟨s,hs⟩ := he.listing
  have hx : sample s (pack e X Z) = X := by ext i;simp [sample,hs]
  rw [field_eq hu s,hx]

lemma mult_pack (e : Layout j k n) {X : Vec j} {Z : Vec k}
    (hx : X ∈ hard j a) (hz : Z ∈ soft k a) (φ : ℝ → ℝ) :
    mult (factor a φ) (pack e X Z) = mult φ Z := by
  rw [mult,←Equiv.prod_comp e (fun i => factor a φ (pack e X Z i)),Fintype.prod_sum_type]
  have he (i : Fin k) : ¬ a ≤ Z i := not_le.mpr (hz i).2
  simp only [pack_left,pack_right,factor,ite_eq_left (hx _),ite_eq_right (he _),
    prod_const_one,one_mul,mult]

lemma fill_cell (U : Profile) (φ : ℝ → ℝ) {x : Vec n} (hx : x ∈ cell a S) :
    fill n a φ U x = field U S x * mult (factor a φ) x := by
  rw [fill,sum_eq_single_of_mem S (mem_univ _),indicator_of_mem hx]
  intro s _ hs
  exact indicator_of_notMem (fun h => hs ((cell_unique h).symm.trans (cell_unique hx))) _

lemma fill_pack (hu : Sectors a R U) (e : Layout j k n) {X : Vec j} {Z : Vec k}
    (hx : X ∈ hard j a) (hz : Z ∈ soft k a) (φ : ℝ → ℝ) :
    fill n a φ U (pack e X Z) = U j X / √(n.choose j:ℝ) * mult φ Z := by
  obtain ⟨S,_,he⟩ := pack_index e
  rw [fill_cell U φ ((pack_cell he _ _).mpr ⟨hx,hz⟩),field_pack hu he,mult_pack e hx hz]

end
end XorOpenProblems.Ladder
