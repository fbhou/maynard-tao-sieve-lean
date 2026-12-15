module

public import LadderCells

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The sum over disjoint cells is a sum over canonical blocks with
binomial multiplicity. -/
open Finset
variable {n j k : ℕ} {a : ℝ} {F : Vec n → ℝ}

def averaged (a : ℝ) (F : Vec n → ℝ) (j : ℕ) (X : Vec j) :=
  if h : j ≤ n then
    (hard j a).indicator
      (fun Y => ∫ Z in soft (n-j) a,F (pack (layout (Nat.add_sub_of_le h)) Y Z)) X
  else 0

lemma averaged_eq (hf : Sym F) (e : Layout j k n) (X : Vec j) :
    averaged a F j X =
      (hard j a).indicator (fun Y => ∫ Z in soft k a,F (pack e Y Z)) X := by
  have h : j+k=n := by simpa using Fintype.card_congr e
  have he : k=n-j := by omega
  subst k
  rw [averaged,dite_eq_left (by omega : j ≤ n)]
  apply congrArg (fun f => (hard j a).indicator f X)
  ext Y
  exact integral_congr_ae (Eventually.of_forall fun Z => pack_sym hf _ _ Y Z)

lemma block_integral (hf : Sym F) (hi : Integrable F) {S : Finset (Fin n)} (hs : S.card = j) :
    (∫ x in cell a S,F x) = ∫ X,averaged a F j X := by
  have hj : j ≤ n := by simpa [hs] using card_le_univ S
  obtain ⟨e,he⟩ := exists_layout hs (Nat.add_sub_of_le hj)
  have hm := cell_meas a S
  rw [←integral_indicator hm,pack_int e,Measure.volume_eq_prod,
    integral_prod _ (pack_integrable e (hi.indicator hm))]
  apply integral_congr_ae
  filter_upwards with X
  rw [averaged_eq hf e]
  by_cases hx : X ∈ hard j a
  · rw [indicator_of_mem hx,←integral_indicator (soft_meas _ _)]
    apply integral_congr_ae
    filter_upwards with Z
    by_cases hz : Z ∈ soft (n-j) a
    · rw [indicator_of_mem hz,indicator_of_mem ((pack_cell he _ _).mpr ⟨hx,hz⟩)]
    rw [indicator_of_notMem hz,indicator_of_notMem (show pack e X Z ∉ cell a S from
      fun h => hz ((pack_cell he _ _).mp h).2)]
  rw [indicator_of_notMem hx]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun Z =>
    indicator_of_notMem (show pack e X Z ∉ cell a S from
      fun h => hx ((pack_cell he _ _).mp h).1) F)

def group (a : ℝ) (F : Vec n → ℝ) (j : ℕ) (x : Vec n) :=
  ∑ S ∈ Rates.sets n j,(cell a S).indicator F x

lemma group_int (hi : Integrable F) (a : ℝ) (j : ℕ) : Integrable (group a F j) :=
  integrable_finsetSum _ fun _ _ => hi.indicator (cell_meas a _)

lemma group_eq (hf : Sym F) (hi : Integrable F) (a : ℝ) (j : ℕ) :
    (∫ x,group a F j x) = (n.choose j:ℝ)*(∫ X,averaged a F j X) := by
  unfold group
  rw [integral_finsetSum _ (fun S _ => hi.indicator (cell_meas a S))]
  have hx (S : Finset (Fin n)) (hs : S ∈ Rates.sets n j) :
      (∫ x,(cell a S).indicator F x) = ∫ X,averaged a F j X := by
    rw [integral_indicator (cell_meas _ _),block_integral hf hi (Rates.sets_mem.mp hs)]
  rw [sum_congr rfl hx,sum_const,Rates.sets_card,nsmul_eq_mul]

lemma group_sum (hs : ∀ x,F x ≠ 0 → ∀ i,0 ≤ x i) (a : ℝ) (x : Vec n) :
    (∑ j ∈ range (n+1),group a F j x) = F x := by
  by_cases hx : F x = 0
  · simp [group,Set.indicator,hx]
  have he (S : Finset (Fin n)) (hu : S ≠ selected a x) :
      (cell a S).indicator F x = 0 :=
    indicator_of_notMem (fun h => hu (cell_unique h).symm) F
  have hk : (selected a x).card ∈ range (n+1) := mem_range.mpr
    (Nat.lt_succ_of_le (selected_card _ _))
  rw [sum_eq_single_of_mem _ hk,group,sum_eq_single_of_mem _
    (Rates.sets_mem.mpr rfl),indicator_of_mem (selected_cell a (hs x hx))]
  · exact fun S _ h => he S h
  intro i _ h
  refine sum_eq_zero fun S hS => he S ?_
  intro h'
  exact h ((Rates.sets_mem.mp hS).symm.trans (congrArg Finset.card h'))

theorem divide (hf : Sym F) (hi : Integrable F)
    (hs : ∀ x,F x ≠ 0 → ∀ i,0 ≤ x i) (a : ℝ) :
    (∫ x,F x) = ∑ j ∈ range (n+1),(n.choose j:ℝ)*(∫ X,averaged a F j X) := by
  simp_rw [← group_eq hf hi]
  rw [←integral_finsetSum _ (fun j _ => group_int hi a j)]
  exact integral_congr_ae (Eventually.of_forall fun x => (group_sum hs a x).symm)

end
end XorOpenProblems.Ladder
