module

public import LadderSym

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Localization by the total of coordinates less than a fixed cutoff.
Using a flat interval for the localization also gives a lower test by
integrating in the radius. -/
variable {n : ℕ} {a η R S w : ℝ} {F : Vec n → ℝ}

def small (a x : ℝ) := if x ∈ Ico 0 a then x else 0
def spent (a : ℝ) (x : Vec n) := ∑ i,small a (x i)
def keep (a η w : ℝ) (F : Vec n → ℝ) : Vec n → ℝ :=
  {x | w ∈ Icc (spent a x) (spent a x+η)}.indicator F

lemma small_meas (a : ℝ) : Measurable (small a) :=
  Measurable.ite measurableSet_Ico measurable_id measurable_const
lemma small_pos (a x : ℝ) : 0 ≤ small a x := by
  unfold small;split
  next h => exact h.1
  exact le_rfl

lemma small_le {x : ℝ} (a : ℝ) (hx : 0 ≤ x) : small a x ≤ x := by
  unfold small;split <;> first | assumption | rfl

lemma small_cap (ha : 0 ≤ a) (x : ℝ) : small a x ≤ a := by
  unfold small;split
  next h => exact h.2.le
  exact ha

lemma small_bdd (ha : 0 ≤ a) : BFn (small a) :=
  ⟨small_meas _,_,ha,fun x => by rw [abs_of_nonneg (small_pos _ _)];exact small_cap ha _⟩

lemma spent_pos (a : ℝ) (x : Vec n) : 0 ≤ spent a x :=
  Finset.sum_nonneg fun _ _ => small_pos _ _

lemma spent_le (a : ℝ) {x : Vec n} (hx : ∀ i,0 ≤ x i) :
    spent a x ≤ ∑ i,x i := Finset.sum_le_sum fun _ _ => small_le _ (hx _)

lemma spent_meas (a : ℝ) : Measurable (spent (n:=n) a) :=
  Finset.measurable_fun_sum _ fun i _ => (small_meas _).comp (measurable_pi_apply i)

lemma spent_bdd (n : ℕ) (ha : 0 ≤ a) : BFn (spent (n:=n) a) := by
  refine ⟨spent_meas _,n*a,by positivity,fun x => ?_⟩
  rw [abs_of_nonneg (spent_pos _ _)]
  simpa only [spent,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _ => small_cap ha (x i))

lemma spent_sym (a : ℝ) : Sym (spent (n:=n) a) := by
  intro x σ
  exact Equiv.sum_comp σ (fun i => small a (x i))

lemma spent_row (a t : ℝ) (x : Vec n) :
    spent a ((Fin.last n).insertNth t x) = small a t + spent a x := by
  unfold spent
  rw [Fin.sum_univ_succAbove _ (Fin.last n)]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]

lemma keep_bfn {α : Type} [MeasurableSpace α] {v : α → ℝ} {y : α → Vec n}
    (a η : ℝ) (hf : BFn F) (hv : Measurable v) (hy : Measurable y) :
    BFn (fun p => keep a η (v p) F (y p)) := by
  have hs := (spent_meas a).comp hy
  have hm : MeasurableSet {p | v p ∈ Icc (spent a (y p)) (spent a (y p)+η)} :=
    (measurableSet_le hs hv).inter (measurableSet_le hv (hs.add_const _))
  exact (hf.comp hy).cut hm

lemma Test.keep (hf : Test R F) (a η w : ℝ) : Test R (Ladder.keep a η w F) := by
  apply hf.cap
  · exact (measurableSet_le (spent_meas a) measurable_const).inter
      (measurableSet_le measurable_const ((spent_meas a).add_const _))
  · intro x σ
    simp only [Set.mem_ofPred_eq,spent_sym a x σ]

lemma keep_support (hf : Test R F) {x : Vec n} (hx : keep a η w F x ≠ 0) :
    x ∈ scaledSimplex n R ∧ w ∈ Icc (spent a x) (spent a x+η) := by
  have hw : x ∈ {y | w ∈ Icc (spent a y) (spent a y+η)} := by
    by_contra h
    exact hx (indicator_of_notMem h _)
  rw [keep,indicator_of_mem hw] at hx
  exact ⟨hf.supp x hx,hw⟩

end
end XorOpenProblems.Ladder
