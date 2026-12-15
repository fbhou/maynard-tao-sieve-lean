module

public import LadderPack

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Add a coordinate to either side of a split. -/
variable {n j k : ℕ} {a : ℝ}

def addLeft (e : Layout j k n) : Layout (j+1) k (n+1) where
  toFun := Sum.elim (Fin.cases 0 (fun i => (e (.inl i)).succ)) (fun i => (e (.inr i)).succ)
  invFun := Fin.cases (.inl 0) (fun i => Sum.map Fin.succ id (e.symm i))
  left_inv := by
    rintro (i|i)
    · refine Fin.cases ?_ ?_ i <;> simp
    simp
  right_inv := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp
    intro r
    obtain ⟨x,rfl⟩ := e.surjective r
    cases x <;> simp

def addRight (e : Layout j k n) : Layout j (k+1) (n+1) where
  toFun := Sum.elim (fun i => (e (.inl i)).succ) (Fin.cases 0 (fun i => (e (.inr i)).succ))
  invFun := Fin.cases (.inr 0) (fun i => Sum.map id Fin.succ (e.symm i))
  left_inv := by
    rintro (i|i)
    · simp
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv := by
    intro i
    refine Fin.cases ?_ ?_ i
    · simp
    intro r
    obtain ⟨x,rfl⟩ := e.surjective r
    cases x <;> simp

lemma add_left (e : Layout j k n) (t : ℝ) (X : Vec j) (Z : Vec k) :
    pack (addLeft e) (Rates.join t X) Z = Rates.join t (pack e X Z) := by
  ext i
  simp only [Rates.join_cons]
  refine Fin.cases ?_ ?_ i
  · simp [pack,addLeft]
  intro r
  obtain ⟨v,rfl⟩ := e.surjective r
  cases v <;> simp [pack,addLeft]

lemma add_right (e : Layout j k n) (t : ℝ) (X : Vec j) (Z : Vec k) :
    pack (addRight e) X (Rates.join t Z) = Rates.join t (pack e X Z) := by
  ext i
  simp only [Rates.join_cons]
  refine Fin.cases ?_ ?_ i
  · simp [pack,addRight]
  intro r
  obtain ⟨v,rfl⟩ := e.surjective r
  cases v <;> simp [pack,addRight]

def soft (k : ℕ) (a : ℝ) : Set (Vec k) := {Z | ∀ i,Z i ∈ Ico 0 a}
def hard (j : ℕ) (a : ℝ) : Set (Vec j) := {X | ∀ i,a ≤ X i}

lemma soft_meas (k : ℕ) (a : ℝ) : MeasurableSet (soft k a) := by
  have h : soft k a = ⋂ i : Fin k,{z : Vec k | z i ∈ Ico (0:ℝ) a} := by ext;simp [soft]
  rw [h]
  exact MeasurableSet.iInter fun _ => measurableSet_Ico.preimage (measurable_pi_apply _)

lemma hard_meas (j : ℕ) (a : ℝ) : MeasurableSet (hard j a) := by
  have h : hard j a = ⋂ i : Fin j,{x : Vec j | a ≤ x i} := by ext;simp [hard]
  rw [h]
  exact MeasurableSet.iInter fun _ => measurableSet_Ici.preimage (measurable_pi_apply _)

instance soft_finite (k : ℕ) (a : ℝ) : IsFiniteMeasure (volume.restrict (soft k a)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have he : soft k a = Set.pi Set.univ (fun _ : Fin k => Ico (0:ℝ) a) := by
    ext;simp [soft]
  rw [he,volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by simp [volume_Ico]

lemma hard_join {t : ℝ} {X : Vec j} : Rates.join t X ∈ hard (j+1) a ↔ a ≤ t ∧ X ∈ hard j a := by
  rw [Rates.join_cons]
  simp [hard,Fin.forall_fin_succ]

lemma soft_join {t : ℝ} {Z : Vec k} :
    Rates.join t Z ∈ soft (k+1) a ↔ t ∈ Ico 0 a ∧ Z ∈ soft k a := by
  rw [Rates.join_cons]
  simp [soft,Fin.forall_fin_succ]

lemma spent_pack (e : Layout j k n) {X : Vec j} {Z : Vec k}
    (hx : X ∈ hard j a) (hz : Z ∈ soft k a) :
    spent a (pack e X Z) = ∑ i,Z i := by
  have he (i : Fin j) : small a (X i) = 0 :=
    ite_eq_right (fun h => (hx i).not_gt h.2)
  have hv (i : Fin k) : small a (Z i) = Z i := ite_eq_left (hz i)
  rw [spent,pack_sum]
  simp only [he,hv,Finset.sum_const_zero,zero_add]

end
end XorOpenProblems.Ladder
