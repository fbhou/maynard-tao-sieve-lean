module

public import LadderParts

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

/-! Exact count factors for the small-coordinate weighted integral. -/
variable {k n j : ℕ} {a b w : ℝ} {F : Vec (k+1) → ℝ}

lemma soft_insert (i : Fin (k+1)) {t : ℝ} {Z : Vec k} :
    i.insertNth t Z ∈ soft (k+1) a ↔ t ∈ Ico 0 a ∧ Z ∈ soft k a := by
  constructor
  · intro h
    exact ⟨by simpa using h i,fun r => by simpa using h (i.succAbove r)⟩
  rintro ⟨ht,hz⟩ r
  refine i.succAboveCases ?_ ?_ r
  · simpa using ht
  intro l;simpa using hz l

lemma soft_split (hf : BFn F) (i : Fin (k+1)) (a : ℝ) :
    (∫ y in soft (k+1) a,F y) =
      ∫ t in Ico 0 a,∫ Z in soft k a,F (i.insertNth t Z) := by
  have he := soft_meas (k+1) a
  have hi : IntegrableOn F (soft (k+1) a) := hf.int _
  rw [←integral_indicator he,slice_integral i (hi.integrable_indicator he),
    ←integral_indicator measurableSet_Ico]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ico 0 a
  · rw [indicator_of_mem ht,←integral_indicator (soft_meas k a)]
    apply integral_congr_ae
    filter_upwards with Z
    by_cases hZ : Z ∈ soft k a
    · rw [indicator_of_mem hZ,indicator_of_mem ((soft_insert i).mpr ⟨ht,hZ⟩)]
    rw [indicator_of_notMem hZ,indicator_of_notMem (show i.insertNth t Z ∉ soft (k+1) a from
      fun h => hZ ((soft_insert i).mp h).2)]
  rw [indicator_of_notMem ht]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun Z => indicator_of_notMem ?_ F)
  exact fun h => ht ((soft_insert i).mp h).1

lemma soft_charge (hf : BFn F) (hs : Sym F) (ha : 0 ≤ a) (b : ℝ) (i : Fin (k+1)) :
    (∫ y in soft (k+1) a,(b+small a (y i))*F y^2) =
    ∫ t in Ico 0 a,∫ Z in soft k a,(b+t)*F (Rates.join t Z)^2 := by
  have h := ((BFn.const b).add ((small_bdd ha).comp
    (u:=fun y : Vec (k+1) => y i) (measurable_pi_apply i))).mul hf.sq
  rw [soft_split h i]
  refine setIntegral_congr_fun measurableSet_Ico (fun t ht => ?_)
  simp only [Fin.insertNth_apply_same,hs.insert,small,ite_eq_left ht]

lemma soft_total (hf : BFn F) (hs : Sym F) (ha : 0 ≤ a)
    (hw : ∀ y ∈ soft (k+1) a,F y ≠ 0 → (∑ i,y i) ≤ w) (b : ℝ) :
    (↑(k+1:ℕ):ℝ)*(∫ t in Ico 0 a,∫ Z in soft k a,(b+t)*F (Rates.join t Z)^2) ≤
      ((↑(k+1:ℕ):ℝ)*b+w)*(∫ y in soft (k+1) a,F y^2) := by
  let J := fun i : Fin (k+1) => fun y : Vec (k+1) => (b+small a (y i))*F y^2
  have hJ (i) : IntegrableOn (J i) (soft (k+1) a) :=
    (((BFn.const b).add ((small_bdd ha).comp
      (u:=fun y : Vec (k+1) => y i) (measurable_pi_apply i))).mul hf.sq).int _
  have hi := integrable_finsetSum Finset.univ (fun i _ => (hJ i).integrable)
  have hu := setIntegral_mono_on hi ((hf.sq.int (volume.restrict (soft (k+1) a))).const_mul
      ((↑(k+1:ℕ):ℝ)*b+w)) (soft_meas _ _) (by
    intro y hy
    by_cases h : F y = 0
    · simp [J,h]
    simp only [J,small,ite_eq_left (hy _),←Finset.sum_mul,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (add_le_add_right (hw y hy h) _) (sq_nonneg _))
  rw [integral_finsetSum _ (fun i _ => hJ i),integral_const_mul] at hu
  simpa only [J,soft_charge hf hs ha,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using hu

lemma pack_bfn {G : Vec n → ℝ} (hf : BFn G) (e : Layout j k n) (X : Vec j) :
    BFn (fun Z => G (pack e X Z)) :=
  hf.comp (u:=fun Z => pack e X Z) ((pack_meas e).comp (measurable_const.prodMk measurable_id))

end
end XorOpenProblems.Ladder
