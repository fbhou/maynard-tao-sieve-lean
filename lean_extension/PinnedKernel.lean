module

public import KernelGeometry

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating out all unmarked positions in a pairing with two
different labels. -/

variable {n : ℕ} {a s t : ℝ} {p q : ℝ → ℝ}
variable (i : Fin (n+2)) (j : Fin (n+1)) (f : CSimplex (n+2))

def two (s t : ℝ) (z : Vec n) : Vec (n+2) :=
  i.insertNth s (j.insertNth t z)

def twoIntegral (w : ℝ × ℝ) :=
  ∫ z in simplex n, extSimplex f (two i j w.1 w.2 z)

lemma two_mem (hs : 0 ≤ s) (ht : 0 ≤ t) (z : Vec n) :
    two i j s t z ∈ simplex (n+2) ↔ z ∈ scaledSimplex n (1-s-t) := by
  rw [two,mem_simplex_insertNth,mem_simplex_insertNth,Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨hz,_⟩,_,h⟩
    exact ⟨hz.1,by linarith⟩
  · intro h
    exact ⟨⟨⟨h.1,by linarith [h.2]⟩,ht,by linarith [h.2]⟩,hs,by linarith [h.2]⟩

lemma two_meas {α : Type} [MeasurableSpace α] {u v : α → ℝ} {w : α → Vec n}
    (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => two i j (u x) (v x) (w x)) :=
  (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
    (hu.prodMk ((volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm.measurable.comp
      (hv.prodMk hw)))

lemma two_bdd (s t : ℝ) : BFn (fun y => extSimplex f (two i j s t y)) :=
  (ext_fit f).toBFn.comp (two_meas i j measurable_const measurable_const measurable_id')

lemma twoIntegral_bdd : BFn (twoIntegral i j f) := by
  have : IsFiniteMeasure (volume.restrict (simplex n)) :=
    isFiniteMeasure_restrict.mpr (volume_simplex_lt_top n).ne
  have h : BFn (fun y : (ℝ × ℝ) × Vec n =>
      extSimplex f (two i j y.1.1 y.1.2 y.2)) :=
    (ext_fit f).toBFn.comp (two_meas i j measurable_fst.fst measurable_fst.snd measurable_snd)
  exact h.integrate (volume.restrict (simplex n))

lemma two_total (s t : ℝ) :
    twoIntegral i j f (s,t) = ∫ z,extSimplex f (two i j s t z) := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
  apply extSimplex_of_notMem
  intro h
  exact hz ((mem_simplex_insertNth j t z).mp
    ((mem_simplex_insertNth i s (j.insertNth t z)).mp h).1).1

lemma two_domain (hs : 0 ≤ s) (ht : 0 ≤ t) :
    twoIntegral i j f (s,t) =
      ∫ z in scaledSimplex n (1-s-t), extSimplex f (two i j s t z) := by
  rw [two_total]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
    extSimplex_of_notMem f (mt (two_mem i j hs ht z).mp hz)).symm

lemma two_dist (s t v w : ℝ) (z : Vec n) :
    l1Dist (two i j s t z) (two i j v w z) = |s-v|+|t-w| := by
  unfold l1Dist two
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  rw [Fin.sum_univ_succAbove _ j]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,sub_self,abs_zero,
    Finset.sum_const_zero,add_zero]

lemma two_kernel (hf : Smooth f) :
    ∃ C, 0 ≤ C ∧ ∀ a : ℝ,0 < a → a ≤ 1/4 → Kernel a C (twoIntegral i j f) := by
  obtain ⟨L,hL,hl⟩ := hf
  have hv := vol_pos n
  refine ⟨(L+‖f‖*n)*vol n,by positivity,fun a ha ha' =>
    ⟨twoIntegral_bdd i j f,by positivity,?_,?_⟩⟩
  · intro s hs t ht
    rw [two_domain i j f hs.1 ht.1,two_domain i j f le_rfl ht.1]
    apply moving (two_bdd i j f s t) (two_bdd i j f 0 t)
       (by linarith [hs.2,ht.2]) (by linarith [hs.1]) (by linarith [ht.1])
       (norm_nonneg f) hL (by linarith) (fun _ => ext_bound _ _)
    intro z hz
    have h₁ := (two_mem i j hs.1 ht.1 z).mpr hz
    have h₂ := (two_mem i j le_rfl ht.1 z).mpr
      (scaled_le n (by linarith [hs.1] : 1-s-t ≤ 1-0-t) hz)
    rw [extSimplex_of_mem _ h₁,extSimplex_of_mem _ h₂]
    have h := hl ⟨_,h₁⟩ ⟨_,h₂⟩
    simpa only [two_dist,sub_zero,sub_self,abs_zero,add_zero,abs_of_nonneg hs.1] using h
  · intro s hs t ht
    rw [two_domain i j f hs.1 ht.1,two_domain i j f hs.1 le_rfl]
    apply moving (two_bdd i j f s t) (two_bdd i j f s 0)
       (by linarith [hs.2,ht.2]) (by linarith [ht.1]) (by linarith [hs.1])
       (norm_nonneg f) hL (by linarith) (fun _ => ext_bound _ _)
    intro z hz
    have h₁ := (two_mem i j hs.1 ht.1 z).mpr hz
    have h₂ := (two_mem i j hs.1 le_rfl z).mpr
      (scaled_le n (by linarith [ht.1] : 1-s-t ≤ 1-s-0) hz)
    rw [extSimplex_of_mem _ h₁,extSimplex_of_mem _ h₂]
    have h := hl ⟨_,h₁⟩ ⟨_,h₂⟩
    simpa only [two_dist,sub_zero,sub_self,abs_zero,zero_add,abs_of_nonneg ht.1] using h

lemma integral_two (hp : Local a p) (hq : Local a q) :
    (∫ x, p (x i)*q (x (i.succAbove j))*extSimplex f x) = edge a p q (twoIntegral i j f) := by
  let g : Vec (n+2) → ℝ := fun x => p (x i)*q (x (i.succAbove j))*extSimplex f x
  have hg : BFn g := ((hp.toBFn.comp (measurable_pi_apply _)).mul
    (hq.toBFn.comp (measurable_pi_apply _))).mul (ext_fit f).toBFn
  have hm (x) (h : g x ≠ 0) : x ∈ simplex (n+2) :=
    (ext_fit f).supp x (right_ne_zero_of_mul h)
  have hi := hg.extInt (simplex_measurableSet _) (volume_simplex_lt_top _).ne hm
  have h₁ (s : ℝ) : Integrable (fun y => g (i.insertNth s y)) volume := by
    have he : Measurable (fun y : Vec (n+1) => i.insertNth (α:=fun _ => ℝ) s y) :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.measurable.comp
        (measurable_const.prodMk measurable_id')
    exact (hg.comp he).extInt (simplex_measurableSet _) (volume_simplex_lt_top _).ne
      (fun y h => ((mem_simplex_insertNth _ _ _).mp (hm _ h)).1)
  change (∫ x,g x) = _
  rw [slice_integral i hi]
  simp_rw [slice_integral j (h₁ _)]
  unfold g
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
     mul_assoc,integral_const_mul]
  simp_rw [hp.allInt,hq.allInt]
  unfold edge
  simp_rw [two_total]
  rfl

end
end XorOpenProblems.Count

