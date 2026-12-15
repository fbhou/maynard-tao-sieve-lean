module

public import LadderSoft

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating the trials over the position of a flat interval. -/
variable {n : ℕ} {a η R S w : ℝ} {F : Vec n → ℝ}

lemma slab_int {u : ℝ → Vec n → ℝ} (hu : BFn (fun p : ℝ × Vec n => u p.1 p.2))
    (ht : ∀ w, Fit R (u w)) (s t : ℝ) :
    Integrable (fun p : ℝ × Vec n => u p.1 p.2^2)
      ((volume.restrict (Icc s t)).prod volume) := by
  refine hu.sq.extInt (MeasurableSet.univ.prod (scaledSimplex_measurableSet _ R)) ?_ ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (scaled_finite _ _)
  exact fun p hp => ⟨trivial,(ht p.1).supp p.2 (by simpa using hp)⟩

lemma keep_int (hf : Test R F) (a η s t : ℝ) :
    Integrable (fun p : ℝ × Vec n => keep a η p.1 F p.2^2)
      ((volume.restrict (Icc s t)).prod volume) :=
  slab_int (u:=fun w => keep a η w F) (keep_bfn a η hf.toBFn measurable_fst measurable_snd)
    (fun w => (hf.keep a η w).toFit) s t

lemma keep_mass_int (hf : Test R F) (a η s t : ℝ) :
    IntegrableOn (fun w => mass (keep a η w F)) (Icc s t) :=
  (keep_int hf a η s t).integral_prod_left

lemma slab_scalar (f : ℝ) (hs : 0 ≤ S) (hs' : S ≤ R) (he : 0 ≤ η) :
    (∫ w in Icc 0 (R+η),(Icc S (S+η)).indicator (fun _ => f) w) = η*f := by
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr
      (Icc_subset_Icc hs (by linarith : S+η ≤ R+η)),setIntegral_const,
      smul_eq_mul,Measure.real,Real.volume_Icc,add_sub_cancel_left,ENNReal.toReal_ofReal he]

lemma keep_point (F : Vec n → ℝ) (a η w : ℝ) (x : Vec n) :
    keep a η w F x = (Icc (spent a x) (spent a x+η)).indicator (fun _ => F x) w := by
  simp only [keep,Set.indicator,Set.mem_ofPred_eq]
  split <;> rfl

lemma keep_mass (hf : Test R F) (a : ℝ) (he : 0 ≤ η) :
    (∫ w in Icc 0 (R+η),mass (keep a η w F)) = η*mass F := by
  unfold mass
  rw [←integral_const_mul]
  rw [integral_integral_swap (keep_int hf a η 0 (R+η))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : F x = 0
  · simp [keep_point,hx]
  have ht := hf.supp x hx
  have h := slab_scalar (F x^2) (spent_pos a x) ((spent_le a ht.1).trans ht.2) he
  refine Eq.trans ?_ h
  apply integral_congr_ae
  filter_upwards with w
  rw [keep_point]
  simp only [Set.indicator]
  split <;> simp

lemma kept_marg_bdd {F : Vec (n+1) → ℝ} (hf : Test R F) (a η : ℝ) :
    BFn (fun p : ℝ × Vec n => marginal (keep a η p.1 F) p.2) := by
  simp_rw [fun (w : ℝ) => (hf.keep a η w).toFit.marg_eq]
  let y := fun p : (ℝ × Vec n) × ℝ => (Fin.last n).insertNth (α:=fun _ => ℝ) p.2 p.1.2
  have hy : Measurable y := by
    exact ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  exact (keep_bfn a η hf.toBFn (measurable_fst.comp measurable_fst) hy).integrate
    (volume.restrict (Icc (0:ℝ) R))

lemma kept_marg_int {F : Vec (n+1) → ℝ} (hf : Test R F) (a η s t : ℝ) :
    Integrable (fun p : ℝ × Vec n => marginal (keep a η p.1 F) p.2^2)
      ((volume.restrict (Icc s t)).prod volume) :=
  slab_int (u:=fun w => marginal (keep a η w F)) (kept_marg_bdd hf a η)
    (fun w => (hf.keep a η w).marg.toFit) s t

lemma kept_marg_mass_int {F : Vec (n+1) → ℝ} (hf : Test R F) (a η s t : ℝ) :
    IntegrableOn (fun w => mass (marginal (keep a η w F))) (Icc s t) :=
  (kept_marg_int hf a η s t).integral_prod_left

end
end XorOpenProblems.Ladder
