module

public import MaynardTaoAnalytic.QuantileChange

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate out the first coordinate of a bounded measurable test
on the unit cube. -/
open Set Topology
variable {k n : ℕ}

def headAvg (H : Vec (k+1) → ℝ) (x : Vec k) :=
  ∫ t in Icc (0:ℝ) 1, H ((0:Fin (k+1)).insertNth t x)

lemma headAvg_meas {H : Vec (k+1) → ℝ} (hm : Measurable H) : Measurable (headAvg H) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have h : Measurable (fun p : Vec k × ℝ => H ((0:Fin (k+1)).insertNth p.2 p.1)) :=
    hm.comp (e.symm.measurable.comp measurable_swap)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma head_range {H : Vec (k+1) → ℝ} (hm : Measurable H)
    (hh : ∀ x, H x ∈ Icc (0:ℝ) 1) (x : Vec k) : headAvg H x ∈ Icc (0:ℝ) 1 := by
  have hi : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Icc (0:ℝ) 1) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have h : Measurable (fun t : ℝ => H ((0:Fin (k+1)).insertNth t x)) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
    exact hm.comp (e.symm.measurable.comp (measurable_id.prodMk measurable_const))
  have hI := integrable_test hi h (fun y => (abs_of_nonneg (hh _).1).le.trans (hh _).2)
  simp only [one_mul] at hI
  exact ⟨integral_nonneg fun t => (hh _).1,
    (integral_mono hI hi (fun _ => (hh _).2)).trans (by simp [Measure.real])⟩

lemma cube_reduce {H : Vec (k+1) → ℝ} (hm : Measurable H)
    (hh : ∀ x, H x ∈ Icc (0:ℝ) 1) :
    (∫ x in unitCube (k+1), H x) = ∫ y in unitCube k, headAvg H y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
  have hi : IntegrableOn (fun _ : Vec (k+1) => (1:ℝ)) (unitCube (k+1)) volume :=
    integrableOn_const (unitCube_isCompact _).measure_lt_top.ne
  have hI := integrable_test hi hm (fun _ => (abs_of_nonneg (hh _).1).le.trans (hh _).2)
  simp only [one_mul] at hI
  have hp : Integrable (fun p : ℝ × Vec k => (unitCube (k+1)).indicator H (e.symm p))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      ((integrable_indicator_iff (unitCube_isCompact _).measurableSet).mpr hI)
  rw [← integral_indicator (unitCube_isCompact _).measurableSet,
    ← hmp.integral_comp' (g:=(unitCube (k+1)).indicator H),Measure.volume_eq_prod,
    integral_prod_symm _ hp,← integral_indicator (unitCube_isCompact _).measurableSet]
  congr 1;ext x
  have e₁ (t : ℝ) : e.symm (t,x) = (0:Fin (k+1)).insertNth t x := rfl
  have hiff (t : ℝ) : e.symm (t,x) ∈ unitCube (k+1) ↔ t ∈ Icc (0:ℝ) 1 ∧ x ∈ unitCube k := by
    rw [e₁]
    constructor
    · intro h
      exact ⟨by simpa using h 0 trivial,fun i _ => by
        simpa only [Fin.insertNth_apply_succAbove] using h ((0:Fin (k+1)).succAbove i) trivial⟩
    rintro ⟨ht,hx⟩ j _
    refine (0:Fin (k+1)).succAboveCases ?_ ?_ j
    · simpa only [Fin.insertNth_apply_same] using ht
    · intro i;rw [Fin.insertNth_apply_succAbove];exact hx i trivial
  by_cases hx : x ∈ unitCube k
  · rw [indicator_of_mem hx,headAvg,← integral_indicator measurableSet_Icc]
    congr 1;ext t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ((hiff t).mpr ⟨ht,hx⟩),indicator_of_mem ht];rfl
    · rw [indicator_of_notMem (fun h => ht ((hiff t).mp h).1),indicator_of_notMem ht]
  · rw [indicator_of_notMem hx]
    have hzero (t) : (unitCube (k+1)).indicator H (e.symm (t,x)) = 0 :=
      indicator_of_notMem (fun h => hx ((hiff t).mp h).2) _
    simp_rw [hzero,integral_zero]

end
end MaynardTaoAnalytic.Fock
