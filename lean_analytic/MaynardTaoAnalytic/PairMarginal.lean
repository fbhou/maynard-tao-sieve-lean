module

public import MaynardTaoAnalytic.SymmetricRaw

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The Gram form of the coordinate marginals on the full product space.
All functions used in the finite-dimensional comparisons are bounded
Borel representatives, extended by zero off the relevant simplex. -/
open Relative
variable {n : ℕ} {F : Vec (n+1) → ℝ}

def remLen (x : Vec n) := 1-∑ j,x j
def tracePair (F : Vec (n+1) → ℝ) (j : Fin (n+1)) (x : Vec n) :=
  marginal F x * ∫ t in Set.Icc (0:ℝ) (remLen x), line j F ((Fin.last n).insertNth t x)

lemma trace_integral (hF : Fit 1 F) (j : Fin (n+1)) :
    Integrable (tracePair F j) ∧
    (∫ x,tracePair F j x) = ⟪A_op (Fin.last n) hF.trial.lift,A_op j hF.trial.lift⟫ := by
  let l := Fin.last n
  let G := onSimplex (n+1) (fun z => line l F z * line j F z)
  have hi : Integrable G :=
    (((hF.line_bdd l).mul (hF.line_bdd j)).on (volume_simplex_lt_top _).ne).integrable_indicator
      (simplex_measurableSet _)
  have he : (∫ z,G z) = ⟪A_op l hF.trial.lift,A_op j hF.trial.lift⟫ := by
    rw [L2.inner_def]
    unfold G onSimplex
    rw [integral_indicator (simplex_measurableSet _)]
    refine integral_congr_ae ?_
    filter_upwards [hF.trial.axis_ae l,hF.trial.axis_ae j] with z h₁ h₂
    rw [Real.inner_apply,h₁,h₂]
  have hh : tracePair F j = fun x => ∫ t,G (l.insertNth t x) := by
    ext x
    rw [tracePair,← integral_const_mul,← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases hx : x ∈ simplex n
    · have hu : l.insertNth t x ∈ simplex (n+1) ↔ t ∈ Set.Icc (0:ℝ) (remLen x) := by
        rw [mem_simplex_insertNth];simp only [hx,true_and,Set.mem_Icc,remLen]
      unfold G onSimplex
      by_cases ht : t ∈ Set.Icc (0:ℝ) (remLen x)
      · rw [Set.indicator_of_mem ht,Set.indicator_of_mem (hu.mpr ht)];unfold l;rw [line_last]
      rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem (mt hu.mp ht)]
    have hz := not_ne_iff.mp (mt (hF.marg.supp x) hx)
    have hn : l.insertNth t x ∉ simplex (n+1) := fun h =>
      hx ((mem_simplex_insertNth _ _ _).mp h).1
    simp only [G,onSimplex,Set.indicator_of_notMem hn,hz,zero_mul]
    by_cases ht : t ∈ Set.Icc (0:ℝ) (remLen x)
    · rw [Set.indicator_of_mem ht]
    rw [Set.indicator_of_notMem ht]
  rw [hh]
  refine ⟨(slice_integrable l hi).integral_prod_right,?_⟩
  rw [← he,slice_integral l hi]
  exact (integral_integral_swap (slice_integrable l hi)).symm

lemma trace_last (hF : Fit 1 F) (x : Vec n) :
    tracePair F (Fin.last n) x = remLen x*(marginal F x)^2 := by
  by_cases hx : marginal F x = 0
  · simp [tracePair,hx]
  have hv := (hF.marg.supp x hx).2
  have hs : 0 ≤ remLen x := sub_nonneg.mpr hv
  simp only [tracePair,line_last,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal hs]
  ring

lemma Symmetric.other_line (hF : Symmetric F) (i : Fin n) (x : Vec n) (t : ℝ) :
    line i.castSucc F ((Fin.last n).insertNth t x) = marginal F (Function.update x i t) := by
  unfold line marginal
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  let σ := Equiv.swap i.castSucc (Fin.last n)
  have hs : Function.update ((Fin.last n).insertNth t x) i.castSucc s =
      (Fin.last n).insertNth (α:=fun _ => ℝ) s (Function.update x i t) ∘ σ := by
    ext j;refine Fin.lastCases ?_ ?_ j
    · simp [σ,Function.update_of_ne (Fin.castSucc_ne_last i).symm]
    intro l
    by_cases h : l = i
    · subst l;simp [σ,Function.update_of_ne (Fin.castSucc_ne_last i).symm]
    simp [σ,Equiv.swap_apply_of_ne_of_ne (show l.castSucc ≠ i.castSucc from
      fun he => h (Fin.castSucc_injective _ he)) (Fin.castSucc_ne_last l),h]
  dsimp only
  rw [hs,hF.sym];rfl

def crossTerm (i : Fin n) (h : Vec n → ℝ) (x : Vec n) :=
  h x * (∫ t in Set.Icc (0:ℝ) (remLen x),h (Function.update x i t))

lemma trace_other (hF : Symmetric F) (i : Fin n) :
    tracePair F i.castSucc = crossTerm i (marginal F) := by
  ext x
  simp only [tracePair,hF.other_line,crossTerm]

end
end MaynardTaoAnalytic.Low

