module

public import BridgeThreshold
public import MaynardTaoAnalytic.OddSpectrum

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Formulate the polynomial criterion using the spectrum alone.  The
essential edge and strict isolated case are both covered. -/

variable {n : ℕ} {q : ℝ}

lemma second_mem {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) :
    lambda2 hu ∈ spectrum ℝ (A_u u) := by
  rcases (B_const_le_lambda2 hu).eq_or_lt with h|h
  · apply weyl_subset_spectrum
    rw [weylEssSpectrum_A_u hu,←h]
    exact ⟨B_const_nonneg u,le_rfl⟩
  obtain ⟨f,hf,_,he⟩ := second_attained hu h
  rw [spectrum.mem_iff]
  intro hx
  have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp hx).1
  apply hf
  apply hi
  simp [he]

theorem marked_spectrum_iff {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) (hq : 0 < q) :
    spectrum ℝ (A_u (Fin.snoc u q)) ∩ Ioi (M_var u) = {M_var (Fin.snoc u q)} ↔
      lambda2 (snoc_positive hu hq) = M_var u := by
  refine ⟨fun h => ?_,fun h => ((equality_iff hu hq).mp h).1⟩
  have hp := snoc_positive hu hq
  have hl := (marked_lower u q).trans (B_const_le_lambda2 hp)
  refine le_antisymm ?_ hl
  by_contra! hx
  have ht : lambda2 hp ∈ spectrum ℝ (A_u (Fin.snoc u q)) ∩ Ioi (M_var u) :=
    ⟨second_mem hp,hx⟩
  rw [h,mem_singleton_iff] at ht
  exact (lambda2_lt_M_var hp).ne ht

def Isolated (n : ℕ) (q : ℝ) :=
  spectrum ℝ (A_u (Fin.snoc (units (n+2)) q)) ∩ Ioi (Mk_val (n+2)) =
      {M_var (Fin.snoc (units (n+2)) q)}

theorem isolated_iff (n : ℕ) (hq : 0 < q) : Isolated n q ↔ q ≤ critical n := by
  have h : Isolated n q ↔ Stable n q := by
    refine Iff.trans (marked_spectrum_iff (units_pos (n+2)) hq) ?_
    exact ⟨fun h => ⟨hq,h⟩,fun ⟨_,h⟩ => h⟩
  rw [h,(critical_spec n).2.2.2]
  exact and_iff_right hq

theorem polynomial_iff_isolated :
    (∃ c C : ℝ,0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        c*(↑(n+2:ℕ):ℝ)^(-C) ≤ gap n) ↔
    (∃ q : ℝ,0 < q ∧ ∀ᶠ n : ℕ in atTop, Isolated n q) := by
  rw [polynomial_iff]
  exact exists_congr fun q => and_congr_right fun hq =>
    eventually_congr (Eventually.of_forall fun n => (isolated_iff n hq).symm)

/-- The subleading level is strictly in the discrete part when the
new weight is no greater than one and the exact threshold is crossed. -/
theorem second_above (n : ℕ) (hq : 0 < q) (hq' : q ≤ 1) (h : critical n < q) :
    let v := Fin.snoc (units (n+2)) q
    let t := lambda2 (snoc_positive (units_pos (n+2)) hq)
    B_const v = Mk_val (n+2) ∧ Mk_val (n+2) < t ∧ t < M_var v ∧
      ∃ f : L2Simplex (n+3), f ≠ 0 ∧ A_u v f = t • f := by
  intro v t
  have hp := snoc_positive (units_pos (n+2)) hq
  have hmin : Mk_val (n+2) ≤ B_const v := marked_lower _ _
  have hle (i : Fin (n+3)) : v i ≤ 1 := by
    refine Fin.lastCases ?_ ?_ i
    · simpa [v] using hq'
    intro j
    simp [v,units]
  have he : B_const v = Mk_val (n+2) := by
    obtain ⟨j,hj⟩ := exists_delWeight_eq_B_const v
    refine le_antisymm ?_ hmin
    rw [←hj]
    exact M_var_mono (u:=delWeight v j) (v:=units (n+2))
      (fun i => (hp (j.succAbove i)).le) (fun i => hle _)
  have ht : Mk_val (n+2) < t := by
    have hg := hmin.trans (B_const_le_lambda2 hp)
    refine lt_of_le_of_ne hg ?_
    exact fun h₁ => h.not_ge (((critical_spec n).2.2.2 q).mp ⟨hq,h₁.symm⟩).2
  obtain ⟨f,hf,_,hx⟩ := second_attained hp (he.trans_lt ht)
  exact ⟨he,ht,lambda2_lt_M_var hp,f,hf,hx⟩

end
end XorOpenProblems.Bridge
