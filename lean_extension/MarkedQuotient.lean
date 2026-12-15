module

public import MarkedInterval

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A Rayleigh quotient giving the critical weight on the full simplex.
The dimension of the core is n+2. -/
variable {n : ℕ} {u : Fin (n+2) → ℝ} {v : CSimplex (n+2)}

def ratios (u : Fin (n+2) → ℝ) (v : CSimplex (n+2)) : Set ℝ :=
  {r | ∃ f, 0 < marginalCost v f ∧ coreCost u f / marginalCost v f = r}

lemma ratio_characterization (hu : ∀ i,0 < u i) (hv : toL2 v=Fhat hu) :
    (ratios u v).Nonempty ∧
    IsGLB (ratios u v) (sSup (good u v)) := by
  let k := sSup (good u v)
  obtain ⟨_,_,hk⟩ := interval_of_core hu hv
  have hvn : ‖toL2 v‖=1 := by rw [hv,(Fhat_spec hu).1]
  have ha : ∀ f, k*marginalCost v f ≤ coreCost u f :=
    (test_line u k hvn).mp ((hk k).mpr le_rfl)
  have hlo : k ∈ lowerBounds (ratios u v) := by
    rintro r ⟨f,hf,rfl⟩
    exact (le_div_iff₀ hf).mpr (ha f)
  have he (q : ℝ) (hq : k < q) : ∃ r ∈ ratios u v,r < q := by
    have ht : ¬Test u q v := mt (hk q).mp hq.not_ge
    rw [test_line _ _ hvn] at ht
    push Not at ht
    obtain ⟨f,hf⟩ := ht
    have hp : 0 < marginalCost v f := by
      by_contra! hx
      exact hf.not_ge ((mul_le_mul_of_nonpos_right hq.le hx).trans (ha f))
    exact ⟨_,⟨f,hp,rfl⟩,(div_lt_iff₀ hp).mpr hf⟩
  obtain ⟨r,hr,_⟩ := he (k+1) (by linarith)
  refine ⟨⟨r,hr⟩,hlo,?_⟩
  intro q hq
  by_contra! hx
  obtain ⟨t,ht,htq⟩ := he q hx
  exact htq.not_ge (hq ht)

lemma equality_iff {q : ℝ} (hu : ∀ i,0 < u i) (hq : 0 < q) :
    lambda2 (snoc_positive hu hq) = M_var u ↔
      (spectrum ℝ (A_u (Fin.snoc u q)) ∩ Ioi (M_var u) = {M_var (Fin.snoc u q)} ∧
       spectralGap (snoc_positive hu hq) = M_var (Fin.snoc u q)-M_var u) := by
  have he := lambda2_lt_M_var (snoc_positive hu hq)
  constructor
  · intro hb
    refine ⟨?_,by rw [spectralGap,hb]⟩
    ext t
    rw [mem_inter_iff,mem_Ioi,mem_singleton_iff]
    constructor
    · exact fun h => (Low.spectrum_upper (snoc_positive hu hq) (hb.le.trans_lt h.2)).mp h.1
    rintro rfl
    exact ⟨(Low.spectrum_upper (snoc_positive hu hq) he).mpr rfl,hb.symm.le.trans_lt he⟩
  intro h
  have hm := h.2
  rw [spectralGap] at hm
  linarith only [hm]

theorem sharp_threshold (hu : ∀ i,0 < u i) :
    ∃ v : CSimplex (n+2), toL2 v=Fhat hu ∧ (ratios u v).Nonempty ∧
      (charge hu)⁻¹ ≤ sInf (ratios u v) ∧
      (∀ i, sInf (ratios u v) ≤ u i) ∧
      ∀ (q : ℝ) (hq : 0 < q),
        (spectrum ℝ (A_u (Fin.snoc u q)) ∩ Ioi (M_var u) = {M_var (Fin.snoc u q)} ∧
         spectralGap (snoc_positive hu hq) = M_var (Fin.snoc u q)-M_var u) ↔
           q ≤ sInf (ratios u v) := by
  obtain ⟨v,hv⟩ := top_trial hu
  obtain ⟨hn,hg⟩ := ratio_characterization hu hv
  obtain ⟨hl,ha,ht⟩ := interval_of_core hu hv
  refine ⟨v,hv,hn,?_⟩
  rw [hg.csInf_eq hn]
  exact ⟨hl,ha,fun q hq => (equality_iff hu hq).symm.trans
      ((test_iff hu hq hv).symm.trans (ht q))⟩

end
end XorOpenProblems.Marked

