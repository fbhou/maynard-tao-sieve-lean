module

public import KyCost

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! For every requested precision it is enough to build the two
comparison maps for one fixed compact window. -/
theorem choose_window {C : ℝ} (hc : 4 < C) :
    ∃ B : ℝ,1 ≤ B ∧ 0 < overlap B ∧ 1/(overlap B)^2 < C := by
  have ht := (tendsto_const_nhds (x:=(2:ℝ))).div_atTop
    (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hl := ht.const_sub (1/2)
  rw [sub_zero] at hl
  have hm := (tendsto_const_nhds (x:=(1:ℝ))).div (hl.pow 2) (by norm_num)
  norm_num at hm
  obtain ⟨B,hb,hp,he⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((hl.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
      (hm.eventually (gt_mem_nhds hc)))).exists
  have hu := overlap_lower (zero_lt_one.trans_le hb)
  exact ⟨B,hb,lt_of_lt_of_le hp hu,
    lt_of_le_of_lt (one_div_le_one_div_of_le (pow_pos hp 2)
      (pow_le_pow_left₀ (le_of_lt hp) hu 2)) he⟩

def ComparisonReady (B : ℝ) :=
  ∃ (s : ∀ n,Tests n) (e : ℕ → ℝ),
    Approx s ((overlap B)^2) (rho B) ∧ Tendsto e indices (𝓝 0) ∧
      ∀ᶠ n in indices,(s n).estimates (rho B) (e n)

theorem assemble (h : ∀ B : ℝ,1 ≤ B → ComparisonReady B) : Variation.TwoLevel := by
  apply curvature_from_active
  intro C hc
  obtain ⟨B,hb,hp,hq⟩ := choose_window hc
  obtain ⟨s,e,ha,he,hh⟩ := h B hb
  exact active_bend ha (pow_pos hp 2) (rho_pos (zero_lt_one.trans_le hb)) he hh hq

end
end XorOpenProblems.Ky
