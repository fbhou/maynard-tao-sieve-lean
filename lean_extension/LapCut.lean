module

public import LapMoment

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Limits for the regular moments. The first two divergent moments
are handled by separate, exact identities. -/
variable {a z : ℝ}

lemma cut_limit {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 0)) :
    Tendsto (fun a : ℝ => ∫ x in Ioi a,g x) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0,g x)) := by
  let f := fun a : ℝ => (Ioi a).indicator g
  have h : Tendsto (fun a => ∫ x in Ioi 0,f a x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in Ioi 0,g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖) ?_ ?_ hg.norm ?_
    · exact Eventually.of_forall fun _ => hg.aestronglyMeasurable.indicator measurableSet_Ioi
    · exact Eventually.of_forall fun a => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < x from hx))] with a ha
    exact (indicator_of_mem (show x ∈ Ioi a from ha) g).symm
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [show f a=(Ioi a).indicator g from rfl,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi (show 0 ≤ a from le_of_lt ha))]

lemma mu_limit (hz : 0 < z) (k : ℕ) :
    Tendsto (fun a => mu a z (k+2)) (𝓝[>] 0) (𝓝 (moment z k)) := by
  have h := cut_limit (moment_int hz k)
  rw [moment_eq hz] at h
  exact h.congr' ((show ∀ᶠ a : ℝ in 𝓝[>] 0,0 < a from self_mem_nhdsWithin).mono fun _ ha => (tail_mu ha z k).symm)

lemma mu_one (ha : 0 < a) (z : ℝ) :
    mu a z 1 = ∫ x in Ioi a,fall z x/x := by
  rw [mu,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : a < x
  · rw [indicator_of_mem (show x ∈ Ioi a from hx),atom,pow_one,mul_assoc,cell_id ha,
      cell_at hx,div_eq_mul_inv]
  rw [indicator_of_notMem (show x ∉ Ioi a from hx),atom_off z (le_of_not_gt hx),zero_mul]

lemma one_scale (ha : 0 < a) (hz : 0 < z) :
    mu a z 1 = mu (z*a) 1 1 := by
  have h := integral_comp_mul_left_Ioi (fun x => fall 1 x/x) a hz
  rw [smul_eq_mul,←mu_one (mul_pos hz ha)] at h
  rw [←mul_inv_cancel_left₀ hz.ne' (mu (z*a) 1 1),←h,mu_one ha,←integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hp := ha.trans (show a < x from hx)
  unfold fall
  rw [one_mul]
  field_simp

end
end XorOpenProblems.Laplace
