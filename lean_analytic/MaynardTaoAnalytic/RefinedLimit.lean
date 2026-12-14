module

public import MaynardTaoAnalytic.RefinedStep

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Send the spectral deficit to zero before removing the
coordinate cutoff and thinning the radius interval. -/
open Topology

lemma choose_window {c : ℝ} (hc : 2 < c) :
    ∃ k α : ℝ, 0 < k ∧ 0 < α ∧ α ≤ 1 ∧
      factor α ^ 2 * (1+α)*(1+4*α) < 2*c*lowerGain k α := by
  have h := (gain_limit.pow 2).const_mul (2*c)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (lt_mem_nhds (show 1 < 2*c*((1:ℝ)/2)^2 by linarith)))).exists
  have hg : factor 0^2 * (1+0)*(1+4*0) < 2*c*lowerGain k 0 := by
    simpa [factor,lowerGain] using hk'
  have hl : Continuous (fun α => factor α ^ 2 * (1+α)*(1+4*α)) := by unfold factor;fun_prop
  have hr : Continuous (fun α => 2*c*lowerGain k α) := by unfold lowerGain;fun_prop
  have he : ∀ᶠ α in 𝓝[>] (0:ℝ), factor α ^ 2 * (1+α)*(1+4*α) < 2*c*lowerGain k α :=
    ((hl.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt
      ((hr.tendsto 0).mono_left nhdsWithin_le_nhds) hg
  have ha : ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α := self_mem_nhdsWithin
  have ha' : ∀ᶠ α in 𝓝[>] (0:ℝ), α < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨α,h₁,h₂,h₃⟩ := (he.and (ha.and ha')).exists
  exact ⟨k,α,hk,h₂,h₃.le,h₁⟩

theorem refined_eventually (c : ℝ) (hc : 2 < c) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+2)^2 * (adjacentIncrement n - adjacentIncrement (n+1)) ≤ c := by
  obtain ⟨k,α,hk,ha,ha1,hc'⟩ := choose_window hc
  have hl := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  have ht : Tendsto (fun n => Mk_val (n+2)) atTop atTop := by
    refine (hl.atTop_add (sieveConstant_spec.2.1.comp (tendsto_add_atTop_nat 2))).congr fun n => ?_
    simp only [Function.comp_apply];ring
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).div pointwise_increment one_ne_zero).sub_const 1
  rw [div_one,sub_self] at hlim
  have hd := (tendsto_const_nhds (x := 2*k)).div_atTop ht
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < α^2/k by positivity)),
    hd.eventually (gt_mem_nhds (show 0 < α^2 by positivity)),
    ht.eventually (eventually_ge_atTop (1/α))] with n h₁ h₂ h₃
  have hn : (n:ℝ)+2 = ((n+2:ℕ):ℝ) := by push_cast;rfl
  refine refined_step hn rfl hk ha ha1 (by linarith) hc' h₁.le h₂.le ?_
  rw [div_le_iff₀ ha] at h₃
  have hx : 0 < Mk_val (n+2) := by nlinarith
  linarith [show 0 ≤ (n:ℝ)*α*Mk_val (n+2) by positivity]

theorem second_difference_limsup :
    limsup (fun n : ℕ => ((n:ℝ)+2)^2*(adjacentIncrement n-adjacentIncrement (n+1))) atTop ≤ 2 := by
  refine (limsup_le_iff' ?_ ?_).mpr refined_eventually
  · refine ⟨0,fun a ha => ?_⟩
    by_contra! hn
    have hneg : ∀ᶠ n in atTop, adjacentIncrement n < adjacentIncrement (n+1) := by
      filter_upwards [eventually_map.mp ha] with n hx
      have hlt := lt_of_le_of_lt hx hn
      exact sub_neg.mp (neg_of_mul_neg_right hlt (sq_nonneg _))
    obtain ⟨N,hN⟩ := eventually_atTop.1 hneg
    have hpos : 0 < adjacentIncrement N := sub_pos.mpr (Mk_val_strict_mono (Nat.lt_succ_self _))
    have hz : Tendsto adjacentIncrement atTop (𝓝 0) := by
      have h := pointwise_increment.div_atTop (tendsto_atTop_add_const_right _ (2:ℝ)
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
      exact h.congr fun n => mul_div_cancel_left₀ _ (by positivity)
    obtain ⟨m,hm,hm'⟩ := ((eventually_ge_atTop N).and (hz.eventually (gt_mem_nhds hpos))).exists
    apply not_le.mpr hm'
    clear hm'
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact ih.trans (hN m hm).le
  · exact ⟨3,eventually_map.mpr (refined_eventually 3 (by norm_num))⟩

end
end MaynardTaoAnalytic.Fock
