module

public import VaryEnergy

@[expose] public section

namespace XorOpenProblems.Variation
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap Real Filter Topology Finset
open scoped Classical
noncomputable section

/-! Sum the local estimate over an arbitrary interval and retain the
two endpoint corrections. -/
variable {H : ℕ → ℝ} {j J ε : ℝ}

def work (H : ℕ → ℝ) (N M : ℕ) :=
  ∑ n ∈ Ico N M, step (scaled H) n ^ 2

lemma log_step {n : ℕ} (hn : 0 < n) :
    1/((n:ℝ)+1) ≤ step (fun k => log k) n := by
  have hp : 0 < (n:ℝ) := by positivity
  have h := log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
  rw [Real.log_div hp.ne' (by positivity),show (n:ℝ)/(n+1) = 1-1/(n+1) by field_simp;ring] at h
  rw [step,Nat.cast_succ]
  linarith only [h]

lemma finite_window (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) (hj : 0 ≤ j) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≥ N,
      work H N M ≤ J*j*(flow Mk_val M-flow Mk_val N)+
        J*(j+ε)*log ((M:ℝ)/N) - (flux J (scaled H) M-flux J (scaled H) N) := by
  obtain ⟨k,hk'⟩ := eventually_atTop.mp (one_step h hk hj he)
  filter_upwards [eventually_ge_atTop k,eventually_gt_atTop 0] with N hn hn'
  intro M hM
  have hJ := (h 0).1.trans (h 0).2
  have hi : 0 < (M:ℝ) := by exact_mod_cast hn'.trans_le hM
  have hx : (∑ n ∈ Ico N M,(step (scaled H) n ^ 2 + step (flux J (scaled H)) n)) ≤
       ∑ n ∈ Ico N M,(J*j*step (flow Mk_val) n + J*(j+ε)*step (fun k => log k) n) := by
    refine sum_le_sum fun i hi => ?_
    have hn₀ := (mem_Ico.mp hi).1
    refine (hk' i (hn.trans hn₀)).trans (add_le_add_right ?_ _)
    have hg := mul_le_mul_of_nonneg_left (log_step (hn'.trans_le hn₀)) (by positivity : 0 ≤ J*(j+ε))
    rwa [← mul_div_assoc,mul_one] at hg
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,slope_sum N M hM,
    slope_sum N M hM,slope_sum N M hM] at hx
  rw [work,Real.log_div hi.ne' (by positivity)]
  exact le_sub_iff_add_le.mpr hx

theorem ratio_window {M : ℕ → ℕ} {R : ℝ}
    (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) (hj : 0 ≤ j)
    (hm : ∀ᶠ n : ℕ in atTop,n ≤ M n)
    (hR : 0 < R) (hM : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 R)) :
    ∀ b : ℝ,J*j*log R < b → ∀ᶠ N : ℕ in atTop,work H N (M N) < b := by
  intro b hb
  have ha : Continuous (fun t : ℝ => J*(j+t)*log R) := by fun_prop
  obtain ⟨ε,he,hε⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0,0 < t from self_mem_nhdsWithin).and
      (((ha.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (show J*(j+0)*log R < b by simpa using hb)))).exists
  have ht : Tendsto M atTop atTop := tendsto_atTop_mono' atTop hm tendsto_id
  have hf := flux_limit h hk
  have hd := ((mk_flow.comp ht).sub mk_flow).const_mul (J*j)
  have hl := (hM.log hR.ne').const_mul (J*(j+ε))
  have hz := (hd.add hl).sub ((hf.comp ht).sub hf)
  rw [sub_self,sub_self,mul_zero,zero_add,sub_zero] at hz
  filter_upwards [hm,finite_window h hk hj he,hz.eventually (gt_mem_nhds hε)] with N hn hv hp
  exact (hv _ hn).trans_lt hp

lemma work_nonneg (H : ℕ → ℝ) (N M : ℕ) : 0 ≤ work H N M :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem variation_bound {M : ℕ → ℕ} {R : ℝ}
    (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) (hj : 0 ≤ j)
    (hm : ∀ᶠ n : ℕ in atTop,n ≤ M n)
    (hR : 0 < R) (hM : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 R)) :
    limsup (fun N => work H N (M N)) atTop ≤ J*j*log R := by
  have hz := ratio_window h hk hj hm hR hM
  refine (limsup_le_iff' ?_ ?_).mpr fun b hb => (hz b hb).mono fun _ h' => h'.le
  · refine ⟨0,fun a ha => ?_⟩
    obtain ⟨N,hN⟩ := (eventually_map.mp ha).exists
    exact (work_nonneg _ _ _).trans hN
  · exact ⟨_,eventually_map.mpr ((hz (J*j*log R+1) (by linarith)).mono fun _ h' => h'.le)⟩

end
end XorOpenProblems.Variation
