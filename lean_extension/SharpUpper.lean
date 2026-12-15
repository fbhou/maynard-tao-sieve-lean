module

public import SharpLower
public import TailRows
public import DualThreshold

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sharp critical weight of one additional coordinate in every
large dimension. The limit is additive and unconditional. -/
variable {n : ℕ} {B η ε : ℝ}

lemma upper_finite (s : Large B n) (he : 0 < η) (hr : 0 < adjusted B η n)
    (ha : mid n/adjusted B η n=mid n-log (2*B)+η)
    (hc : (1-Ky.width B n)*specified n (adjusted B η n) ≤ mid n) :
    remainder n ≤ trimming B+η+toll B n := by
  have hm := mid_pos n
  have hb := s.bpos
  have h₁ : 0 ≤ trimming B := sub_nonneg.mpr (log_le_log (by positivity) (by linarith))
  have h₂ := log_nonpos (sizeGap_pos n).le (sizeGap_one n)
  have h₃ : 0 ≤ toll B n := by
    have := s.pos
    have := dim_pos n
    unfold toll;positivity
  let A := (mid n-log (sizeGap n)+trimming B+η+toll B n)/mid n
  have hp : 0 < A := div_pos (by linarith only [hm,he,h₁,h₂,h₃]) hm
  have hh : bounded n A := by
    intro h hh F hf
    have hfront := front_le s (le_refl (0:ℝ)) hh hf
    have hback := mul_le_mul_of_nonneg_left (back_le s hh hf hr hc) hm.le
    rw [add_zero,segment_zero] at hfront
    rw [←mul_div_assoc,mul_one,ha] at hback
    have hl := log_le_log (add_pos (sizeGap_pos n) (mul_pos (by norm_num) hb))
      (add_le_add_left (sizeGap_one n) (2*B))
    rw [both s _ hh.fit hf]
    unfold A trimming
    rw [le_div_iff₀ hm]
    linarith only [hfront,hback,hl]
  have h₄ := (le_div_iff₀ hm).mp (bound_critical hp hh)
  unfold remainder
  linarith only [h₄]

theorem upper (he : 0 < ε) : ∀ᶠ n in atTop,remainder n < ε := by
  have h : 0 < ε/3 := by positivity
  obtain ⟨B,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (trimming_zero.eventually (gt_mem_nhds h))).exists
  filter_upwards [large_positive hb,adjusted_spec B h,appendix hb h,
    (toll_zero B).eventually (gt_mem_nhds h)] with n hs hr hc ht
  linarith only [hb',ht,upper_finite hs h hr.1 hr.2.2 hc]

theorem critical_limit : Tendsto remainder atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [lower he,upper he] with n ha hb
  rw [Real.dist_eq,sub_zero]
  exact abs_lt.mpr ⟨ha,hb⟩

theorem sharp_bridge :
    Tendsto (fun n : ℕ => Mk_val (n+3)*((Bridge.critical (n+1))⁻¹-1) -
      log (1/((↑(n+3:ℕ):ℝ)*gap (n+1)))) atTop (𝓝 0) := by
  refine critical_limit.congr fun n => ?_
  rw [one_div,log_inv,sub_neg_eq_add,remainder,one_div]
  rfl

end
end XorOpenProblems.Transition
