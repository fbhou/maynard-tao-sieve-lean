module

public import VaryCurve

@[expose] public section

namespace XorOpenProblems.Variation
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap Real Filter Topology Finset
open scoped Classical
noncomputable section

/-! A weighted summation-by-parts formula. The weights J-b are chosen
so that the unknown second difference enters with a nonpositive sign. -/
variable {H : ℕ → ℝ} {j J ε : ℝ}

def flux (J : ℝ) (b : ℕ → ℝ) (n : ℕ) := (J-b n)*step b n

lemma identity (b : ℕ → ℝ) (J : ℝ) (n : ℕ) :
    step b n ^ 2 + step (flux J b) n = (J-b (n+1))*step (step b) n := by
  simp only [flux,step];ring

lemma flux_limit (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) :
    Tendsto (flux J (scaled H)) atTop (𝓝 0) := by
  have hz := (first_limit h hk).abs.const_mul J
  rw [abs_zero,mul_zero] at hz
  refine squeeze_zero_norm (fun n => ?_) hz
  rw [flux,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h n).2)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (h n).1) (abs_nonneg _)

lemma flow_limit (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) :
    Tendsto (flow H) atTop (𝓝 0) := by
  have he := (first_limit h hk).sub (tiny h)
  rw [sub_zero] at he
  refine he.congr fun n => ?_
  rw [scaled_step,add_sub_cancel_right]

lemma radial_error (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*(H (n+2)-H n)) atTop (𝓝 0) := by
  have hu := flow_limit h hk
  have hl := ((hu.sub (step_small (tiny h))).comp (tendsto_add_atTop_nat 1)).add hu
  rw [sub_zero,add_zero] at hl
  refine hl.congr fun n => ?_
  simp only [Function.comp_apply,flow,step,Nat.cast_add,Nat.cast_one]
  ring

lemma reference_drop :
    Tendsto (fun n : ℕ => ((n:ℝ)+1)*step Mk_val (n+1)) atTop (𝓝 1) := by
  have hl := (mk_flow.sub (flow_tends_zero mk_flow)).comp (tendsto_add_atTop_nat 1)
  rw [sub_zero] at hl
  refine hl.congr fun n => ?_
  simp only [Function.comp_apply,flow,Nat.cast_add,Nat.cast_one]
  ring

lemma nonneg_cost (hj : 0 ≤ j) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,0 ≤ curvatureCost j ε n := by
  filter_upwards [mk_curvature ε he] with n hn
  have h : 0 ≤ ((n:ℝ)+1)*step (step Mk_val) n + (2+ε)/((n:ℝ)+1) := by
    have hp : 0 < (n:ℝ)+1 := by positivity
    apply nonneg_of_mul_nonneg_right _ hp
    rw [mul_add,mul_div_cancel₀ _ hp.ne']
    linarith only [hn]
  rw [flow_diff] at h
  unfold curvatureCost
  rw [mul_comm (2+ε) j,mul_div_assoc]
  linarith only [mul_nonneg hj h]

lemma one_step (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) (hj : 0 ≤ j)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (step (scaled H) n)^2 + step (flux J (scaled H)) n ≤
      J*j*step (flow Mk_val) n + J*(j+ε)/((n:ℝ)+1) := by
  let v := ε/(2*(j+1))
  have hv : 0 < v := by unfold v;positivity
  have hv' : (2+v)*j-j < j+ε := by
    have hw : v*(2*(j+1))=ε := div_mul_cancel₀ _ (by positivity)
    linarith only [hw,hv,he]
  have hlim := ((tendsto_const_nhds (x:=(2+v)*j)).sub
    (reference_drop.const_mul j)).add (radial_error h hk).abs
  rw [mul_one,abs_zero,add_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hv'),hk v hv,nonneg_cost hj hv]
    with n h₁ h₂ h₃
  have hJ := (h n).1.trans (h n).2
  have hp : 0 < (n:ℝ)+1 := by positivity
  let r := H (n+2)-H n
  have ht : step (step (scaled H)) n ≤ curvatureCost j v n + |r| := by
    rw [scaled_second]
    exact add_le_add (cost_bound h₂) (le_abs_self _)
  rw [identity]
  refine (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr (h (n+1)).2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (sub_le_self J (h (n+1)).1)
    (add_nonneg h₃ (abs_nonneg _))).trans ?_
  change (2+v)*j-j*(((n:ℝ)+1)*step Mk_val (n+1))+|((n:ℝ)+1)*r| < j+ε at h₁
  rw [abs_mul,abs_of_pos hp] at h₁
  have hc : curvatureCost j v n + |r| ≤ j*step (flow Mk_val) n + (j+ε)/((n:ℝ)+1) := by
    unfold curvatureCost
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,mul_div_cancel₀ ((2+v)*j) hp.ne',mul_div_cancel₀ (j+ε) hp.ne']
  exact (mul_le_mul_of_nonneg_left hc hJ).trans_eq (by ring)

end
end XorOpenProblems.Variation
