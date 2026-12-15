module

public import VaryStep

@[expose] public section

namespace XorOpenProblems.Variation
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap Real Filter Topology Finset
open scoped Classical
noncomputable section

/-! Sequences with an upper bound on the decrease of successive
increments. The reference sequence is the actual simplex norm. -/

def scaled (H : ℕ → ℝ) (n : ℕ) := n*H n

def flow (M : ℕ → ℝ) (n : ℕ) := ((n:ℝ)+1)*step M n

def levelSum (j : ℝ) (H : ℕ → ℝ) (n : ℕ) := j*Mk_val n-H n

def Curvature (S : ℕ → ℝ) (j : ℝ) :=
  ∀ ε : ℝ,0 < ε → ∀ᶠ n : ℕ in atTop,
    -(2+ε)*j ≤ ((n:ℝ)+1)^2*step (step S) n

variable {H : ℕ → ℝ} {j J : ℝ}

lemma mk_flow : Tendsto (flow Mk_val) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine pointwise_increment.congr fun n => ?_
  simp only [flow,step,adjacentIncrement,Nat.cast_add,Nat.cast_one]
  ring

lemma mk_curvature : Curvature Mk_val 1 := by
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Fock.refined_eventually (2+ε) (by linarith))
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  have h := hN k (by omega)
  simp only [step,adjacentIncrement,Nat.cast_add,Nat.cast_one] at h ⊢
  linarith only [h]

lemma flow_diff (M : ℕ → ℝ) (n : ℕ) :
    ((n:ℝ)+1)*step (step M) n = step (flow M) n-step M (n+1) := by
  simp only [flow,step,Nat.cast_add,Nat.cast_one]
  ring

lemma scaled_step (H : ℕ → ℝ) (n : ℕ) :
    step (scaled H) n = flow H n + H n := by
  simp only [scaled,flow,step,Nat.cast_add,Nat.cast_one]
  ring

lemma scaled_second (H : ℕ → ℝ) (n : ℕ) :
    step (step (scaled H)) n =
      ((n:ℝ)+1)*step (step H) n + (H (n+2)-H n) := by
  simp only [scaled,step,Nat.cast_add,Nat.cast_one]
  ring

lemma flow_tends_zero {b : ℕ → ℝ} {v : ℝ} (ht : Tendsto (flow b) atTop (𝓝 v)) :
    Tendsto (step b) atTop (𝓝 0) := by
  have hl := ht.div_atTop
    (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  refine hl.congr fun n => ?_
  exact mul_div_cancel_left₀ _ (by positivity : (n:ℝ)+1 ≠ 0)

lemma tiny (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J) : Tendsto H atTop (𝓝 0) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have htop := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
  refine squeeze_zero (fun n => ?_) (fun n => ?_)
      ((tendsto_const_nhds (x:=J)).div_atTop htop)
  · exact nonneg_of_mul_nonneg_right (h (n+1)).1 (by positivity)
  · rw [le_div_iff₀ (by simp;positivity),mul_comm]
    exact (h (n+1)).2

def curvatureCost (j ε : ℝ) (n : ℕ) :=
  j*step (flow Mk_val) n - j*step Mk_val (n+1) + (2+ε)*j/((n:ℝ)+1)

lemma cost_bound {ε : ℝ} {n : ℕ}
    (h : -(2+ε)*j ≤ ((n:ℝ)+1)^2*step (step (levelSum j H)) n) :
    ((n:ℝ)+1)*step (step H) n ≤ curvatureCost j ε n := by
  have hs : step (step (levelSum j H)) n =
      j*step (step Mk_val) n-step (step H) n := by unfold step levelSum;ring
  rw [hs] at h
  have hp : 0 < (n:ℝ)+1 := by positivity
  unfold curvatureCost
  apply le_of_mul_le_mul_left _ hp
  have hq : ((n:ℝ)+1)*((2+ε)*j/((n:ℝ)+1)) = (2+ε)*j := mul_div_cancel₀ _ hp.ne'
  linarith only [h,hq,congrArg (fun x => j*((n:ℝ)+1)*x) (flow_diff Mk_val n)]

lemma first_limit (h : ∀ n,0 ≤ scaled H n ∧ scaled H n ≤ J)
    (hk : Curvature (levelSum j H) j) :
    Tendsto (step (scaled H)) atTop (𝓝 0) := by
  have ht := tiny h
  have hc : Tendsto (curvatureCost j 1) atTop (𝓝 0) := by
    have h₁ := ((step_small mk_flow).const_mul j).sub
      (((flow_tends_zero mk_flow).comp (tendsto_add_atTop_nat 1)).const_mul j)
    have h₂ := (tendsto_const_nhds (x:=(2+(1:ℝ))*j)).div_atTop
      (tendsto_atTop_add_const_right _ (1:ℝ) (tendsto_natCast_atTop_atTop (R:=ℝ)))
    have h₃ := h₁.add h₂
    rw [mul_zero,sub_zero,add_zero] at h₃
    exact h₃
  have he := hc.add ((ht.comp (tendsto_add_atTop_nat 2)).sub ht)
  rw [sub_zero,add_zero] at he
  refine bounded_slope h (fun a ha => ?_)
  filter_upwards [he.eventually (gt_mem_nhds ha),hk 1 zero_lt_one] with n hn hn'
  rw [scaled_second]
  exact (add_le_add_left (cost_bound hn') _).trans (le_of_lt hn)

end
end XorOpenProblems.Variation
