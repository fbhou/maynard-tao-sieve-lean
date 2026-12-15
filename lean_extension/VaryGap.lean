module

public import VaryInterval

@[expose] public section

namespace XorOpenProblems.Variation
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap Real Filter Topology Finset
open scoped Classical
noncomputable section

/-! Specialization to the actual gap. The only remaining hypothesis is the
upper bound on the decrease of the increments of the sum of the first two
variational levels. This module does not assume a gap lower bound. -/

def TwoLevel := Curvature (levelSum 2 gamma) 2

lemma scaled_bounds (n : ℕ) : 0 ≤ scaled gamma n ∧ scaled gamma n ≤ 1 := by
  match n with
  | 0 => norm_num [scaled,gamma]
  | 1 => norm_num [scaled,gamma]
  | k+2 =>
    obtain ⟨hg,hg',h⟩ := two_sided k
    refine ⟨mul_nonneg (Nat.cast_nonneg _) hg.le,?_⟩
    rw [scaled,mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (hg'.trans h.le)

lemma two_eq (n : ℕ) : levelSum 2 gamma (n+2) = Mk_val (n+2)+second n := by
  rw [levelSum,gamma,gap_eq]
  ring

theorem two_flow (hk : TwoLevel) :
    Tendsto (flow (levelSum 2 gamma)) atTop (𝓝 2) := by
  have h := (mk_flow.const_mul 2).sub (flow_limit scaled_bounds hk)
  rw [mul_one,sub_zero] at h
  refine h.congr fun n => ?_
  simp only [flow,step,levelSum]
  ring

theorem gap_change (hk : TwoLevel) :
    Tendsto (step (scaled gamma)) atTop (𝓝 0) := first_limit scaled_bounds hk

lemma twice_ratio : Tendsto (fun N : ℕ => (↑(2*N:ℕ):ℝ)/N) atTop (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  push_cast
  field_simp

theorem dyadic (hk : TwoLevel) :
    limsup (fun N : ℕ => ∑ n ∈ Ico N (2*N),
      ((↑(n+1:ℕ):ℝ)*gamma (n+1)-n*gamma n)^2) atTop ≤ 2 * log 2 := by
  have h := variation_bound (M:=fun N => 2*N) scaled_bounds hk (by norm_num)
    (Eventually.of_forall fun n => by omega) (by norm_num) twice_ratio
  rw [one_mul] at h
  exact h

theorem dyadic_eventually (hk : TwoLevel) :
    ∀ᶠ N : ℕ in atTop, work gamma N (2*N) ≤ 2 := by
  have h := ratio_window (M:=fun N => 2*N) scaled_bounds hk (by norm_num)
    (Eventually.of_forall fun n => by omega) (by norm_num) twice_ratio
  exact (h 2 (by linarith only [Real.log_two_lt_d9])).mono fun _ he => he.le

end
end XorOpenProblems.Variation
