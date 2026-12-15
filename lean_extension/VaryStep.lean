module

public import MaynardTaoAnalytic.HighDimensionalGap
public import MaynardTaoAnalytic.RefinedLimit

@[expose] public section

namespace XorOpenProblems.Variation
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap Real Filter Topology Finset
open scoped Classical
noncomputable section

/-! A bounded real sequence whose positive second differences tend to
zero has vanishing first differences. No rate assumption is needed. -/

def step (b : ℕ → ℝ) (n : ℕ) := b (n+1)-b n

lemma diff_sum (f : ℕ → ℝ) (n k : ℕ) :
    ∑ i ∈ range k,step f (n+i) = f (n+k) - f n := by
  simpa [step,add_assoc] using sum_range_sub (fun i => f (n+i)) k

lemma forward {b : ℕ → ℝ} {a : ℝ} {n : ℕ}
    (h : ∀ i ≥ n, step (step b) i ≤ a) (i : ℕ) :
    step b (n+i) ≤ step b n + i*a := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [←add_assoc,Nat.cast_succ]
    have he : step b (n+i+1)-step b (n+i) ≤ a := h _ (by omega)
    linarith

lemma bounded_slope {b : ℕ → ℝ} {J : ℝ} (hb : ∀ n,0 ≤ b n ∧ b n ≤ J)
    (h : ∀ a : ℝ,0 < a → ∀ᶠ n : ℕ in atTop,step (step b) n ≤ a) :
    Tendsto (step b) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (2*(J+1)/ε)
  have hJ := (hb 0).1.trans (hb 0).2
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  have hε' := (div_lt_iff₀ hε).mp hk
  let a := ε/(2*k)
  have ha : 0 < a := by unfold a;positivity
  have he : (k:ℝ)*a=ε/2 := by unfold a;field_simp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h a ha)
  filter_upwards [eventually_ge_atTop (N+k)] with n hn
  have h₁ : ∑ i ∈ range k,step b (n+i) ≤ ∑ _i ∈ range k,(step b n + ε/2) := by
    refine sum_le_sum fun i hi => ?_
    refine (forward (n:=n) (fun j hj => hN j (by omega)) i).trans (add_le_add_right ?_ _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hi).le) ha.le).trans_eq he
  have h₂ : ∑ _i ∈ range k,(step b n - ε/2) ≤ ∑ i ∈ range k,step b (n-k+i) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have hh := forward (b:=b) (n:=n-k+i) (fun j hj => hN j (by omega)) (k-i)
    rw [show n-k+i+(k-i) = n by omega] at hh
    have hr : (↑(k-i:ℕ):ℝ)*a ≤ ε/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) ha.le).trans_eq he
    linarith
  rw [diff_sum,sum_const,card_range,nsmul_eq_mul] at h₁
  rw [diff_sum,sum_const,card_range,nsmul_eq_mul] at h₂
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor
  · apply lt_of_mul_lt_mul_left _ hk0.le
    linarith only [h₁,hε',(hb (n+k)).1,(hb n).2]
  · apply lt_of_mul_lt_mul_left _ hk0.le
    linarith only [h₂,hε',(hb (n-k+k)).2,(hb (n-k)).1]

lemma step_small {b : ℕ → ℝ} {c : ℝ} (h : Tendsto b atTop (𝓝 c)) :
    Tendsto (step b) atTop (𝓝 0) := by
  have hh := (h.comp (tendsto_add_atTop_nat 1)).sub h
  rw [sub_self] at hh
  exact hh

lemma slope_sum {b : ℕ → ℝ} (N M : ℕ) (h : N ≤ M) :
    ∑ i ∈ Ico N M,step b i = b M-b N :=
  sum_Ico_sub b h

end
end XorOpenProblems.Variation
