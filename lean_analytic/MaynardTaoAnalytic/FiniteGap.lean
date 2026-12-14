module

public import MaynardTaoAnalytic.OverlapGap

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An explicit gap estimate. The fourth power of the dimension
suffices for the complete-word approximation. -/
variable {n k : ℕ} {N m T α P z : ℝ}

lemma short_power (hN : 4 ≤ N) (hk : (k:ℝ) = N^4) (hm : 0 ≤ m) (hT : 1 ≤ T)
    (hT' : T ≤ N) (hD : 1/2 ≤ N*(T-m)) : (m/T)^k ≤ exp (-N) := by
  have hn : 0 < N := by linarith
  have ht : 0 < T := by linarith
  have h₁ : m/T ≤ exp (-(1/(2*N^2))) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hD hn.le]
  refine (pow_le_pow_left₀ (div_nonneg hm ht.le) h₁ k).trans ?_
  rw [← Real.exp_nat_mul,hk,exp_le_exp]
  field_simp
  nlinarith

lemma power_error (hN : 4 ≤ N) (hk : (k:ℝ) = N^4) (hm : 0 ≤ m) (hT : 1 ≤ T)
    (hT' : T ≤ N) (hD : 1/2 ≤ N*(T-m)) (hp : 1 ≤ P)
    (hl : log N ≤ P) (hu : 1000*P ≤ N) (hz : z ≤ exp (-1200*P)) :
    k*(2*√z) + N*(m/T)^k ≤ 3*exp (-595*P) := by
  have hn : 0 < N := by linarith
  have h₁ : N ≤ exp P := (Real.log_le_iff_le_exp hn).mp hl
  have h₂ : √z ≤ exp (-600*P) := by
    rw [Real.sqrt_le_iff]
    refine ⟨(exp_pos _).le,hz.trans_eq ?_⟩
    rw [sq,← exp_add];congr 1;ring
  have h₃ : (k:ℝ)*(2*√z) ≤ 2*exp (-595*P) := by
    rw [hk]
    refine (mul_le_mul (pow_le_pow_left₀ hn.le h₁ 4)
      (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2)) (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm,← Real.exp_nat_mul,← exp_add]
    norm_num;linarith
  have h₄ : N*(m/T)^k ≤ exp (-595*P) := by
    refine (mul_le_mul h₁ (short_power hN hk hm hT hT' hD)
      (pow_nonneg (div_nonneg hm (by linarith)) _) (exp_pos _).le).trans ?_
    rw [← exp_add];exact exp_le_exp.mpr (by linarith)
  linarith

lemma error_small (hp : 1 ≤ P) :
    3*exp (-595*P) ≤ 1/4 ∧ 24*(3*exp (-595*P)) < exp (-563*P) := by
  constructor
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    linarith [add_one_le_exp (595*P)]
  have h : 72 < exp (32*P) := by
    rw [show 32*P = 16*P+16*P by ring,exp_add]
    nlinarith [add_one_le_exp (16*P)]
  rw [show -563*P = 32*P+ -595*P by ring,exp_add]
  linarith [mul_lt_mul_of_pos_right h (exp_pos (-595*P))]

lemma inverse_error (hN : 4 ≤ N) (hp : 1 ≤ P) (hl : log N ≤ P) :
    exp (-1200*P) ≤ 1/N^4 := by
  have hn : 0 < N := by linarith
  have h : N ≤ exp P := (Real.log_le_iff_le_exp hn).mp hl
  rw [neg_mul,exp_neg,← one_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine (pow_le_pow_left₀ hn.le h 4).trans ?_
  rw [← Real.exp_nat_mul,exp_le_exp];norm_num;linarith

theorem Narrow.finite_gap (hn : Narrow n N T α) (hN : 4 ≤ N) (ht1 : 1 ≤ T) (ht2 : T ≤ N)
    (hp : 1 ≤ price N (10*α)) (hl : log N ≤ price N (10*α))
    (hu : 1000*price N (10*α) ≤ N) :
    exp (-1200*price N (10*α)) ≤ gap n := by
  by_contra! hz
  have hD : 1/2 ≤ N*(T-Mk_val (n+1)) := by linarith [hn.inc,hn.bound]
  have hd := hz.le.trans (inverse_error hN hp hl)
  have hx : 1/N^4 < 1/2/N := by
    have h := hn.npos
    field_simp
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ N) (n:=2),sq_nonneg N]
  have h₀ : gap n < T-Mk_val (n+1) :=
    (hd.trans_lt hx).trans_le ((div_le_iff₀ hn.npos).mpr (by linarith))
  have hs : Mk_val (n+1) < second n := by
    rw [gap_eq,← hn.top] at h₀;linarith
  let k := (n+2)^4
  have hk : (k:ℝ) = N^4 := by unfold k;rw [Nat.cast_pow,hn.dim]
  have he := power_error hN hk (Mk_val_nonneg (n+1)) ht1 ht2 hD hp hl hu hz.le
  exact (error_small hp).2.not_ge (hn.gap_comparison ht1 hs hd k he (error_small hp).1)

end
end MaynardTaoAnalytic.Gap

