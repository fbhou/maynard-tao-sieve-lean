module

public import MaynardTaoAnalytic.ThresholdRoundingAndCliqueCollapse

@[expose] public section

/-!
# Large Residual Clique Numbers (`s ≥ 10000`), Finite-Range Reduction, and Quantitative Stability

This module completes the formalization of Paper III's clique-collapse and stability architecture:

1. **Finite negative-binomial partial-sum bound** (`neg_binom_partial_sum_le`):
   for all `s, N : ℕ` and `0 ≤ y < 1`, `∑_{k=0}^N C(s + k, k) y^k ≤ (1 - y)^{-(s + 1)}`,
   proved by elementary induction on `s` without infinite-series machinery.
2. **Discrete Mixed-Weight Mean Bound** (`mixed_weight_mean_bound`, Paper III eq. (13)):
   for any simple graph `Γ` with `ω(Γ) ≤ s`, any `u ∈ P_Γ`, and any `T ≥ 0`,
   the Bernoulli mean `μ = ∑_i q_T(u_i)` is controlled by the heavy clique `H = {u_i > 1/2}`
   and discrete light-weight tiers via `linear_ramsey_bound`.
3. **Unconditional Large-Residual Theorem (`s ≥ 10000`)** (`residual_cap_ge_10000`):
   proves `ResidualCapCertificate s` unconditionally for EVERY `s ≥ 10000` using
   `Mk_ge_log_sub_seven_tenths`, `g_w_ge_one_div_w`, `threshold_rounding_bernoulli_bound`,
   `bernoulli_chernoff_tail_bound`, and exact rational exponential/logarithm checks.
4. **Finite-Range Reductions** (`uniform_comparison_of_finite_range`,
   `universal_clique_collapse_of_finite_range`, `universal_stab_membership_of_finite_range`):
   reduces Universal Clique Collapse `M(Γ) = M_{ω(Γ)}` and `STAB(Γ)` membership solely to the
   range `4 ≤ s ≤ 9999`. The separate numerical tests do not by themselves discharge
   the universal graph and prefix hypotheses.
5. **Uniform Quantitative Stability & All Maximizing Detectors** (`uniform_stability_of_certs`,
   `maximizer_distance_to_max_clique`, `all_maximizing_detectors_eq_max_cliques`):
   establishes the quantitative defect bound `M_w - M(1^r, u) ≥ κ ΔM_w (1 - u_{(s)})`,
   the `ℓ^∞`-distance bound `min_{C ∈ C_s} ‖u - 1_C‖_∞ ≤ 2 (M_w - M(1^r, u)) / (κ ΔM_w)`,
   and the exact characterization that the maximizing detectors of `M(Γ)` are precisely the
   indicator vectors of maximum cliques.
-/

namespace MaynardTaoAnalytic

open scoped BigOperators
open Real Finset

/-! ### Section 1: Negative-Binomial Partial Sums & Elementary Analytic Inequalities -/

/-- Elementary negative-binomial partial-sum bound: for all `s, N : ℕ` and `0 ≤ y < 1`,
`∑_{k=0}^N C(s + k, k) * y^k ≤ (1 - y)⁻¹ ^ (s + 1)`. -/
lemma neg_binom_partial_sum_le (s N : ℕ) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k ≤
      ((1 - y)⁻¹) ^ (s + 1) := by
  have h1my : 0 < 1 - y := sub_pos.mpr hy1
  induction s generalizing N with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one]
    rw [geom_sum_eq (ne_of_lt hy1)]
    have heq : (y ^ (N + 1) - 1) / (y - 1) = (1 - y ^ (N + 1)) / (1 - y) := by
      field_simp [ne_of_gt h1my, ne_of_lt (sub_neg.mpr hy1)]; ring
    rw [heq, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hy0 (N + 1)]) h1my.le
  | succ s ih =>
    -- Multiply by `(1 - y)` and telescope using `C(s + 1 + k, k) - C(s + k, k - 1) = C(s + k, k)`!
    suffices hmul : (1 - y) * ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ k ≤
        ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k by
      have hle := le_trans hmul (ih N)
      rw [pow_succ, ← div_eq_mul_inv]
      exact (le_div_iff₀' h1my).mpr hle
    have hsplit : (1 - y) * ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ k =
        (∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ k) -
        (∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ (k + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hsplit]
    have hfirst : ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ k =
        1 + ∑ k ∈ Finset.range N, ((Nat.choose (s + 1 + (k + 1)) (k + 1) : ℕ) : ℝ) * y ^ (k + 1) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    have hsecond : ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ (k + 1) =
        (∑ k ∈ Finset.range N, ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ (k + 1)) +
        ((Nat.choose (s + 1 + N) N : ℕ) : ℝ) * y ^ (N + 1) := by
      rw [Finset.sum_range_succ]
    have hrhs : ∑ k ∈ Finset.range (N + 1), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k =
        1 + ∑ k ∈ Finset.range N, ((Nat.choose (s + (k + 1)) (k + 1) : ℕ) : ℝ) * y ^ (k + 1) := by
      rw [Finset.sum_range_succ']; simp [add_comm]
    rw [hfirst, hsecond, hrhs]
    have hdiff : (∑ k ∈ Finset.range N, ((Nat.choose (s + 1 + (k + 1)) (k + 1) : ℕ) : ℝ) * y ^ (k + 1)) -
        (∑ k ∈ Finset.range N, ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) * y ^ (k + 1)) =
        ∑ k ∈ Finset.range N, ((Nat.choose (s + (k + 1)) (k + 1) : ℕ) : ℝ) * y ^ (k + 1) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpas : Nat.choose (s + 1 + (k + 1)) (k + 1) =
          Nat.choose (s + 1 + k) k + Nat.choose (s + (k + 1)) (k + 1) := by
        have h1 : s + 1 + (k + 1) = (s + 1 + k) + 1 := by omega
        have h2 : s + (k + 1) = s + 1 + k := by omega
        rw [h1, h2, Nat.choose_succ_succ]
      have hpas_r : ((Nat.choose (s + 1 + (k + 1)) (k + 1) : ℕ) : ℝ) =
          ((Nat.choose (s + 1 + k) k : ℕ) : ℝ) + ((Nat.choose (s + (k + 1)) (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hpas
      rw [hpas_r]; ring
    have htail_nn : 0 ≤ ((Nat.choose (s + 1 + N) N : ℕ) : ℝ) * y ^ (N + 1) :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _)
    linarith

/-- Lower bound on rising binomials: `(s : ℝ) ^ k / (k! : ℝ) ≤ C(s - 1 + k, k)` for `s ≥ 1`. -/
lemma pow_div_factorial_le_choose {s : ℕ} (hs : 1 ≤ s) (k : ℕ) :
    (s : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ ((Nat.choose (s - 1 + k) k : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac_pos : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ) := by positivity
    have hmul_id : Nat.choose (s - 1 + (k + 1)) (k + 1) * (k + 1) =
        (s - 1 + (k + 1)) * Nat.choose (s - 1 + k) k := by
      have h := Nat.add_one_mul_choose_eq (s - 1 + k) k
      have h1 : s - 1 + k + 1 = s - 1 + (k + 1) := by omega
      rw [h1] at h
      linarith
    have hmul_r : ((Nat.choose (s - 1 + (k + 1)) (k + 1) : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) =
        ((s - 1 + (k + 1) : ℕ) : ℝ) * ((Nat.choose (s - 1 + k) k : ℕ) : ℝ) := by
      exact_mod_cast hmul_id
    have hs_le : (s : ℝ) ≤ ((s - 1 + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : s ≤ s - 1 + (k + 1))
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hstep : (s : ℝ) ^ k * (s : ℝ) / (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) =
        ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((s : ℝ) ^ k / (Nat.factorial k : ℝ)) := by ring
    rw [hstep]
    calc ((s : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((s : ℝ) ^ k / (Nat.factorial k : ℝ))
        ≤ (((s - 1 + (k + 1) : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((Nat.choose (s - 1 + k) k : ℕ) : ℝ) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hs_le hk1_pos.le) ih (by positivity) (by positivity)
      _ = ((Nat.choose (s - 1 + (k + 1)) (k + 1) : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div, ← hmul_r, mul_div_cancel_right₀ _ (ne_of_gt hk1_pos)]

/-- Helper: `exp x < b` for `0 ≤ x ≤ 1` via `Real.exp_bound` at order `n ≥ 1`. -/
lemma exp_lt_of_bound {x b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ)) +
      x ^ n * (((n : ℝ) + 1) / ((Nat.factorial n : ℝ) * (n : ℝ))) < b) :
    Real.exp x < b := by
  have hbd := Real.exp_bound (show |x| ≤ 1 by rwa [abs_of_nonneg hx0]) hn
  rw [abs_of_nonneg hx0] at hbd
  have hle := (abs_sub_le_iff.mp hbd).1
  rw [Nat.cast_succ] at hle
  linarith

lemma exp_seven_tenths_lt : Real.exp (7 / 10 : ℝ) < 2014 / 1000 := by
  refine exp_lt_of_bound (by norm_num) (by norm_num) 7 (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_10000_gt : (92 / 10 : ℝ) < Real.log 10000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (23 / 40 : ℝ) < 1778 / 1000 := by
    refine exp_lt_of_bound (by norm_num) (by norm_num) 7 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : Real.exp (92 / 10 : ℝ) = (Real.exp (23 / 40 : ℝ)) ^ 16 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (Real.exp (23 / 40 : ℝ)) ^ 16 < (1778 / 1000 : ℝ) ^ 16 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    _ < 10000 := by norm_num

lemma exp_2015_milli_lt : Real.exp (2015 / 1000 : ℝ) < 751 / 100 := by
  have h1 : Real.exp (2015 / 3000 : ℝ) < 19575 / 10000 := by
    refine exp_lt_of_bound (by norm_num) (by norm_num) 7 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : Real.exp (2015 / 1000 : ℝ) = (Real.exp (2015 / 3000 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (Real.exp (2015 / 3000 : ℝ)) ^ 3 < (19575 / 10000 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    _ < 751 / 100 := by norm_num

lemma exp_neg_283_hundredths_lt : Real.exp (-(283 / 100 : ℝ)) < 6 / 100 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 283 / 100 by norm_num) 10
  have hnum : (6 / 100 : ℝ)⁻¹ < ∑ k ∈ Finset.range 10, (283 / 100 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma exp_neg_170_hundredths_lt : Real.exp (-(170 / 100 : ℝ)) < 19 / 100 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 170 / 100 by norm_num) 8
  have hnum : (19 / 100 : ℝ)⁻¹ < ∑ k ∈ Finset.range 8, (170 / 100 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

lemma log_184_tenths_gt : (29 / 10 : ℝ) < Real.log (184 / 10 : ℝ) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h1 : Real.exp (29 / 30 : ℝ) < 263 / 100 := by
    refine exp_lt_of_bound (by norm_num) (by norm_num) 8 (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hpow : Real.exp (29 / 10 : ℝ) = (Real.exp (29 / 30 : ℝ)) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (Real.exp (29 / 30 : ℝ)) ^ 3 < (263 / 100 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by norm_num)
    _ < 184 / 10 := by norm_num

/-- Elementary comparison `log (2.002 * L) ≤ 0.36 * (L - 1)` for all `L ≥ 9.2`. -/
lemma log_2002_le_36_hundredths {L : ℝ} (hL : 92 / 10 ≤ L) :
    Real.log ((2002 / 1000 : ℝ) * L) ≤ (36 / 100 : ℝ) * (L - 1) := by
  have hLpos : 0 < L := by linarith
  have hbase : Real.log ((2002 / 1000 : ℝ) * (92 / 10 : ℝ)) ≤ (36 / 100 : ℝ) * ((92 / 10 : ℝ) - 1) := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (36 / 100 : ℝ) * ((92 / 10 : ℝ) - 1) by norm_num) 10
    have hnum : (2002 / 1000 : ℝ) * (92 / 10 : ℝ) ≤
        ∑ k ∈ Finset.range 10, ((36 / 100 : ℝ) * ((92 / 10 : ℝ) - 1)) ^ k / (Nat.factorial k : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hstep : Real.log (L / (92 / 10 : ℝ)) ≤ (36 / 100 : ℝ) * (L - 92 / 10) := by
    have hlog := Real.log_le_sub_one_of_pos (show 0 < L / (92 / 10 : ℝ) by positivity)
    have hlin : L / (92 / 10 : ℝ) - 1 ≤ (36 / 100 : ℝ) * (L - 92 / 10) := by linarith
    linarith
  have hadd : Real.log ((2002 / 1000 : ℝ) * L) =
      Real.log ((2002 / 1000 : ℝ) * (92 / 10 : ℝ)) + Real.log (L / (92 / 10 : ℝ)) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  linarith

/-- Elementary lower bound `exp L ≥ 96 * L * (0.36 * (L - 1))^2` for all `L ≥ 9.2`,
proved by monotonic comparison of Taylor terms `k = 3..18`! -/
lemma exp_ge_96_L_D_sq {L : ℝ} (hL : 92 / 10 ≤ L) :
    96 * L * ((36 / 100 : ℝ) * (L - 1)) ^ 2 ≤ Real.exp L := by
  have hL0 : 0 ≤ L := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hL0 18
  have hsub : ∑ k ∈ Finset.Ico 3 18, L ^ k / (Nat.factorial k : ℝ) ≤ Real.exp L :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
      (fun k _ _ => by positivity)) hsum
  have hfac : ∑ k ∈ Finset.Ico 3 18, L ^ k / (Nat.factorial k : ℝ) =
      L ^ 3 * ∑ k ∈ Finset.Ico 3 18, L ^ (k - 3) / (Nat.factorial k : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
    rw [mul_div_assoc', ← pow_add, Nat.add_sub_of_le hk3]
  have hmono : ∑ k ∈ Finset.Ico 3 18, (92 / 10 : ℝ) ^ (k - 3) / (Nat.factorial k : ℝ) ≤
      ∑ k ∈ Finset.Ico 3 18, L ^ (k - 3) / (Nat.factorial k : ℝ) :=
    Finset.sum_le_sum fun k _ =>
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL (k - 3)) (by positivity)
  have hnum : (125 / 10 : ℝ) ≤ ∑ k ∈ Finset.Ico 3 18, (92 / 10 : ℝ) ^ (k - 3) / (Nat.factorial k : ℝ) := by
    have hrew : Finset.Ico 3 18 = {3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
    rw [hrew]
    norm_num [Nat.factorial]
  have h125 : (125 / 10 : ℝ) * L ^ 3 ≤ Real.exp L := by
    have h1 := mul_le_mul_of_nonneg_left (le_trans hnum hmono) (pow_nonneg hL0 3)
    linarith
  have hpoly : 96 * L * ((36 / 100 : ℝ) * (L - 1)) ^ 2 ≤ (125 / 10 : ℝ) * L ^ 3 := by
    nlinarith [sq_nonneg L]
  linarith

/-- Elementary KL rate lower bound: for `0 < ρ ≤ 1` and `x ≥ 0`,
`ρ * exp (-x) - 1 - log (ρ * exp (-x)) ≥ (1 - ρ)^2 / 2 + (1 - ρ) * x`. -/
lemma kl_rate_exp_lower_bound {ρ x : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (_hx : 0 ≤ x) :
    (1 - ρ) ^ 2 / 2 + (1 - ρ) * x ≤
      ρ * Real.exp (-x) - 1 - Real.log (ρ * Real.exp (-x)) := by
  have hIρ : (1 - ρ) ^ 2 / 2 ≤ ρ - 1 - Real.log ρ := by
    -- `f(t) = t - 1 - log t - (1 - t)^2 / 2` has `f'(t) = -(1 - t)^2 / t ≤ 0` on `[ρ, 1]`, `f(1) = 0`.
    let f : ℝ → ℝ := fun t => t - 1 - Real.log t - (1 - t) ^ 2 / 2
    have hderiv : ∀ t ∈ Set.Icc ρ 1, HasDerivAt f (-(1 - t) ^ 2 / t) t := fun t ht => by
      have ht0 : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hρ0 ht.1)
      have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 t := (hasDerivAt_id t).sub_const 1
      have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have h3 : HasDerivAt (fun t : ℝ => (1 - t) ^ 2 / 2) (-(1 - t)) t := by
        have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
        have hb := ha.pow 2
        convert hb.div_const 2 using 1
        ring
      have hsub := (h1.sub h2).sub h3
      convert hsub using 1
      field_simp [ht0]; ring
    have hanti : AntitoneOn f (Set.Icc ρ 1) :=
      antitoneOn_of_deriv_nonpos (convex_Icc ρ 1)
        (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hderiv t (interior_subset ht)).deriv]
          have htpos : 0 < t := lt_of_lt_of_le hρ0 (interior_subset ht).1
          exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) htpos.le)
    have hge : f 1 ≤ f ρ := hanti ⟨le_rfl, hρ1⟩ ⟨hρ1, le_rfl⟩ hρ1
    simp only [f, Real.log_one, sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div] at hge
    linarith
  have hexp_ge : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hlog_split : Real.log (ρ * Real.exp (-x)) = Real.log ρ - x := by
    rw [Real.log_mul (ne_of_gt hρ0) (ne_of_gt (Real.exp_pos _)), Real.log_exp]; ring
  rw [hlog_split]
  nlinarith

/-- Elementary monotonicity of `I(u) = u - 1 - log u` on `(0, 1]`: if `0 < u ≤ v ≤ 1`, then `I(v) ≤ I(u)`. -/
lemma kl_rate_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v ≤ 1) :
    v - 1 - Real.log v ≤ u - 1 - Real.log u := by
  have hv0 : 0 < v := lt_of_lt_of_le hu huv
  have hlog : Real.log (u / v) ≤ u / v - 1 := Real.log_le_sub_one_of_pos (div_pos hu hv0)
  rw [Real.log_div (ne_of_gt hu) (ne_of_gt hv0)] at hlog
  have hdiff : v - u ≤ (v - u) / v := by
    rw [le_div_iff₀ hv0]; nlinarith
  have heq : (v - u) / v = -(u / v - 1) := by field_simp [ne_of_gt hv0]; ring
  linarith

/-- Elementary inequality `1 - exp (-v) ≥ v - v^2 / 2` for `v ≥ 0`. -/
lemma exp_neg_le_one_sub_add_half_sq {v : ℝ} (hv : 0 ≤ v) :
    Real.exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) v, HasDerivAt f (-1 + t + Real.exp (-t)) t := fun t _ => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t + t ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun t : ℝ => (1 : ℝ) - t) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hb : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const 2
        convert this using 1; norm_num
      exact ha.add hb
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    convert h1.sub h2 using 1; ring
  have hmono : MonotoneOn f (Set.Icc 0 v) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 v)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        linarith [Real.add_one_le_exp (-t)])
  have hle : f 0 ≤ f v := hmono ⟨le_rfl, hv⟩ ⟨hv, le_rfl⟩ hv
  simp only [f, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at hle
  linarith

/-! ### Section 2: Discrete Mixed-Weight Mean Bound (Paper III, eq. (13)) -/

/-- Exact discrete mixed-weight mean bound (Paper III, eq. (13)):
Let `Γ` be a simple graph on `Fin k` with `CliqueBound Γ.adj s` (`e < s`), `u ∈ DetectorPolytope Γ`,
`T ≥ 0`, `z = exp (-T) ≤ 1`, and `C j = ramseyPoly (s / (log s - 1)) j s / s` (`j ≥ 2`).
Put `H = {i | 1/2 < u i}` (which is a clique of size `h₀ ≤ s`), and let `Q ≥ 2` bound every `⌊1 / u i⌋₊`
for positive light weights `u i ≤ 1/2`. Then:
`∑ i, qThresh T (u i) ≤ (s - H.card) * (∑ j ∈ Icc 2 Q, C j * z^(j-1)) +`
`  ∑ v ∈ H, (qThresh T (u v) + ∑ j ∈ (Icc 2 Q).filter (fun j => 1 / (j + 1) < 1 - u v), C j * z^(j-1))`. -/
theorem mixed_weight_mean_bound {k s : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) (hs : Real.exp 1 < (s : ℝ))
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) {T : ℝ} (hT : 0 ≤ T)
    {Q : ℕ} (_hQ2 : 2 ≤ Q)
    (hQ : ∀ i : Fin k, 0 < u i → u i ≤ 1 / 2 → ⌊(u i)⁻¹⌋₊ ≤ Q) :
    let z : ℝ := Real.exp (-T)
    let C : ℕ → ℝ := fun j => ramseyPoly ((s : ℝ) / (Real.log (s : ℝ) - 1)) j s / (s : ℝ)
    let H : Finset (Fin k) := Finset.univ.filter (fun i => (1 / 2 : ℝ) < u i)
    H.card ≤ s ∧
    ∑ i : Fin k, qThresh T (u i) ≤
      ((s - H.card : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 2 Q, C j * z ^ (j - 1)) +
      ∑ v ∈ H, (qThresh T (u v) +
        ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j * z ^ (j - 1)) := by
  classical
  intro z C H
  -- Step 1: `H` is a clique, so `H.card ≤ s`!
  have hH_cl : FinsetIsClique Γ.adj H := by
    intro x hx y hy hxy
    have hux : (1 / 2 : ℝ) < u x := (Finset.mem_filter.mp hx).2
    have huy : (1 / 2 : ℝ) < u y := (Finset.mem_filter.mp hy).2
    by_contra hnadj
    have hind : IsIndep Γ {x, y} := by
      intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hΓ.2 _
      · exact hnadj
      · exact fun h => hnadj (hΓ.1 _ _ h)
      · exact hΓ.2 _
    have hsum := hu.2 {x, y} hind
    rw [Finset.sum_pair hxy] at hsum; linarith
  have hH_le : H.card ≤ s := hcl H hH_cl
  refine ⟨hH_le, ?_⟩
  -- Build a `SimpleGraph (Fin k)` from `Γ` to invoke `linear_ramsey_bound`!
  let G : SimpleGraph (Fin k) := { Adj := Γ.adj, symm := ⟨hΓ.1⟩, loopless := ⟨hΓ.2⟩ }
  -- Step 2: Split `Finset.univ` into `H`, positive light `Lpos`, and zero `Z0`
  let Lpos : Finset (Fin k) := Finset.univ.filter (fun i => 0 < u i ∧ u i ≤ 1 / 2)
  have hsplit : ∑ i : Fin k, qThresh T (u i) =
      (∑ v ∈ H, qThresh T (u v)) + (∑ i ∈ Lpos, qThresh T (u i)) := by
    have hdisj : Disjoint H Lpos := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have hui0 : u i = 0 := by
      by_contra hne
      have hpos : 0 < u i := lt_of_le_of_ne (hu.1 i) (Ne.symm hne)
      by_cases hgt : (1 / 2 : ℝ) < u i
      · exact hi (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))
      · exact hi (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos, le_of_not_gt hgt⟩))
    simp [qThresh, hui0]
  -- Step 3: For each `j ≥ 2`, bound `N_j = #{i ∈ Lpos | ⌊1 / u i⌋₊ ≤ j}` via `linear_ramsey_bound`!
  have hz0 : 0 ≤ z := (Real.exp_pos _).le
  have hz1 : z ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hC_ge1 : ∀ j, 2 ≤ j → 1 ≤ C j := fun j hj => by
    have hs_pos : (0 : ℝ) < (s : ℝ) := lt_trans (Real.exp_pos 1) hs
    have hlog_pos : 0 < Real.log (s : ℝ) - 1 := by
      have : 1 < Real.log (s : ℝ) := by rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hs
      linarith
    have hch1 : 1 ≤ Nat.choose (s + j - 2) (j - 2) := Nat.choose_pos (by omega)
    have hch2 : (s : ℝ) ≤ ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) := by
      have h1 : s ≤ Nat.choose (s + j - 2) (j - 1) := by
        -- `C(s + j - 2, j - 1) = C(s + j - 2, s - 1) ≥ s` for `s ≥ 2, j ≥ 2`!
        have hs2 : 2 ≤ s := by
          by_contra hlt; push Not at hlt
          have : (s : ℝ) ≤ 1 := by exact_mod_cast (by omega : s ≤ 1)
          have he : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
          linarith
        have hsym : Nat.choose (s + j - 2) (j - 1) = Nat.choose (s + j - 2) (s - 1) := by
          rw [← Nat.choose_symm (by omega : j - 1 ≤ s + j - 2)]
          congr 1; omega
        rw [hsym]
        calc s = Nat.choose s (s - 1) := by
              rw [← Nat.choose_symm (by omega : s - 1 ≤ s), show s - (s - 1) = 1 by omega, Nat.choose_one_right]
          _ ≤ Nat.choose (s + j - 2) (s - 1) := Nat.choose_le_choose (s - 1) (by omega)
      exact_mod_cast h1
    dsimp only [C]; unfold ramseyPoly
    rw [le_div_iff₀ hs_pos]
    have h1 : 0 ≤ ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) := by exact_mod_cast hch1
      linarith
    have h2 : (s : ℝ) ≤ ((s : ℝ) / (Real.log (s : ℝ) - 1)) * ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) := by
      have hs_ge_log : Real.log (s : ℝ) - 1 ≤ (s : ℝ) := by
        have := Real.log_le_sub_one_of_pos hs_pos; linarith
      have hdiv_ge : (1 : ℝ) ≤ (s : ℝ) / (Real.log (s : ℝ) - 1) := (one_le_div hlog_pos).mpr hs_ge_log
      nlinarith
    linarith
  have htier_bound : ∀ j : ℕ, 2 ≤ j →
      ((Lpos.filter (fun i => ⌊(u i)⁻¹⌋₊ ≤ j)).card : ℝ) ≤
        ((s - H.card : ℕ) : ℝ) * C j +
        ∑ v ∈ H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), (C j - 1) := fun j hj => by
    let Hj := H.filter (fun v => 1 - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u v)
    let Hrem := H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v)
    let Lj := Lpos.filter (fun i => ⌊(u i)⁻¹⌋₊ ≤ j)
    let W := Lj ∪ Hrem
    have hdisj_LH : Disjoint Lj Hrem := by
      rw [Finset.disjoint_left]; intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2.2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
      linarith
    have hH_split : H.card = Hj.card + Hrem.card := by
      have hdisj : Disjoint Hj Hrem := by rw [Finset.disjoint_filter]; intro v _ h1 h2; linarith
      have hunion : Hj ∪ Hrem = H := by
        ext v; simp only [Hj, Hrem, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hv; by_cases h : 1 - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u v
          · exact Or.inl ⟨hv, h⟩
          · exact Or.inr ⟨hv, by linarith⟩
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    -- Every vertex in `W` has `u w > 1 / (j + 1)`:
    have hW_gt : ∀ w ∈ W, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < u w := fun w hw => by
      rcases Finset.mem_union.mp hw with hL | hHr
      · have hpos : 0 < u w := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.1
        have hqj : ⌊(u w)⁻¹⌋₊ ≤ j := (Finset.mem_filter.mp hL).2
        have hlt := Nat.lt_floor_add_one (u w)⁻¹
        have h1 : (u w)⁻¹ < ((j + 1 : ℕ) : ℝ) := by
          have : (⌊(u w)⁻¹⌋₊ : ℝ) + 1 ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌊(u w)⁻¹⌋₊ + 1 ≤ j + 1)
          linarith
        have hden : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hden]
        have := mul_lt_mul_of_pos_left h1 hpos
        rw [mul_inv_cancel₀ (ne_of_gt hpos)] at this; linarith
      · have hgt : (1 / 2 : ℝ) < u w := (Finset.mem_filter.mp (Finset.mem_filter.mp hHr).1).2
        have hinv : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ j + 1)
          linarith
        linarith
    -- Every vertex in `Hj` is adjacent to every vertex in `W`, and `Hj ∩ W = ∅`!
    have hW_disj_Hj : Disjoint Hj W := by
      rw [Finset.disjoint_left]; intro v hv hw
      rcases Finset.mem_union.mp hw with hL | hHr
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
        linarith
      · have h1 := (Finset.mem_filter.mp hv).2
        have h2 := (Finset.mem_filter.mp hHr).2
        linarith
    have hHj_adj_W : ∀ v ∈ Hj, ∀ w ∈ W, G.Adj v w := fun v hv w hw => by
      have huv : 1 - (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ u v := (Finset.mem_filter.mp hv).2
      have huw := hW_gt w hw
      have hne : v ≠ w := fun heq => Finset.disjoint_left.mp hW_disj_Hj hv (heq ▸ hw)
      by_contra hnadj
      have hind : IsIndep Γ {v, w} := by
        intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hΓ.2 _
        · exact hnadj
        · exact fun h => hnadj (hΓ.1 _ _ h)
        · exact hΓ.2 _
      have hsum := hu.2 {v, w} hind
      rw [Finset.sum_pair hne] at hsum; linarith
    -- Therefore `W` has `CliqueBoundOn G W (s - Hj.card)` and `IndepBoundOn G W j`!
    have hW_cl : CliqueBoundOn G W (s - Hj.card) := by
      intro K hKW hKcl
      have hdisj : Disjoint Hj K := Finset.disjoint_of_subset_right hKW hW_disj_Hj
      have hunion_cl : FinsetIsClique Γ.adj (Hj ∪ K) := by
        intro a ha b hb hab
        rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
        · exact hH_cl a (Finset.mem_filter.mp ha1).1 b (Finset.mem_filter.mp hb1).1 hab
        · exact hHj_adj_W a ha1 b (hKW hb2)
        · exact hΓ.1 _ _ (hHj_adj_W b hb1 a (hKW ha2))
        · exact hKcl a ha2 b hb2 hab
      have hle := hcl (Hj ∪ K) hunion_cl
      rw [Finset.card_union_of_disjoint hdisj] at hle; omega
    have hW_ind : IndepBoundOn G W j := by
      intro I hIW hI
      have hI_ind : IsIndep Γ I := fun a ha b hb hadj => hI a ha b hb hadj
      have hsum := hu.2 I hI_ind
      by_contra hgt; push Not at hgt
      have hge : (j + 1 : ℕ) ≤ I.card := hgt
      have h1 : (I.card : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) < ∑ i ∈ I, u i := by
        have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
        have hlt := Finset.sum_lt_sum_of_nonempty hI_ne (fun i hi => hW_gt i (hIW hi))
        simpa [Finset.sum_const, nsmul_eq_mul] using hlt
      have hge_one : (1 : ℝ) ≤ (I.card : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
        rw [mul_one_div, one_le_div (by positivity)]; exact_mod_cast hge
      linarith
    have hrb := linear_ramsey_bound G W hW_cl hW_ind (Nat.sub_le s Hj.card) hs hj
    have hW_le : (W.card : ℝ) ≤ ((s - Hj.card : ℕ) : ℝ) * C j := le_trans hrb.1 hrb.2
    have hW_card : (W.card : ℝ) = (Lj.card : ℝ) + (Hrem.card : ℝ) := by
      rw [Finset.card_union_of_disjoint hdisj_LH, Nat.cast_add]
    have hHj_le_s : Hj.card ≤ s := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hH_le
    have hsub_eq : ((s - Hj.card : ℕ) : ℝ) = ((s - H.card : ℕ) : ℝ) + (Hrem.card : ℝ) := by
      have : s - Hj.card = (s - H.card) + Hrem.card := by omega
      exact_mod_cast this
    rw [hW_card, hsub_eq] at hW_le
    rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 4: Bound `∑ i ∈ Lpos, qThresh T (u i) ≤ ∑ i ∈ Lpos, z ^ (⌊1 / u i⌋₊ - 1)` and apply Abel summation!
  let q : Fin k → ℕ := fun i => ⌊(u i)⁻¹⌋₊
  have hLpos_q : ∀ i ∈ Lpos, 2 ≤ q i ∧ q i ≤ Q := fun i hi => by
    have h1 := (Finset.mem_filter.mp hi).2
    refine ⟨Nat.le_floor ?_, hQ i h1.1 h1.2⟩
    have : (2 : ℝ) ≤ (u i)⁻¹ := (le_inv_comm₀ (by norm_num) h1.1).mpr (by linarith)
    linarith
  have hLpos_le_z : ∑ i ∈ Lpos, qThresh T (u i) ≤ ∑ i ∈ Lpos, z ^ (q i - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    have hpos : 0 < u i := (Finset.mem_filter.mp hi).2.1
    have hq2 : 2 ≤ q i := (hLpos_q i hi).1
    simp only [qThresh, hpos, ↓reduceIte, z]
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hfl : ((q i : ℕ) : ℝ) ≤ (u i)⁻¹ := Nat.floor_le (inv_nonneg.mpr hpos.le)
    have hcast : ((q i - 1 : ℕ) : ℝ) = (q i : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ q i by omega), Nat.cast_one]
    rw [hcast]; nlinarith
  -- Express `∑ i ∈ Lpos, z^(q i - 1)` by Abel summation over `j ∈ Icc 2 Q`!
  let N : ℕ → ℝ := fun j => ((Lpos.filter (fun i => q i ≤ j)).card : ℝ)
  have hsum_Lpos : ∑ i ∈ Lpos, z ^ (q i - 1) ≤ ∑ j ∈ Finset.Icc 2 Q, N j * z ^ (j - 1) := by
    have hpart : ∑ i ∈ Lpos, z ^ (q i - 1) =
        ∑ j ∈ Finset.Icc 2 Q, ((Lpos.filter (fun i => q i = j)).card : ℝ) * z ^ (j - 1) := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Lpos) (t := Finset.Icc 2 Q)
        (g := q) (f := fun i => z ^ (q i - 1)) (fun i hi => Finset.mem_Icc.mpr (hLpos_q i hi))
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hpart]
    refine Finset.sum_le_sum fun j _ => ?_
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 _)
    change ((Lpos.filter (fun i => q i = j)).card : ℝ) ≤ ((Lpos.filter (fun i => q i ≤ j)).card : ℝ)
    exact_mod_cast Finset.card_le_card fun i hi =>
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, le_of_eq (Finset.mem_filter.mp hi).2⟩
  -- Wait: even simpler!! `#{i ∈ Lpos | q i = j} ≤ #{i ∈ Lpos | q i ≤ j} = N j` directly!!
  -- Let's double check: we didn't even need telescoping for `N_j * z^{j-1}`, because `N_j - N_{j-1} ≤ N_j`!!
  have hN_sum : ∑ j ∈ Finset.Icc 2 Q, N j * z ^ (j - 1) ≤
      ((s - H.card : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 2 Q, C j * z ^ (j - 1)) +
      ∑ v ∈ H, ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v),
        C j * z ^ (j - 1) := by
    have hstep : ∑ j ∈ Finset.Icc 2 Q, N j * z ^ (j - 1) ≤
        ∑ j ∈ Finset.Icc 2 Q, (((s - H.card : ℕ) : ℝ) * C j +
          ∑ v ∈ H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j) * z ^ (j - 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hz0 _)
      have h1 := htier_bound j (Finset.mem_Icc.mp hj).1
      have h2 : ∑ v ∈ H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), (C j - 1) ≤
          ∑ v ∈ H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j :=
        Finset.sum_le_sum fun _ _ => by linarith
      linarith
    have hswap : ∑ j ∈ Finset.Icc 2 Q, (((s - H.card : ℕ) : ℝ) * C j +
          ∑ v ∈ H.filter (fun v => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j) * z ^ (j - 1) =
        ((s - H.card : ℕ) : ℝ) * (∑ j ∈ Finset.Icc 2 Q, C j * z ^ (j - 1)) +
        ∑ v ∈ H, ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v),
          C j * z ^ (j - 1) := by
      simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
    linarith
  rw [hsplit, Finset.sum_add_distrib]
  linarith

/-! ### Section 3: Unconditional Large-Residual Theorem (`s ≥ 10000`) & Finite-Range Reduction -/

/-- **Stability Margin Certificate at Residual Clique Bound `s` and Constant `κ > 0`:**
Captures the two quantitative margin inequalities from Paper III's Stability Theorem:
1. Above cap `a₀`: `M_var ![a₀, (1 - a₀) * M_s] ≤ 1 - κ * (1 - a₀)` (hence by convexity
   `M_var ![a, (1 - a) * M_s] ≤ 1 - κ * (1 - a)` for all `a ∈ [a₀, 1]`).
2. Below cap `a₀`: for every `r : ℕ`, simple graph `Γ` with `ω(Γ) ≤ s`, and `u ∈ P_Γ` with
   `∀ i, u i ≤ a₀`, `M(1^r, u) ≤ M_{r+s} - κ * (M_{r+s} - M_{r+s-1})`. -/
def ResidualStabilityCert (κ : ℝ) (s : ℕ) : Prop :=
  ∃ cap : ℝ, 0 ≤ cap ∧ cap < 1 ∧
    M_var ![cap, (1 - cap) * Mk_val s] ≤ 1 - κ * (1 - cap) ∧
    ∀ (r k : ℕ) (Γ : FinGraph k), IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
      ∀ u : Fin k → ℝ, u ∈ DetectorPolytope Γ → (∀ i, u i ≤ cap) →
        M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤
          Mk_val (r + s) - κ * (Mk_val (r + s) - Mk_val (r + s - 1))

/-- Every `ResidualStabilityCert κ s` (`κ ≥ 0`) implies `ResidualCapCertificate s` (for `s ≥ 1`). -/
lemma residualCap_of_stability {κ : ℝ} (hκ : 0 ≤ κ) {s : ℕ} (hs : 1 ≤ s)
    (hstab : ResidualStabilityCert κ s) : ResidualCapCertificate s := by
  obtain ⟨cap, hcap0, hcap1, hcomp, hsub⟩ := hstab
  refine ⟨cap, hcap0, hcap1, le_trans hcomp (by nlinarith), fun r k Γ hΓ hcl u hu hle => ?_⟩
  have hinc : 0 ≤ Mk_val (r + s) - Mk_val (r + s - 1) :=
    sub_nonneg.mpr (Mk_val_mono (by omega))
  exact le_trans (hsub r k Γ hΓ hcl u hu hle) (by nlinarith)

set_option maxHeartbeats 800000 in
/-- **Unconditional Large-Residual Theorem (Paper III, Proposition "All residual clique numbers at least 10000"):**
For EVERY `s ≥ 10000`, `ResidualStabilityCert (1/10^6) s` holds unconditionally. -/
theorem residual_stability_ge_10000 (s : ℕ) (hs : 10000 ≤ s) :
    ResidualStabilityCert (1 / 10^6) s := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hs_ge : (10000 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hs_gt_e : Real.exp 1 < (s : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hs_ge
  let L : ℝ := Real.log (s : ℝ)
  have hL_gt : (92 / 10 : ℝ) < L :=
    lt_of_lt_of_le log_10000_gt (Real.log_le_log (by norm_num) hs_ge)
  have hL_pos : 0 < L := by linarith
  have hLm1_pos : 0 < L - 1 := by linarith
  let Us : ℝ := (s : ℝ) * L / ((s : ℝ) - 1)
  have hUs_ge_L : L ≤ Us := by
    dsimp only [Us]; rw [le_div_iff₀ (by linarith)]; nlinarith
  have hUs_le : Us ≤ (1001 / 1000 : ℝ) * L := by
    dsimp only [Us]; rw [div_le_iff₀ (by linarith)]; nlinarith
  have hUs_pos : 0 < Us := by linarith
  have hMs_le_Us : Mk_val s ≤ Us := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 2 := ⟨s - 2, by omega⟩
    have hfib := Mk_le_k_log_k_div m
    change M_var (fun _ : Fin (m + 2) => (1 : ℝ)) ≤ Us
    dsimp only [Us, L]
    convert hfib using 1
    push_cast; ring
  let D : ℝ := Real.log (2 * Us)
  have hD_gt : (29 / 10 : ℝ) < D := by
    have h2Us : (184 / 10 : ℝ) < 2 * Us := by linarith
    exact lt_trans log_184_tenths_gt (Real.log_lt_log (by norm_num) h2Us)
  have hD_pos : 0 < D := by linarith
  have hD_le : D ≤ (36 / 100 : ℝ) * (L - 1) := by
    have h1 : 2 * Us ≤ (2002 / 1000 : ℝ) * L := by linarith
    exact le_trans (Real.log_le_log (by positivity) h1) (log_2002_le_36_hundredths hL_gt.le)
  let p : ℝ := 1 / (2 * Us * D)
  have hp_pos : 0 < p := by positivity
  have hp_lt : p < 1 / 50 := by
    dsimp only [p]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Witness `cap = 1 - p`!
  refine ⟨1 - p, by linarith, by linarith, ?_, ?_⟩
  · -- Part 1: Complementary block `M_var ![1 - p, p * Mk_val s] ≤ 1 - 10⁻⁶ p` via fiber sizes `(1 - p, p)`!
    have hsub : 1 - (1 - p) = p := by ring
    rw [hsub]
    refine M_var_two_le_of_fiber (s := 1 - p) (by linarith) (mul_nonneg hp_pos.le (Mk_val_nonneg s))
      (by norm_num; linarith) (by linarith) (by linarith) ?_ ?_
    · rw [show 1 - (1 - p) = p by ring]
      let y := Real.log (1 / (1 - p))
      have hp1 : 0 < 1 - p := by linarith
      have hy : p ≤ y := by
        unfold y; rw [one_div, Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos hp1]
      have hex := Real.quadratic_le_exp_of_nonneg (hp_pos.le.trans hy)
      rw [show Real.exp y = 1 / (1 - p) from Real.exp_log (by positivity),
        le_div_iff₀ hp1] at hex
      have hsquare : p^2 ≤ y^2 := pow_le_pow_left₀ hp_pos.le hy 2
      have hrem := mul_le_mul_of_nonneg_left hsquare hp1.le
      have hsmall := mul_le_mul_of_nonneg_right hp_lt.le (sq_nonneg p)
      change (1-p) * (y / p) ≤ _
      rw [← mul_div_assoc, div_le_iff₀ hp_pos]
      linarith [sq_nonneg p]
    · rw [show 1 - (1 - p) = p by ring]
      have hlogp : Real.log (1 / p) = D + Real.log D := by
        have h1 : 1 / p = (2 * Us) * D := by dsimp only [p]; field_simp [ne_of_gt hUs_pos, ne_of_gt hD_pos]
        rw [h1, Real.log_mul (by positivity) (ne_of_gt hD_pos)]
      have hlogD_le : Real.log D ≤ D / 2 := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < D / 2 by positivity)
        rw [Real.log_div (ne_of_gt hD_pos) (by norm_num)] at h1
        linarith [log_two_lt]
      have hpUs : p * Us = 1 / (2 * D) := by dsimp only [p]; field_simp [ne_of_gt hUs_pos, ne_of_gt hD_pos]
      have hle1 : p * Mk_val s * (Real.log (1 / p) / (1 - p)) ≤
          (D + Real.log D) / (2 * D * (1 - p)) := by
        have h1 : p * Mk_val s ≤ p * Us := mul_le_mul_of_nonneg_left hMs_le_Us hp_pos.le
        have hnn : 0 ≤ Real.log (1 / p) / (1 - p) :=
          div_nonneg (Real.log_nonneg (by rw [one_le_div hp_pos]; linarith)) (by linarith)
        calc p * Mk_val s * (Real.log (1 / p) / (1 - p))
            ≤ (p * Us) * (Real.log (1 / p) / (1 - p)) := mul_le_mul_of_nonneg_right h1 hnn
          _ = (D + Real.log D) / (2 * D * (1 - p)) := by
              rw [hpUs, hlogp]; field_simp [ne_of_gt hD_pos, ne_of_gt (show 0 < 1 - p by linarith)]
      have hle2 : (D + Real.log D) / (2 * D * (1 - p)) ≤ 9/10 := by
        rw [div_le_iff₀ (by nlinarith)]
        linarith [mul_le_mul_of_nonneg_left hp_lt.le hD_pos.le]
      exact le_trans (hle1.trans hle2) (by norm_num; linarith)
  · -- Part 2: Sub-cap comparison `M(1^r, u) ≤ M_{r + s}` whenever `∀ i, u i ≤ 1 - p`!
    intro r k Γ hΓ hcl u hu hu_cap
    set w := r + s
    have hw_ge : 10000 ≤ w := by omega
    have hw_pos : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hs_le_w : (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : s ≤ w)
    set T := Mk_val (w - 1)
    have hT_ge : Real.log (w : ℝ) - 7 / 10 ≤ T := by
      obtain ⟨n, hn⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
      have hn9998 : 9998 ≤ n := by omega
      have h := Mk_ge_log_sub_seven_tenths hn9998
      have hw1 : w - 1 = n + 1 := by omega
      change Real.log (w : ℝ) - 7 / 10 ≤ Mk_val (w - 1)
      rw [hw1, hn]; exact h
    have hT_nonneg : 0 ≤ T := by
      have : (92 / 10 : ℝ) < Real.log (w : ℝ) :=
        lt_of_lt_of_le hL_gt (Real.log_le_log hs_pos hs_le_w)
      linarith
    -- Adjacent increment lower bound `g = (w + 1) * (M_w - M_{w - 1}) ≥ 1 / w`!
    let g : ℝ := ((w + 1 : ℕ) : ℝ) * (Mk_val w - Mk_val (w - 1))
    have hg_ge : 1 / (w : ℝ) ≤ g := by
      obtain ⟨n, hn⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
      have hn9998 : 9998 ≤ n := by omega
      have h := g_w_ge_one_div_w hn9998
      have hw1 : w - 1 = n + 1 := by omega
      dsimp only [g]; rw [hw1, hn]
      exact h
    have hg_pos : 0 < g := lt_of_lt_of_le (by positivity) hg_ge
    -- Apply `threshold_rounding_bernoulli_bound` with `E = 1/2`.
    suffices hE : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
        bernoulliSubsetWeight (fun i => qThresh T (u i)) S *
          (1 + ((S.card - s : ℕ) : ℝ) / g) ≤ 1 / 2 by
      have htr := threshold_rounding_bernoulli_bound (r := r) (s := s) (by omega) hu.1
        (fun i => le_trans (hu_cap i) (by linarith)) hE
      have hΔ : 0 ≤ Mk_val (r+s) - Mk_val (r+s-1) :=
        sub_nonneg.mpr (Mk_val_mono (by omega))
      linarith
    -- Case `μ = 0`: every `qThresh T (u i) = 0`, so every `S` with `|S| ≥ s ≥ 1` has weight 0!
    set μ : ℝ := ∑ i : Fin k, qThresh T (u i)
    have hμ_nn : 0 ≤ μ := Finset.sum_nonneg fun i _ => qThresh_nonneg T (u i)
    rcases eq_or_lt_of_le hμ_nn with hμ0 | hμ_pos
    · have hq0 : ∀ i : Fin k, qThresh T (u i) = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => qThresh_nonneg T (u j))).mp hμ0.symm i (Finset.mem_univ i)
      have hsum0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin k) => s ≤ S.card),
          bernoulliSubsetWeight (fun i => qThresh T (u i)) S * (1 + ((S.card - s : ℕ) : ℝ) / g) = 0 := by
        refine Finset.sum_eq_zero fun S hS => ?_
        have hSne : S.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hS).2; omega)
        obtain ⟨i, hi⟩ := hSne
        have hprod0 : ∏ j ∈ S, qThresh T (u j) = 0 := Finset.prod_eq_zero hi (hq0 i)
        simp [bernoulliSubsetWeight, hprod0]
      linarith
    -- Main case `μ > 0`: prove `μ / s ≤ ρ * (s / w)^p` with `ρ = 1 - 1 / (4 * D)`!
    let ρ : ℝ := 1 - 1 / (4 * D)
    have hρ_pos : 0 < ρ := by dsimp only [ρ]; rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hρ_lt1 : ρ < 1 := by dsimp only [ρ]; linarith [show (0 : ℝ) < 1 / (4 * D) by positivity]
    have hμ_bound : μ / (s : ℝ) ≤ ρ * ((s : ℝ) / (w : ℝ)) ^ p := by
      let z : ℝ := Real.exp (-T)
      have hz_le : z ≤ (2014 / 1000 : ℝ) / (w : ℝ) := by
        dsimp only [z]
        calc Real.exp (-T) ≤ Real.exp (-(Real.log (w : ℝ) - 7 / 10)) := Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (7 / 10) / (w : ℝ) := by
              rw [show -(Real.log (w : ℝ) - 7 / 10) = 7 / 10 + (-Real.log (w : ℝ)) by ring,
                Real.exp_add, Real.exp_neg, Real.exp_log hw_pos, ← div_eq_mul_inv]
          _ ≤ (2014 / 1000 : ℝ) / (w : ℝ) :=
              div_le_div_of_nonneg_right exp_seven_tenths_lt.le hw_pos.le
      let y : ℝ := (2014 / 1000 : ℝ) / (s : ℝ)
      have hy0 : 0 ≤ y := by positivity
      have hy_lt : y < 1 / 4000 := by dsimp only [y]; rw [div_lt_div_iff₀ hs_pos (by norm_num)]; linarith
      have hy1 : y < 1 := by linarith
      have h1my_pos : 0 < 1 - y := by linarith
      have hsy_eq : (s : ℝ) * y = 2014 / 1000 := by dsimp only [y]; field_simp [ne_of_gt hs_pos]
      have hz_le_y : z ≤ ((s : ℝ) / (w : ℝ)) * y := by
        calc z ≤ (2014 / 1000 : ℝ) / (w : ℝ) := hz_le
          _ = ((s : ℝ) / (w : ℝ)) * y := by dsimp only [y]; field_simp [ne_of_gt hs_pos, ne_of_gt hw_pos]
      -- For `j ≥ 2`, `z^(j - 1) ≤ (s / w)^p * y^(j - 1)` because `j - 1 ≥ 1 > p` and `s / w ≤ 1`!
      have hz_pow_le : ∀ j : ℕ, 2 ≤ j → z ^ (j - 1) ≤ ((s : ℝ) / (w : ℝ)) ^ p * y ^ (j - 1) := fun j hj => by
        have hsw0 : 0 < (s : ℝ) / (w : ℝ) := div_pos hs_pos hw_pos
        have hsw1 : (s : ℝ) / (w : ℝ) ≤ 1 := (div_le_one hw_pos).mpr hs_le_w
        have hrpow : ((s : ℝ) / (w : ℝ)) ^ (j - 1) ≤ ((s : ℝ) / (w : ℝ)) ^ p := by
          rw [← Real.rpow_natCast]
          have hj1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ j - 1 by omega)
          exact Real.rpow_le_rpow_of_exponent_ge hsw0 hsw1 (by linarith [hp_lt])
        calc z ^ (j - 1) ≤ (((s : ℝ) / (w : ℝ)) * y) ^ (j - 1) :=
              pow_le_pow_left₀ (Real.exp_pos _).le hz_le_y (j - 1)
          _ = ((s : ℝ) / (w : ℝ)) ^ (j - 1) * y ^ (j - 1) := mul_pow _ _ _
          _ ≤ ((s : ℝ) / (w : ℝ)) ^ p * y ^ (j - 1) :=
              mul_le_mul_of_nonneg_right hrpow (pow_nonneg hy0 _)
      -- Choose `Q = max 6 (sup_{i} ⌊1/u i⌋₊)` and invoke `mixed_weight_mean_bound`!
      let g_sup : Fin k → ℕ := fun i => if 0 < u i then ⌊(u i)⁻¹⌋₊ else 0
      let Q : ℕ := max 6 (Finset.univ.sup g_sup)
      have hQ6 : 6 ≤ Q := le_max_left _ _
      have hQ_bd : ∀ i : Fin k, 0 < u i → u i ≤ 1 / 2 → ⌊(u i)⁻¹⌋₊ ≤ Q := fun i hpos _ => by
        have h1 : g_sup i ≤ Finset.univ.sup g_sup := Finset.le_sup (f := g_sup) (Finset.mem_univ i)
        simp only [g_sup, hpos, ↓reduceIte] at h1
        exact le_trans h1 (le_max_right _ _)
      let C : ℕ → ℝ := fun j => ramseyPoly ((s : ℝ) / (L - 1)) j s / (s : ℝ)
      have hmix := mixed_weight_mean_bound hΓ hcl hs_gt_e hu hT_nonneg (le_trans (by omega) hQ6) hQ_bd
      -- Bound `∑_{j=m}^Q C j * y^(j-1)` for `m ∈ {2, 4, 6}` using `neg_binom_partial_sum_le`!
      have hpow_1my : ((1 - y)⁻¹) ^ (s + 1) ≤ 751 / 100 := by
        have h1 : (1 - y)⁻¹ ≤ Real.exp (y / (1 - y)) := by
          have heq : (1 - y)⁻¹ = y / (1 - y) + 1 := by field_simp [ne_of_gt h1my_pos]; ring
          rw [heq]; exact Real.add_one_le_exp _
        have h2 : ((1 - y)⁻¹) ^ (s + 1) ≤ Real.exp (((s + 1 : ℕ) : ℝ) * (y / (1 - y))) := by
          rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) h1 (s + 1)
        have hexp_arg : ((s + 1 : ℕ) : ℝ) * (y / (1 - y)) ≤ 2015 / 1000 := by
          have hnum : ((s + 1 : ℕ) : ℝ) * y ≤ (2014 / 1000 : ℝ) * (10001 / 10000 : ℝ) := by
            push_cast; rw [add_mul, one_mul, hsy_eq]
            have : y ≤ 2014 / 1000 / 10000 := by dsimp only [y]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_ge
            linarith
          rw [mul_div_assoc', div_le_iff₀ h1my_pos]
          nlinarith
        exact le_trans h2 (le_trans (Real.exp_le_exp.mpr hexp_arg) exp_2015_milli_lt.le)
      have hpow_1my_s : ((1 - y)⁻¹) ^ s ≤ 751 / 100 := by
        have h1 : (1 : ℝ) ≤ (1 - y)⁻¹ := (one_le_inv₀ h1my_pos).mpr (by linarith)
        have h2 : ((1 - y)⁻¹) ^ s ≤ ((1 - y)⁻¹) ^ (s + 1) := by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by positivity) s) h1
        exact le_trans h2 hpow_1my
      have hBm : ∀ m : ℕ, 2 ≤ m → m ≤ Q →
          ∑ j ∈ Finset.Icc m Q, C j * y ^ (j - 1) ≤
            (y / (s : ℝ)) * (751 / 100 : ℝ) +
            (1 / (L - 1)) * (751 / 100 - ∑ k ∈ Finset.range (m - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ)) := fun m hm hmQ => by
        -- Split `C j ≤ C(s+j-2, j-2)/s + C(s+j-2, j-1)/(L-1)`!
        have hC_split : ∀ j ∈ Finset.Icc m Q, C j * y ^ (j - 1) ≤
            (1 / (s : ℝ)) * (((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) * y ^ (j - 1)) +
            (1 / (L - 1)) * (((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) * y ^ (j - 1)) := fun j _ => by
          dsimp only [C]; unfold ramseyPoly
          have hle : (((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) - 1 +
              (s : ℝ) / (L - 1) * ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ)) / (s : ℝ) ≤
              (1 / (s : ℝ)) * ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) +
              (1 / (L - 1)) * ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) := by
            field_simp [ne_of_gt hs_pos, ne_of_gt hLm1_pos]; linarith
          calc ramseyPoly ((s : ℝ) / (L - 1)) j s / (s : ℝ) * y ^ (j - 1)
              ≤ ((1 / (s : ℝ)) * ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) +
                (1 / (L - 1)) * ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ)) * y ^ (j - 1) :=
                mul_le_mul_of_nonneg_right hle (pow_nonneg hy0 _)
            _ = _ := by ring
        have hsum1 : ∑ j ∈ Finset.Icc m Q, ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) * y ^ (j - 1) ≤
            y * (751 / 100 : ℝ) := by
          have hshift : ∑ j ∈ Finset.Icc m Q, ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) * y ^ (j - 1) =
              y * ∑ k ∈ Finset.Icc (m - 2) (Q - 2), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun j _ => j - 2) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
            · intro k hk; simp only [Finset.mem_Icc] at hk
              exact ⟨k + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; simp only [Finset.mem_Icc] at hj
              have h1 : s + j - 2 = s + (j - 2) := by omega
              have h2 : j - 1 = (j - 2) + 1 := by omega
              rw [h1, h2, pow_succ]; ring
          rw [hshift]
          have hsub : ∑ k ∈ Finset.Icc (m - 2) (Q - 2), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k ≤
              ∑ k ∈ Finset.range (Q - 2 + 1), ((Nat.choose (s + k) k : ℕ) : ℝ) * y ^ k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega))
              (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hy0 _))
          exact mul_le_mul_of_nonneg_left (le_trans hsub (le_trans (neg_binom_partial_sum_le s (Q - 2) hy0 hy1) hpow_1my)) hy0
        have hsum2 : ∑ j ∈ Finset.Icc m Q, ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) * y ^ (j - 1) ≤
            751 / 100 - ∑ k ∈ Finset.range (m - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
          have hshift : ∑ j ∈ Finset.Icc m Q, ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) * y ^ (j - 1) =
              ∑ k ∈ Finset.Icc (m - 1) (Q - 1), ((Nat.choose (s - 1 + k) k : ℕ) : ℝ) * y ^ k := by
            refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
            · intro a ha b hb h; simp only [Finset.mem_Icc] at ha hb; omega
            · intro k hk; simp only [Finset.mem_Icc] at hk
              exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro j hj; simp only [Finset.mem_Icc] at hj
              have h1 : s + j - 2 = s - 1 + (j - 1) := by omega
              rw [h1]
          rw [hshift]
          have hdisj : Disjoint (Finset.range (m - 1)) (Finset.Icc (m - 1) (Q - 1)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            have := Finset.mem_range.mp hk1; have := (Finset.mem_Icc.mp hk2).1; omega
          have hunion : Finset.range (m - 1) ∪ Finset.Icc (m - 1) (Q - 1) = Finset.range (Q - 1 + 1) := by
            ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
          have htot := neg_binom_partial_sum_le (s - 1) (Q - 1) hy0 hy1
          rw [show s - 1 + 1 = s by omega, ← hunion, Finset.sum_union hdisj] at htot
          have hlow : ∑ k ∈ Finset.range (m - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
              ∑ k ∈ Finset.range (m - 1), ((Nat.choose (s - 1 + k) k : ℕ) : ℝ) * y ^ k := by
            refine Finset.sum_le_sum fun k _ => ?_
            have h1 := pow_div_factorial_le_choose (by omega : 1 ≤ s) k
            have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hy0 k)
            rw [div_mul_eq_mul_div, ← mul_pow, hsy_eq] at h2
            exact h2
          linarith
        have htot := Finset.sum_le_sum hC_split
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at htot
        have h1 := mul_le_mul_of_nonneg_left hsum1 (show (0 : ℝ) ≤ 1 / (s : ℝ) by positivity)
        have h2 := mul_le_mul_of_nonneg_left hsum2 (show (0 : ℝ) ≤ 1 / (L - 1) by positivity)
        have heq1 : (1 / (s : ℝ)) * (y * (751 / 100 : ℝ)) = (y / (s : ℝ)) * (751 / 100 : ℝ) := by ring
        linarith
      -- Numeric specializations of `B_2, B_4, B_6`!
      have hfirst_small : (y / (s : ℝ)) * (751 / 100 : ℝ) < 1 / (10000 * (L - 1)) := by
        have h10 : Real.log (10000 : ℝ) ≤ 10 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 10 by norm_num) 10
          have hnum : (10000 : ℝ) ≤ ∑ k ∈ Finset.range 10, (10 : ℝ) ^ k / (Nat.factorial k : ℝ) := by
            norm_num [Finset.sum_range_succ, Nat.factorial]
          linarith
        have hdiv := Real.log_le_sub_one_of_pos (show 0 < (s : ℝ) / 10000 by positivity)
        rw [Real.log_div (ne_of_gt hs_pos) (by norm_num)] at hdiv
        have h2 : L - 1 ≤ (s : ℝ) / 1000 := by linarith
        have hprod : (y / (s : ℝ)) * (L - 1) ≤ (2014 / 1000 : ℝ) / 10000000 := by
          have hs_sq : (10000 : ℝ) * (s : ℝ) ≤ (s : ℝ) * (s : ℝ) := mul_le_mul_of_nonneg_right hs_ge hs_pos.le
          have hnum_le : (2014 / 1000 : ℝ) * (L - 1) ≤ (2014 / 1000 : ℝ) * ((s : ℝ) / 1000) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
          dsimp only [y]
          rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hs_pos hs_pos) (by norm_num)]
          linarith [hs_sq, hnum_le]
        rw [lt_div_iff₀ (mul_pos (by norm_num) hLm1_pos)]
        linarith [hprod]
      have hB2 : ∑ j ∈ Finset.Icc 2 Q, C j * y ^ (j - 1) < 80 / 100 := by
        have h := hBm 2 le_rfl (le_trans (by omega) hQ6)
        have hnum : (751 / 100 : ℝ) - ∑ k ∈ Finset.range (2 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) =
            651 / 100 := by norm_num [Finset.sum_range_succ, Nat.factorial]
        rw [hnum] at h
        have hdiv : (1 / (L - 1)) * (651 / 100 : ℝ) < (651 / 100 : ℝ) / (82 / 10 : ℝ) := by
          rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
        have hsm : (1 : ℝ) / (10000 * (L - 1)) < 1 / 82000 :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      have hB4 : ∑ j ∈ Finset.Icc 4 Q, C j * y ^ (j - 1) < 31 / 100 := by
        have h := hBm 4 (by omega) (le_trans (by omega) hQ6)
        have hnum : (751 / 100 : ℝ) - ∑ k ∈ Finset.range (4 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
            250 / 100 := by norm_num [Finset.sum_range_succ, Nat.factorial]
        have hdiv : (1 / (L - 1)) * ((751 / 100 : ℝ) - ∑ k ∈ Finset.range (4 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ)) <
            (250 / 100 : ℝ) / (82 / 10 : ℝ) := by
          have h1 : (1 / (L - 1)) * ((751 / 100 : ℝ) - ∑ k ∈ Finset.range (4 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ)) ≤
              (250 / 100 : ℝ) / (L - 1) := by
            rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hnum hLm1_pos.le
          have h2 : (250 / 100 : ℝ) / (L - 1) < (250 / 100 : ℝ) / (82 / 10 : ℝ) :=
            div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
          linarith
        have hsm : (1 : ℝ) / (10000 * (L - 1)) < 1 / 82000 :=
          one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      have hB6 : ∑ j ∈ Finset.Icc 6 Q, C j * y ^ (j - 1) < (43 / 100 : ℝ) / (L - 1) := by
        have h := hBm 6 (by omega) hQ6
        have hnum : (751 / 100 : ℝ) - ∑ k ∈ Finset.range (6 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ) <
            429 / 1000 := by norm_num [Finset.sum_range_succ, Nat.factorial]
        have hmul : (1 / (L - 1)) * ((751 / 100 : ℝ) - ∑ k ∈ Finset.range (6 - 1), (2014 / 1000 : ℝ) ^ k / (Nat.factorial k : ℝ)) <
            (429 / 1000 : ℝ) / (L - 1) := by
          rw [one_div_mul_eq_div]; exact div_lt_div_of_pos_right hnum hLm1_pos
        have hsm : (1 : ℝ) / (10000 * (L - 1)) = (1 / 10000 : ℝ) / (L - 1) := by
          field_simp [ne_of_gt hLm1_pos]
        have hadd : (1 / 10000 : ℝ) / (L - 1) + (429 / 1000 : ℝ) / (L - 1) ≤ (43 / 100 : ℝ) / (L - 1) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hLm1_pos.le
        linarith
      have hB6_D : ∑ j ∈ Finset.Icc 6 Q, C j * y ^ (j - 1) < (155 / 1000 : ℝ) / D := by
        have h1 : (43 / 100 : ℝ) / (L - 1) ≤ (43 / 100 : ℝ) * (36 / 100 : ℝ) / D := by
          rw [div_le_div_iff₀ hLm1_pos hD_pos]
          have hmul := mul_le_mul_of_nonneg_left hD_le (show (0 : ℝ) ≤ 43 / 100 by norm_num)
          linarith
        have h2 : (43 / 100 : ℝ) * (36 / 100 : ℝ) / D < (155 / 1000 : ℝ) / D :=
          div_lt_div_of_pos_right (by norm_num) hD_pos
        linarith
      -- Bound every `∑_{j ∈ Icc m Q} C j * z^(j-1) ≤ (s/w)^p * ∑_{j ∈ Icc m Q} C j * y^(j-1)`!
      have hC_nn : ∀ j, 2 ≤ j → 0 ≤ C j := fun j hj => by
        dsimp only [C]; unfold ramseyPoly
        have h1 : (1 : ℝ) ≤ ((Nat.choose (s + j - 2) (j - 2) : ℕ) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : j - 2 ≤ s + j - 2)
        have h2 : 0 ≤ (s : ℝ) / (L - 1) * ((Nat.choose (s + j - 2) (j - 1) : ℕ) : ℝ) := by positivity
        exact div_nonneg (by linarith) hs_pos.le
      have hsum_z_le_y : ∀ m : ℕ, 2 ≤ m →
          ∑ j ∈ Finset.Icc m Q, C j * z ^ (j - 1) ≤
            ((s : ℝ) / (w : ℝ)) ^ p * ∑ j ∈ Finset.Icc m Q, C j * y ^ (j - 1) := fun m hm => by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hj2 : 2 ≤ j := le_trans hm (Finset.mem_Icc.mp hj).1
        calc C j * z ^ (j - 1) ≤ C j * (((s : ℝ) / (w : ℝ)) ^ p * y ^ (j - 1)) :=
              mul_le_mul_of_nonneg_left (hz_pow_le j hj2) (hC_nn j hj2)
          _ = ((s : ℝ) / (w : ℝ)) ^ p * (C j * y ^ (j - 1)) := by ring
      -- Bound the pure light-weight term `B_2(z) ≤ ρ * (s/w)^p`!
      have hρ_ge : 80 / 100 ≤ ρ := by
        dsimp only [ρ]; have : 1 / (4 * D) < 1 / 11 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
        linarith
      have hswp_pos : 0 < ((s : ℝ) / (w : ℝ)) ^ p := Real.rpow_pos_of_pos (div_pos hs_pos hw_pos) p
      have hlight_term : ∑ j ∈ Finset.Icc 2 Q, C j * z ^ (j - 1) ≤ ρ * ((s : ℝ) / (w : ℝ)) ^ p :=
        le_trans (hsum_z_le_y 2 le_rfl) (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_trans hB2.le hρ_ge) hswp_pos.le)
      -- Bound each heavy vertex `v ∈ H`: `qThresh T (u v) + ∑_{j : 1/(j+1) < 1 - u v} C j * z^(j-1) ≤ ρ * (s/w)^p`!
      have hheavy_term : ∀ v ∈ Finset.univ.filter (fun i : Fin k => (1 / 2 : ℝ) < u i),
          qThresh T (u v) +
            ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j * z ^ (j - 1) ≤
          ρ * ((s : ℝ) / (w : ℝ)) ^ p := fun v hv => by
        have huv_gt : (1 / 2 : ℝ) < u v := (Finset.mem_filter.mp hv).2
        have huv_pos : 0 < u v := by linarith
        let t : ℝ := 1 - u v
        have ht_ge_p : p ≤ t := by dsimp only [t]; linarith [hu_cap v]
        have ht_lt_half : t < 1 / 2 := by dsimp only [t]; linarith
        have ht_pos : 0 < t := lt_of_lt_of_le hp_pos ht_ge_p
        -- Key bound on `qThresh T (1 - t)`: `≤ (s/w)^p * exp (-(L - 7/10) * t / (1 - t))`!
        have hq_heavy : qThresh T (u v) ≤
            ((s : ℝ) / (w : ℝ)) ^ p * Real.exp (-((L - 7 / 10) * (t / (1 - t)))) := by
          simp only [qThresh, huv_pos, ↓reduceIte]
          have huv_eq : u v = 1 - t := by dsimp only [t]; ring
          have h1mt_pos : 0 < 1 - t := by linarith
          have hinv_sub : (u v)⁻¹ - 1 = t / (1 - t) := by rw [huv_eq]; field_simp [ne_of_gt h1mt_pos]; ring
          rw [hinv_sub]
          have hlog_ws : Real.log ((w : ℝ) / (s : ℝ)) = Real.log (w : ℝ) - L :=
            Real.log_div (ne_of_gt hw_pos) (ne_of_gt hs_pos)
          have hsw_rpow : ((s : ℝ) / (w : ℝ)) ^ p = Real.exp (-p * Real.log ((w : ℝ) / (s : ℝ))) := by
            rw [Real.rpow_def_of_pos (div_pos hs_pos hw_pos)]
            congr 1
            have : Real.log ((s : ℝ) / (w : ℝ)) = -Real.log ((w : ℝ) / (s : ℝ)) := by
              rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hw_pos),
                Real.log_div (ne_of_gt hw_pos) (ne_of_gt hs_pos)]; ring
            rw [this]; ring
          rw [hsw_rpow, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have hp_le_frac : p ≤ t / (1 - t) := by
            rw [le_div_iff₀ h1mt_pos]
            have hpt : p * (1 - t) ≤ p * 1 := mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
            linarith
          have hlog_nn : 0 ≤ Real.log ((w : ℝ) / (s : ℝ)) :=
            Real.log_nonneg ((one_le_div hs_pos).mpr hs_le_w)
          have h1 : (L - 7 / 10 + Real.log ((w : ℝ) / (s : ℝ))) * (t / (1 - t)) ≤ T * (t / (1 - t)) := by
            have : L - 7 / 10 + Real.log ((w : ℝ) / (s : ℝ)) ≤ T := by linarith
            exact mul_le_mul_of_nonneg_right this (div_nonneg ht_pos.le h1mt_pos.le)
          have h2 : p * Real.log ((w : ℝ) / (s : ℝ)) ≤ (t / (1 - t)) * Real.log ((w : ℝ) / (s : ℝ)) :=
            mul_le_mul_of_nonneg_right hp_le_frac hlog_nn
          have h3 : (L - 7 / 10 + Real.log ((w : ℝ) / (s : ℝ))) * (t / (1 - t)) =
              (L - 7 / 10) * (t / (1 - t)) + (t / (1 - t)) * Real.log ((w : ℝ) / (s : ℝ)) := by ring
          linarith
        -- Split into 3 regimes: `t ≥ 1/4`, `1/6 ≤ t < 1/4`, and `p ≤ t < 1/6`!
        by_cases ht4 : (1 / 4 : ℝ) ≤ t
        · have hfrac : (1 / 3 : ℝ) ≤ t / (1 - t) := by rw [le_div_iff₀ (by linarith)]; linarith
          have hexp : Real.exp (-((L - 7 / 10) * (t / (1 - t)))) < 6 / 100 := by
            have harg : (283 / 100 : ℝ) ≤ (L - 7 / 10) * (t / (1 - t)) := by
              calc (283 / 100 : ℝ) ≤ (92 / 10 - 7 / 10) * (1 / 3) := by norm_num
                _ ≤ (L - 7 / 10) * (t / (1 - t)) := mul_le_mul (by linarith) hfrac (by norm_num) (by linarith)
            exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_283_hundredths_lt
          have hsum_sub : ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < t), C j * z ^ (j - 1) ≤
              ∑ j ∈ Finset.Icc 2 Q, C j * z ^ (j - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun j hj _ => mul_nonneg (hC_nn j (Finset.mem_Icc.mp hj).1) (pow_nonneg (Real.exp_pos _).le _))
          have hsum_bd := le_trans hsum_sub (hsum_z_le_y 2 le_rfl)
          have hρ_ge2 : 86 / 100 ≤ ρ := by
            dsimp only [ρ]; have : 1 / (4 * D) < 1 / 11 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
            linarith
          have h1 := mul_le_mul_of_nonneg_left hexp.le hswp_pos.le
          have h2 := mul_le_mul_of_nonneg_left hB2.le hswp_pos.le
          have h3 := mul_le_mul_of_nonneg_right hρ_ge2 hswp_pos.le
          linarith
        · push Not at ht4
          by_cases ht6 : (1 / 6 : ℝ) ≤ t
          · have hfrac : (1 / 5 : ℝ) ≤ t / (1 - t) := by rw [le_div_iff₀ (by linarith)]; linarith
            have hexp : Real.exp (-((L - 7 / 10) * (t / (1 - t)))) < 19 / 100 := by
              have harg : (170 / 100 : ℝ) ≤ (L - 7 / 10) * (t / (1 - t)) := by
                calc (170 / 100 : ℝ) ≤ (92 / 10 - 7 / 10) * (1 / 5) := by norm_num
                  _ ≤ (L - 7 / 10) * (t / (1 - t)) := mul_le_mul (by linarith) hfrac (by norm_num) (by linarith)
              exact lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) exp_neg_170_hundredths_lt
            have hfilt_sub : (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < t) ⊆ Finset.Icc 4 Q := by
              intro j hj
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
              have h2 := (Finset.mem_filter.mp hj).2
              have h3 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 / 4 := lt_trans h2 ht4
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
              have hj4 : 4 ≤ j := by
                have : (4 : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
                have : 4 < j + 1 := by exact_mod_cast this
                omega
              exact Finset.mem_Icc.mpr ⟨hj4, h1.2⟩
            have hsum_sub : ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < t), C j * z ^ (j - 1) ≤
                ∑ j ∈ Finset.Icc 4 Q, C j * z ^ (j - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub
                (fun j hj _ => mul_nonneg (hC_nn j (le_trans (by omega) (Finset.mem_Icc.mp hj).1)) (pow_nonneg (Real.exp_pos _).le _))
            have hsum_bd := le_trans hsum_sub (hsum_z_le_y 4 (by omega))
            have hρ_ge2 : 50 / 100 ≤ ρ := by linarith
            have h1 := mul_le_mul_of_nonneg_left hexp.le hswp_pos.le
            have h2 := mul_le_mul_of_nonneg_left hB4.le hswp_pos.le
            have h3 := mul_le_mul_of_nonneg_right hρ_ge2 hswp_pos.le
            linarith
          · push Not at ht6
            -- `p ≤ t < 1/6`: use `exp(-(L - 0.7) * t / (1 - t)) ≤ exp(-0.46 / D) ≤ 1 - 0.42 / D` and `B_6 < 0.155 / D`!
            have hv_le : (46 / 100 : ℝ) / D ≤ (L - 7 / 10) * (t / (1 - t)) := by
              have h1 : p ≤ t / (1 - t) := by
                rw [le_div_iff₀ (by linarith)]
                have hpt : p * (1 - t) ≤ p * 1 := mul_le_mul_of_nonneg_left (by linarith) hp_pos.le
                linarith
              have h2 : (46 / 100 : ℝ) / D ≤ (L - 7 / 10) * p := by
                dsimp only [p]
                rw [mul_one_div, div_le_div_iff₀ hD_pos (by positivity)]
                have hL_frac : (92 / 100 : ℝ) * Us ≤ L - 7 / 10 := by linarith
                have hmulD := mul_le_mul_of_nonneg_right hL_frac hD_pos.le
                linarith
              exact le_trans h2 (mul_le_mul_of_nonneg_left h1 (by linarith))
            have hexp : Real.exp (-((L - 7 / 10) * (t / (1 - t)))) ≤ 1 - (42 / 100 : ℝ) / D := by
              have h1 : Real.exp (-((L - 7 / 10) * (t / (1 - t)))) ≤ Real.exp (-((46 / 100 : ℝ) / D)) :=
                Real.exp_le_exp.mpr (by linarith)
              have h2 := exp_neg_le_one_sub_add_half_sq (show (0 : ℝ) ≤ (46 / 100 : ℝ) / D by positivity)
              have hsq : ((46 / 100 : ℝ) / D) ^ 2 / 2 ≤ (4 / 100 : ℝ) / D := by
                rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hD_pos]
                have hD2_ge : (29 / 10 : ℝ) * D ≤ D ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hD_gt.le hD_pos.le
                linarith
              have hsub : (46 / 100 : ℝ) / D - (4 / 100 : ℝ) / D = (42 / 100 : ℝ) / D := by ring
              linarith
            have hfilt_sub : (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < t) ⊆ Finset.Icc 6 Q := by
              intro j hj
              have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
              have h2 := (Finset.mem_filter.mp hj).2
              have h3 : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 / 6 := lt_trans h2 ht6
              rw [div_lt_div_iff₀ (by positivity) (by norm_num)] at h3
              have hj6 : 6 ≤ j := by
                have : (6 : ℝ) < ((j + 1 : ℕ) : ℝ) := by linarith
                have : 6 < j + 1 := by exact_mod_cast this
                omega
              exact Finset.mem_Icc.mpr ⟨hj6, h1.2⟩
            have hsum_sub : ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < t), C j * z ^ (j - 1) ≤
                ∑ j ∈ Finset.Icc 6 Q, C j * z ^ (j - 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hfilt_sub
                (fun j hj _ => mul_nonneg (hC_nn j (le_trans (by omega) (Finset.mem_Icc.mp hj).1)) (pow_nonneg (Real.exp_pos _).le _))
            have hsum_bd := le_trans hsum_sub (hsum_z_le_y 6 (by omega))
            have hcomb : (1 - (42 / 100 : ℝ) / D) + (155 / 1000 : ℝ) / D ≤ ρ := by
              dsimp only [ρ]
              have : (1 / (4 * D) : ℝ) = (250 / 1000 : ℝ) / D := by field_simp [ne_of_gt hD_pos]; ring
              have : (42 / 100 : ℝ) / D - (155 / 1000 : ℝ) / D = (265 / 1000 : ℝ) / D := by ring
              have : (250 / 1000 : ℝ) / D ≤ (265 / 1000 : ℝ) / D := div_le_div_of_nonneg_right (by norm_num) hD_pos.le
              linarith
            have h1 := mul_le_mul_of_nonneg_left hexp hswp_pos.le
            have h2 := mul_le_mul_of_nonneg_left hB6_D.le hswp_pos.le
            have h3 := mul_le_mul_of_nonneg_right hcomb hswp_pos.le
            linarith
      -- Combine light and heavy terms using `(s - H.card) + H.card = s`!
      set H := Finset.univ.filter (fun i : Fin k => (1 / 2 : ℝ) < u i)
      have hsum_heavy : ∑ v ∈ H, (qThresh T (u v) +
            ∑ j ∈ (Finset.Icc 2 Q).filter (fun j => (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < 1 - u v), C j * z ^ (j - 1)) ≤
          (H.card : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) := by
        calc _ ≤ ∑ _v ∈ H, (ρ * ((s : ℝ) / (w : ℝ)) ^ p) := Finset.sum_le_sum hheavy_term
          _ = (H.card : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) := by rw [Finset.sum_const, nsmul_eq_mul]
      have htot_μ : μ ≤ (s : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) := by
        have h1 := hmix.2
        have hcard_add : ((s - H.card : ℕ) : ℝ) + (H.card : ℝ) = (s : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hmix.1
        have h2 := mul_le_mul_of_nonneg_left hlight_term (Nat.cast_nonneg (s - H.card))
        have hdist : ((s - H.card : ℕ) : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) +
            (H.card : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) = (s : ℝ) * (ρ * ((s : ℝ) / (w : ℝ)) ^ p) := by
          rw [← add_mul, hcard_add]
        linarith
      exact (div_le_iff₀ hs_pos).mpr (by linarith)
    -- Step 5: Apply `bernoulli_chernoff_tail_bound` and `kl_rate_exp_lower_bound`!
    have hμ_lt_s : μ < (s : ℝ) := by
      have hsw1 : ((s : ℝ) / (w : ℝ)) ^ p ≤ 1 :=
        Real.rpow_le_one (div_nonneg hs_pos.le hw_pos.le) ((div_le_one hw_pos).mpr hs_le_w) hp_pos.le
      have hρsw : ρ * ((s : ℝ) / (w : ℝ)) ^ p ≤ ρ * 1 := mul_le_mul_of_nonneg_left hsw1 hρ_pos.le
      have h1 : μ / (s : ℝ) < 1 := lt_of_le_of_lt hμ_bound (by linarith)
      exact (div_lt_one hs_pos).mp h1
    have hch := bernoulli_chernoff_tail_bound (m := k) (s := s) (by omega)
      (p := fun i => qThresh T (u i)) (fun i => qThresh_nonneg T (u i))
      (fun i => qThresh_le_one hT_nonneg (le_trans (hu_cap i) (by linarith)))
      hg_pos hμ_pos hμ_lt_s
    -- Bound `(1 + s / g) ≤ 1 + w * s` and `s * I(μ / s) ≥ 3 * log s + 2 * log (w / s)`!
    have hpref : 1 + (s : ℝ) / g ≤ 1 + (w : ℝ) * (s : ℝ) := by
      have h1 : (s : ℝ) / g ≤ (s : ℝ) / (1 / (w : ℝ)) :=
        div_le_div_of_nonneg_left hs_pos.le (by positivity) hg_ge
      rw [one_div, div_inv_eq_mul, mul_comm] at h1; linarith
    have hs_ge_96 : 96 * L * D ^ 2 ≤ (s : ℝ) := by
      have h1 := exp_ge_96_L_D_sq hL_gt.le
      rw [show Real.exp L = (s : ℝ) from Real.exp_log hs_pos] at h1
      have hD2 : D ^ 2 ≤ ((36 / 100 : ℝ) * (L - 1)) ^ 2 :=
        pow_le_pow_left₀ hD_pos.le hD_le 2
      have hmul := mul_le_mul_of_nonneg_left hD2 (show 0 ≤ 96 * L by linarith)
      linarith
    have hKL_ge : 3 * L + 2 * Real.log ((w : ℝ) / (s : ℝ)) ≤
        (s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ))) := by
      let x : ℝ := p * Real.log ((w : ℝ) / (s : ℝ))
      have hx_nn : 0 ≤ x := mul_nonneg hp_pos.le (Real.log_nonneg ((one_le_div hs_pos).mpr hs_le_w))
      have hρex : ρ * ((s : ℝ) / (w : ℝ)) ^ p = ρ * Real.exp (-x) := by
        congr 1; rw [Real.rpow_def_of_pos (div_pos hs_pos hw_pos)]
        congr 1
        have : Real.log ((s : ℝ) / (w : ℝ)) = -Real.log ((w : ℝ) / (s : ℝ)) := by
          rw [Real.log_div (ne_of_gt hs_pos) (ne_of_gt hw_pos),
            Real.log_div (ne_of_gt hw_pos) (ne_of_gt hs_pos)]; ring
        dsimp only [x]; rw [this]; ring
      have hρex_le1 : ρ * Real.exp (-x) ≤ 1 := by
        have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h2 : ρ * Real.exp (-x) ≤ ρ * 1 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        linarith
      have hI_mono : ρ * Real.exp (-x) - 1 - Real.log (ρ * Real.exp (-x)) ≤
          μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)) :=
        kl_rate_antitone (div_pos hμ_pos hs_pos) (by rwa [← hρex]) hρex_le1
      have hI_lo := kl_rate_exp_lower_bound hρ_pos hρ_lt1.le hx_nn
      have h1 : 3 * L ≤ (s : ℝ) * ((1 - ρ) ^ 2 / 2) := by
        have hsq : (1 - ρ) ^ 2 / 2 = 1 / (32 * D ^ 2) := by dsimp only [ρ]; ring
        rw [hsq, mul_one_div, le_div_iff₀ (by positivity)]
        linarith
      have h2 : 2 * Real.log ((w : ℝ) / (s : ℝ)) ≤ (s : ℝ) * ((1 - ρ) * x) := by
        have hcoef : (1 - ρ) * p = 1 / (8 * Us * D ^ 2) := by dsimp only [ρ, p]; ring
        have hterm : (s : ℝ) * ((1 - ρ) * x) = ((s : ℝ) / (8 * Us * D ^ 2)) * Real.log ((w : ℝ) / (s : ℝ)) := by
          dsimp only [x]; rw [← mul_assoc, ← mul_assoc]; congr 1
          rw [mul_assoc, hcoef]; ring
        rw [hterm]
        have hfac : (2 : ℝ) ≤ (s : ℝ) / (8 * Us * D ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hUsD : 16 * Us * D ^ 2 ≤ 96 * L * D ^ 2 := by
            have h16 : 16 * Us ≤ 96 * L := by linarith
            exact mul_le_mul_of_nonneg_right h16 (sq_nonneg D)
          linarith
        exact mul_le_mul_of_nonneg_right hfac (Real.log_nonneg ((one_le_div hs_pos).mpr hs_le_w))
      have hcomb := mul_le_mul_of_nonneg_left (le_trans hI_lo hI_mono) hs_pos.le
      linarith
    have hexp_le : Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) ≤
        1 / ((s : ℝ) * (w : ℝ) ^ 2) := by
      have h1 : Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) ≤
          Real.exp (-(3 * L + 2 * Real.log ((w : ℝ) / (s : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(3 * L + 2 * Real.log ((w : ℝ) / (s : ℝ)))) = 1 / ((s : ℝ) * (w : ℝ) ^ 2) := by
        rw [Real.exp_neg, Real.exp_add, show 3 * L = ((3 : ℕ) : ℝ) * L by norm_num, Real.exp_nat_mul,
          show 2 * Real.log ((w : ℝ) / (s : ℝ)) = ((2 : ℕ) : ℝ) * Real.log ((w : ℝ) / (s : ℝ)) by norm_num,
          Real.exp_nat_mul, Real.exp_log hs_pos, Real.exp_log (div_pos hw_pos hs_pos), inv_eq_one_div]
        field_simp [ne_of_gt hs_pos, ne_of_gt hw_pos]
      linarith
    have hfinal : (1 + (s : ℝ) / g) * Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) ≤ 1/2 := by
      calc (1 + (s : ℝ) / g) * Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ))))
          ≤ (1 + (w : ℝ) * (s : ℝ)) * (1 / ((s : ℝ) * (w : ℝ) ^ 2)) :=
            mul_le_mul hpref hexp_le (Real.exp_pos _).le (by positivity)
        _ ≤ 1/2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            have hws : 1 ≤ (w : ℝ) * (s : ℝ) := by nlinarith
            have hw4 : (4:ℝ) ≤ w := by linarith
            linarith [mul_le_mul_of_nonneg_right hw4
              (show 0 ≤ (w:ℝ)*(s:ℝ) by positivity)]
    exact le_trans hch hfinal

/-- Forget the quantitative margin to recover the original comparison. -/
theorem residual_cap_ge_10000 (s : ℕ) (hs : 10000 ≤ s) :
    ResidualCapCertificate s :=
  residualCap_of_stability (by norm_num) (by omega) (residual_stability_ge_10000 s hs)

/-- **Finite-Range Reduction for Uniform Comparison (Paper III):**
Since `s ≤ 3` (`uniform_comparison_clique_le_three`) and `s ≥ 10000` (`residual_cap_ge_10000`)
are both proved unconditionally in Lean 4, the full Uniform Comparison Theorem reduces solely
to the finite range `4 ≤ s ≤ 9999` of residual indices. The hypotheses remain quantified over
all graphs and prefix lengths. -/
theorem uniform_comparison_of_finite_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualCapCertificate s) :
    ∀ (k r s : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + s) :=
  uniform_comparison_of_caps fun s hs4 =>
    if hle : s ≤ 9999 then hfin s hs4 hle else residual_cap_ge_10000 s (by omega)

/-- **Finite-Range Reduction for Universal Clique Collapse (`M(Γ) = M_{ω(Γ)}`):** -/
theorem universal_clique_collapse_of_finite_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualCapCertificate s)
    {n w : ℕ} {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w) :
    M_graph Γ = Mk_val w :=
  universal_clique_collapse_of_caps
    (fun s hs4 => if hle : s ≤ 9999 then hfin s hs4 hle else residual_cap_ge_10000 s (by omega))
    hΓ hcl hex

/-- **Finite-Range Reduction for Universal `STAB(Γ)` Membership:** -/
theorem universal_stab_membership_of_finite_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualCapCertificate s)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    {F : L2Simplex (n + 1)} (hF : F ≠ 0) :
    (fun i : Fin (n + 1) => J_func i F / (Mk_val w * ‖F‖ ^ 2)) ∈ STAB Γ :=
  universal_stab_membership_of_caps
    (fun s hs4 => if hle : s ≤ 9999 then hfin s hs4 hle else residual_cap_ge_10000 s (by omega))
    hw hΓ hcl hF

/-! ### Section 4: Uniform Quantitative Stability & Complete Characterization of All Maximizers -/

/-- Convexity along `[a₀, 1]` for the stability complementary block:
if `M(a₀, (1 - a₀) * C) ≤ 1 - κ * (1 - a₀)`, then `M(a, (1 - a) * C) ≤ 1 - κ * (1 - a)`
for every `a ∈ [a₀, 1]`. -/
lemma complementary_block_stability {a₀ a C κ : ℝ} (ha_ge : a₀ ≤ a) (ha1 : a ≤ 1)
    (hend : M_var ![a₀, (1 - a₀) * C] ≤ 1 - κ * (1 - a₀)) :
    M_var ![a, (1 - a) * C] ≤ 1 - κ * (1 - a) := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
  · have heq : ![(1 : ℝ), (1 - 1) * C] = Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (1 : ℝ)) 0 := by
      ext i; fin_cases i
      · simp
      · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; simp
    rw [heq, M_var_snoc_zero (fun _ => zero_le_one), M1_eq_one]; ring_nf; exact le_rfl
  · have h1ma0 : 0 < 1 - a₀ := by linarith
    let t : ℝ := (a - a₀) / (1 - a₀)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h1ma0.le
    have ht1 : t ≤ 1 := (div_le_one h1ma0).mpr (by linarith)
    have hcomb : ![a, (1 - a) * C] = (1 - t) • ![a₀, (1 - a₀) * C] + t • ![(1 : ℝ), 0] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt h1ma0]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt h1ma0]; ring
    have h10 : M_var ![(1 : ℝ), 0] = 1 := by
      have heq : ![(1 : ℝ), 0] = Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (1 : ℝ)) 0 := by
        ext i; fin_cases i
        · simp
        · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; rfl
      rw [heq, M_var_snoc_zero (fun _ => zero_le_one), M1_eq_one]
    change M_var_any ![a, (1 - a) * C] ≤ 1 - κ * (1 - a)
    rw [hcomb]
    have hconv := M_var_any_convex (u := ![a₀, (1 - a₀) * C]) (v := ![(1 : ℝ), 0]) ht0 ht1
    change M_var_any ((1 - t) • ![a₀, (1 - a₀) * C] + t • ![(1 : ℝ), 0]) ≤
      (1 - t) * M_var ![a₀, (1 - a₀) * C] + t * M_var ![(1 : ℝ), 0] at hconv
    rw [h10] at hconv
    have hlin : (1 - t) * (1 - κ * (1 - a₀)) + t * 1 = 1 - κ * (1 - a) := by
      dsimp only [t]; field_simp [ne_of_gt h1ma0]; ring
    have hle := add_le_add_right (mul_le_mul_of_nonneg_left hend (sub_nonneg.mpr ht1)) (t * 1)
    linarith

/-- **Unconditional `s = 1` Stability Certificate** (blueprint line 3332):
For `s = 1`, `ResidualStabilityCert (1 / 10^6) 1` holds unconditionally! -/
theorem residual_stability_one : ResidualStabilityCert (1 / 10 ^ 6 : ℝ) 1 := by
  refine ⟨1 / 2, by norm_num, by norm_num, ?_, ?_⟩
  · -- `M_var ![1/2, 1/2] = (1/2) * M_2 ≤ log 2 < 7/10 < 1 - 10^{-6}/2`!
    have heq : ![(1 / 2 : ℝ), (1 - 1 / 2) * Mk_val 1] = (1 / 2 : ℝ) • (fun _ : Fin 2 => (1 : ℝ)) := by
      ext i; fin_cases i <;> simp [Mk_val_one]; norm_num
    rw [heq, M_var_smul (by norm_num)]
    have h2 := Mk_le_k_log_k_div 0; norm_num at h2
    linarith [log_two_lt]
  · -- When `ω(Γ) ≤ 1` (`Γ` has no edges), `∑ u_i ≤ 1`, and `∀ i, u_i ≤ 1/2`,
    -- `M(u) ≤ M_2 / 2 < 7 / 10` (by `M(u) ≤ max (u_i) * ...` — even simpler: fiber bound with `s_i = u_i`? No,
    -- `∑ u_i ≤ 1` and `u_i ≤ 1/2` gives `M(u) ≤ M_2 / 2`: split into two blocks? Even simpler:
    -- `M_var_any u ≤ 7/10`: if `∑ u_i ≤ 7/10`, `M_var_any u ≤ 7/10`; if `∑ u_i > 7/10`, greedy partition into 2 bins each ≤ 3/4?
    -- Actually `bin_pack_two_of_sum_lt`! Wait: `∑ u_i ≤ 1 < 7/4` and `∀ i, u_i ≤ 1/2`, so ANY greedy partition
    -- into 2 bins puts `≤ 1` total into 2 bins; even simpler, for ANY `u_i ∈ [0, 1/2]` with `∑ u_i ≤ 1`:
    -- take `s_i = (9/10) * u_i`! No, `u_i * log(1 / s_i) / (1 - s_i)` blows up as `u_i → 0`!
    -- Use the exact convex-hull argument from blueprint line 3332: wait — we can prove `M_var_any u ≤ 9/10`
    -- by strong induction on `k` using `block_compression_any`! If `∑ u_i ≤ 9/10`, `M_var_any u ≤ ∑ u_i ≤ 9/10`;
    -- otherwise pick a minimal subset `S` with `∑_{i ∈ S} u_i ≥ 1/3` (since each `u_i ≤ 1/2`, `1/3 ≤ ∑_S ≤ 5/6` and `∑_{Sᶜ} ≤ 2/3`!),
    -- compress `S` to `≤ 5/6` and `Sᶜ` to `≤ 2/3`: `M(u) ≤ M(5/6, 2/3)`!Wait: `M(5/6, 2/3) ≤ 5/6 * M_2` is > 1!
    -- Even better: `1/4 ≤ ∑_S ≤ 3/4`? No, take `1/3 ≤ ∑_S ≤ 1/2`? If `∑_S > 1/2`, drop the last element `v`:
    -- then `∑_{S \ {v}} < 1/2` and `u_v ≤ 1/2`, so `M(u) ≤ M(1/2, 1/2, 1/2) = M_3 / 2 < (3/4) log 3 < 33/40 = 0.825 < 1 - 10^{-6}`!!
    intro r k Γ hΓ hcl u hu hcap
    have hind : IsIndep Γ Finset.univ := by
      intro x _ y _ hadj
      have hne : x ≠ y := fun h => hΓ.2 x (h ▸ hadj)
      have hcl2 : FinsetIsClique Γ.adj {x, y} := by
        intro a ha b hb hab; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hΓ.1 _ _ hadj
        · exact (hab rfl).elim
      have hle := hcl {x, y} hcl2; rw [Finset.card_pair hne] at hle; omega
    have hsum_le : ∑ i : Fin k, u i ≤ 1 := hu.2 Finset.univ hind
    -- Partition `Finset.univ` into 3 blocks each of sum `≤ 1/2`!
    -- Greedy: take a maximal subset `S` with `∑_{i ∈ S} u i ≤ 1/2`.
    -- If `Sᶜ` is empty, done (`∑_S ≤ 1/2`). Otherwise pick `v ∈ Sᶜ`; then `∑_S + u v > 1/2`,
    -- so `∑_{Sᶜ \ {v}} = ∑_univ - (∑_S + u v) < 1 - 1/2 = 1/2`!
    -- Thus `S`, `{v}`, `Sᶜ \ {v}` are 3 disjoint blocks, EACH with sum `≤ 1/2`!
    have hMu_le : M_var_any u ≤ 33 / 40 := by
      have hex_max : ∃ S : Finset (Fin k), ∑ i ∈ S, u i ≤ 1 / 2 ∧
          ∀ v ∉ S, (1 / 2 : ℝ) < (∑ i ∈ S, u i) + u v := by
        let fam := (Finset.univ : Finset (Finset (Fin k))).filter (fun S => ∑ i ∈ S, u i ≤ 1 / 2)
        have hfam_ne : fam.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        obtain ⟨S, hSm, hSmax⟩ := Finset.exists_max_image fam (fun S => S.card) hfam_ne
        refine ⟨S, (Finset.mem_filter.mp hSm).2, fun v hv => ?_⟩
        by_contra hle; push Not at hle
        have hins_mem : insert v S ∈ fam := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [Finset.sum_insert hv]; linarith⟩
        have hc := hSmax (insert v S) hins_mem
        rw [Finset.card_insert_of_notMem hv] at hc; omega
      obtain ⟨S, hS_le, hS_max⟩ := hex_max
      by_cases hSc : Sᶜ = ∅
      · have hSu : S = Finset.univ := by
          ext i; simp only [Finset.mem_univ, iff_true]
          by_contra hi; exact Finset.notMem_empty i (hSc ▸ Finset.mem_compl.mpr hi)
        rw [hSu] at hS_le
        exact le_trans (M_var_any_le_sum hu.1) (by linarith)
      · obtain ⟨v, hvSc⟩ := Finset.nonempty_iff_ne_empty.mpr hSc
        have hvS : v ∉ S := Finset.mem_compl.mp hvSc
        let bin : Fin k → Fin 3 := fun i => if i ∈ S then 0 else if i = v then 1 else 2
        have hbin : ∀ b : Fin 3, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ 1 / 2 := by
          intro b
          refine le_trans (M_var_any_le_sum (fun _ => hu.1 _)) ?_
          have hsum_eq : ∀ T : Finset (Fin k), ∑ a : Fin T.card, restrictWeight u T a = ∑ i ∈ T, u i := fun T =>
            Finset.sum_bij (fun a _ => (T.equivFin.symm a).1) (fun a _ => (T.equivFin.symm a).2)
              (fun _ _ _ _ h => T.equivFin.symm.injective (Subtype.ext h))
              (fun i hi => ⟨T.equivFin ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
          rw [hsum_eq]
          fin_cases b
          · change ∑ i ∈ Finset.univ.filter (fun i : Fin k => bin i = 0), u i ≤ 1 / 2
            have hflt : Finset.univ.filter (fun i : Fin k => bin i = 0) = S := by
              ext i; simp only [bin, Finset.mem_filter, Finset.mem_univ, true_and]
              by_cases h1 : i ∈ S
              · simp [h1]
              · by_cases h2 : i = v <;> simp [h1, h2]
            rw [hflt]; exact hS_le
          · change ∑ i ∈ Finset.univ.filter (fun i : Fin k => bin i = 1), u i ≤ 1 / 2
            have hflt : Finset.univ.filter (fun i : Fin k => bin i = 1) = {v} := by
              ext i; simp only [bin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              by_cases h1 : i ∈ S
              · simp [h1, show i ≠ v from fun h => hvS (h ▸ h1)]
              · by_cases h2 : i = v <;> simp [h1, h2, hvS]
            rw [hflt, Finset.sum_singleton]; exact hcap v
          · change ∑ i ∈ Finset.univ.filter (fun i : Fin k => bin i = 2), u i ≤ 1 / 2
            have hflt : Finset.univ.filter (fun i : Fin k => bin i = 2) = (insert v S)ᶜ := by
              ext i; simp only [bin, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_insert]
              by_cases h1 : i ∈ S
              · simp [h1]
              · by_cases h2 : i = v <;> simp [h1, h2, hvS]
            rw [hflt]
            have htot := Finset.sum_add_sum_compl (insert v S) u
            rw [Finset.sum_insert hvS] at htot
            have hgt := hS_max v hvS
            linarith
        have hcomp := M_var_any_compress_partition_gen (r := 0) (v := Fin.elim0) (fun j => j.elim0)
          hu.1 bin (c := fun _ => 1 / 2) (fun _ => by norm_num) hbin
        rw [M_var_any_append_zero_left hu.1, M_var_any_append_zero_left (fun _ => by norm_num)] at hcomp
        have hM3 : M_var_any (fun _ : Fin 3 => (1 / 2 : ℝ)) ≤ 33 / 40 := by
          have hsm : (fun _ : Fin 3 => (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (fun _ : Fin 3 => (1 : ℝ)) := by ext; simp
          rw [hsm, M_var_any_smul (by norm_num)]
          have h3 := Mk_le_k_log_k_div 1; norm_num at h3
          change (1 / 2 : ℝ) * M_var (fun _ : Fin 3 => (1 : ℝ)) ≤ 33 / 40
          linarith [log_three_lt]
        exact le_trans hcomp hM3
    -- Compress `u` to `33/40` in `M(1^r, u)` and interpolate between `0` and `1`!
    have hcomp := block_compression_any (v := fun _ : Fin r => (1 : ℝ)) (fun _ => zero_le_one) hu.1
    have hmono : M_var_any (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (M_var_any u)) ≤
        M_var_any (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (33 / 40)) :=
      M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
          (fun _ => by rw [Fin.snoc_castSucc]; exact zero_le_one) l)
        (fun l => Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hMu_le)
          (fun _ => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]) l)
    have hconv : M_var_any (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (33 / 40)) ≤
        (7 / 40 : ℝ) * Mk_val r + (33 / 40 : ℝ) * Mk_val (r + 1) := by
      let u0 : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) 0
      let u1 : Fin (r + 1) → ℝ := fun _ => 1
      have heq : Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (33 / 40) =
          (1 - (33 / 40 : ℝ)) • u0 + (33 / 40 : ℝ) • u1 := by
        ext l; refine Fin.lastCases (by simp [u0, u1]) (fun _ => by simp [u0, u1]) l
      rw [heq]
      have h1 := M_var_any_convex (u := u0) (v := u1) (t := 33 / 40) (by norm_num) (by norm_num)
      have hu0 : M_var_any u0 = Mk_val r := by rw [M_var_any_snoc_zero (fun _ => zero_le_one), M_var_any_ones]
      have hu1 : M_var_any u1 = Mk_val (r + 1) := M_var_any_ones (r + 1)
      rw [hu0, hu1] at h1; linarith
    have hinc : 0 ≤ Mk_val (r + 1) - Mk_val r := sub_nonneg.mpr (Mk_val_mono (by omega))
    have hsub1 : r + 1 - 1 = r := by omega
    rw [hsub1]
    nlinarith

/-- Prefix-dependent stability, needed when r+s switches the numerical regime. -/
def ResidualStabilityAt (κ : ℝ) (s r : ℕ) : Prop :=
  ∃ cap : ℝ, 0 ≤ cap ∧ cap < 1 ∧
    M_var ![cap, (1-cap)*Mk_val s] ≤ 1 - κ*(1-cap) ∧
    ∀ (k : ℕ) (Γ : FinGraph k), IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
      ∀ u : Fin k → ℝ, u ∈ DetectorPolytope Γ → (∀ i, u i ≤ cap) →
        M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤
          Mk_val (r+s) - κ*(Mk_val (r+s)-Mk_val (r+s-1))

lemma ResidualStabilityCert.atPrefix {κ : ℝ} {s : ℕ} (h : ResidualStabilityCert κ s) (r : ℕ) :
    ResidualStabilityAt κ s r := by
  obtain ⟨a, ha, ha', hm, hsub⟩ := h
  exact ⟨a, ha, ha', hm, hsub r⟩

lemma ResidualStabilityAt.toCap {κ : ℝ} {s r : ℕ} (h : ResidualStabilityAt κ s r)
    (hκ : 0 ≤ κ) : ResidualCapAt s r := by
  obtain ⟨a, ha, ha', hm, hsub⟩ := h
  refine ⟨a, ha, ha', hm.trans (sub_le_self _ (mul_nonneg hκ (by linarith))), ?_⟩
  intro k Γ hΓ hcl u hu hmax
  exact (hsub k Γ hΓ hcl u hu hmax).trans
    (sub_le_self _ (mul_nonneg hκ (sub_nonneg.mpr (Mk_val_mono (by omega)))))

/-- **Uniform Quantitative Stability Theorem (Paper III, Theorem "Uniform stability and all maximizing detectors"):**
Given `ResidualStabilityCert κ s` for all `s ≥ 1` (`0 < κ ≤ 1`), for EVERY `r : ℕ`, `s ≥ 1`,
every finite simple graph `Γ` on `Fin k` with `CliqueBound Γ.adj s`, every `u ∈ DetectorPolytope Γ`,
and every threshold `t ∈ [0, 1]` such that `# {i | t < u i} < s` (equivalently `u_{(s)} ≤ t`),
`M_{r+s} - M(1^r, u) ≥ κ * (M_{r+s} - M_{r+s-1}) * (1 - t)`. -/
theorem uniform_stability_of_prefix_certs {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ∀ r, ResidualStabilityAt κ s r) :
    ∀ (s k r : ℕ), 1 ≤ s → ∀ {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      (Finset.univ.filter (fun i : Fin k => t < u i)).card < s →
      κ * (Mk_val (r + s) - Mk_val (r + s - 1)) * (1 - t) ≤
        Mk_val (r + s) - M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) := by
  classical
  have hcomp_all : ∀ (k r s : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
      ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
        M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + s) :=
    uniform_comparison_of_prefix_caps fun s hs4 r => (hcerts s (by omega) r).toCap hκ0
  intro s
  induction s with
  | zero => intro _ _ hs; omega
  | succ s' ih =>
    intro k r _ Γ hΓ hcl u hu t ht0 ht1 hcnt
    set s := s' + 1
    set w := r + s
    have hΔ_nn : 0 ≤ Mk_val w - Mk_val (w - 1) := sub_nonneg.mpr (Mk_val_mono (by omega))
    obtain ⟨a₀, ha₀0, ha₀1, hcomp_end, hsub_cap⟩ := hcerts s (by omega) r
    -- Case 1: `∀ i, u i ≤ a₀` -> sub-cap margin directly gives `κ * ΔM_w ≥ κ * ΔM_w * (1 - t)`!
    by_cases hall : ∀ i : Fin k, u i ≤ a₀
    · have h1 := hsub_cap k Γ hΓ hcl u hu hall
      have h2 : κ * (Mk_val w - Mk_val (w - 1)) * (1 - t) ≤ κ * (Mk_val w - Mk_val (w - 1)) := by
        nlinarith [mul_nonneg hκ0 hΔ_nn]
      linarith
    -- Case 2: some vertex has `u v > a₀`; choose a MAXIMUM-weight vertex `v`!
    push Not at hall
    obtain ⟨v0, hv0_gt⟩ := hall
    have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨v0, Finset.mem_univ v0⟩
    obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image Finset.univ u hk_ne
    have hv_gt : a₀ < u v := lt_of_lt_of_le hv0_gt (hv_max v0 (Finset.mem_univ v0))
    have hv_le1 : u v ≤ 1 := by
      have := hu.2 {v} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
      simpa using this
    let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
    let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
    have hNc : Nᶜ = insert v B := by
      ext x; simp only [N, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hxv : x = v
      · subst hxv; simp [hΓ.2 x]
      · simp [hxv]
    have hvB : v ∉ B := by simp [B]
    -- Bound `M(u|_B) ≤ (1 - u v) * Mk_val s` via `hcomp_all`!
    have hMB : M_var_any (restrictWeight u B) ≤ (1 - u v) * Mk_val s := by
      rcases eq_or_lt_of_le hv_le1 with hveq | hvlt
      · have hB0 : restrictWeight u B = fun _ => 0 := by
          ext a; simp only [restrictWeight]
          have hmem := (Finset.mem_filter.mp (B.equivFin.symm a).2).2
          have hind : IsIndep Γ {v, (B.equivFin.symm a).1} := by
            intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact hΓ.2 _
            · exact hmem.2
            · exact fun h => hmem.2 (hΓ.1 _ _ h)
            · exact hΓ.2 _
          have hsum := hu.2 _ hind
          rw [Finset.sum_pair hmem.1.symm] at hsum; linarith [hu.1 (B.equivFin.symm a).1]
        rw [hB0, M_var_any_zero, hveq]; ring_nf; exact le_rfl
      · have h1 := hcomp_all B.card 0 s (restrictGraph_simple hΓ B) (restrictGraph_cliqueBound hcl B)
          (nonneighbors_scaled_detector hΓ hu v hvlt)
        rw [M_var_any_append_zero_left (u := (1 - u v)⁻¹ • restrictWeight u B)
            (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _)),
          M_var_any_smul (inv_nonneg.mpr (sub_pos.mpr hvlt).le), zero_add] at h1
        exact (inv_mul_le_iff₀ (sub_pos.mpr hvlt)).mp h1
    -- Compress `Nᶜ` to `c := 1 - κ * (1 - u v)`!
    let c : ℝ := 1 - κ * (1 - u v)
    have hc0 : 0 ≤ c := by dsimp only [c]; nlinarith
    have hc1 : c ≤ 1 := by dsimp only [c]; nlinarith
    have hMNc : M_var_any (restrictWeight u Nᶜ) ≤ c :=
      le_trans (M_var_any_insert_subset_le hu.1 hNc hvB hMB)
        (complementary_block_stability (le_of_lt hv_gt) hv_le1 hcomp_end)
    -- Step A: Compress `Nᶜ` to `c` inside `M(1^r, u)` and interpolate `c` between `0` and `1`!
    have hstep_c : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤
        (1 - c) * M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) +
        c * M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) := by
      -- Split `u` into `N` and `Nᶜ`
      have hrew : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) =
          M_var_any (Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (restrictWeight u Nᶜ)) := by
        let e0 : Fin k ≃ Fin (N.card + Nᶜ.card) :=
          { toFun := fun i =>
              if hi : i ∈ N then Fin.castAdd Nᶜ.card (N.equivFin ⟨i, hi⟩)
              else Fin.natAdd N.card (Nᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩)
            invFun := fun l =>
              Fin.addCases (fun a => (N.equivFin.symm a).1) (fun b => (Nᶜ.equivFin.symm b).1) l
            left_inv := fun i => by dsimp only; split_ifs <;> simp
            right_inv := fun l => by
              refine Fin.addCases (fun a => by simp [(N.equivFin.symm a).2]) (fun b => ?_) l
              have hm : (Nᶜ.equivFin.symm b).1 ∉ N := Finset.mem_compl.mp (Nᶜ.equivFin.symm b).2
              simp [hm] }
        let e : Fin (r + k) ≃ Fin ((r + N.card) + Nᶜ.card) :=
          { toFun := fun l =>
              Fin.addCases (fun j => Fin.castAdd Nᶜ.card (Fin.castAdd N.card j))
                (fun i => Fin.addCases (fun a => Fin.castAdd Nᶜ.card (Fin.natAdd r a))
                  (fun b => Fin.natAdd (r + N.card) b) (e0 i)) l
            invFun := fun l =>
              Fin.addCases (fun m => Fin.addCases (fun j => Fin.castAdd k j)
                  (fun a => Fin.natAdd r (e0.symm (Fin.castAdd Nᶜ.card a))) m)
                (fun b => Fin.natAdd r (e0.symm (Fin.natAdd N.card b))) l
            left_inv := fun l => by
              refine Fin.addCases (fun j => by simp) (fun i => ?_) l
              simp only [Fin.addCases_right]
              by_cases hi : i ∈ N <;> simp [e0, hi]
            right_inv := fun l => by
              refine Fin.addCases (fun m => Fin.addCases (fun _ => by simp) (fun _ => by simp) m) (fun _ => by simp) l }
        have h1 := M_var_any_congr_equiv e
          (u := Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (restrictWeight u Nᶜ))
          (fun l => Fin.addCases (fun m => by
            rw [Fin.append_left]
            exact Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
              (fun _ => by rw [Fin.append_right]; exact hu.1 _) m)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]; congr 1; ext l
        refine Fin.addCases (fun j => by simp [e, Fin.append_left]) (fun i => ?_) l
        simp only [Function.comp_apply, Fin.append_right, e]
        by_cases hi : i ∈ N
        · simp [e0, hi, Fin.append_left, Fin.append_right, restrictWeight]
        · simp [e0, hi, Fin.append_right, restrictWeight]
      rw [hrew]
      have hcomp := block_compression_any
        (v := Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N))
        (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
          (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        (b := restrictWeight u Nᶜ) (fun _ => hu.1 _)
      have hmono := M_var_any_mono
        (u := Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (M_var_any (restrictWeight u Nᶜ)))
        (v := Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) c)
        (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
          (fun j => by
            rw [Fin.snoc_castSucc]
            exact Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
              (fun _ => by rw [Fin.append_right]; exact hu.1 _) j) l)
        (fun l => Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hMNc)
          (fun _ => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]) l)
      -- Convexity: `snoc (1^r, u_N) c = (1 - c) • snoc (1^r, u_N) 0 + c • snoc (1^r, u_N) 1`!
      let u0 := Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) 0
      let u1 := Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) 1
      have hcomb : Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) c =
          (1 - c) • u0 + c • u1 := by
        ext l; refine Fin.lastCases (by simp [u0, u1]) (fun _ => by simp [u0, u1]; ring) l
      have hconv := M_var_any_convex (u := u0) (v := u1) hc0 hc1
      rw [← hcomb] at hconv
      have hu0 : M_var_any u0 = M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) :=
        M_var_any_snoc_zero fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
          (fun _ => by rw [Fin.append_right]; exact hu.1 _) l
      have hu1 : M_var_any u1 = M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) := by
        let e : Fin ((r + N.card) + 1) ≃ Fin ((r + 1) + N.card) := snocAppendEquiv r N.card
        have h1 := M_var_any_congr_equiv e
          (u := Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N))
          (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]; congr 1; ext l
        simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk, u1]
        refine Fin.lastCases (by simp [show ¬ (r + N.card < r) by omega, Fin.append_left]) (fun j => ?_) l
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun b => by simp [ne_of_lt b.isLt, Fin.append_right]) j
      rw [hu0, hu1] at hconv
      exact le_trans hcomp (le_trans hmono hconv)
    -- Step B: By `hcomp_all`, `M(1^r, u_N) ≤ M_{w - 1}` and `M(1^{r+1}, u_N) ≤ M_w`!
    have hN_cl : CliqueBound (restrictGraph Γ N).adj s' := neighborhood_cliqueBound hΓ hcl v
    have hM0_le : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) ≤ Mk_val (w - 1) := by
      have h := hcomp_all N.card r s' (restrictGraph_simple hΓ N) hN_cl (restrictWeight_mem_detector hu N)
      rw [show r + s' = w - 1 by omega] at h; exact h
    have hM1_le : M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) ≤ Mk_val w := by
      have h := hcomp_all N.card (r + 1) s' (restrictGraph_simple hΓ N) hN_cl (restrictWeight_mem_detector hu N)
      rw [show r + 1 + s' = w by omega] at h; exact h
    -- Immediate loss from vertex `v`: `M_w - M(1^r, u) ≥ (1 - c) * ΔM_w = κ * ΔM_w * (1 - u v)`!
    have hloss_v : κ * (Mk_val w - Mk_val (w - 1)) * (1 - u v) ≤
        Mk_val w - M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) := by
      have h1 : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ (1 - c) * Mk_val (w - 1) + c * Mk_val w :=
        le_trans hstep_c (add_le_add (mul_le_mul_of_nonneg_left hM0_le (by linarith))
          (mul_le_mul_of_nonneg_left hM1_le hc0))
      dsimp only [c] at h1; linarith
    -- If `u v ≤ t`, we are IMMEDIATELY DONE!
    by_cases hvt : u v ≤ t
    · have : κ * (Mk_val w - Mk_val (w - 1)) * (1 - t) ≤ κ * (Mk_val w - Mk_val (w - 1)) * (1 - u v) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hκ0 hΔ_nn)
      linarith
    -- Otherwise `t < u v`! Then `s' ≥ 1` (since `v ∈ {i | t < u i}` so `1 ≤ card < s' + 1`)
    -- AND `M(1^r, u) ≤ M(1^{r+1}, u_N)`, AND `# {a ∈ Fin N.card | t < u_N a} < s'` (since `v ∉ N`)!
    push Not at hvt
    have hv_in : v ∈ Finset.univ.filter (fun i : Fin k => t < u i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvt⟩
    have hs'_pos : 1 ≤ s' := by
      have h1 : 1 ≤ (Finset.univ.filter (fun i : Fin k => t < u i)).card := Finset.card_pos.mpr ⟨v, hv_in⟩
      omega
    have hM_le_next : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤
        M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) := by
      have hmono_r : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) ≤
          M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) := by
        rw [← M_var_any_snoc_zero (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
          (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)]
        let e : Fin ((r + N.card) + 1) ≃ Fin ((r + 1) + N.card) := snocAppendEquiv r N.card
        have h1 := M_var_any_congr_equiv e
          (u := Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N))
          (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]
        refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last])
          (fun j => by
            rw [Fin.snoc_castSucc]
            exact Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
              (fun _ => by rw [Fin.append_right]; exact hu.1 _) j) l) fun l => ?_
        simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
        refine Fin.lastCases (by simp [show ¬ (r + N.card < r) by omega, Fin.append_left]) (fun j => ?_) l
        rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun b => by simp [ne_of_lt b.isLt, Fin.append_right]) j
      nlinarith
    have hcnt_N : (Finset.univ.filter (fun a : Fin N.card => t < restrictWeight u N a)).card < s' := by
      let f : Fin N.card → Fin k := fun a => (N.equivFin.symm a).1
      have hsub : (Finset.univ.filter (fun a : Fin N.card => t < restrictWeight u N a)).image f ⊆
          (Finset.univ.filter (fun i : Fin k => t < u i)).erase v := by
        intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        have hne : (N.equivFin.symm a).1 ≠ v := fun h => hΓ.2 v (h ▸ (Finset.mem_filter.mp (N.equivFin.symm a).2).2)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩⟩
      have hcard_img : ((Finset.univ.filter (fun a : Fin N.card => t < restrictWeight u N a)).image f).card =
          (Finset.univ.filter (fun a : Fin N.card => t < restrictWeight u N a)).card :=
        Finset.card_image_of_injective _ fun _ _ h => N.equivFin.symm.injective (Subtype.ext h)
      have hle := Finset.card_le_card hsub
      rw [hcard_img, Finset.card_erase_of_mem hv_in] at hle
      omega
    have hih := ih N.card (r + 1) hs'_pos (restrictGraph_simple hΓ N) hN_cl
      (restrictWeight_mem_detector hu N) ht0 ht1 hcnt_N
    rw [show (r + 1) + s' = w by omega] at hih
    linarith

/-- **Quantitative `ℓ^∞`-Distance to Maximum Cliques & Exact Maximizer Characterization (Paper III):**
If `Γ` is a simple graph on `Fin (n + 1)` with clique number `w ≥ 1` (`CliqueBound Γ.adj w` and
containing a `w`-clique), and `u ∈ DetectorPolytope Γ` satisfies the stability bound with `κ > 0`,
then there exists a maximum `w`-clique `C` of `Γ` such that for every vertex `i`:
`|u i - indVec C i| ≤ 2 * (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1)))`. -/
theorem maximizer_distance_of_prefix_certs {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ∀ r, ResidualStabilityAt κ s r)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    ∃ C : Finset (Fin (n + 1)), IsClique Γ C ∧ C.card = w ∧
      ∀ i : Fin (n + 1), |u i - indVec C i| ≤
        2 * (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1))) := by
  classical
  have hΔ_pos : 0 < Mk_val w - Mk_val (w - 1) := sub_pos.mpr (Mk_val_strict_mono (by omega))
  have hden_pos : 0 < κ * (Mk_val w - Mk_val (w - 1)) := mul_pos hκ0 hΔ_pos
  have hu_le1 : ∀ i : Fin (n + 1), u i ≤ 1 := fun i => by
    have := hu.2 {i} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
    simpa using this
  let H : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => (1 / 2 : ℝ) < u i)
  -- `H` is a clique, so `H.card ≤ w`!
  have hH_cl : IsClique Γ H := fun x hx y hy hxy => by
    have hux := (Finset.mem_filter.mp hx).2
    have huy := (Finset.mem_filter.mp hy).2
    by_contra hnadj
    have hind : IsIndep Γ {x, y} := by
      intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hΓ.2 _
      · exact hnadj
      · exact fun h => hnadj (hΓ.1 _ _ h)
      · exact hΓ.2 _
    have hsum := hu.2 {x, y} hind
    rw [Finset.sum_pair hxy] at hsum; linarith
  have hH_le : H.card ≤ w := hcl H hH_cl
  by_cases hH_eq : H.card = w
  · -- Case 1: `|H| = w`, so `H` IS a maximum `w`-clique! Let `m = min_{i ∈ H} u i > 1/2`.
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v0, hv0, hv0_min⟩ := Finset.exists_min_image H u hH_ne
    let m : ℝ := u v0
    have hm_gt : (1 / 2 : ℝ) < m := (Finset.mem_filter.mp hv0).2
    have hm_le1 : m ≤ 1 := hu_le1 v0
    -- Every vertex outside `H` has a nonneighbor in `H`, so `u i ≤ 1 - m`!
    have hout_le : ∀ i ∉ H, u i ≤ 1 - m := fun i hi => by
      have hex_non : ∃ x ∈ H, ¬ Γ.adj i x := by
        by_contra hall; push Not at hall
        have hins_cl : FinsetIsClique Γ.adj (insert i H) := by
          intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hall b hb'
          · exact hΓ.1 _ _ (hall a ha')
          · exact hH_cl a ha' b hb' hab
        have hle := hcl (insert i H) hins_cl
        rw [Finset.card_insert_of_notMem hi, hH_eq] at hle; omega
      obtain ⟨x, hxH, hnadj⟩ := hex_non
      have hne : i ≠ x := fun h => hi (h ▸ hxH)
      have hind : IsIndep Γ {i, x} := by
        intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact hΓ.2 _
        · exact hnadj
        · exact fun h => hnadj (hΓ.1 _ _ h)
        · exact hΓ.2 _
      have hsum := hu.2 {i, x} hind
      rw [Finset.sum_pair hne] at hsum
      linarith [hv0_min x hxH]
    -- Count `{i | m < u i} ⊆ H.erase v0`, so its card is `< w`!
    have hcnt : (Finset.univ.filter (fun i : Fin (n + 1) => m < u i)).card < w := by
      have hsub : Finset.univ.filter (fun i : Fin (n + 1) => m < u i) ⊆ H.erase v0 := by
        intro i hi
        have hgt := (Finset.mem_filter.mp hi).2
        refine Finset.mem_erase.mpr ⟨fun h => by linarith [show u i = m from congrArg u h],
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_trans hm_gt hgt⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hv0, hH_eq] at hle; omega
    have hstab := uniform_stability_of_prefix_certs hκ0.le hκ1 hcerts w (n + 1) 0 hw hΓ hcl hu
      (by linarith) hm_le1 hcnt
    rw [M_var_any_append_zero_left hu.1, zero_add] at hstab
    refine ⟨H, hH_cl, hH_eq, fun i => ?_⟩
    have hdist_le : 1 - m ≤ (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1))) :=
      (le_div_iff₀' hden_pos).mpr hstab
    have h1m_nn : 0 ≤ 1 - m := by linarith
    have hdist_le2 : 1 - m ≤ 2 * (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1))) := by
      rw [mul_div_assoc]; linarith
    dsimp only [indVec]
    by_cases hiH : i ∈ H
    · simp only [hiH, ↓reduceIte]
      have h1 : m ≤ u i := hv0_min i hiH
      have h2 : u i ≤ 1 := hu_le1 i
      rw [abs_le]; constructor <;> linarith
    · simp only [hiH, ↓reduceIte, sub_zero]
      rw [abs_of_nonneg (hu.1 i)]
      exact le_trans (hout_le i hiH) hdist_le2
  · -- Case 2: `|H| < w`: apply stability with `t = 1 / 2`!
    have hcnt : (Finset.univ.filter (fun i : Fin (n + 1) => (1 / 2 : ℝ) < u i)).card < w := by
      change H.card < w; omega
    have hstab := uniform_stability_of_prefix_certs hκ0.le hκ1 hcerts w (n + 1) 0 hw hΓ hcl hu
      (by norm_num) (by norm_num) hcnt
    rw [M_var_any_append_zero_left hu.1, zero_add] at hstab
    change κ * (Mk_val w - Mk_val (w - 1)) * (1 - 1 / 2) ≤ Mk_val w - M_var u at hstab
    obtain ⟨C, hC_cl, hC_card⟩ := hex
    refine ⟨C, hC_cl, hC_card, fun i => ?_⟩
    have h1_le : (1 : ℝ) ≤ 2 * (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1))) := by
      rw [le_div_iff₀ hden_pos]; linarith
    have hdiff_le1 : |u i - indVec C i| ≤ 1 := by
      dsimp only [indVec]
      split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hu.1 i, hu_le1 i]
    exact le_trans hdiff_le1 h1_le

/-- **Complete Characterization of All Maximizing Detectors (Paper III, Theorem "Uniform stability and all maximizing detectors"):**
For every finite simple graph `Γ` on `Fin (n + 1)` with clique number `w ≥ 1`, a detector `u ∈ DetectorPolytope Γ`
attains `M_var u = Mk_val w` IF AND ONLY IF `u = indVec C` for some maximum `w`-clique `C` of `Γ`! -/
theorem maximizing_detectors_of_prefix_certs {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ∀ r, ResidualStabilityAt κ s r)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var u = Mk_val w ↔ ∃ C : Finset (Fin (n + 1)), IsClique Γ C ∧ C.card = w ∧ u = indVec C := by
  constructor
  · intro hMeq
    obtain ⟨C, hC_cl, hC_card, hdist⟩ := maximizer_distance_of_prefix_certs hκ0 hκ1 hcerts hw hΓ hcl hex hu
    refine ⟨C, hC_cl, hC_card, funext fun i => ?_⟩
    have h0 := hdist i
    rw [hMeq, sub_self, mul_zero, zero_div] at h0
    have habs0 : |u i - indVec C i| = 0 := le_antisymm h0 (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp habs0)
  · rintro ⟨C, _, hC_card, rfl⟩
    change M_var_any (indVec C) = Mk_val w
    rw [M_var_any_split_subset hu.1 C]
    have hCc0 : restrictWeight (indVec C) Cᶜ = fun _ => 0 := by
      ext a; simp only [restrictWeight, indVec]
      have hm : (Cᶜ.equivFin.symm a).1 ∉ C := Finset.mem_compl.mp (Cᶜ.equivFin.symm a).2
      simp [hm]
    have hC1 : restrictWeight (indVec C) C = fun _ => 1 := by
      ext a; simp only [restrictWeight, indVec, (C.equivFin.symm a).2, ↓reduceIte]
    rw [hCc0, hC1, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones, hC_card]

theorem uniform_stability_of_certs {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ResidualStabilityCert κ s) :
    ∀ (s k r : ℕ), 1 ≤ s → ∀ {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
    ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 →
      (Finset.univ.filter (fun i : Fin k => t < u i)).card < s →
      κ * (Mk_val (r + s) - Mk_val (r + s - 1)) * (1 - t) ≤
        Mk_val (r + s) - M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) :=
  uniform_stability_of_prefix_certs hκ0 hκ1 (fun s hs => (hcerts s hs).atPrefix)

theorem maximizer_distance_to_max_clique {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ResidualStabilityCert κ s)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    ∃ C : Finset (Fin (n + 1)), IsClique Γ C ∧ C.card = w ∧
      ∀ i : Fin (n + 1), |u i - indVec C i| ≤
        2 * (Mk_val w - M_var u) / (κ * (Mk_val w - Mk_val (w - 1))) :=
  maximizer_distance_of_prefix_certs hκ0 hκ1 (fun s hs => (hcerts s hs).atPrefix) hw hΓ hcl hex hu

theorem all_maximizing_detectors_eq_max_cliques {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hcerts : ∀ s : ℕ, 1 ≤ s → ResidualStabilityCert κ s)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n + 1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var u = Mk_val w ↔ ∃ C : Finset (Fin (n + 1)), IsClique Γ C ∧ C.card = w ∧ u = indVec C :=
  maximizing_detectors_of_prefix_certs hκ0 hκ1 (fun s hs => (hcerts s hs).atPrefix) hw hΓ hcl hex hu

/-- Only residual indices 2 through 9999 remain in the stability hypothesis.
Each such certificate still quantifies over all prefix lengths and graphs. -/
theorem residual_stability_of_finite_range
    (hfin : ∀ s : ℕ, 2 ≤ s → s ≤ 9999 → ResidualStabilityCert (1 / 10^6) s)
    (s : ℕ) (hs : 1 ≤ s) : ResidualStabilityCert (1 / 10^6) s := by
  by_cases h : s = 1
  · subst s; exact residual_stability_one
  by_cases h' : s ≤ 9999
  · exact hfin s (by omega) h'
  · exact residual_stability_ge_10000 s (by omega)

end MaynardTaoAnalytic
