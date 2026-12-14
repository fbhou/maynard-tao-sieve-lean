module

public import MaynardTaoAnalytic.AppendedWeights

@[expose] public section

/-! Paper IV, pointwise increments. Isolate the analytic one-step estimate
from its Tauberian consequence. The summability input is the actual series
proved by weighted deletion. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Finset
open scoped Classical

/-- A summable nonnegative sequence with at most quadratic-scale upward
steps satisfies (n+2)d(n) → 0. Downward jumps need no control. -/
theorem summable_slow_rise {d : ℕ → ℝ} (hd : ∀ n, 0 ≤ d n) (hs : Summable d)
    {C : ℝ} (hc : 1 ≤ C)
    (hstep : ∀ᶠ n in atTop, d (n+1) - d n ≤ C / ((n:ℝ)+2)^2) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)*d n) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 hstep
  have hc0 : 0 < C := by linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  let e := min ε 1
  have he : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  let a := e/(8*C)
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1/2 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨S, hS⟩ := hs.vanishing (gt_mem_nhds (show 0 < a*e/2 by positivity))
  let M := S.sup id
  refine ⟨2*(B+M+2), ?_⟩
  intro n hn
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg (by positivity) (hd n))]
  let x := (n:ℝ)+2
  have hx : 0 < x := by unfold x; positivity
  let j := ⌊a*x⌋₊
  have hj : (j:ℝ) ≤ a*x := Nat.floor_le (by positivity)
  have hj2 : 2*j ≤ n+2 := by
    have h : (2:ℝ)*j ≤ n+2 := by
      change (2:ℝ)*j ≤ x
      nlinarith
    exact_mod_cast h
  have htail : Disjoint (Finset.Icc (n-j) n) S := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    have hm1 := (Finset.mem_Icc.mp hm).1
    have hm2 : m ≤ M := Finset.le_sup (f := id) hm'
    omega
  have hsmall : ∑ m ∈ Finset.Icc (n-j) n, d m < a*e/2 := hS _ htail
  by_contra! hne
  have hn' : e ≤ x*d n := (min_le_left _ _).trans hne
  have hl (m : ℕ) (hm : m ∈ Finset.Icc (n-j) n) : e/(2*x) ≤ d m := by
    obtain ⟨hm1, hm2⟩ := Finset.mem_Icc.mp hm
    have hdiff (k : ℕ) (hkm : m ≤ k) (hkn : k ≤ n) :
        (d k - d m) * x^2 ≤ ((k:ℝ)-m)*(4*C) := by
      induction k, hkm using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        have h0 : 2*((k:ℝ)+2) ≥ x := by
          have h : n+2 ≤ 2*(k+2) := by omega
          unfold x; exact_mod_cast h
        have h1 : d (k+1) - d k ≤ 4*C/x^2 := by
          refine (hB k (by omega)).trans ?_
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : x^2 ≤ (2*((k:ℝ)+2))^2 := pow_le_pow_left₀ hx.le h0 _
          linarith [mul_le_mul_of_nonneg_left hsq hc0.le]
        rw [le_div_iff₀ (by positivity)] at h1
        rw [Nat.cast_succ]
        linarith [ih (by omega)]
    have hmj : (n:ℝ)-m ≤ j := by
      rw [sub_le_iff_le_add]; exact_mod_cast (by omega : n ≤ j+m)
    have h2 := mul_le_mul_of_nonneg_right (hmj.trans hj) (show 0 ≤ 4*C by positivity)
    have heq : a*x*(4*C) = e*x/2 := by unfold a; field_simp; norm_num
    rw [heq] at h2
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hx
    linarith [hdiff n hm2 le_rfl, mul_le_mul_of_nonneg_right hn' hx.le]
  have hlo := (sum_le_sum hl).trans_lt hsmall
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show n+1-(n-j) = j+1 by omega,
    Nat.cast_succ, ← mul_div_assoc, div_lt_iff₀ (by positivity)] at hlo
  have hj' : a*x < (j:ℝ)+1 := Nat.lt_floor_add_one _
  linarith [mul_lt_mul_of_pos_right hj' he]

noncomputable def adjacentIncrement (n : ℕ) : ℝ := Mk_val (n+2) - Mk_val (n+1)

/-- The remaining hypothesis is the one-step analytic bound, not the
asymptotic result itself. -/
theorem pointwise_increment_of_one_step {C : ℝ} (hc : 1 ≤ C)
    (hstep : ∀ᶠ n : ℕ in atTop, adjacentIncrement n - adjacentIncrement (n+1) ≤ C/((n:ℝ)+2)^2) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2) * adjacentIncrement n) atTop (𝓝 1) := by
  let d := fun n : ℕ => 1/((n:ℝ)+2) - adjacentIncrement n
  have hd (n) : 0 ≤ d n := by
    have h := (Mk_increment_le_inv n).2
    push_cast at h
    exact sub_nonneg.mpr h
  have hs : Summable d := by
    simpa only [d, adjacentIncrement, Mk_val, Nat.cast_add, Nat.cast_ofNat] using
      summable_inv_sub_Mk_increment
  have hδ : ∀ᶠ n in atTop, d (n+1) - d n ≤ C / ((n:ℝ)+2)^2 := by
    filter_upwards [hstep] with n hn
    have h := one_div_le_one_div_of_le (show (0:ℝ) < n+2 by positivity)
      (show (n:ℝ)+2 ≤ (↑(n+1:ℕ):ℝ)+2 by push_cast; linarith)
    unfold d; linarith
  have hl := (summable_slow_rise hd hs hc hδ).const_sub 1
  rw [sub_zero] at hl
  refine hl.congr fun n => ?_
  unfold d
  rw [mul_sub, mul_one_div, div_self (by positivity), sub_sub_cancel]

/-- The leading five-half deficit once the analytic one-step estimate holds. -/
theorem five_halves_deficit_of_one_step {C : ℝ} (hc : 1 ≤ C)
    (hstep : ∀ᶠ n : ℕ in atTop, adjacentIncrement n - adjacentIncrement (n+1) ≤ C/((n:ℝ)+2)^2) :
    Tendsto (fun r : ℕ => (r:ℝ) * (Mk_val (r+2) -
      M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin 5 => (1/2:ℝ)))))
      atTop (𝓝 2) := by
  let V := fun r => M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin 5 => (1/2:ℝ)))
  have herr : Tendsto (fun r : ℕ => (r:ℝ) * (V r - Mk_val r)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun r : ℕ => 5 * exp 1 / ((r:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_ge_atTop 1] with r hr
      exact mul_nonneg (Nat.cast_nonneg _) (five_halves_join_bounds hr).1
    · filter_upwards [eventually_ge_atTop 1] with r hr
      obtain ⟨_, h, h', _⟩ := five_halves_join_bounds hr
      refine (mul_le_mul_of_nonneg_left (h.trans h') (Nat.cast_nonneg r)).trans ?_
      field_simp; linarith [exp_pos 1]
  have hm := pointwise_increment_of_one_step hc hstep
  have hzero : Tendsto adjacentIncrement atTop (𝓝 0) := by
    have h := hm.div_atTop (tendsto_atTop_add_const_right _ (2:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact h.congr fun n => mul_div_cancel_left₀ _ (by positivity)
  have h1 := (hm.sub hzero).add ((hm.comp (tendsto_add_atTop_nat 1)).sub
    ((hzero.comp (tendsto_add_atTop_nat 1)).const_mul 2))
  have h2 := h1.sub (herr.comp (tendsto_add_atTop_nat 1))
  norm_num at h2
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine h2.congr fun n => ?_
  simp only [adjacentIncrement, V, Nat.cast_add, Nat.cast_one]
  ring

end MaynardTaoAnalytic
