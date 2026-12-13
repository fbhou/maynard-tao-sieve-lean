module

public import MaynardTaoAnalytic.RadiusAndIncrementLower
public import MaynardTaoAnalytic.WeightedDeletion
public import MaynardTaoAnalytic.SmoothnessDecrease
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Harmonic Asymptotics, Existence of `lim (M_n - log n)`, and Unconditional Increment Lower Bound

Formalizes the analytic increment and asymptotic theorems of Paper III in Lean 4 + Mathlib4:
1. `M1_eq_one`: `M_1 = 1`.
2. `harmonicSum` inequalities (`log (n + 1) ≤ H_n ≤ 1 + log n`).
3. `summable_inv_sub_Mk_increment`: `∑_{n ≥ 2} (1/n - (M_n - M_{n-1})) < ∞`.
4. `exists_Mk_sub_log_limit`: existence of a finite constant `c ≤ 0` with `M_n - log n → c` and
   exact lower bound `M_n ≥ log n + c` for all `n ≥ 1`.
5. `Mk_increment_lower_bound` (Paper III, eq. (1)):
   `M_n / (exp (M_n + H_n) - 1) ≤ M_{n+1} - M_n` for all `n ≥ 1`, proved directly via the
   radially decreasing positive smooth maximizer from `SmoothnessDecrease`.
6. `Mk_ge_log_sub_seven_tenths` and `g_w_ge_one_div_w`: explicit large-`w` lower bounds
   `M_{w-1} ≥ log w - 7/10` and `(w + 1) * (M_w - M_{w-1}) ≥ 1 / w` for all `w ≥ 10000`.
-/

namespace MaynardTaoAnalytic

open MeasureTheory Set Filter Topology BigOperators
open scoped Classical RealInnerProductSpace

/-! ## Section 1: `M_1 = 1`, Harmonic Sums, and `lim (M_n - log n) = c` -/

/-- Exact value `M_1 = 1` for the one-dimensional unweighted Maynard–Tao constant. -/
theorem M1_eq_one : M_var (fun _ : Fin 1 => (1 : ℝ)) = 1 := by
  have hge : (1 : ℝ) ≤ M_var (fun _ : Fin 1 => (1 : ℝ)) := by
    have h := Mk_ge_two_k_div 0
    norm_num at h
    exact h
  have hle : M_var (fun _ : Fin 1 => (1 : ℝ)) ≤ 1 := by
    rw [M_var_eq_iSup_rayleigh (fun _ => zero_le_one)]
    refine ciSup_le fun f => ?_
    by_cases hf : f = 0
    · subst hf; simp
    · have hI : 0 < ‖f‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf) 2
      rw [div_le_iff₀ hI, one_mul, Fin.sum_univ_one, one_mul]
      have h1 : J_func (0 : Fin 1) f = ⟪f, A_op 0 f⟫ := by
        have h := inner_A_u_self (fun _ : Fin 1 => (1 : ℝ)) f
        simp only [one_mul] at h
        have hA : A_u (fun _ : Fin 1 => (1 : ℝ)) = A_op 0 := by
          unfold A_u; simp
        have hsum1 : ∑ i : Fin 1, J_func i f = J_func 0 f := Fin.sum_univ_one _
        rw [hA, hsum1] at h; exact h.symm
      rw [h1]
      calc ⟪f, A_op 0 f⟫ ≤ ‖f‖ * ‖A_op 0 f‖ := real_inner_le_norm _ _
        _ ≤ ‖f‖ * (‖A_op (0 : Fin 1)‖ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg f)
        _ ≤ ‖f‖ * (1 * ‖f‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (A_op_norm_le_one 0) (norm_nonneg f)) (norm_nonneg f)
        _ = ‖f‖ ^ 2 := by ring
  exact le_antisymm hle hge

/-- The `n`-th harmonic number `H_n = ∑_{j=1}^n 1 / j`. -/
noncomputable def harmonicSum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)

lemma harmonicSum_zero : harmonicSum 0 = 0 := by simp [harmonicSum]

lemma harmonicSum_succ (n : ℕ) :
    harmonicSum (n + 1) = harmonicSum n + 1 / ((n + 1 : ℕ) : ℝ) := by
  simp [harmonicSum, Finset.sum_range_succ]

lemma harmonicSum_nonneg (n : ℕ) : 0 ≤ harmonicSum n :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma inv_succ_le_log_ratio (n : ℕ) :
    (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos h1 h2)
  have hinv : Real.log (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ)) =
      -Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    rw [Real.log_div (ne_of_gt h1) (ne_of_gt h2), Real.log_div (ne_of_gt h2) (ne_of_gt h1)]; ring
  rw [hinv] at hlog
  have hsub : ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) - 1 = -(1 / ((n + 2 : ℕ) : ℝ)) := by
    push_cast; field_simp; ring
  linarith

lemma log_ratio_le_inv (n : ℕ) :
    Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
  have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos h2 h1)
  have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  linarith

lemma harmonicSum_ge_log (n : ℕ) : Real.log ((n + 1 : ℕ) : ℝ) ≤ harmonicSum n := by
  induction n with
  | zero => simp [harmonicSum]
  | succ n ih =>
    rw [harmonicSum_succ]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (Real.log_div (ne_of_gt h2) (ne_of_gt h1)).symm
    linarith [log_ratio_le_inv n]

lemma harmonicSum_le_one_add_log (n : ℕ) :
    harmonicSum (n + 1) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp [harmonicSum]
  | succ n ih =>
    rw [harmonicSum_succ]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (Real.log_div (ne_of_gt h2) (ne_of_gt h1)).symm
    linarith [inv_succ_le_log_ratio n]

/-- **Summability of Increment Defects (Paper III, Weighted Deletion Lemma):**
`∑_{n ≥ 0} (1/(n+2) - (M_{n+2} - M_{n+1})) < ∞`. -/
theorem summable_inv_sub_Mk_increment :
    Summable (fun n : ℕ =>
      (1 : ℝ) / ((n + 2 : ℕ) : ℝ) -
        (M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)))) := by
  refine summable_of_sum_range_le (c := 2) (fun n => sub_nonneg.mpr (Mk_increment_le_inv n).2) fun N => ?_
  have htel : ∑ n ∈ Finset.range N,
      ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) -
        (M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)))) =
      (harmonicSum (N + 1) - 1) - (M_var (fun _ : Fin (N + 1) => (1 : ℝ)) - 1) := by
    induction N with
    | zero => simp [harmonicSum, M1_eq_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, harmonicSum_succ (N + 1)]
      ring
  rw [htel]
  have hH := harmonicSum_le_one_add_log N
  have hM := Mk_ge_log_sub_one N
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log (((N + 1 : ℝ) + 1)) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  linarith

/-- **Existence of the Limiting Constant `c = lim_{n → ∞} (M_n - log n)` (Paper III):**
The sequence `n ↦ M_{n+1} - log (n + 1)` is antitone and bounded below by `-1`, hence converges
to a finite constant `c ≤ 0` with `M_n ≥ log n + c` for every `n ≥ 1`. -/
theorem exists_Mk_sub_log_limit :
    ∃ c : ℝ,
      Tendsto (fun n : ℕ => M_var (fun _ : Fin (n + 1) => (1 : ℝ)) - Real.log ((n + 1 : ℕ) : ℝ))
        atTop (nhds c) ∧
      (∀ n : ℕ, Real.log ((n + 1 : ℕ) : ℝ) + c ≤ M_var (fun _ : Fin (n + 1) => (1 : ℝ))) ∧
      c ≤ 0 := by
  let f : ℕ → ℝ := fun n => M_var (fun _ : Fin (n + 1) => (1 : ℝ)) - Real.log ((n + 1 : ℕ) : ℝ)
  have hanti : Antitone f := antitone_nat_of_succ_le fun n => by
    dsimp only [f]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hdiff : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (Real.log_div (ne_of_gt h2) (ne_of_gt h1)).symm
    linarith [(Mk_increment_le_inv n).2, inv_succ_le_log_ratio n]
  have hbdd : BddBelow (Set.range f) := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only [f]
    have hM := Mk_ge_log_sub_one n
    have hlog : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    linarith
  refine ⟨⨅ n, f n, tendsto_atTop_ciInf hanti hbdd, fun n => ?_, ?_⟩
  · have hle : ⨅ m, f m ≤ f n := ciInf_le hbdd n
    dsimp only [f] at hle; linarith
  · -- Upper bound `f (n + 1) ≤ log (n + 2) / (n + 1) → 0`
    have hup : ∀ n : ℕ, f (n + 1) ≤ Real.log ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun n => by
      dsimp only [f]
      have hfib := Mk_le_k_log_k_div n
      have halg : ((n + 2 : ℕ) : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) -
          Real.log ((n + 2 : ℕ) : ℝ) = Real.log ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        push_cast at hpos ⊢; field_simp; ring
      have hcast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]; push_cast at hfib halg ⊢; linarith
    have htend0 : Tendsto (fun n : ℕ => Real.log ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h2 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
      have h3 := h1.comp h2
      have hrat : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
          simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have heq : (fun n : ℕ => ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
            fun n => 1 + 1 / ((n + 1 : ℕ) : ℝ) := by
          ext n; have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          push_cast at this ⊢; field_simp; ring
        rw [heq]; simpa using tendsto_const_nhds.add hinv
      have hprod := h3.mul hrat
      rw [zero_mul] at hprod
      refine hprod.congr fun n => ?_
      dsimp only [Function.comp_apply]
      have hpos2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hshift : Tendsto (fun n : ℕ => f (n + 1)) atTop (nhds (⨅ n, f n)) :=
      (tendsto_atTop_ciInf hanti hbdd).comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hshift htend0 (Eventually.of_forall hup)

/-! ## Section 2: Unconditional Increment Lower Bound (Paper III, eq. (1)) -/

/-- Elementary harmonic integral identity:
`∫ s in Ioo 0 1, (1 - (1 - s)^k) / s = harmonicSum k`. -/
lemma integral_one_sub_pow_div (k : ℕ) :
    ∫ s in Ioo (0 : ℝ) 1, (1 - (1 - s) ^ k) / s = harmonicSum k := by
  have heq : ∀ s ∈ Ioo (0 : ℝ) 1,
      (1 - (1 - s) ^ k) / s = ∑ j ∈ Finset.range k, (1 - s) ^ j := fun s hs => by
    have hgeom : (1 - (1 - s)) * ∑ j ∈ Finset.range k, (1 - s) ^ j = 1 - (1 - s) ^ k := by
      have := geom_sum_mul (1 - s) k
      linarith
    have hs_ne : s ≠ 0 := ne_of_gt hs.1
    rw [div_eq_iff hs_ne]; linarith
  rw [setIntegral_congr_fun measurableSet_Ioo heq]
  have hsum_int : ∀ m : ℕ, ∫ s in Ioo (0 : ℝ) 1, (∑ j ∈ Finset.range m, (1 - s) ^ j) = harmonicSum m := by
    intro m; induction m with
    | zero => simp [harmonicSum]
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have hint1 : IntegrableOn (fun s : ℝ => ∑ j ∈ Finset.range m, (1 - s) ^ j) (Ioo (0 : ℝ) 1) volume :=
        (by fun_prop : ContinuousOn (fun s : ℝ => ∑ j ∈ Finset.range m, (1 - s) ^ j) (Icc (0 : ℝ) 1)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have hint2 : IntegrableOn (fun s : ℝ => (1 - s) ^ m) (Ioo (0 : ℝ) 1) volume :=
        ((continuousOn_const.sub continuousOn_id).pow m).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [integral_add hint1 hint2, ih, harmonicSum_succ]
      congr 1
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      have hrefl := intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ m) (a := (0 : ℝ)) (b := 1) 1
      simp only [sub_zero, sub_self] at hrefl
      rw [hrefl, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
      push_cast; rfl
  exact hsum_int k

/-- Elementary reciprocal-linear integral on `(0, 1)`:
`∫ s in Ioo 0 1, (δ + M * s)⁻¹ = Real.log (1 + M / δ) / M` for `δ > 0`, `M > 0`. -/
lemma integral_inv_add_mul_Ioo {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    ∫ s in Ioo (0 : ℝ) 1, (δ + M * s)⁻¹ = Real.log (1 + M / δ) / M := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let F : ℝ → ℝ := fun s => Real.log (δ + M * s) / M
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (δ + M * s)⁻¹ s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hpos : 0 < δ + M * s := by nlinarith [hs.1]
    have hlin : HasDerivAt (fun t : ℝ => δ + M * t) M s := by
      simpa using ((hasDerivAt_id s).const_mul M).const_add δ
    have hlog := (hlin.log (ne_of_gt hpos)).div_const M
    convert hlog using 1
    field_simp
  have hcont : ContinuousOn (fun s : ℝ => (δ + M * s)⁻¹) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [F]
  rw [mul_one, mul_zero, add_zero, ← sub_div, ← Real.log_div (by positivity) (ne_of_gt hδ)]
  congr 2; field_simp

/-- Lower bound for `D(δ) = ∫_0^1 (1 - s)^k / (δ + M s) ds` in terms of `log (1 + M / δ) - H_k`. -/
lemma dilation_integral_ge {k : ℕ} {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) :
    (Real.log (1 + M / δ) - harmonicSum k) / M ≤
      ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ k / (δ + M * s) := by
  have hint1 : IntegrableOn (fun s : ℝ => (δ + M * s)⁻¹) (Ioo (0 : ℝ) 1) volume :=
    ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).inv₀
      fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint2 : IntegrableOn (fun s : ℝ => (1 - s) ^ k / (δ + M * s)) (Ioo (0 : ℝ) 1) volume :=
    (((continuousOn_const.sub continuousOn_id).pow k).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hint3 : IntegrableOn (fun s : ℝ => (1 - (1 - s) ^ k) / (M * s)) (Ioo (0 : ℝ) 1) volume := by
    have heq : EqOn (fun s : ℝ => (1 - (1 - s) ^ k) / (M * s))
        (fun s => M⁻¹ * ∑ j ∈ Finset.range k, (1 - s) ^ j) (Ioo (0 : ℝ) 1) := by
      intro s hs
      have hgeom : s * ∑ j ∈ Finset.range k, (1 - s) ^ j = 1 - (1 - s) ^ k := by
        have := geom_sum_mul (1 - s) k; linarith
      have hs_ne : s ≠ 0 := ne_of_gt hs.1
      have hM_ne : M ≠ 0 := ne_of_gt hM
      rw [div_eq_iff (mul_ne_zero hM_ne hs_ne)]
      calc 1 - (1 - s) ^ k = s * ∑ j ∈ Finset.range k, (1 - s) ^ j := hgeom.symm
        _ = M⁻¹ * (∑ j ∈ Finset.range k, (1 - s) ^ j) * (M * s) := by field_simp
    have hcont_rhs : ContinuousOn (fun s : ℝ => M⁻¹ * ∑ j ∈ Finset.range k, (1 - s) ^ j) (Icc (0 : ℝ) 1) := by
      fun_prop
    exact (hcont_rhs.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun heq.symm measurableSet_Ioo
  have hsub_le : ∫ s in Ioo (0 : ℝ) 1, ((δ + M * s)⁻¹ - (1 - s) ^ k / (δ + M * s)) ≤
      ∫ s in Ioo (0 : ℝ) 1, (1 - (1 - s) ^ k) / (M * s) := by
    refine setIntegral_mono_on (hint1.sub hint2) hint3 measurableSet_Ioo fun s hs => ?_
    have hnum_nn : 0 ≤ 1 - (1 - s) ^ k := sub_nonneg.mpr (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))
    have hden_le : M * s ≤ δ + M * s := by linarith
    have heq : (δ + M * s)⁻¹ - (1 - s) ^ k / (δ + M * s) = (1 - (1 - s) ^ k) / (δ + M * s) := by
      rw [inv_eq_one_div, sub_div]
    rw [heq]
    exact div_le_div_of_nonneg_left hnum_nn (mul_pos hM hs.1) hden_le
  rw [integral_sub hint1 hint2, integral_inv_add_mul_Ioo hδ hM] at hsub_le
  have hM_div : ∫ s in Ioo (0 : ℝ) 1, (1 - (1 - s) ^ k) / (M * s) = harmonicSum k / M := by
    have heq : (fun s : ℝ => (1 - (1 - s) ^ k) / (M * s)) =
        fun s => M⁻¹ * ((1 - (1 - s) ^ k) / s) := by ext s; rw [div_mul_eq_div_div, div_eq_mul_inv, mul_comm M⁻¹]; ring
    rw [heq, integral_const_mul, integral_one_sub_pow_div, div_eq_mul_inv, mul_comm]
  rw [hM_div] at hsub_le
  rw [sub_div]
  linarith

/-- Existence of a radially nonincreasing normalized maximizer `f_raw` on `simplex (n + 1)`
for every `n : ℕ`. For `n = 0` this is the indicator of `Δ_1`; for `n ≥ 1` this is the normalized
continuous strictly positive smooth maximizer from `SmoothnessDecrease`. -/
lemma exists_radially_decreasing_maximizer (n : ℕ) :
    ∃ (f_raw : (Fin (n + 1) → ℝ) → ℝ) (B : ℝ),
      Measurable f_raw ∧
      (∀ x, 0 ≤ f_raw x ∧ f_raw x ≤ B) ∧
      (∀ x, x ∉ simplex (n + 1) → f_raw x = 0) ∧
      (∀ x ∈ simplex (n + 1), ∀ r ∈ Icc (0 : ℝ) 1, f_raw x ≤ f_raw (r • x)) ∧
      (∫ x : Fin (n + 1) → ℝ, f_raw x ^ 2 = 1) ∧
      (∑ i : Fin (n + 1), ∫ y : Fin n → ℝ, (T_op i f_raw y) ^ 2 =
        M_var (fun _ : Fin (n + 1) => (1 : ℝ))) := by
  cases n with
  | zero =>
    refine ⟨(simplex 1).indicator (fun _ => 1), 1,
      measurable_const.indicator (simplex_measurableSet 1),
      fun x => by by_cases hx : x ∈ simplex 1 <;> simp [hx],
      fun x hx => Set.indicator_of_notMem hx _,
      fun x hx r hr => ?_, ?_, ?_⟩
    · have hrx : r • x ∈ simplex 1 := ⟨fun i => mul_nonneg hr.1 (hx.1 i), by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        calc r * ∑ i : Fin 1, x i ≤ 1 * 1 := mul_le_mul hr.2 hx.2 (Finset.sum_nonneg fun i _ => hx.1 i) zero_le_one
          _ = 1 := one_mul 1⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hrx]
    · have heq : (fun x : Fin 1 → ℝ => ((simplex 1).indicator (fun _ => (1 : ℝ)) x) ^ 2) =
          (simplex 1).indicator (fun _ => (1 : ℝ)) := by
        ext x; by_cases hx : x ∈ simplex 1 <;> simp [hx]
      rw [heq, integral_indicator (simplex_measurableSet 1), setIntegral_const, smul_eq_mul, mul_one,
        Measure.real]
      have hvol : volume (simplex 1) = 1 := by
        let e : (Fin 1 → ℝ) ≃ᵐ ℝ := MeasurableEquiv.funUnique (Fin 1) ℝ
        have hmp : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) ℝ
        have hpre : e ⁻¹' Icc (0 : ℝ) 1 = simplex 1 := by
          ext x; simp [e, simplex]
        rw [← hpre, hmp.measure_preimage (measurableSet_Icc.nullMeasurableSet), Real.volume_Icc,
          sub_zero, ENNReal.ofReal_one]
      rw [hvol, ENNReal.toReal_one]
    · rw [Fin.sum_univ_one, M1_eq_one]
      have hT : ∀ y : Fin 0 → ℝ, T_op (0 : Fin 1) ((simplex 1).indicator (fun _ => (1 : ℝ))) y = 1 := fun y => by
        unfold T_op onSimplex
        have heq : (fun r : ℝ => (simplex 1).indicator ((simplex 1).indicator (fun _ => (1 : ℝ)))
            ((0 : Fin 1).insertNth r y)) = (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
          ext r
          have hiff : (0 : Fin 1).insertNth (α := fun _ => ℝ) r y ∈ simplex 1 ↔ r ∈ Icc (0 : ℝ) 1 := by
            simp [simplex]
          by_cases hr : r ∈ Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (hiff.mpr hr), Set.indicator_of_mem (hiff.mpr hr)]
          · rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem (fun hm => hr (hiff.mp hm))]
        rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
          Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
      simp_rw [hT, one_pow]
      rw [integral_const, smul_eq_mul, mul_one, Measure.real]
      have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
        have h : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
        rw [h, MeasureTheory.volume_pi_pi]; simp
      rw [hvol0, ENNReal.toReal_one]
  | succ m =>
    let u : Fin (m + 2) → ℝ := fun _ => 1
    have hu : ∀ i, 0 < u i := fun _ => zero_lt_one
    obtain ⟨gC, hgC_pos, hgC_eig, hgC_lip, hF_ne, hF_eig⟩ := maximizer_continuous_pos_lipschitz (m + 1) u hu
    obtain ⟨w, m_u, _, _, hgrad, _, hw_neg⟩ := maximizer_C1_and_strict_decrease hu hgC_pos hgC_eig hgC_lip
    let F_L2 : L2Simplex (m + 2) := toL2 gC
    have hF_pos : 0 < ‖F_L2‖ := norm_pos_iff.mpr hF_ne
    let c : ℝ := ‖F_L2‖⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hF_pos
    let f_raw : (Fin (m + 2) → ℝ) → ℝ := fun x => c * extSimplex gC x
    have hgC_meas : Measurable (extSimplex gC) := by
      refine measurable_of_isClosed fun s hs => ?_
      have hpre : extSimplex gC ⁻¹' s =
          (Subtype.val '' (gC ⁻¹' s)) ∪ (if (0 : ℝ) ∈ s then (simplex (m + 2))ᶜ else ∅) := by
        ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_image]
        by_cases hx : x ∈ simplex (m + 2)
        · rw [extSimplex_of_mem gC hx]
          constructor
          · intro h; left; exact ⟨⟨x, hx⟩, h, rfl⟩
          · rintro (⟨y, hy, rfl⟩ | h2)
            · exact hy
            · split_ifs at h2 with h0
              · exact absurd hx h2
              · exact h2.elim
        · rw [extSimplex_of_notMem gC hx]
          constructor
          · intro h; right; simp [h, hx]
          · rintro (⟨y, _, rfl⟩ | h2)
            · exact absurd y.2 hx
            · split_ifs at h2 with h0
              · exact h0
              · exact h2.elim
      rw [hpre]
      refine MeasurableSet.union ?_ ?_
      · exact ((hs.preimage gC.continuous).isCompact.image continuous_subtype_val).isClosed.measurableSet
      · split_ifs
        · exact (simplex_measurableSet (m + 2)).compl
        · exact MeasurableSet.empty
    have hgC_nn : ∀ x, 0 ≤ extSimplex gC x := fun x => by
      by_cases hx : x ∈ simplex (m + 2)
      · rw [extSimplex_of_mem gC hx]; exact (hgC_pos ⟨x, hx⟩).le
      · rw [extSimplex_of_notMem gC hx]
    refine ⟨f_raw, c * ‖gC‖, measurable_const.mul hgC_meas,
      fun x => ⟨mul_nonneg hc_pos.le (hgC_nn x),
        mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) (extSimplex_abs_le gC x)) hc_pos.le⟩,
      fun x hx => by dsimp only [f_raw]; rw [extSimplex_of_notMem gC hx, mul_zero],
      fun x hx r hr => ?_, ?_, ?_⟩
    · have hrx : r • x ∈ simplex (m + 2) := ⟨fun i => mul_nonneg hr.1 (hx.1 i), by
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        calc r * ∑ i : Fin (m + 2), x i ≤ 1 * 1 := mul_le_mul hr.2 hx.2 (Finset.sum_nonneg fun i _ => hx.1 i) zero_le_one
          _ = 1 := one_mul 1⟩
      dsimp only [f_raw]
      rw [extSimplex_of_mem gC hx, extSimplex_of_mem gC hrx]
      refine mul_le_mul_of_nonneg_left ?_ hc_pos.le
      have hdiff := hgrad ⟨r • x, hrx⟩ ⟨x, hx⟩
      have hint_nonpos : ∫ t in (0 : ℝ)..1,
          ∑ j : Fin (m + 2), (x j - (r • x) j) * extSimplex (w j) (segPt (r • x) x t) ≤ 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine integral_nonpos_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hmem := segPt_mem_simplex hrx hx (le_of_lt ht.1) ht.2
        refine Finset.sum_nonpos fun j _ => ?_
        have hxj : 0 ≤ x j - (r • x) j := by
          simp only [Pi.smul_apply, smul_eq_mul]
          nlinarith [hx.1 j, hr.2]
        have hwj : extSimplex (w j) (segPt (r • x) x t) ≤ 0 := by
          rw [extSimplex_of_mem (w j) hmem]
          exact le_of_lt (lt_of_le_of_lt (hw_neg j ⟨segPt (r • x) x t, hmem⟩).1
            (hw_neg j ⟨segPt (r • x) x t, hmem⟩).2)
        exact mul_nonpos_of_nonneg_of_nonpos hxj hwj
      linarith
    · -- `∫ x, f_raw x ^ 2 = c^2 * ‖F_L2‖^2 = 1`
      have hF_sq : ∫ x : Fin (m + 2) → ℝ, (extSimplex gC x) ^ 2 = ‖F_L2‖ ^ 2 := by
        rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' (simplex_measurableSet (m + 2))).mp (toL2_ae_eq gC)] with x hx
        by_cases hxm : x ∈ simplex (m + 2)
        · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
        · rw [onSimplex, Set.indicator_of_notMem hxm, extSimplex_of_notMem gC hxm]
      have heq : (fun x : Fin (m + 2) → ℝ => f_raw x ^ 2) = fun x => c ^ 2 * (extSimplex gC x) ^ 2 := by
        ext x; dsimp only [f_raw]; ring
      rw [heq, integral_const_mul, hF_sq]
      dsimp only [c]; field_simp
    · -- `∑ i, J_func i f_raw = c^2 * ∑ i, J_func i F_L2 = c^2 * M * ‖F_L2‖^2 = M`
      have hJ_each : ∀ i : Fin (m + 2),
          ∫ y : Fin (m + 1) → ℝ, (T_op i f_raw y) ^ 2 = c ^ 2 * J_func i F_L2 := fun i => by
        unfold J_func
        rw [← integral_const_mul]
        have hae : ∀ᵐ x : Fin (m + 2) → ℝ ∂volume, onSimplex (m + 2) F_L2 x = extSimplex gC x := by
          filter_upwards [(ae_restrict_iff' (simplex_measurableSet (m + 2))).mp (toL2_ae_eq gC)] with x hx
          by_cases hxm : x ∈ simplex (m + 2)
          · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
          · rw [onSimplex, Set.indicator_of_notMem hxm, extSimplex_of_notMem gC hxm]
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => ℝ) i
        have hmp : MeasurePreserving el.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
        have hpr : ∀ᵐ p : (Fin (m + 1) → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (m + 2) F_L2 (i.insertNth (α := fun _ => ℝ) p.2 p.1) =
            onSimplex (m + 2) (extSimplex gC) (i.insertNth (α := fun _ => ℝ) p.2 p.1) := by
          have h1 := hmp.quasiMeasurePreserving.ae hae
          rw [Measure.volume_eq_prod] at h1
          filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
          have hel_p : el.symm p.swap = i.insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
          rw [hel_p] at hp
          simpa only [onSimplex_extSimplex] using hp
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with y hy
        have hT_eq : T_op i f_raw y = c * T_op i F_L2 y := by
          unfold T_op
          rw [← integral_const_mul]
          refine integral_congr_ae (hy.mono fun r hr => ?_)
          dsimp only [f_raw]
          rw [hr, onSimplex, onSimplex]
          by_cases hm : i.insertNth (α := fun _ => ℝ) r y ∈ simplex (m + 2)
          · simp [hm]
          · simp [hm]
        rw [hT_eq]; ring
      simp_rw [hJ_each, ← Finset.mul_sum]
      have hinner : ∑ i : Fin (m + 2), J_func i F_L2 = M_var u * ‖F_L2‖ ^ 2 := by
        have h1 := inner_A_u_self u F_L2
        simp only [u, one_mul] at h1
        rw [← h1, hF_eig, real_inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hinner]
      dsimp only [c, u]; field_simp

set_option maxHeartbeats 600000 in
/-- **Unconditional Lower Bound on Adjacent Increments (Paper III, eq. (1)):**
For every `n : ℕ` (dimension `k = n + 1 ≥ 1`),
`M_{n+1} / (exp (M_{n+1} + H_{n+1}) - 1) ≤ M_{n+2} - M_{n+1}`. -/
theorem Mk_increment_lower_bound (n : ℕ) :
    let M := M_var (fun _ : Fin (n + 1) => (1 : ℝ))
    M / (Real.exp (M + harmonicSum (n + 1)) - 1) ≤
      M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M := by
  intro M
  have hM_ge1 : 1 ≤ M := by
    induction n with
    | zero => simp [M, M1_eq_one]
    | succ k ih => exact le_trans ih (le_of_lt (Mk_strict_mono k))
  have hM_pos : 0 < M := by linarith
  have hH_ge1 : 1 ≤ harmonicSum (n + 1) := by
    have hmono : ∀ m, harmonicSum 1 ≤ harmonicSum (m + 1) := fun m => by
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        rw [harmonicSum_succ (m + 1)]
        linarith [show (0 : ℝ) < 1 / ((m + 2 : ℕ) : ℝ) by positivity]
    have h1val : harmonicSum 1 = 1 := by simp [harmonicSum]
    linarith [hmono n]
  have hexp_gt : 1 + M < Real.exp (M + harmonicSum (n + 1)) := by
    have hlin := Real.add_one_le_exp (M + harmonicSum (n + 1))
    linarith
  set δ₀ : ℝ := M / (Real.exp (M + harmonicSum (n + 1)) - 1)
  have hδ₀_pos : 0 < δ₀ := div_pos hM_pos (by linarith)
  have hδ₀_lt1 : δ₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  -- Step 1: By IVT on `[δ₀, 2]`, find `δ ∈ [δ₀, 2]` with `D(δ) = ∫_0^1 (1 - s)^(n+1) / (δ + M * s) ds = 1`.
  let D : ℝ → ℝ := fun δ => ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 1) / (δ + M * s)
  have hD_ge : 1 ≤ D δ₀ := by
    have h := dilation_integral_ge (k := n + 1) hδ₀_pos hM_pos
    have harg : 1 + M / δ₀ = Real.exp (M + harmonicSum (n + 1)) := by
      dsimp only [δ₀]
      have hne : Real.exp (M + harmonicSum (n + 1)) - 1 ≠ 0 := by linarith
      field_simp; ring
    rw [harg, Real.log_exp] at h
    have hval : (M + harmonicSum (n + 1) - harmonicSum (n + 1)) / M = 1 := by
      rw [add_sub_cancel_right, div_self (ne_of_gt hM_pos)]
    linarith
  have hD_le : D 2 ≤ 1 := by
    have hle : D 2 ≤ ∫ _s in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) := by
      refine setIntegral_mono_on
        ((((continuousOn_const.sub continuousOn_id).pow (n + 1)).div
          (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
          fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioo fun s hs => ?_
      have hnum : (1 - s) ^ (n + 1) ≤ 1 := pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1])
      have hden : (2 : ℝ) ≤ 2 + M * s := by nlinarith [hs.1]
      exact div_le_div₀ zero_le_one hnum (by norm_num) hden
    have hval : ∫ _s in Ioo (0 : ℝ) 1, (1 / 2 : ℝ) = 1 / 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
    linarith
  have hD_cont : ContinuousOn D (Icc δ₀ 2) := by
    rw [Metric.continuousOn_iff]
    intro δ hδ ε hε
    refine ⟨ε * δ₀ ^ 2, by positivity, fun δ' hδ' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hint : ∀ d ∈ Icc δ₀ 2, IntegrableOn (fun s : ℝ => (1 - s) ^ (n + 1) / (d + M * s)) (Ioo (0 : ℝ) 1) volume :=
      fun d hd => (((continuousOn_const.sub continuousOn_id).pow (n + 1)).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hd.1, hs.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    dsimp only [D]
    rw [← integral_sub (hint δ' hδ') (hint δ hδ)]
    calc |∫ s in Ioo (0 : ℝ) 1, ((1 - s) ^ (n + 1) / (δ' + M * s) - (1 - s) ^ (n + 1) / (δ + M * s))|
        ≤ ∫ s in Ioo (0 : ℝ) 1, |(1 - s) ^ (n + 1) / (δ' + M * s) - (1 - s) ^ (n + 1) / (δ + M * s)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _s in Ioo (0 : ℝ) 1, |δ' - δ| / δ₀ ^ 2 := by
          refine setIntegral_mono_on ((hint δ' hδ').sub (hint δ hδ)).abs (integrableOn_const (by simp))
            measurableSet_Ioo fun s hs => ?_
          have hd1 : δ₀ ≤ δ' + M * s := by nlinarith [hδ'.1, hs.1]
          have hd2 : δ₀ ≤ δ + M * s := by nlinarith [hδ.1, hs.1]
          have h1 : δ' + M * s ≠ 0 := by linarith
          have h2 : δ + M * s ≠ 0 := by linarith
          have hsub : (1 - s) ^ (n + 1) / (δ' + M * s) - (1 - s) ^ (n + 1) / (δ + M * s) =
              (1 - s) ^ (n + 1) * (δ - δ') / ((δ' + M * s) * (δ + M * s)) := by
            apply mul_right_cancel₀ (mul_ne_zero h1 h2)
            rw [sub_mul, div_mul_cancel₀ _ (mul_ne_zero h1 h2)]
            have hA : (1 - s) ^ (n + 1) / (δ' + M * s) * ((δ' + M * s) * (δ + M * s)) =
                (1 - s) ^ (n + 1) * (δ + M * s) := by rw [← mul_assoc, div_mul_cancel₀ _ h1]
            have hB : (1 - s) ^ (n + 1) / (δ + M * s) * ((δ' + M * s) * (δ + M * s)) =
                (1 - s) ^ (n + 1) * (δ' + M * s) := by
              rw [mul_comm (δ' + M * s), ← mul_assoc, div_mul_cancel₀ _ h2]
            rw [hA, hB]; ring
          rw [hsub, abs_div, abs_mul, abs_of_nonneg (pow_nonneg (by linarith [hs.2]) _),
            abs_sub_comm δ δ', abs_of_pos (mul_pos (lt_of_lt_of_le hδ₀_pos hd1) (lt_of_lt_of_le hδ₀_pos hd2))]
          have hnum : (1 - s) ^ (n + 1) * |δ' - δ| ≤ |δ' - δ| :=
            mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by linarith [hs.2]) (by linarith [hs.1]))
          have hden : δ₀ ^ 2 ≤ (δ' + M * s) * (δ + M * s) := by nlinarith
          exact div_le_div₀ (abs_nonneg _) hnum (sq_pos_of_pos hδ₀_pos) hden
      _ = |δ' - δ| / δ₀ ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal zero_le_one, one_mul]
      _ < ε := (div_lt_iff₀ (sq_pos_of_pos hδ₀_pos)).mpr hdist
  obtain ⟨δ, hδ_mem, hD_eq⟩ := intermediate_value_Icc' (show δ₀ ≤ 2 by linarith) hD_cont ⟨hD_le, hD_ge⟩
  have hδ_pos : 0 < δ := lt_of_lt_of_le hδ₀_pos hδ_mem.1
  -- Step 2: Obtain the radially nonincreasing normalized maximizer `f_raw` on `Δ_{n+1}`
  obtain ⟨f_raw, B, hf_meas, hf_bd, hf_zero, hf_rad, hf_I, hf_J⟩ := exists_radially_decreasing_maximizer n
  have hB_nn : 0 ≤ B := le_trans (hf_bd 0).1 (hf_bd 0).2
  -- Define the bounded trial `F_raw(y) = (δ + M * y_last)⁻¹ * f_raw ((1 - y_last)⁻¹ • y_init)` on `Δ_{n+2}`
  let F_raw : (Fin (n + 2) → ℝ) → ℝ := fun y =>
    let s := y (Fin.last (n + 1))
    if s ∈ Ioo (0 : ℝ) 1 then (δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • fun i : Fin (n + 1) => y i.castSucc) else 0
  have hF_meas : Measurable F_raw := by
    have hs_m : Measurable (fun y : Fin (n + 2) → ℝ => y (Fin.last (n + 1))) := measurable_pi_apply _
    have harg : Measurable (fun y : Fin (n + 2) → ℝ =>
        (1 - y (Fin.last (n + 1)))⁻¹ • fun i : Fin (n + 1) => y i.castSucc) :=
      ((measurable_const.sub hs_m).inv).smul (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    exact Measurable.ite (measurableSet_Ioo.preimage hs_m)
      (((measurable_const.add (measurable_const.mul hs_m)).inv).mul (hf_meas.comp harg))
      measurable_const
  have hF_bd : ∀ y, 0 ≤ F_raw y ∧ F_raw y ≤ δ⁻¹ * B := fun y => by
    dsimp only [F_raw]
    split_ifs with hs
    · have hden : δ ≤ δ + M * y (Fin.last (n + 1)) := by nlinarith [hs.1]
      exact ⟨mul_nonneg (inv_nonneg.mpr (by linarith)) (hf_bd _).1,
        mul_le_mul (inv_anti₀ hδ_pos hden) (hf_bd _).2 (hf_bd _).1 (inv_nonneg.mpr hδ_pos.le)⟩
    · exact ⟨le_rfl, mul_nonneg (inv_nonneg.mpr hδ_pos.le) hB_nn⟩
  have hF_supp : ∀ y, y ∉ simplex (n + 2) → F_raw y = 0 := fun y hy => by
    dsimp only [F_raw]
    split_ifs with hs
    · have h1ms : 0 < 1 - y (Fin.last (n + 1)) := sub_pos.mpr hs.2
      have hnot : (1 - y (Fin.last (n + 1)))⁻¹ • (fun i : Fin (n + 1) => y i.castSucc) ∉ simplex (n + 1) := by
        intro hm; apply hy
        refine ⟨fun j => Fin.lastCases (by exact le_of_lt hs.1) (fun i => by
          have hi := hm.1 i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          exact nonneg_of_mul_nonneg_right hi (inv_pos.mpr h1ms)) j, ?_⟩
        rw [Fin.sum_univ_castSucc]
        have hsum := hm.2
        simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
        have h1 := (inv_mul_le_iff₀ h1ms).mp hsum
        linarith
      rw [hf_zero _ hnot, mul_zero]
    · rfl
  have hF_memLp : MemLp F_raw 2 (μSimplex (n + 2)) :=
    MemLp.of_bound hF_meas.aestronglyMeasurable (δ⁻¹ * B) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (hF_bd y).1]; exact (hF_bd y).2)
  let F_L2 : L2Simplex (n + 2) := hF_memLp.toLp F_raw
  have hF_coe : ∀ᵐ y : Fin (n + 2) → ℝ ∂volume, onSimplex (n + 2) F_L2 y = F_raw y := by
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet (n + 2))).mp (MemLp.coeFn_toLp hF_memLp)] with y hy
    by_cases hym : y ∈ simplex (n + 2)
    · rw [onSimplex, Set.indicator_of_mem hym, hy hym]
    · rw [onSimplex, Set.indicator_of_notMem hym, hF_supp y hym]
  -- Evaluate `I(F_L2) = ∫ s in Ioo 0 1, (1 - s)^(n+1) / (δ + M * s)^2`
  have hI_val : ‖F_L2‖ ^ 2 = ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 1) / (δ + M * s) ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
    have hF_sq_congr : (∫ y : Fin (n + 2) → ℝ, onSimplex (n + 2) F_L2 y ^ 2) =
        ∫ y : Fin (n + 2) → ℝ, F_raw y ^ 2 :=
      integral_congr_ae (hF_coe.mono fun y hy => by dsimp only; rw [hy])
    rw [hF_sq_congr]
    let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
    have hmp : MeasurePreserving el.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
    rw [← hmp.integral_comp' (g := fun y : Fin (n + 2) → ℝ => F_raw y ^ 2), Measure.volume_eq_prod]
    have hint_F2 : Integrable (fun y : Fin (n + 2) → ℝ => F_raw y ^ 2) volume := by
      have hsq := (MeasureTheory.memLp_two_iff_integrable_sq hF_meas.aestronglyMeasurable).mp hF_memLp
      have heq : (fun y : Fin (n + 2) → ℝ => F_raw y ^ 2) =
          (simplex (n + 2)).indicator (fun y => F_raw y ^ 2) := by
        ext y; by_cases hy : y ∈ simplex (n + 2)
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, hF_supp y hy, zero_pow two_ne_zero]
      rw [heq]; exact (integrable_indicator_iff (simplex_measurableSet (n + 2))).mpr hsq
    have hint_prod : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => F_raw (el.symm p) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (hmp.integrable_comp_emb el.symm.measurableEmbedding).mpr hint_F2
    rw [integral_prod _ hint_prod]
    have hslice : ∀ s : ℝ, ∫ t : Fin (n + 1) → ℝ, F_raw (el.symm (s, t)) ^ 2 =
        (Ioo (0 : ℝ) 1).indicator (fun s => (1 - s) ^ (n + 1) / (δ + M * s) ^ 2) s := fun s => by
      have hel_val : ∀ t : Fin (n + 1) → ℝ,
          F_raw (el.symm (s, t)) =
          if s ∈ Ioo (0 : ℝ) 1 then (δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • t) else 0 := fun t => by
        have hel_eq : el.symm (s, t) = (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t := rfl
        rw [hel_eq]
        dsimp only [F_raw]
        have hlast : (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t (Fin.last (n + 1)) = s :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last (n + 1)) s t
        have hinit : (fun i : Fin (n + 1) => (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t i.castSucc) = t := by
          ext i; rw [← congrFun Fin.succAbove_last i, Fin.insertNth_apply_succAbove]
        rw [hlast, hinit]
      simp_rw [hel_val]
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · simp only [hs, ↓reduceIte, Set.indicator_of_mem hs, mul_pow, integral_const_mul]
        have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
        have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
          (fun z : Fin (n + 1) → ℝ => f_raw z ^ 2) (le_of_lt h1ms)
        have hfr : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
        rw [hfr, smul_eq_mul] at hsc
        rw [hsc, hf_I, mul_one, inv_pow, div_eq_inv_mul]
      · simp [hs]
    simp_rw [hslice, integral_indicator measurableSet_Ioo]
  -- Evaluate `∑_{i < n+1} J_func i.castSucc F_L2 = M * ∫ s in Ioo 0 1, (1 - s)^(n+2) / (δ + M * s)^2`
  have hJ_init : ∑ i : Fin (n + 1), J_func i.castSucc F_L2 =
      M * ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 2) / (δ + M * s) ^ 2 := by
    have hJ_i : ∀ i : Fin (n + 1), J_func i.castSucc F_L2 =
        (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 2) / (δ + M * s) ^ 2) *
          (∫ z : Fin n → ℝ, (T_op i f_raw z) ^ 2) := fun i => by
      unfold J_func
      -- Replace `F_L2` by `F_raw` via `hF_coe`
      have hT_ae : ∀ᵐ w : Fin (n + 1) → ℝ ∂volume,
          T_op i.castSucc F_L2 w = T_op i.castSucc F_raw w := by
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i.castSucc
        have hmp : MeasurePreserving el.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
        have hpr : ∀ᵐ p : (Fin (n + 1) → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (n + 2) F_L2 (i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1) =
            onSimplex (n + 2) F_raw (i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1) := by
          have h1 := hmp.quasiMeasurePreserving.ae hF_coe
          rw [Measure.volume_eq_prod] at h1
          filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
          have hel_p : el.symm p.swap = i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
          rw [hel_p] at hp
          have hon : onSimplex (n + 2) F_raw (i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1) =
              F_raw (i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1) := by
            unfold onSimplex; by_cases hm : i.castSucc.insertNth (α := fun _ => ℝ) p.2 p.1 ∈ simplex (n + 2)
            · rw [Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, hF_supp _ hm]
          rw [hp, hon]
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with w hw
        unfold T_op; exact integral_congr_ae hw
      have hJ_congr : (∫ w : Fin (n + 1) → ℝ, T_op i.castSucc F_L2 w ^ 2) =
          ∫ w : Fin (n + 1) → ℝ, T_op i.castSucc F_raw w ^ 2 :=
        integral_congr_ae (hT_ae.mono fun w hw => by dsimp only; rw [hw])
      rw [hJ_congr]
      -- Split `w : Fin (n + 1) → ℝ` into `s = w (Fin.last n)` and `z : Fin n → ℝ`
      let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
      have hmp : MeasurePreserving el.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm
      rw [← hmp.integral_comp' (g := fun w : Fin (n + 1) → ℝ => (T_op i.castSucc F_raw w) ^ 2),
        Measure.volume_eq_prod]
      have hT_eval : ∀ (s : ℝ) (z : Fin n → ℝ),
          T_op i.castSucc F_raw (el.symm (s, z)) =
          if s ∈ Ioo (0 : ℝ) 1 then
            (δ + M * s)⁻¹ * (1 - s) * T_op i f_raw ((1 - s)⁻¹ • z)
          else 0 := fun s z => by
        unfold T_op
        have hon : ∀ r : ℝ, onSimplex (n + 2) F_raw (i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z))) =
            F_raw (i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z))) := fun r => by
          unfold onSimplex; by_cases hm : i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z)) ∈ simplex (n + 2)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, hF_supp _ hm]
        simp_rw [hon]
        -- Note `i.castSucc.insertNth r (el.symm (s, z))` has last coord `s` and initial coords `i.insertNth r z`!
        have hlast_eq : ∀ r : ℝ,
            i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z)) (Fin.last (n + 1)) = s := fun r => by
          have h1 : i.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
            ext; simp only [Fin.succAbove, Fin.val_last]
            split_ifs with h
            · exact absurd h (not_lt.mpr (by change i.val ≤ n; omega))
            · rfl
          rw [← h1, Fin.insertNth_apply_succAbove]
          exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last n) s z
        have hinit_eq : ∀ r : ℝ,
            (fun j : Fin (n + 1) => i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z)) j.castSucc) =
            i.insertNth (α := fun _ => ℝ) r z := fun r => by
          ext j
          by_cases hji : j = i
          · subst hji
            rw [Fin.insertNth_apply_same (α := fun _ => ℝ), Fin.insertNth_apply_same (α := fun _ => ℝ)]
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
            have h1 : i.castSucc.succAbove l.castSucc = (i.succAbove l).castSucc := by
              ext; dsimp only [Fin.succAbove]
              split_ifs with hA hB hB
              · rfl
              · exfalso; exact hB (by exact_mod_cast hA)
              · exfalso; exact hA (by exact_mod_cast hB)
              · rfl
            rw [← h1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            change (Fin.last n).insertNth (α := fun _ => ℝ) s z l.castSucc = z l
            rw [← congrFun Fin.succAbove_last l, Fin.insertNth_apply_succAbove]
        have hF_eval : ∀ r : ℝ,
            F_raw (i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm (s, z))) =
            if s ∈ Ioo (0 : ℝ) 1 then
              (δ + M * s)⁻¹ * f_raw (i.insertNth (α := fun _ => ℝ) ((1 - s)⁻¹ * r) ((1 - s)⁻¹ • z))
            else 0 := fun r => by
          dsimp only [F_raw]
          rw [hlast_eq r, hinit_eq r]
          split_ifs with hs
          · congr 2; ext j
            by_cases hji : j = i
            · subst hji; simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same]
            · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
              simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
          · rfl
        simp_rw [hF_eval]
        by_cases hs : s ∈ Ioo (0 : ℝ) 1
        · simp only [hs, ↓reduceIte, integral_const_mul]
          have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
          have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
            (fun u : ℝ => f_raw (i.insertNth (α := fun _ => ℝ) u ((1 - s)⁻¹ • z))) (le_of_lt h1ms)
          simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsc
          rw [hsc]
          have hon_f : ∀ u : ℝ, f_raw (i.insertNth (α := fun _ => ℝ) u ((1 - s)⁻¹ • z)) =
              onSimplex (n + 1) f_raw (i.insertNth (α := fun _ => ℝ) u ((1 - s)⁻¹ • z)) := fun u => by
            unfold onSimplex; by_cases hm : i.insertNth (α := fun _ => ℝ) u ((1 - s)⁻¹ • z) ∈ simplex (n + 1)
            · rw [Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm, hf_zero _ hm]
          simp_rw [hon_f]; ring
        · simp [hs]
      have hint_w : Integrable (fun p : ℝ × (Fin n → ℝ) => (T_op i.castSucc F_raw (el.symm p)) ^ 2)
          (volume.prod volume) := by
        -- Bounded by `(δ⁻¹ * B)^2` on `Ioo 0 1 × simplex n` (finite measure!)
        have hsupp_T : ∀ (s : ℝ) (z : Fin n → ℝ),
            (s ∉ Ioo (0 : ℝ) 1 ∨ z ∉ simplex n) → T_op i.castSucc F_raw (el.symm (s, z)) = 0 := by
          intro s z hnot
          rw [hT_eval s z]
          rcases hnot with hs | hz
          · simp [hs]
          · split_ifs with hs
            · have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
              have hnot_sc : (1 - s)⁻¹ • z ∉ simplex n := fun hm => hz ⟨fun l =>
                nonneg_of_mul_nonneg_right (hm.1 l) (inv_pos.mpr h1ms), by
                have hsum := hm.2
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
                have h1 := (inv_mul_le_iff₀ h1ms).mp hsum
                linarith [hs.1]⟩
              have hT0 : T_op i f_raw ((1 - s)⁻¹ • z) = 0 := by
                unfold T_op
                have hz_r : ∀ r : ℝ, onSimplex (n + 1) f_raw (i.insertNth (α := fun _ => ℝ) r ((1 - s)⁻¹ • z)) = 0 := fun r => by
                  have hnm : i.insertNth (α := fun _ => ℝ) r ((1 - s)⁻¹ • z) ∉ simplex (n + 1) := fun hm =>
                    hnot_sc ⟨fun l => by simpa [Fin.insertNth_apply_succAbove] using hm.1 (i.succAbove l), by
                      have hsum := hm.2
                      rw [Fin.sum_univ_succAbove _ i] at hsum
                      have hri := hm.1 i
                      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hsum hri
                      linarith⟩
                  rw [onSimplex, Set.indicator_of_notMem hnm]
                simp_rw [hz_r, integral_zero]
              rw [hT0, mul_zero]
            · rfl
        have hT_bd : ∀ p : ℝ × (Fin n → ℝ), |T_op i.castSucc F_raw (el.symm p)| ≤ δ⁻¹ * B := fun p => by
          unfold T_op
          calc |∫ r : ℝ, onSimplex (n + 2) F_raw (i.castSucc.insertNth r (el.symm p))|
              ≤ ∫ r : ℝ, |onSimplex (n + 2) F_raw (i.castSucc.insertNth r (el.symm p))| := abs_integral_le_integral_abs
            _ ≤ ∫ r : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => δ⁻¹ * B) r := by
                refine integral_mono ?_ ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := δ⁻¹ * B)
                  (by simp)).integrable_indicator measurableSet_Icc) fun r => ?_
                · refine ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := δ⁻¹ * B)
                    (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
                  · have harg : Measurable (fun r : ℝ => i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm p)) := by
                      refine measurable_pi_iff.mpr fun j => ?_
                      by_cases hj : j = i.castSucc
                      · subst hj
                        have : (fun r : ℝ => i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm p) i.castSucc) = id := by
                          ext r; exact Fin.insertNth_apply_same (α := fun _ => ℝ) i.castSucc r (el.symm p)
                        rw [this]; exact measurable_id
                      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
                        have : (fun r : ℝ => i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm p) (i.castSucc.succAbove l)) =
                            fun _ => el.symm p l := by
                          ext r; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i.castSucc r (el.symm p) l
                        rw [this]; exact measurable_const
                    exact (continuous_abs.measurable.comp ((hF_meas.indicator (simplex_measurableSet (n + 2))).comp harg)).aestronglyMeasurable
                  · filter_upwards with r
                    by_cases hm : i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm p) ∈ simplex (n + 2)
                    · have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by simpa [Fin.insertNth_apply_same] using hm.1 i.castSucc, by
                        have hle := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i.castSucc)
                        simpa [Fin.insertNth_apply_same] using le_trans hle hm.2⟩
                      rw [Set.indicator_of_mem hr, onSimplex, Set.indicator_of_mem hm,
                        Real.norm_of_nonneg (abs_nonneg _), abs_of_nonneg (hF_bd _).1]
                      exact (hF_bd _).2
                    · rw [onSimplex, Set.indicator_of_notMem hm, abs_zero, norm_zero]
                      exact Set.indicator_nonneg (fun _ _ => mul_nonneg (inv_nonneg.mpr hδ_pos.le) hB_nn) r
                · by_cases hm : i.castSucc.insertNth (α := fun _ => ℝ) r (el.symm p) ∈ simplex (n + 2)
                  · have hr : r ∈ Icc (0 : ℝ) 1 := ⟨by simpa [Fin.insertNth_apply_same] using hm.1 i.castSucc, by
                      have hle := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ i.castSucc)
                      simpa [Fin.insertNth_apply_same] using le_trans hle hm.2⟩
                    rw [Set.indicator_of_mem hr, onSimplex, Set.indicator_of_mem hm, abs_of_nonneg (hF_bd _).1]
                    exact (hF_bd _).2
                  · rw [onSimplex, Set.indicator_of_notMem hm, abs_zero]
                    exact Set.indicator_nonneg (fun _ _ => mul_nonneg (inv_nonneg.mpr hδ_pos.le) hB_nn) r
            _ = δ⁻¹ * B := by
                rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
                  Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
        have hdom_fin : (volume.prod volume) (Ioo (0 : ℝ) 1 ×ˢ simplex n) < ⊤ := by
          rw [Measure.prod_prod]
          exact ENNReal.mul_lt_top (by simp) (simplex_isCompact n).measure_lt_top
        refine ((integrableOn_const (C := (δ⁻¹ * B) ^ 2) (ne_of_lt hdom_fin)).integrable_indicator
          (measurableSet_Ioo.prod (simplex_measurableSet n))).mono' ?_ ?_
        · have hm_T : StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => T_op i.castSucc F_raw (el.symm p)) := by
            let el' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i.castSucc
            have hjoint : Measurable (fun q : (ℝ × (Fin n → ℝ)) × ℝ =>
                onSimplex (n + 2) F_raw (i.castSucc.insertNth (α := fun _ => ℝ) q.2 (el.symm q.1))) :=
              (hF_meas.indicator (simplex_measurableSet (n + 2))).comp
                (el'.symm.measurable.comp (measurable_snd.prodMk (el.symm.measurable.comp measurable_fst)))
            exact hjoint.stronglyMeasurable.integral_prod_right'
          exact (hm_T.pow 2).aestronglyMeasurable
        · filter_upwards with p
          by_cases hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ simplex n
          · rw [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
            have h1 := hT_bd p
            nlinarith [abs_nonneg (T_op i.castSucc F_raw (el.symm p)), sq_abs (T_op i.castSucc F_raw (el.symm p))]
          · have hnot : p.1 ∉ Ioo (0 : ℝ) 1 ∨ p.2 ∉ simplex n := by
              by_contra h; push Not at h; exact hp ⟨h.1, h.2⟩
            rw [Set.indicator_of_notMem hp, hsupp_T p.1 p.2 hnot, zero_pow two_ne_zero, norm_zero]
      rw [integral_prod _ hint_w]
      have hslice_J : ∀ s : ℝ, ∫ z : Fin n → ℝ, (T_op i.castSucc F_raw (el.symm (s, z))) ^ 2 =
          (Ioo (0 : ℝ) 1).indicator
            (fun s => ((1 - s) ^ (n + 2) / (δ + M * s) ^ 2) * ∫ z : Fin n → ℝ, (T_op i f_raw z) ^ 2) s := fun s => by
        simp_rw [hT_eval s]
        by_cases hs : s ∈ Ioo (0 : ℝ) 1
        · simp only [hs, ↓reduceIte, Set.indicator_of_mem hs, mul_pow, integral_const_mul]
          have h1ms : 0 < 1 - s := sub_pos.mpr hs.2
          have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
            (fun z : Fin n → ℝ => (T_op i f_raw z) ^ 2) (le_of_lt h1ms)
          have hfr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
          rw [hfr, smul_eq_mul] at hsc
          rw [hsc, inv_pow, div_eq_inv_mul]
          have hpow : (1 - s) ^ 2 * (1 - s) ^ n = (1 - s) ^ (n + 2) := by rw [← pow_add]; congr 1; omega
          calc ((δ + M * s) ^ 2)⁻¹ * (1 - s) ^ 2 * ((1 - s) ^ n * ∫ z : Fin n → ℝ, (T_op i f_raw z) ^ 2)
              = ((δ + M * s) ^ 2)⁻¹ * ((1 - s) ^ 2 * (1 - s) ^ n) * ∫ z : Fin n → ℝ, (T_op i f_raw z) ^ 2 := by ring
            _ = ((δ + M * s) ^ 2)⁻¹ * (1 - s) ^ (n + 2) * ∫ z : Fin n → ℝ, (T_op i f_raw z) ^ 2 := by rw [hpow]
        · simp [hs]
      simp_rw [hslice_J, integral_indicator measurableSet_Ioo, integral_mul_const]
    simp_rw [hJ_i, ← Finset.mul_sum, hf_J, mul_comm]; rfl
  -- Lower-bound `J_func (Fin.last (n + 1)) F_L2 ≥ D(δ)^2 = 1` using radial monotonicity of `f_raw`!
  have hJ_last_ge : (1 : ℝ) ≤ J_func (Fin.last (n + 1)) F_L2 := by
    unfold J_func
    have hT_ae : ∀ᵐ t : Fin (n + 1) → ℝ ∂volume,
        T_op (Fin.last (n + 1)) F_L2 t = T_op (Fin.last (n + 1)) F_raw t := by
      let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
      have hmp : MeasurePreserving el.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
      have hpr : ∀ᵐ p : (Fin (n + 1) → ℝ) × ℝ ∂(volume.prod volume),
          onSimplex (n + 2) F_L2 ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) =
          onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) := by
        have h1 := hmp.quasiMeasurePreserving.ae hF_coe
        rw [Measure.volume_eq_prod] at h1
        filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
        have hel_p : el.symm p.swap = (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
        rw [hel_p] at hp
        have hon : onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) =
            F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) := by
          unfold onSimplex; by_cases hm : (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) p.2 p.1 ∈ simplex (n + 2)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, hF_supp _ hm]
        rw [hp, hon]
      filter_upwards [Measure.ae_ae_of_ae_prod hpr] with t ht
      unfold T_op; exact integral_congr_ae ht
    have hJ_last_congr : (∫ t : Fin (n + 1) → ℝ, T_op (Fin.last (n + 1)) F_L2 t ^ 2) =
        ∫ t : Fin (n + 1) → ℝ, T_op (Fin.last (n + 1)) F_raw t ^ 2 :=
      integral_congr_ae (hT_ae.mono fun t ht => by dsimp only; rw [ht])
    rw [hJ_last_congr]
    -- Expand `∫ t, (T_op last F_raw t)^2` as `∫ s in Ioo 0 1, ∫ s' in Ioo 0 1, (δ+Ms)⁻¹ (δ+Ms')⁻¹ ∫ t, f(t/(1-s)) f(t/(1-s'))`
    have hT_last_eval : ∀ t : Fin (n + 1) → ℝ,
        T_op (Fin.last (n + 1)) F_raw t =
        ∫ s in Ioo (0 : ℝ) 1, (δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • t) := fun t => by
      unfold T_op
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      have hon : onSimplex (n + 1 + 1) F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t) =
          F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t) := by
        unfold onSimplex; by_cases hm : (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t ∈ simplex (n + 1 + 1)
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hF_supp _ hm]
      rw [hon]
      dsimp only [F_raw]
      have hlast : (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t (Fin.last (n + 1)) = s :=
        Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last (n + 1)) s t
      have hinit : (fun i : Fin (n + 1) => (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) s t i.castSucc) = t := by
        ext i; rw [← congrFun Fin.succAbove_last i, Fin.insertNth_apply_succAbove]
      rw [hlast, hinit]
      by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> simp [hs]
    -- Key radial-scaling inner-product lower bound: for `s, s' ∈ Ioo 0 1`,
    -- `∫ t, f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t) ≥ (1 - s)^(n+1) * (1 - s')^(n+1)`!
    have hinner_ge : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ s' ∈ Ioo (0 : ℝ) 1,
        (1 - s) ^ (n + 1) * (1 - s') ^ (n + 1) ≤
          ∫ t : Fin (n + 1) → ℝ, f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t) := by
      have hordered : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b' ∈ Ioo (0 : ℝ) 1, b' ≤ a →
          (1 - a) ^ (n + 1) * (1 - b') ^ (n + 1) ≤
            ∫ t : Fin (n + 1) → ℝ, f_raw ((1 - a)⁻¹ • t) * f_raw ((1 - b')⁻¹ • t) := by
        intro a ha b' hb' hba
        have h1ma : 0 < 1 - a := sub_pos.mpr ha.2
        have h1mb : 0 < 1 - b' := sub_pos.mpr hb'.2
        have hrat_mem : (1 - a) / (1 - b') ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg h1ma.le h1mb.le, (div_le_one h1mb).mpr (by linarith)⟩
        -- Change variables `z = (1 - a)⁻¹ • t`, so `t = (1 - a) • z` and `(1 - b')⁻¹ • t = ((1 - a)/(1 - b')) • z`!
        have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
          (fun z : Fin (n + 1) → ℝ => f_raw z * f_raw (((1 - a) / (1 - b')) • z)) (le_of_lt h1ma)
        have hfr : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
        rw [hfr, smul_eq_mul] at hsc
        have heq_fn : (fun t : Fin (n + 1) → ℝ => f_raw ((1 - a)⁻¹ • t) * f_raw ((1 - b')⁻¹ • t)) =
            fun t => f_raw ((1 - a)⁻¹ • t) * f_raw (((1 - a) / (1 - b')) • ((1 - a)⁻¹ • t)) := by
          ext t; congr 2; rw [smul_smul]; congr 1; field_simp
        rw [heq_fn, hsc]
        have hge_I : (1 : ℝ) ≤ ∫ z : Fin (n + 1) → ℝ, f_raw z * f_raw (((1 - a) / (1 - b')) • z) := by
          refine le_trans (le_of_eq hf_I.symm) ?_
          have hint_sq : Integrable (fun z : Fin (n + 1) → ℝ => f_raw z ^ 2) volume := by
            refine ((integrableOn_const (s := simplex (n + 1)) (C := B ^ 2)
              (ne_of_lt (simplex_isCompact (n + 1)).measure_lt_top)).integrable_indicator
              (simplex_measurableSet (n + 1))).mono' (hf_meas.pow_const 2).aestronglyMeasurable
              (Eventually.of_forall fun z => ?_)
            by_cases hz : z ∈ simplex (n + 1)
            · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
              nlinarith [(hf_bd z).1, (hf_bd z).2]
            · rw [Set.indicator_of_notMem hz, hf_zero z hz, zero_pow two_ne_zero, norm_zero]
          have hint_prod : Integrable (fun z : Fin (n + 1) → ℝ =>
              f_raw z * f_raw (((1 - a) / (1 - b')) • z)) volume := by
            refine ((integrableOn_const (s := simplex (n + 1)) (C := B ^ 2)
              (ne_of_lt (simplex_isCompact (n + 1)).measure_lt_top)).integrable_indicator
              (simplex_measurableSet (n + 1))).mono'
              (hf_meas.mul (hf_meas.comp ((measurable_const (a := (1 - a) / (1 - b'))).smul measurable_id))).aestronglyMeasurable
              (Eventually.of_forall fun z => ?_)
            by_cases hz : z ∈ simplex (n + 1)
            · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg (mul_nonneg (hf_bd _).1 (hf_bd _).1)]
              nlinarith [(hf_bd z).1, (hf_bd z).2, (hf_bd (((1 - a) / (1 - b')) • z)).1,
                (hf_bd (((1 - a) / (1 - b')) • z)).2]
            · rw [Set.indicator_of_notMem hz, hf_zero z hz, zero_mul, norm_zero]
          refine integral_mono hint_sq hint_prod fun z => ?_
          by_cases hz : z ∈ simplex (n + 1)
          · rw [sq]; exact mul_le_mul_of_nonneg_left (hf_rad z hz _ hrat_mem) (hf_bd z).1
          · rw [hf_zero z hz, zero_pow two_ne_zero, zero_mul]
        have hpow_le : (1 - a) ^ (n + 1) * (1 - b') ^ (n + 1) ≤ (1 - a) ^ (n + 1) :=
          mul_le_of_le_one_right (pow_nonneg h1ma.le _) (pow_le_one₀ h1mb.le (by linarith [hb'.1]))
        exact le_trans hpow_le (by nlinarith [pow_nonneg h1ma.le (n + 1)])
      intro s hs s' hs'
      rcases le_total s' s with hle | hle
      · exact hordered s hs s' hs' hle
      · rw [mul_comm ((1 - s) ^ (n + 1))]
        simpa only [mul_comm (f_raw ((1 - s)⁻¹ • _))] using hordered s' hs' s hs hle
    -- Apply Tonelli (`lintegral`!) to avoid any 3-variable Bochner integrability boilerplate!
    have hnn_T : ∀ t, 0 ≤ T_op (Fin.last (n + 1)) F_raw t := fun t => by
      rw [hT_last_eval t]
      refine setIntegral_nonneg measurableSet_Ioo fun s hs =>
        mul_nonneg (inv_nonneg.mpr (by nlinarith [hs.1])) (hf_bd _).1
    have hsq_lint : ENNReal.ofReal (1 : ℝ) ≤
        ∫⁻ t : Fin (n + 1) → ℝ, ENNReal.ofReal ((T_op (Fin.last (n + 1)) F_raw t) ^ 2) := by
      have hT_lint : ∀ t : Fin (n + 1) → ℝ,
          ENNReal.ofReal (T_op (Fin.last (n + 1)) F_raw t) =
          ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • t)) := fun t => by
        rw [hT_last_eval t]
        have hint_t : IntegrableOn (fun s : ℝ => (δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • t))
            (Ioo (0 : ℝ) 1) volume := by
          refine (integrableOn_const (C := δ⁻¹ * B) (by simp)).mono' ?_ ?_
          · exact (((measurable_const.add (measurable_const.mul measurable_id)).inv).mul
              (hf_meas.comp (((measurable_const.sub measurable_id).inv).smul measurable_const))).aestronglyMeasurable
          · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
            have hden : δ ≤ δ + M * s := by nlinarith [hs.1]
            rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (hf_bd _).1)]
            exact mul_le_mul (inv_anti₀ hδ_pos hden) (hf_bd _).2 (hf_bd _).1 (inv_nonneg.mpr hδ_pos.le)
        exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact mul_nonneg (inv_nonneg.mpr (by nlinarith [hs.1])) (hf_bd _).1)
      have hm_pair : Measurable (fun p : (Fin (n + 1) → ℝ) × (ℝ × ℝ) =>
          ENNReal.ofReal ((δ + M * p.2.1)⁻¹ * (δ + M * p.2.2)⁻¹ *
            (f_raw ((1 - p.2.1)⁻¹ • p.1) * f_raw ((1 - p.2.2)⁻¹ • p.1)))) := by
        refine ENNReal.measurable_ofReal.comp ?_
        have h1 : Measurable (fun p : (Fin (n + 1) → ℝ) × (ℝ × ℝ) => (δ + M * p.2.1)⁻¹) :=
          (measurable_const.add (measurable_const.mul (measurable_fst.comp measurable_snd))).inv
        have h2 : Measurable (fun p : (Fin (n + 1) → ℝ) × (ℝ × ℝ) => (δ + M * p.2.2)⁻¹) :=
          (measurable_const.add (measurable_const.mul (measurable_snd.comp measurable_snd))).inv
        have h3 : Measurable (fun p : (Fin (n + 1) → ℝ) × (ℝ × ℝ) => f_raw ((1 - p.2.1)⁻¹ • p.1)) :=
          hf_meas.comp (((measurable_const.sub (measurable_fst.comp measurable_snd)).inv).smul measurable_fst)
        have h4 : Measurable (fun p : (Fin (n + 1) → ℝ) × (ℝ × ℝ) => f_raw ((1 - p.2.2)⁻¹ • p.1)) :=
          hf_meas.comp (((measurable_const.sub (measurable_snd.comp measurable_snd)).inv).smul measurable_fst)
        exact (h1.mul h2).mul (h3.mul h4)
      have hstep1 : ∫⁻ t : Fin (n + 1) → ℝ, ENNReal.ofReal ((T_op (Fin.last (n + 1)) F_raw t) ^ 2) =
          ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ s' in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹) *
              ∫⁻ t : Fin (n + 1) → ℝ, ENNReal.ofReal (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t)) := by
        have hsq_eq : ∀ t : Fin (n + 1) → ℝ,
            ENNReal.ofReal ((T_op (Fin.last (n + 1)) F_raw t) ^ 2) =
            ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ s' in Ioo (0 : ℝ) 1,
              ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹ *
                (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t))) := fun t => by
          rw [sq, ENNReal.ofReal_mul (hnn_T t), hT_lint t]
          rw [← lintegral_const_mul' _ _ (by rw [← hT_lint t]; exact ENNReal.ofReal_ne_top)]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioo fun s' hs' => ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (by nlinarith [hs'.1])) (hf_bd _).1)]
          congr 1; ring
        simp_rw [hsq_eq]
        -- Swap `t` inside `(s, s')` via `lintegral_lintegral_swap` twice
        rw [lintegral_lintegral_swap (f := fun t s => ∫⁻ s' in Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹ *
            (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t))))]
        · refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
          rw [lintegral_lintegral_swap (f := fun t s' =>
            ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹ *
              (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t))))]
          · refine setLIntegral_congr_fun measurableSet_Ioo fun s' hs' => ?_
            have hpull : ∀ t, ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹ *
                (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t))) =
                ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹) *
                ENNReal.ofReal (f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t)) := fun t =>
              ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (by nlinarith [hs.1]))
                (inv_nonneg.mpr (by nlinarith [hs'.1])))
            simp_rw [hpull]
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · exact (hm_pair.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable
        · exact (Measurable.lintegral_prod_right' (f := fun p : ((Fin (n + 1) → ℝ) × ℝ) × ℝ =>
            ENNReal.ofReal ((δ + M * p.1.2)⁻¹ * (δ + M * p.2)⁻¹ *
              (f_raw ((1 - p.1.2)⁻¹ • p.1.1) * f_raw ((1 - p.2)⁻¹ • p.1.1))))
            (hm_pair.comp ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))).aemeasurable
      rw [hstep1]
      have hD_lint : ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - s) ^ (n + 1) / (δ + M * s)) = ENNReal.ofReal 1 := by
        conv_rhs => rw [← hD_eq]
        dsimp only [D]
        have hintD : IntegrableOn (fun s : ℝ => (1 - s) ^ (n + 1) / (δ + M * s)) (Ioo (0 : ℝ) 1) volume :=
          (((continuousOn_const.sub continuousOn_id).pow (n + 1)).div
            (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            fun s hs => ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintD
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact div_nonneg (pow_nonneg (by linarith [hs.2]) _) (by nlinarith [hs.1]))).symm
      have hprod_D : ENNReal.ofReal (1 : ℝ) =
          ∫⁻ s in Ioo (0 : ℝ) 1, ∫⁻ s' in Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((δ + M * s)⁻¹ * (δ + M * s')⁻¹) *
              ENNReal.ofReal ((1 - s) ^ (n + 1) * (1 - s') ^ (n + 1)) := by
        have h1 : ENNReal.ofReal (1 : ℝ) = ENNReal.ofReal 1 * ENNReal.ofReal 1 := by simp
        rw [h1, ← hD_lint, ← lintegral_const_mul' _ _ (by rw [hD_lint]; exact ENNReal.ofReal_ne_top)]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_congr_fun measurableSet_Ioo fun s' hs' => ?_
        rw [← ENNReal.ofReal_mul (div_nonneg (pow_nonneg (by linarith [hs'.2]) _) (by nlinarith [hs'.1])),
          ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (by nlinarith [hs.1]))
            (inv_nonneg.mpr (by nlinarith [hs'.1])))]
        congr 1; ring
      rw [hprod_D]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
      refine setLIntegral_mono' measurableSet_Ioo fun s' hs' => ?_
      gcongr
      have hint_ss : Integrable (fun t : Fin (n + 1) → ℝ =>
          f_raw ((1 - s)⁻¹ • t) * f_raw ((1 - s')⁻¹ • t)) volume := by
        refine ((integrableOn_const (s := simplex (n + 1)) (C := B ^ 2)
          (ne_of_lt (simplex_isCompact (n + 1)).measure_lt_top)).integrable_indicator
          (simplex_measurableSet (n + 1))).mono'
          ((hf_meas.comp ((measurable_const (a := (1 - s)⁻¹)).smul measurable_id)).mul
            (hf_meas.comp ((measurable_const (a := (1 - s')⁻¹)).smul measurable_id))).aestronglyMeasurable
          (Eventually.of_forall fun t => ?_)
        by_cases ht : t ∈ simplex (n + 1)
        · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (mul_nonneg (hf_bd _).1 (hf_bd _).1)]
          nlinarith [(hf_bd ((1 - s)⁻¹ • t)).1, (hf_bd ((1 - s)⁻¹ • t)).2,
            (hf_bd ((1 - s')⁻¹ • t)).1, (hf_bd ((1 - s')⁻¹ • t)).2]
        · have hnot : (1 - s)⁻¹ • t ∉ simplex (n + 1) := fun hm => ht ⟨fun i =>
            nonneg_of_mul_nonneg_right (hm.1 i) (inv_pos.mpr (sub_pos.mpr hs.2)), by
            have hsum := hm.2
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
            have h1 := (inv_mul_le_iff₀ (sub_pos.mpr hs.2)).mp hsum
            linarith [hs.1]⟩
          rw [Set.indicator_of_notMem ht, hf_zero _ hnot, zero_mul, norm_zero]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_ss
        (Eventually.of_forall fun t => mul_nonneg (hf_bd _).1 (hf_bd _).1)]
      exact ENNReal.ofReal_le_ofReal (hinner_ge s hs s' hs')
    -- Convert `lintegral` back to Bochner integral via `ofReal_integral_eq_lintegral_ofReal`
    have hint_Jlast : Integrable (fun t : Fin (n + 1) → ℝ => (T_op (Fin.last (n + 1)) F_raw t) ^ 2) volume := by
      have hm_Tlast : StronglyMeasurable (fun t : Fin (n + 1) → ℝ => T_op (Fin.last (n + 1)) F_raw t) := by
        let el' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
        have hjoint : Measurable (fun q : (Fin (n + 1) → ℝ) × ℝ =>
            onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) q.2 q.1)) :=
          (hF_meas.indicator (simplex_measurableSet (n + 2))).comp
            (el'.symm.measurable.comp (measurable_snd.prodMk measurable_fst))
        exact hjoint.stronglyMeasurable.integral_prod_right'
      refine ((integrableOn_const (s := simplex (n + 1)) (C := (δ⁻¹ * B) ^ 2)
        (ne_of_lt (simplex_isCompact (n + 1)).measure_lt_top)).integrable_indicator
        (simplex_measurableSet (n + 1))).mono' (hm_Tlast.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ simplex (n + 1)
      · rw [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _)]
        have hT_le : T_op (Fin.last (n + 1)) F_raw t ≤ δ⁻¹ * B := by
          rw [hT_last_eval t]
          calc ∫ s in Ioo (0 : ℝ) 1, (δ + M * s)⁻¹ * f_raw ((1 - s)⁻¹ • t)
              ≤ ∫ _s in Ioo (0 : ℝ) 1, (δ⁻¹ * B) := by
                refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo fun s hs => ?_
                · refine (integrableOn_const (C := δ⁻¹ * B) (by simp)).mono'
                    (((measurable_const.add (measurable_const.mul measurable_id)).inv).mul
                      (hf_meas.comp (((measurable_const.sub measurable_id).inv).smul measurable_const))).aestronglyMeasurable ?_
                  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s' hs'
                  have hden : δ ≤ δ + M * s' := by nlinarith [hs'.1]
                  rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith)) (hf_bd _).1)]
                  exact mul_le_mul (inv_anti₀ hδ_pos hden) (hf_bd _).2 (hf_bd _).1 (inv_nonneg.mpr hδ_pos.le)
                · have hden : δ ≤ δ + M * s := by nlinarith [hs.1]
                  exact mul_le_mul (inv_anti₀ hδ_pos hden) (hf_bd _).2 (hf_bd _).1 (inv_nonneg.mpr hδ_pos.le)
            _ = δ⁻¹ * B := by
                rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                  ENNReal.toReal_ofReal zero_le_one, one_mul]
        nlinarith [hnn_T t]
      · rw [Set.indicator_of_notMem ht]
        have hT0 : T_op (Fin.last (n + 1)) F_raw t = 0 := by
          rw [hT_last_eval t]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
          have hnot : (1 - s)⁻¹ • t ∉ simplex (n + 1) := fun hm => ht ⟨fun i =>
            nonneg_of_mul_nonneg_right (hm.1 i) (inv_pos.mpr (sub_pos.mpr hs.2)), by
            have hsum := hm.2
            simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum
            have h1 := (inv_mul_le_iff₀ (sub_pos.mpr hs.2)).mp hsum
            linarith [hs.1]⟩
          rw [hf_zero _ hnot, mul_zero]
        rw [hT0, zero_pow two_ne_zero, norm_zero]
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_Jlast
      (Eventually.of_forall fun t => sq_nonneg _)] at hsq_lint
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hsq_lint
  -- Step 3: Conclude `(M + δ) * ‖F_L2‖^2 ≤ ∑_i J_i(F_L2) ≤ M_{n+2} * ‖F_L2‖^2`, so `M + δ₀ ≤ M + δ ≤ M_{n+2}`!
  have hI_pos : 0 < ‖F_L2‖ ^ 2 := by
    rw [hI_val]
    have hle : ∫ _s in Ioo (0 : ℝ) (1 / 2), ((1 / 2 : ℝ) ^ (n + 1) / (δ + M) ^ 2) ≤
        ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 1) / (δ + M * s) ^ 2 := by
      have hsub : ∫ s in Ioo (0 : ℝ) (1 / 2), (1 - s) ^ (n + 1) / (δ + M * s) ^ 2 ≤
          ∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 1) / (δ + M * s) ^ 2 :=
        setIntegral_mono_set
          ((((continuousOn_const.sub continuousOn_id).pow (n + 1)).div
            ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
            fun s hs => pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              exact div_nonneg (pow_nonneg (by linarith [hs.2]) _) (sq_nonneg _))
          (Eventually.of_forall fun s hs => ⟨hs.1, lt_trans hs.2 (by norm_num)⟩)
      have hlo : ∫ _s in Ioo (0 : ℝ) (1 / 2), ((1 / 2 : ℝ) ^ (n + 1) / (δ + M) ^ 2) ≤
          ∫ s in Ioo (0 : ℝ) (1 / 2), (1 - s) ^ (n + 1) / (δ + M * s) ^ 2 := by
        have hint_half : IntegrableOn (fun s : ℝ => (1 - s) ^ (n + 1) / (δ + M * s) ^ 2) (Ioo (0 : ℝ) (1 / 2)) volume :=
          ((((continuousOn_const.sub (continuousOn_id (s := Icc (0 : ℝ) 1))).pow (n + 1)).div
            ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id (s := Icc (0 : ℝ) 1)))).pow 2)
            fun s hs => pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1]))).integrableOn_Icc.mono_set
            (fun s hs => ⟨le_of_lt hs.1, le_of_lt (lt_trans hs.2 (by norm_num))⟩))
        refine setIntegral_mono_on (integrableOn_const (by simp)) hint_half
          measurableSet_Ioo fun s hs =>
          div_le_div₀ (pow_nonneg (by linarith [hs.2]) _)
            (pow_le_pow_left₀ (by norm_num) (by linarith [hs.2]) _)
            (sq_pos_of_pos (by nlinarith [hs.1]))
            (sq_le_sq' (by nlinarith [hs.1, hs.2]) (by nlinarith [hs.2]))
      exact le_trans hlo hsub
    have hval : ∫ _s in Ioo (0 : ℝ) (1 / 2), ((1 / 2 : ℝ) ^ (n + 1) / (δ + M) ^ 2) =
        (1 / 2) * ((1 / 2 : ℝ) ^ (n + 1) / (δ + M) ^ 2) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal (by norm_num)]
    have hpos : 0 < (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) / (δ + M) ^ 2) := by positivity
    linarith
  have hcomb : (M + δ) * ‖F_L2‖ ^ 2 ≤ ∑ i : Fin (n + 2), J_func i F_L2 := by
    rw [Fin.sum_univ_castSucc, hJ_init, hI_val]
    have hintA : IntegrableOn (fun s : ℝ => (1 - s) ^ (n + 1) / (δ + M * s) ^ 2) (Ioo (0 : ℝ) 1) volume :=
      (((continuousOn_const.sub continuousOn_id).pow (n + 1)).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
        fun s hs => pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hintB : IntegrableOn (fun s : ℝ => (1 - s) ^ (n + 2) / (δ + M * s) ^ 2) (Ioo (0 : ℝ) 1) volume :=
      (((continuousOn_const.sub continuousOn_id).pow (n + 2)).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
        fun s hs => pow_ne_zero 2 (ne_of_gt (by dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]; nlinarith [hs.1]))).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hdiff_D : (M + δ) * (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 1) / (δ + M * s) ^ 2) -
        M * (∫ s in Ioo (0 : ℝ) 1, (1 - s) ^ (n + 2) / (δ + M * s) ^ 2) = 1 := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (hintA.const_mul _) (hintB.const_mul _)]
      conv_rhs => rw [← hD_eq]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
      have hne : δ + M * s ≠ 0 := by nlinarith [hs.1]
      have hpow : (1 - s) ^ (n + 2) = (1 - s) ^ (n + 1) * (1 - s) := pow_succ (1 - s) (n + 1)
      rw [hpow]; field_simp; ring
    linarith
  have hray : ∑ i : Fin (n + 2), J_func i F_L2 ≤ M_var (fun _ : Fin (n + 2) => (1 : ℝ)) * ‖F_L2‖ ^ 2 := by
    have h1 := inner_A_u_le_M_var (fun _ : Fin (n + 2) => (1 : ℝ)) F_L2
    rw [inner_A_u_self] at h1
    simpa only [one_mul] using h1
  have hM_ge : M + δ ≤ M_var (fun _ : Fin (n + 2) => (1 : ℝ)) :=
    le_of_mul_le_mul_right (le_trans hcomb hray) hI_pos
  linarith [hδ_mem.1]

/-! ## Section 3: Explicit Large-`w` Bounds (`w ≥ 10000`) for Residual Clique Collapse -/

/-- Explicit lower bound `M_{n+1} ≥ log (n + 2) - 7 / 10` for all `n ≥ 9998` (i.e. `w = n + 2 ≥ 10000`,
Paper III, residual clique numbers `s ≥ 10000`). -/
theorem Mk_ge_log_sub_seven_tenths {n : ℕ} (hn : 9998 ≤ n) :
    Real.log ((n + 2 : ℕ) : ℝ) - 7 / 10 ≤ M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := by
  have hn1_ge : 9999 ≤ n + 1 := by omega
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set h : ℝ := 1 / ((n + 1 : ℕ) : ℝ)
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 / 9999 := by
    dsimp only [h]; exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn1_ge)
  -- `M_{n+1} ≥ radiusE h`
  have hM_ge_E : radiusE h ≤ M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := Mk_ge_radius_E n
  -- Rewrite `radiusE h ≥ ∫ x in Ioo h 1, exp (-x) / x + ∫ x in Ioo 1 2, exp (-x) / x`
  have hE_ge_shift : (∫ x in Ioo h 1, Real.exp (-x) / x) + (∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / x) ≤
      radiusE h := by
    have hshift : ∫ u in Ioo (0 : ℝ) (2 - h), Real.exp (-u) / (h + u) ≤ radiusE h :=
      setIntegral_mono_set (integrableOn_exp_div_add hh_pos)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            exact div_nonneg (Real.exp_pos _).le (by linarith [Set.mem_Ioi.mp hu]))
        (Eventually.of_forall fun u hu => Set.mem_Ioi.mpr hu.1)
    have hch : ∫ x in Ioo h 2, Real.exp (-x) / x ≤ ∫ u in Ioo (0 : ℝ) (2 - h), Real.exp (-u) / (h + u) := by
      have h1 : ∫ x in Ioo h 2, Real.exp (-x) / x =
          Real.exp (-h) * ∫ u in Ioo (0 : ℝ) (2 - h), Real.exp (-u) / (h + u) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : h ≤ 2),
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ 2 - h),
          ← intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_add_left (fun x : ℝ => Real.exp (-x) / x) h (a := 0) (b := 2 - h)
        simp only [add_zero, add_sub_cancel] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [show -(h + u) = -h + -u by ring, Real.exp_add]; ring
      rw [h1]
      have hnn : 0 ≤ ∫ u in Ioo (0 : ℝ) (2 - h), Real.exp (-u) / (h + u) :=
        setIntegral_nonneg measurableSet_Ioo fun u hu => div_nonneg (Real.exp_pos _).le (by linarith [hu.1])
      exact mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (by linarith))
    have hsplit : (∫ x in Ioo h 1, Real.exp (-x) / x) + (∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / x) =
        ∫ x in Ioo h 2, Real.exp (-x) / x := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : h ≤ 1),
        ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
        ← intervalIntegral.integral_of_le (by linarith : h ≤ 2)]
      exact intervalIntegral.integral_add_adjacent_intervals
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun x hx => ne_of_gt (by rw [uIcc_of_le (by linarith)] at hx; dsimp only [id_eq]; linarith [hx.1])).intervalIntegrable
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun x hx => ne_of_gt (by rw [uIcc_of_le (by norm_num)] at hx; dsimp only [id_eq]; linarith [hx.1])).intervalIntegrable
    linarith
  -- Part 1: On `[h, 1]`, `exp (-x) ≥ 1 - x + x^2/2 - x^3/6`
  have hexp_poly : ∀ x : ℝ, 0 ≤ x → 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
    intro x hx
    have h2 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by
      linarith [Real.add_one_le_exp (-t)]
    have h3 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht => by
      let φ : ℝ → ℝ := fun s => 1 - s + s ^ 2 / 2 - Real.exp (-s)
      have hmono : MonotoneOn φ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun s _ => (by fun_prop : Continuous φ).continuousAt.continuousWithinAt)
        (fun s _ => (by fun_prop : Differentiable ℝ φ).differentiableAt.differentiableWithinAt)
        fun s hs => by
          have hd : HasDerivAt φ (-1 + s + Real.exp (-s)) s := by
            have hd1 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2) (-1 + s) s := by
              have ha := (hasDerivAt_id s).const_sub 1
              have hb := ((hasDerivAt_pow 2 s).div_const 2)
              have hab := ha.add hb
              convert hab using 1
              · ext u; simp only [Pi.add_apply, id_eq]
              · simp
            have hd2 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
              simpa using (hasDerivAt_id s).neg.exp
            convert hd1.sub hd2 using 1; ring
          rw [hd.deriv]; linarith [h2 s (interior_subset hs)]
      have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
      dsimp only [φ] at h0; norm_num at h0; linarith
    let ψ : ℝ → ℝ := fun s => Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)
    have hmono : MonotoneOn ψ (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ => (by fun_prop : Continuous ψ).continuousAt.continuousWithinAt)
      (fun s _ => (by fun_prop : Differentiable ℝ ψ).differentiableAt.differentiableWithinAt)
      fun s hs => by
        have hd : HasDerivAt ψ (-Real.exp (-s) + (1 - s + s ^ 2 / 2)) s := by
          have hd1 : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-s)) s := by
            simpa using (hasDerivAt_id s).neg.exp
          have hd2 : HasDerivAt (fun u : ℝ => 1 - u + u ^ 2 / 2 - u ^ 3 / 6) (-1 + s - s ^ 2 / 2) s := by
            have ha := (hasDerivAt_id s).const_sub 1
            have hb := ((hasDerivAt_pow 2 s).div_const 2)
            have hc := ((hasDerivAt_pow 3 s).div_const 6)
            have habc := (ha.add hb).sub hc
            convert habc using 1
            · ext u; simp only [Pi.add_apply, Pi.sub_apply, id_eq]
            · simp; ring
          convert hd1.sub hd2 using 1; ring
        rw [hd.deriv]; linarith [h3 s (interior_subset hs)]
    have h0 := hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx
    dsimp only [ψ] at h0; norm_num at h0; linarith
  have hint1_ge : Real.log ((n + 1 : ℕ) : ℝ) - 1 + 1 / 4 - 1 / 18 ≤ ∫ x in Ioo h 1, Real.exp (-x) / x := by
    have hmono : ∫ x in Ioo h 1, (x⁻¹ - 1 + x / 2 - x ^ 2 / 6) ≤ ∫ x in Ioo h 1, Real.exp (-x) / x := by
      have hint_lhs : IntegrableOn (fun x : ℝ => x⁻¹ - 1 + x / 2 - x ^ 2 / 6) (Ioo h 1) volume :=
        (((((continuousOn_id (s := Icc h 1)).inv₀ fun x hx => ne_of_gt (by dsimp only [id_eq]; linarith [hx.1])).sub
          continuousOn_const).add (continuousOn_id.div_const 2)).sub
          ((continuousOn_id.pow 2).div_const 6)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hint_rhs : IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioo h 1) volume :=
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun x hx => ne_of_gt (by dsimp only [id_eq]; linarith [hx.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioo fun x hx => ?_
      have hx0 : 0 < x := lt_trans hh_pos hx.1
      have h1 := hexp_poly x hx0.le
      have hdiv := div_le_div_of_nonneg_right h1 hx0.le
      have heq : (1 - x + x ^ 2 / 2 - x ^ 3 / 6) / x = x⁻¹ - 1 + x / 2 - x ^ 2 / 6 := by
        field_simp
      linarith
    have hval : ∫ x in Ioo h 1, (x⁻¹ - 1 + x / 2 - x ^ 2 / 6) =
        Real.log ((n + 1 : ℕ) : ℝ) - (1 - h) + (1 - h ^ 2) / 4 - (1 - h ^ 3) / 18 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith : h ≤ 1)]
      let G : ℝ → ℝ := fun x => Real.log x - x + x ^ 2 / 4 - x ^ 3 / 18
      have hderiv : ∀ x ∈ Set.uIcc h 1, HasDerivAt G (x⁻¹ - 1 + x / 2 - x ^ 2 / 6) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : h ≤ 1)] at hx
        have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le hh_pos hx.1)
        have hd1 := Real.hasDerivAt_log hx0
        have hd2 := hasDerivAt_id x
        have hd3 := (hasDerivAt_pow 2 x).div_const 4
        have hd4 := (hasDerivAt_pow 3 x).div_const 18
        have hcomb := ((hd1.sub hd2).add hd3).sub hd4
        convert hcomb using 1
        · ext u; simp only [G, Pi.add_apply, Pi.sub_apply, id_eq]
        · simp; ring
      have hcont : ContinuousOn (fun x : ℝ => x⁻¹ - 1 + x / 2 - x ^ 2 / 6) (Set.uIcc h 1) := by
        rw [Set.uIcc_of_le (by linarith : h ≤ 1)]
        exact ((((continuousOn_id (s := Icc h 1)).inv₀ fun x hx => ne_of_gt (by dsimp only [id_eq]; linarith [hx.1])).sub
          continuousOn_const).add (continuousOn_id.div_const 2)).sub ((continuousOn_id.pow 2).div_const 6)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      dsimp only [G]
      rw [Real.log_one, show Real.log h = -Real.log ((n + 1 : ℕ) : ℝ) by dsimp only [h]; rw [one_div, Real.log_inv]]
      ring
    have hrem1 : h ^ 2 / 4 ≤ h := by
      have hsq : h ^ 2 ≤ h := by
        rw [sq]; exact mul_le_of_le_one_right hh_pos.le (by linarith [hh_le])
      linarith [sq_nonneg h]
    have hrem2 : 0 ≤ h ^ 3 / 18 := by positivity
    linarith
  -- Part 2: On `[1, 2]`, `exp (-x) / x ≥ exp (-x) / 2`, integral = `(e⁻¹ - e⁻²) / 2 > 115 / 1000`
  have hint2_ge : (115 / 1000 : ℝ) ≤ ∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / x := by
    have hmono : ∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / 2 ≤ ∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / x := by
      refine setIntegral_mono_on
        (((Real.continuous_exp.comp continuous_neg).continuousOn.div_const 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
          fun x hx => ne_of_gt (by dsimp only [id_eq]; linarith [hx.1])).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        measurableSet_Ioo fun x hx =>
        div_le_div_of_nonneg_left (Real.exp_pos _).le (by linarith [hx.1]) (le_of_lt hx.2)
    have hval : ∫ x in Ioo (1 : ℝ) 2, Real.exp (-x) / 2 = (Real.exp (-1) - Real.exp (-2)) / 2 := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      let G : ℝ → ℝ := fun x => -Real.exp (-x) / 2
      have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) 2, HasDerivAt G (Real.exp (-x) / 2) x := fun x _ => by
        have hd := ((hasDerivAt_id x).neg.exp).neg.div_const 2
        convert hd using 1
        · ext u; simp only [G, Pi.neg_apply, id_eq]
        · simp only [Pi.neg_apply, id_eq]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((Real.continuous_exp.comp continuous_neg).continuousOn.div_const 2).intervalIntegrable]
      dsimp only [G]; ring
    have he_lo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he_hi : Real.exp 1 < (2719 / 1000 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hinv_lo : (1000 / 2719 : ℝ) < Real.exp (-1) := by
      rw [Real.exp_neg, show (1000 / 2719 : ℝ) = (2719 / 1000 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (Real.exp_pos 1) he_hi
    have hinv_hi : Real.exp (-1) < (1000 / 2718 : ℝ) := by
      rw [Real.exp_neg, show (1000 / 2718 : ℝ) = (2718 / 1000 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) he_lo
    have hexp2 : Real.exp (-2) = Real.exp (-1) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hval, hexp2] at hmono
    have hquad : (23 / 100 : ℝ) ≤ Real.exp (-1) - Real.exp (-1) ^ 2 := by
      have hsq : Real.exp (-1) ^ 2 < (1000 / 2718 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hinv_hi (Real.exp_pos _).le two_ne_zero
      norm_num at hsq; linarith
    linarith
  have hlog_diff : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) ≤ 1 / 9999 := by
    have hdiv : Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
      (Real.log_div (by positivity) (ne_of_gt hn1_pos)).symm
    rw [hdiv]
    have hle := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ)) hn1_pos)
    have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = h := by
      dsimp only [h]; push_cast; field_simp; ring
    linarith [hh_le]
  linarith

/-- Explicit lower bound `((n + 3) : ℝ) * (M_{n+2} - M_{n+1}) ≥ 1 / (n + 2)` for all `n ≥ 9998`
(i.e. `w = n + 2 ≥ 10000`, Paper III, residual clique numbers `s ≥ 10000`). -/
theorem g_w_ge_one_div_w {n : ℕ} (hn : 9998 ≤ n) :
    (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) *
      (M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ))) := by
  have hn1_ge : 9999 ≤ n + 1 := by omega
  have hM_lo := Mk_ge_log_sub_seven_tenths hn
  have hM_hi : M_var (fun _ : Fin (n + 1) => (1 : ℝ)) ≤ Real.log ((n + 1 : ℕ) : ℝ) + 1 / 500 := by
    have hfib : M_var (fun _ : Fin (n + 1) => (1 : ℝ)) ≤
        ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      cases n with
      | zero => omega
      | succ m =>
        have hfib' := Mk_le_k_log_k_div m
        convert hfib' using 1
        push_cast; ring_nf
    have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) / 500 := by
      have hlog1000 : Real.log (1000 : ℝ) ≤ 7 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (27 / 10 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
        have h7 : ((27 / 10 : ℝ) ^ 7) ≤ Real.exp 7 := by
          rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (by norm_num) he 7
        norm_num at h7; linarith
      have hdiv := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 1000 by positivity)
      rw [Real.log_div (by positivity) (by norm_num)] at hdiv
      have hn_r : (9998 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast at hdiv ⊢; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hstep : ((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) - Real.log ((n + 1 : ℕ) : ℝ) =
        Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
      push_cast; field_simp; ring
    have hdiv_le : Real.log ((n + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / 500 :=
      (div_le_iff₀ hn_pos).mpr (by linarith)
    linarith
  have hH_hi : harmonicSum (n + 1) ≤ 1 + Real.log ((n + 1 : ℕ) : ℝ) := harmonicSum_le_one_add_log n
  have hinc := Mk_increment_lower_bound n
  dsimp only at hinc
  have hlogw_ge : (8.5 : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h9 : Real.exp (9 : ℝ) ≤ (272 / 100 : ℝ) ^ 9 := by
      rw [show (9 : ℝ) = (9 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (le_of_lt he) 9
    have h85 : Real.exp (8.5 : ℝ) ≤ Real.exp 9 := Real.exp_le_exp.mpr (by norm_num)
    have hw_r : (10000 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 10000 ≤ n + 2)
    norm_num at h9; linarith
  have hM_gt7 : (7.8 : ℝ) ≤ M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := by linarith
  have hlogn_le_logw : Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by push_cast; linarith)
  have hexp_bound : Real.exp (M_var (fun _ : Fin (n + 1) => (1 : ℝ)) + harmonicSum (n + 1)) ≤
      (2.8 : ℝ) * ((n + 2 : ℕ) : ℝ) ^ 2 := by
    have hsum : M_var (fun _ : Fin (n + 1) => (1 : ℝ)) + harmonicSum (n + 1) ≤
        1.002 + 2 * Real.log ((n + 2 : ℕ) : ℝ) := by linarith
    have hexp_1002 : Real.exp (1.002 : ℝ) ≤ 2.8 := by
      have he : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h002 : Real.exp (0.002 : ℝ) ≤ 1.01 := by
        have h := Real.add_one_le_exp (-(0.002 : ℝ))
        have hinv : Real.exp (0.002 : ℝ) = (Real.exp (-(0.002 : ℝ)))⁻¹ := by rw [Real.exp_neg, inv_inv]
        rw [hinv]; exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
      rw [show (1.002 : ℝ) = 1 + 0.002 by norm_num, Real.exp_add]
      have hprod : Real.exp 1 * Real.exp (0.002 : ℝ) ≤ (272 / 100 : ℝ) * 1.01 :=
        mul_le_mul he.le h002 (Real.exp_pos _).le (by norm_num)
      norm_num at hprod; linarith
    calc Real.exp (M_var (fun _ : Fin (n + 1) => (1 : ℝ)) + harmonicSum (n + 1))
        ≤ Real.exp (1.002 + 2 * Real.log ((n + 2 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hsum
      _ = Real.exp 1.002 * Real.exp (2 * Real.log ((n + 2 : ℕ) : ℝ)) := Real.exp_add _ _
      _ = Real.exp 1.002 * ((n + 2 : ℕ) : ℝ) ^ 2 := by
          rw [show (2 : ℝ) * Real.log ((n + 2 : ℕ) : ℝ) = (2 : ℕ) * Real.log ((n + 2 : ℕ) : ℝ) by norm_num,
            Real.exp_nat_mul, Real.exp_log (by positivity)]
      _ ≤ 2.8 * ((n + 2 : ℕ) : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hexp_1002 (sq_nonneg _)
  have hden_pos : 0 < Real.exp (M_var (fun _ : Fin (n + 1) => (1 : ℝ)) + harmonicSum (n + 1)) - 1 := by
    have h := Real.add_one_le_exp (M_var (fun _ : Fin (n + 1) => (1 : ℝ)) + harmonicSum (n + 1))
    linarith [harmonicSum_nonneg (n + 1)]
  have hlower : (7.8 : ℝ) / (2.8 * ((n + 2 : ℕ) : ℝ) ^ 2) ≤
      M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := by
    refine le_trans ?_ hinc
    exact div_le_div₀ (by linarith) hM_gt7 hden_pos (by linarith)
  have hw_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hmul : ((n + 3 : ℕ) : ℝ) * (7.8 / (2.8 * ((n + 2 : ℕ) : ℝ) ^ 2)) ≥ 1 / ((n + 2 : ℕ) : ℝ) := by
    rw [ge_iff_le, div_le_iff₀ hw_pos]
    have hne : 2.8 * ((n + 2 : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
    have heq : ((n + 3 : ℕ) : ℝ) * (7.8 / (2.8 * ((n + 2 : ℕ) : ℝ) ^ 2)) * ((n + 2 : ℕ) : ℝ) =
        7.8 * ((n + 3 : ℕ) : ℝ) / (2.8 * ((n + 2 : ℕ) : ℝ)) := by field_simp
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < 2.8 * ((n + 2 : ℕ) : ℝ))]
    push_cast; linarith
  exact le_trans hmul (mul_le_mul_of_nonneg_left hlower (by positivity))

end MaynardTaoAnalytic
