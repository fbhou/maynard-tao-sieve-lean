module

public import MaynardTaoAnalytic.FiberAndRadiusBounds

@[expose] public section

/-!
# Weighted Deletion, Exponential Interpolation, Sharp Increment Bound `M_n - M_{n-1} ≤ 1/n`,
# and Spectral-Gap Ceiling `γ_k ≤ 1/k`

This module formalizes Lemma "Weighted deletion and interpolation" (Paper III eqs. (3)–(5))
directly on top of `MaynardTaoAnalytic`'s continuous positive eigenfunction
(`maximizer_continuous_pos_lipschitz`) and Hellmann–Feynman derivative (`hellmann_feynman_partial`).
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### Section 1: General Symmetric Nonnegative Operator Powers and Finite Neumann Sums -/

lemma isSymmetric_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : T.IsSymmetric) : ∀ r : ℕ, (T ^ r).IsSymmetric
  | 0 => fun x y => by simp
  | r + 1 => fun x y => by
      change ⟪(T ^ (r + 1)) x, y⟫ = ⟪x, (T ^ (r + 1)) y⟫
      have ha : ∀ z : E, (T ^ (r + 1)) z = T ((T ^ r) z) := fun z => by
        rw [pow_succ']; rfl
      rw [ha x, ha y]
      have h1 : ⟪T ((T ^ r) x), y⟫ = ⟪(T ^ r) x, T y⟫ := hsym ((T ^ r) x) y
      have h2 : ⟪(T ^ r) x, T y⟫ = ⟪x, (T ^ r) (T y)⟫ := isSymmetric_pow hsym r x (T y)
      have hcomm : (T ^ r) (T y) = T ((T ^ r) y) := by
        have hc : (T ^ r) * T = T * (T ^ r) := by rw [← pow_succ, ← pow_succ']
        exact ContinuousLinearMap.ext_iff.mp hc y
      rw [h1, h2, hcomm]

/-- For any bounded symmetric positive semidefinite operator `T` on a real Hilbert space,
every power `T ^ m` is positive semidefinite: `0 ≤ ⟪x, (T ^ m) x⟫`. -/
lemma inner_symm_nonneg_pow_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : T.IsSymmetric) (hnn : ∀ x, 0 ≤ ⟪x, T x⟫) :
    ∀ (m : ℕ) (x : E), 0 ≤ ⟪x, (T ^ m) x⟫ := by
  intro m x
  rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    have hsplit : (T ^ (r + r)) x = (T ^ r) ((T ^ r) x) := by
      rw [pow_add]; rfl
    rw [hsplit]
    have hs : ⟪(T ^ r) x, (T ^ r) x⟫ = ⟪x, (T ^ r) ((T ^ r) x)⟫ :=
      isSymmetric_pow hsym r x ((T ^ r) x)
    rw [← hs]
    exact real_inner_self_nonneg
  · subst hr
    have hsplit : (T ^ (2 * r + 1)) x = (T ^ r) (T ((T ^ r) x)) := by
      have hp : T ^ (2 * r + 1) = (T ^ r) * (T * (T ^ r)) := by
        rw [two_mul, pow_add, pow_add, pow_one, mul_assoc]
        congr 1
        rw [← pow_succ, ← pow_succ']
      rw [hp]; rfl
    rw [hsplit]
    have hs : ⟪(T ^ r) x, T ((T ^ r) x)⟫ = ⟪x, (T ^ r) (T ((T ^ r) x))⟫ :=
      isSymmetric_pow hsym r x (T ((T ^ r) x))
    rw [← hs]
    exact hnn ((T ^ r) x)

/-- Finite Neumann partial sum `R_N(T, λ) = ∑_{j=0}^{N-1} λ^{-(j+1)} T^j`. -/
noncomputable def finiteNeumann {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (lam : ℝ) (N : ℕ) : E →L[ℝ] E :=
  ∑ j ∈ Finset.range N, (lam ^ (j + 1))⁻¹ • (T ^ j)

lemma finiteNeumann_telescoping {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {lam : ℝ} (hlam : lam ≠ 0) (N : ℕ) :
    (lam • (1 : E →L[ℝ] E) - T) * finiteNeumann T lam N =
      (1 : E →L[ℝ] E) - (lam ^ N)⁻¹ • (T ^ N) := by
  induction N with
  | zero => simp [finiteNeumann]
  | succ N ih =>
    unfold finiteNeumann
    rw [Finset.sum_range_succ, mul_add]
    change (lam • (1 : E →L[ℝ] E) - T) * finiteNeumann T lam N +
      (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (N + 1))⁻¹ • (T ^ N)) = _
    rw [ih]
    have hterm : (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (N + 1))⁻¹ • (T ^ N)) =
        (lam ^ N)⁻¹ • (T ^ N) - (lam ^ (N + 1))⁻¹ • (T ^ (N + 1)) := by
      rw [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, pow_succ',
        mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam, one_mul, pow_succ']
    rw [hterm]
    abel

lemma finiteNeumann_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : T.IsSymmetric) (lam : ℝ) (N : ℕ) :
    (finiteNeumann T lam N).IsSymmetric := by
  intro x y
  change ⟪finiteNeumann T lam N x, y⟫ = ⟪x, finiteNeumann T lam N y⟫
  unfold finiteNeumann
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs : ⟪(T ^ j) x, y⟫ = ⟪x, (T ^ j) y⟫ := isSymmetric_pow hsym j x y
  rw [hs]

/-- Key quadratic-form inequality for finite Neumann sums of symmetric nonnegative `T`:
`⟪R_N x, (λ I - T)(R_N x)⟫ ≤ ⟪x, R_N x⟫` with ZERO error term! -/
lemma finiteNeumann_form_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : T.IsSymmetric) (hnn : ∀ x, 0 ≤ ⟪x, T x⟫)
    {lam : ℝ} (hlam : 0 < lam) (N : ℕ) (x : E) :
    ⟪finiteNeumann T lam N x, (lam • (1 : E →L[ℝ] E) - T) (finiteNeumann T lam N x)⟫ ≤
      ⟪x, finiteNeumann T lam N x⟫ := by
  have htel := finiteNeumann_telescoping T (ne_of_gt hlam) N
  have happ : (lam • (1 : E →L[ℝ] E) - T) (finiteNeumann T lam N x) =
      x - (lam ^ N)⁻¹ • (T ^ N) x := by
    have h1 := ContinuousLinearMap.ext_iff.mp htel x
    simpa using h1
  rw [happ, inner_sub_right, inner_smul_right]
  rw [real_inner_comm (finiteNeumann T lam N x) x]
  suffices htail : 0 ≤ (lam ^ N)⁻¹ * ⟪finiteNeumann T lam N x, (T ^ N) x⟫ by linarith
  refine mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam) N)) ?_
  unfold finiteNeumann
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, sum_inner, inner_smul_left, starRingEnd_apply, star_trivial]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam) _)) ?_
  have heq : ⟪(T ^ j) x, (T ^ N) x⟫ = ⟪x, (T ^ (j + N)) x⟫ := by
    have hs : ⟪(T ^ j) x, (T ^ N) x⟫ = ⟪x, (T ^ j) ((T ^ N) x)⟫ :=
      isSymmetric_pow hsym j x ((T ^ N) x)
    rw [hs]
    have hp : (T ^ j) ((T ^ N) x) = (T ^ (j + N)) x := by rw [pow_add]; rfl
    rw [hp]
  rw [heq]
  exact inner_symm_nonneg_pow_nonneg hsym hnn (j + N) x

/-- Norm bound `‖T ^ j‖ ≤ ‖T‖ ^ j` for `E →L[ℝ] E` (all `j : ℕ`, including `j = 0`). -/
lemma clm_norm_pow_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : ∀ j : ℕ, ‖T ^ j‖ ≤ max 1 ‖T‖ ^ j := by
  intro j; induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ j ih =>
    rw [pow_succ', pow_succ']
    calc ‖T * T ^ j‖ ≤ ‖T‖ * ‖T ^ j‖ := ContinuousLinearMap.opNorm_comp_le T (T ^ j)
      _ ≤ max 1 ‖T‖ * max 1 ‖T‖ ^ j :=
          mul_le_mul (le_max_right 1 ‖T‖) ih (norm_nonneg _) (le_trans zero_le_one (le_max_left _ _))

lemma clm_norm_pow_le_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (j : ℕ) (hj : 1 ≤ j) : ‖T ^ j‖ ≤ ‖T‖ ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero => simp
    | succ k =>
      rw [pow_succ, pow_succ]
      exact le_trans (ContinuousLinearMap.opNorm_comp_le (T ^ (k + 1)) T)
        (mul_le_mul_of_nonneg_right (ih (by omega)) (norm_nonneg T))

/-- Resolvent monotonicity for infinite Neumann series:
for `0 < h < 1` and `lam > 0` with `‖T‖ < (1 - h) * lam`, the Neumann series `R(μ) = ∑' j, μ^{-(j+1)} T^j`
satisfies `h * lam * ‖R(lam) x‖² ≤ ⟪x, R((1 - h) * lam) x⟫ - ⟪x, R(lam) x⟫`. -/
lemma neumann_resolvent_diff_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} (hsym : T.IsSymmetric) (hnn : ∀ x, 0 ≤ ⟪x, T x⟫)
    {lam h : ℝ} (hlam : 0 < lam) (hh0 : 0 < h) (hh1 : h < 1)
    (hnorm : ‖T‖ < (1 - h) * lam) (x : E) :
    let R := fun μ : ℝ => ∑' j : ℕ, (μ ^ (j + 1))⁻¹ • (T ^ j)
    h * lam * ‖R lam x‖ ^ 2 ≤ ⟪x, R ((1 - h) * lam) x⟫ - ⟪x, R lam x⟫ := by
  intro R
  have h1h : 0 < 1 - h := sub_pos.mpr hh1
  have hmu_pos : 0 < (1 - h) * lam := mul_pos h1h hlam
  have hnorm_lam : ‖T‖ < lam :=
    lt_of_lt_of_le hnorm (mul_le_of_le_one_left (le_of_lt hlam) (by linarith))
  have hsumm : ∀ {μ : ℝ}, 0 < μ → ‖T‖ < μ → Summable (fun j : ℕ => (μ ^ (j + 1))⁻¹ • (T ^ j)) := by
    intro μ hμ hTμ
    refine Summable.of_norm_bounded (g := fun j : ℕ => μ⁻¹ * (‖T‖ / μ) ^ j) ?_ ?_
    · exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg T) (le_of_lt hμ))
        ((div_lt_one hμ).mpr hTμ)).mul_left μ⁻¹
    · intro j
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hμ) _))]
      cases j with
      | zero =>
        simp only [zero_add, pow_zero, pow_one, mul_one]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (le_of_lt hμ))
          (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E))
      | succ k =>
        calc (μ ^ (k + 2))⁻¹ * ‖T ^ (k + 1)‖
            ≤ (μ ^ (k + 2))⁻¹ * ‖T‖ ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (clm_norm_pow_le_of_pos T (k + 1) (by omega)) (by positivity)
          _ = μ⁻¹ * (‖T‖ / μ) ^ (k + 1) := by
              rw [div_pow, pow_succ', mul_inv]; ring
  have hS1 := hsumm hlam hnorm_lam
  have hS2 := hsumm hmu_pos hnorm
  have hleft_inv : ∀ {μ : ℝ}, 0 < μ → ‖T‖ < μ →
      (μ • (1 : E →L[ℝ] E) - T) * R μ = 1 := by
    intro μ hμ hTμ
    have hS := hsumm hμ hTμ
    have htend : Tendsto (fun N => (μ • (1 : E →L[ℝ] E) - T) * finiteNeumann T μ N) atTop
        (nhds ((μ • (1 : E →L[ℝ] E) - T) * R μ)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp hS.hasSum.tendsto_sum_nat
    have htend1 : Tendsto (fun N => (1 : E →L[ℝ] E) - (μ ^ N)⁻¹ • (T ^ N)) atTop (nhds 1) := by
      have h0 : Tendsto (fun N => (μ ^ N)⁻¹ • (T ^ N)) atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
          (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg T) (le_of_lt hμ))
            ((div_lt_one hμ).mpr hTμ))
        filter_upwards [eventually_ge_atTop 1] with N hN
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hμ) _)),
          div_pow]
        calc (μ ^ N)⁻¹ * ‖T ^ N‖ ≤ (μ ^ N)⁻¹ * ‖T‖ ^ N :=
              mul_le_mul_of_nonneg_left (clm_norm_pow_le_of_pos T N hN) (by positivity)
          _ = ‖T‖ ^ N / μ ^ N := by ring
      simpa using tendsto_const_nhds.sub h0
    have heq : (fun N => (μ • (1 : E →L[ℝ] E) - T) * finiteNeumann T μ N) =
        fun N => (1 : E →L[ℝ] E) - (μ ^ N)⁻¹ • (T ^ N) := by
      funext N; exact finiteNeumann_telescoping T (ne_of_gt hμ) N
    rw [heq] at htend
    exact tendsto_nhds_unique htend htend1
  have hcomm_R : ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → ‖T‖ < μ₁ → 0 < μ₂ → ‖T‖ < μ₂ →
      R μ₁ * (μ₂ • (1 : E →L[ℝ] E) - T) = (μ₂ • (1 : E →L[ℝ] E) - T) * R μ₁ := by
    intro μ₁ μ₂ hμ₁ hT₁ _ _
    have hS := hsumm hμ₁ hT₁
    have h1 : Tendsto (fun N => finiteNeumann T μ₁ N * (μ₂ • (1 : E →L[ℝ] E) - T)) atTop
        (nhds (R μ₁ * (μ₂ • (1 : E →L[ℝ] E) - T))) :=
      ((continuous_id.mul (continuous_const (y := μ₂ • (1 : E →L[ℝ] E) - T))).continuousAt.tendsto.comp
        hS.hasSum.tendsto_sum_nat)
    have h2 : Tendsto (fun N => (μ₂ • (1 : E →L[ℝ] E) - T) * finiteNeumann T μ₁ N) atTop
        (nhds ((μ₂ • (1 : E →L[ℝ] E) - T) * R μ₁)) :=
      (((continuous_const (y := μ₂ • (1 : E →L[ℝ] E) - T)).mul continuous_id).continuousAt.tendsto.comp
        hS.hasSum.tendsto_sum_nat)
    have heq : (fun N => finiteNeumann T μ₁ N * (μ₂ • (1 : E →L[ℝ] E) - T)) =
        fun N => (μ₂ • (1 : E →L[ℝ] E) - T) * finiteNeumann T μ₁ N := by
      funext N; unfold finiteNeumann
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, mul_smul_comm]
      congr 1
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
        ← pow_succ, ← pow_succ']
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hR_sym : ∀ {μ : ℝ}, 0 < μ → ‖T‖ < μ → (R μ).IsSymmetric := by
    intro μ hμ hTμ a b
    have hS := hsumm hμ hTμ
    have h1 : Tendsto (fun N => ⟪finiteNeumann T μ N a, b⟫) atTop (nhds ⟪R μ a, b⟫) :=
      ((ContinuousLinearMap.apply ℝ E a).continuous.inner continuous_const).continuousAt.tendsto.comp
        hS.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N => ⟪a, finiteNeumann T μ N b⟫) atTop (nhds ⟪a, R μ b⟫) :=
      (continuous_const.inner (ContinuousLinearMap.apply ℝ E b).continuous).continuousAt.tendsto.comp
        hS.hasSum.tendsto_sum_nat
    have heq : (fun N => ⟪finiteNeumann T μ N a, b⟫) = fun N => ⟪a, finiteNeumann T μ N b⟫ := by
      funext N; exact finiteNeumann_isSymmetric hsym μ N a b
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hres_id : R ((1 - h) * lam) - R lam = (h * lam) • (R ((1 - h) * lam) * R lam) := by
    have hL1 := hleft_inv hlam hnorm_lam
    have hL2 := hleft_inv hmu_pos hnorm
    have hR2 : R ((1 - h) * lam) * (((1 - h) * lam) • (1 : E →L[ℝ] E) - T) = 1 := by
      rw [hcomm_R hmu_pos hnorm hmu_pos hnorm, hL2]
    have hdiff_op : (lam • (1 : E →L[ℝ] E) - T) - (((1 - h) * lam) • (1 : E →L[ℝ] E) - T) =
        (h * lam) • (1 : E →L[ℝ] E) := by
      ext v
      simp only [sub_apply, smul_apply]
      rw [sub_sub_sub_cancel_right, ← sub_smul]
      congr 1; ring
    calc R ((1 - h) * lam) - R lam
        = R ((1 - h) * lam) * ((lam • (1 : E →L[ℝ] E) - T) * R lam) -
          (R ((1 - h) * lam) * (((1 - h) * lam) • (1 : E →L[ℝ] E) - T)) * R lam := by
          rw [hL1, hR2, mul_one, one_mul]
      _ = R ((1 - h) * lam) * ((lam • (1 : E →L[ℝ] E) - T) - (((1 - h) * lam) • (1 : E →L[ℝ] E) - T)) * R lam := by
          simp only [mul_sub, sub_mul, mul_assoc]
      _ = (h * lam) • (R ((1 - h) * lam) * R lam) := by
          rw [hdiff_op, mul_smul_comm, mul_one, smul_mul_assoc]
  have hres_id2 : R ((1 - h) * lam) - R lam =
      (h * lam) • (R lam * R lam) + (h * lam) ^ 2 • (R lam * R ((1 - h) * lam) * R lam) := by
    have hcomm12 : R ((1 - h) * lam) * R lam = R lam * R ((1 - h) * lam) := by
      have hc := hcomm_R hmu_pos hnorm hlam hnorm_lam
      have hL1 := hleft_inv hlam hnorm_lam
      have hR1 : R lam * (lam • (1 : E →L[ℝ] E) - T) = 1 := by
        rw [hcomm_R hlam hnorm_lam hlam hnorm_lam, hL1]
      calc R ((1 - h) * lam) * R lam
          = R lam * (lam • (1 : E →L[ℝ] E) - T) * (R ((1 - h) * lam) * R lam) := by rw [hR1, one_mul]
        _ = R lam * ((lam • (1 : E →L[ℝ] E) - T) * R ((1 - h) * lam)) * R lam := by simp [mul_assoc]
        _ = R lam * (R ((1 - h) * lam) * (lam • (1 : E →L[ℝ] E) - T)) * R lam := by rw [hc]
        _ = R lam * R ((1 - h) * lam) * ((lam • (1 : E →L[ℝ] E) - T) * R lam) := by simp [mul_assoc]
        _ = R lam * R ((1 - h) * lam) := by rw [hL1, mul_one]
    have hstep : R ((1 - h) * lam) * R lam =
        R lam * R lam + (h * lam) • (R lam * R ((1 - h) * lam) * R lam) := by
      have hsub := congrArg (fun X => X * R lam) hres_id
      rw [sub_mul, smul_mul_assoc, hcomm12] at hsub
      rw [hcomm12, add_comm]
      exact eq_add_of_sub_eq hsub
    rw [hres_id, hstep, smul_add, smul_smul, sq]
  have hRmu_nn : ∀ y : E, 0 ≤ ⟪y, R ((1 - h) * lam) y⟫ := by
    intro y
    have htend : Tendsto (fun N => ⟪y, finiteNeumann T ((1 - h) * lam) N y⟫) atTop
        (nhds ⟪y, R ((1 - h) * lam) y⟫) :=
      (continuous_const.inner (ContinuousLinearMap.apply ℝ E y).continuous).continuousAt.tendsto.comp
        hS2.hasSum.tendsto_sum_nat
    refine ge_of_tendsto htend (Eventually.of_forall fun N => ?_)
    unfold finiteNeumann
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, inner_sum, inner_smul_right]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hmu_pos) _))
        (inner_symm_nonneg_pow_nonneg hsym hnn j y)
  have hinner_eq : ⟪x, R ((1 - h) * lam) x⟫ - ⟪x, R lam x⟫ =
      h * lam * ‖R lam x‖ ^ 2 + (h * lam) ^ 2 * ⟪R lam x, R ((1 - h) * lam) (R lam x)⟫ := by
    rw [← inner_sub_right]
    have happ : (R ((1 - h) * lam)) x - (R lam) x =
        (h * lam) • (R lam) ((R lam) x) + (h * lam) ^ 2 • (R lam) ((R ((1 - h) * lam)) ((R lam) x)) := by
      have h0 := ContinuousLinearMap.ext_iff.mp hres_id2 x
      simpa using h0
    rw [happ, inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : ⟪x, R lam (R lam x)⟫ = ‖R lam x‖ ^ 2 := by
      have hs : ⟪R lam x, R lam x⟫ = ⟪x, R lam (R lam x)⟫ := hR_sym hlam hnorm_lam x (R lam x)
      rw [← hs, real_inner_self_eq_norm_sq]
    have h2 : ⟪x, R lam (R ((1 - h) * lam) (R lam x))⟫ = ⟪R lam x, R ((1 - h) * lam) (R lam x)⟫ :=
      (hR_sym hlam hnorm_lam x (R ((1 - h) * lam) (R lam x))).symm
    rw [h1, h2]
  rw [hinner_eq]
  have htail : 0 ≤ (h * lam) ^ 2 * ⟪R lam x, R ((1 - h) * lam) (R lam x)⟫ :=
    mul_nonneg (sq_nonneg _) (hRmu_nn (R lam x))
  linarith

/-! ### Section 2: Scaled Simplex Projection `P_scaled` and Slice Operator `B_op a s` -/

/-- Orthogonal projection `P_scaled k s` on `L²(Δ_k)` restricting to the scaled simplex `s Δ_k`. -/
noncomputable def P_scaled (k : ℕ) (s : ℝ) : L2Simplex k →L[ℝ] L2Simplex k :=
  let hms : NullMeasurableSet (scaledSimplex k s) (μSimplex k) :=
    (scaledSimplex_measurableSet k s).nullMeasurableSet
  LinearMap.mkContinuous
    { toFun := fun f =>
        ((Lp.memLp f).indicator hms).toLp ((scaledSimplex k s).indicator f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).indicator hms),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hms),
          MemLp.coeFn_toLp ((Lp.memLp g).indicator hms),
          Lp.coeFn_add (((Lp.memLp f).indicator hms).toLp _) (((Lp.memLp g).indicator hms).toLp _),
          Lp.coeFn_add f g] with x h1 h2 h3 h4 h5
        rw [h1, h4, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ scaledSimplex k s
        · simp only [Set.indicator_of_mem hx, h5, Pi.add_apply]
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).indicator hms),
          MemLp.coeFn_toLp ((Lp.memLp f).indicator hms),
          Lp.coeFn_smul c (((Lp.memLp f).indicator hms).toLp _),
          Lp.coeFn_smul c f] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, Pi.smul_apply, h2]
        by_cases hx : x ∈ scaledSimplex k s
        · simp only [Set.indicator_of_mem hx, h4, Pi.smul_apply]
        · simp [hx] }
    1
    (fun f => by
      change ‖(((Lp.memLp f).indicator hms).toLp ((scaledSimplex k s).indicator f) : L2Simplex k)‖ ≤ 1 * ‖f‖
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      have hcoe : ((((Lp.memLp f).indicator hms).toLp
          ((scaledSimplex k s).indicator f) : L2Simplex k) : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k]
          (scaledSimplex k s).indicator f := MemLp.coeFn_toLp ((Lp.memLp f).indicator hms)
      have hcoe' := (ae_restrict_iff' (simplex_measurableSet k)).mp hcoe
      refine integral_mono_ae (L2Simplex.integrable_sq_onSimplex _) (L2Simplex.integrable_sq_onSimplex f) ?_
      filter_upwards [hcoe'] with x hx
      by_cases hm : x ∈ simplex k
      · simp only [onSimplex, Set.indicator_of_mem hm, hx hm]
        by_cases hs : x ∈ scaledSimplex k s
        · simp [hs]
        · simp [hs, sq_nonneg]
      · simp [onSimplex, hm])

lemma P_scaled_coeFn (k : ℕ) (s : ℝ) (f : L2Simplex k) :
    (P_scaled k s f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] (scaledSimplex k s).indicator f :=
  MemLp.coeFn_toLp ((Lp.memLp f).indicator (scaledSimplex_measurableSet k s).nullMeasurableSet)

lemma P_scaled_isSymmetric (k : ℕ) (s : ℝ) : (P_scaled k s).IsSymmetric := by
  intro f g
  change ⟪P_scaled k s f, g⟫ = ⟪f, P_scaled k s g⟫
  rw [L2Simplex.inner_eq_integral_onSimplex, L2Simplex.inner_eq_integral_onSimplex]
  have hf := (ae_restrict_iff' (simplex_measurableSet k)).mp (P_scaled_coeFn k s f)
  have hg := (ae_restrict_iff' (simplex_measurableSet k)).mp (P_scaled_coeFn k s g)
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  by_cases hm : x ∈ simplex k
  · simp only [onSimplex, Set.indicator_of_mem hm, hfx hm, hgx hm]
    by_cases hs : x ∈ scaledSimplex k s <;> simp [hs]
  · simp [onSimplex, hm]

lemma P_scaled_norm_le_one (k : ℕ) (s : ℝ) : ‖P_scaled k s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
  unfold I_func
  have hcoe' := (ae_restrict_iff' (simplex_measurableSet k)).mp (P_scaled_coeFn k s f)
  refine integral_mono_ae (L2Simplex.integrable_sq_onSimplex _) (L2Simplex.integrable_sq_onSimplex f) ?_
  filter_upwards [hcoe'] with x hx
  by_cases hm : x ∈ simplex k
  · simp only [onSimplex, Set.indicator_of_mem hm, hx hm]
    by_cases hs : x ∈ scaledSimplex k s
    · simp [hs]
    · simp [hs, sq_nonneg]
  · simp [onSimplex, hm]

/-- The slice operator `B_op a s = P_s A_a P_s` on `L²(Δ_{k+1})`. -/
noncomputable def B_op {k : ℕ} (a : Fin (k + 1) → ℝ) (s : ℝ) :
    L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1) :=
  (P_scaled (k + 1) s).comp ((A_u a).comp (P_scaled (k + 1) s))

lemma B_op_isSymmetric {k : ℕ} (a : Fin (k + 1) → ℝ) (s : ℝ) : (B_op a s).IsSymmetric := by
  intro f g
  change ⟪P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s f)), g⟫ =
    ⟪f, P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s g))⟫
  have h1 : ⟪P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s f)), g⟫ =
      ⟪A_u a (P_scaled (k + 1) s f), P_scaled (k + 1) s g⟫ := P_scaled_isSymmetric (k + 1) s _ _
  have h2 : ⟪A_u a (P_scaled (k + 1) s f), P_scaled (k + 1) s g⟫ =
      ⟪P_scaled (k + 1) s f, A_u a (P_scaled (k + 1) s g)⟫ := A_u_isSymmetric a _ _
  have h3 : ⟪P_scaled (k + 1) s f, A_u a (P_scaled (k + 1) s g)⟫ =
      ⟪f, P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s g))⟫ := P_scaled_isSymmetric (k + 1) s _ _
  rw [h1, h2, h3]

lemma inner_B_op_eq {k : ℕ} (a : Fin (k + 1) → ℝ) (s : ℝ) (f : L2Simplex (k + 1)) :
    ⟪f, B_op a s f⟫ = ⟪P_scaled (k + 1) s f, A_u a (P_scaled (k + 1) s f)⟫ := by
  change ⟪f, P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s f))⟫ = _
  exact (P_scaled_isSymmetric (k + 1) s f (A_u a (P_scaled (k + 1) s f))).symm

lemma inner_B_op_nonneg {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (s : ℝ) (f : L2Simplex (k + 1)) :
    0 ≤ ⟪f, B_op a s f⟫ := by
  rw [inner_B_op_eq]
  exact inner_A_u_nonneg ha _

/-- Integrability under positive scalar dilation on `Fin m → ℝ`. -/
lemma integrable_comp_pos_smul {m : ℕ} {g : (Fin m → ℝ) → ℝ} {s : ℝ} (hs0 : 0 < s)
    (hg : Integrable g volume) :
    Integrable (fun v : Fin m → ℝ => g (s • v)) volume := by
  have hqmp := quasiMeasurePreserving_smul_real (r := m) (ne_of_gt hs0)
  refine ⟨hg.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp, ?_⟩
  unfold HasFiniteIntegral
  have hmap : Measure.map (fun v : Fin m → ℝ => s • v) volume =
      ENNReal.ofReal (s⁻¹ ^ m) • (volume : Measure (Fin m → ℝ)) := by
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA, smul_apply, smul_eq_mul]
    have hpre : (fun v : Fin m → ℝ => s • v) ⁻¹' A = s⁻¹ • A := by
      ext v; rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero (ne_of_gt hs0)), inv_inv]
    rw [hpre, Measure.addHaar_smul]
    simp [abs_of_pos hs0]
  have hle : ∫⁻ v : Fin m → ℝ, ‖g (s • v)‖ₑ =
      ENNReal.ofReal (s⁻¹ ^ m) * ∫⁻ x : Fin m → ℝ, ‖g x‖ₑ := by
    have hmeas_map : AEMeasurable (fun x : Fin m → ℝ => ‖g x‖ₑ)
        (Measure.map (fun v : Fin m → ℝ => s • v) volume) := by
      rw [hmap]
      exact hg.aestronglyMeasurable.eNorm.smul_measure _
    have hch := lintegral_map' hmeas_map (by fun_prop : Measurable fun v : Fin m → ℝ => s • v).aemeasurable
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at hch
    exact hch.symm
  rw [hle]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.hasFiniteIntegral

/-- Norm bound `‖B_op a s‖ ≤ s * M_var a` for `0 < s ≤ 1` and `a ≥ 0` by simplex rescaling. -/
lemma norm_B_op_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ‖B_op a s‖ ≤ s * M_var a := by
  have hC_nn : 0 ≤ s * M_var a := mul_nonneg (le_of_lt hs0) (M_var_nonneg a)
  rw [(B_op a s).norm_eq_iSup_rayleighQuotient (B_op_isSymmetric a s)]
  refine ciSup_le fun f => ?_
  by_cases hf : f = 0
  · subst hf; simp [hC_nn]
  · have hpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hnn : 0 ≤ (B_op a s).rayleighQuotient f := by
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real]
      rw [real_inner_comm]
      exact div_nonneg (inner_B_op_nonneg ha s f) (le_of_lt hpos)
    rw [abs_of_nonneg hnn]
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    rw [real_inner_comm, div_le_iff₀ hpos, inner_B_op_eq]
    let pf : L2Simplex (k + 1) := P_scaled (k + 1) s f
    have hpf_supp : ∀ᵐ x : Fin (k + 1) → ℝ ∂volume,
        onSimplex (k + 1) pf x = (scaledSimplex (k + 1) s).indicator f x := by
      have hcoe := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (P_scaled_coeFn (k + 1) s f)
      filter_upwards [hcoe] with x hx
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · have hxm : x ∈ simplex (k + 1) := ⟨hxs.1, le_trans hxs.2 hs1⟩
        simp only [onSimplex, Set.indicator_of_mem hxm, Set.indicator_of_mem hxs]
        simpa [pf, Set.indicator_of_mem hxs] using hx hxm
      · by_cases hxm : x ∈ simplex (k + 1)
        · simp only [onSimplex, Set.indicator_of_mem hxm, Set.indicator_of_notMem hxs]
          simpa [pf, Set.indicator_of_notMem hxs] using hx hxm
        · simp [onSimplex, hxm, hxs]
    have hqmp : QuasiMeasurePreserving (fun v : Fin (k + 1) → ℝ => s • v) volume volume :=
      quasiMeasurePreserving_smul_real (ne_of_gt hs0)
    have hh_meas : AEStronglyMeasurable (fun v : Fin (k + 1) → ℝ => f (s • v)) (μSimplex (k + 1)) := by
      have h1 : AEStronglyMeasurable (onSimplex (k + 1) f) volume :=
        (L2Simplex.integrable_onSimplex f).aestronglyMeasurable
      have h2 := h1.comp_quasiMeasurePreserving hqmp
      have heq : (fun v : Fin (k + 1) → ℝ => onSimplex (k + 1) f (s • v)) =ᵐ[μSimplex (k + 1)]
          fun v => f (s • v) := by
        filter_upwards [ae_restrict_mem (simplex_measurableSet (k + 1))] with v hv
        have hmem : s • v ∈ simplex (k + 1) := by
          have hs_mem := (mem_scaledSimplex_smul hs0 v).mpr hv
          exact ⟨hs_mem.1, le_trans hs_mem.2 hs1⟩
        simp [onSimplex, hmem]
      exact h2.restrict.congr heq
    have hI_scale : ∫ v : Fin (k + 1) → ℝ, (onSimplex (k + 1) (fun v => f (s • v)) v) ^ 2 =
        s⁻¹ ^ (k + 1) * I_func (k + 1) pf := by
      have hch := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (k + 1) → ℝ)))
        (fun x : Fin (k + 1) → ℝ => (onSimplex (k + 1) pf x) ^ 2) (inv_nonneg.mpr (le_of_lt hs0))
      have hfr : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := by simp
      rw [hfr, smul_eq_mul, inv_inv] at hch
      have hcomp_ae : (fun v : Fin (k + 1) → ℝ => (onSimplex (k + 1) pf (s • v)) ^ 2) =ᵐ[volume]
          fun v => (onSimplex (k + 1) (fun v => f (s • v)) v) ^ 2 := by
        filter_upwards [hqmp.ae hpf_supp] with v hv
        rw [hv]
        by_cases hv_m : v ∈ simplex (k + 1)
        · have hsm : s • v ∈ scaledSimplex (k + 1) s := (mem_scaledSimplex_smul hs0 v).mpr hv_m
          simp [onSimplex, hv_m, hsm]
        · have hsm : s • v ∉ scaledSimplex (k + 1) s := mt (mem_scaledSimplex_smul hs0 v).mp hv_m
          simp [onSimplex, hv_m, hsm]
      rw [← integral_congr_ae hcomp_ae]
      exact hch
    have hh_int_sq : Integrable (fun v : Fin (k + 1) → ℝ => (f (s • v)) ^ 2) (μSimplex (k + 1)) := by
      change IntegrableOn (fun v => (f (s • v)) ^ 2) (simplex (k + 1)) volume
      rw [← integrable_indicator_iff (simplex_measurableSet (k + 1))]
      have h1 : Integrable (fun v => (onSimplex (k + 1) pf (s • v)) ^ 2) volume :=
        integrable_comp_pos_smul hs0 (L2Simplex.integrable_sq_onSimplex pf)
      refine h1.congr ?_
      filter_upwards [hqmp.ae hpf_supp] with v hv
      rw [hv]
      by_cases hv_m : v ∈ simplex (k + 1)
      · have hsm : s • v ∈ scaledSimplex (k + 1) s := (mem_scaledSimplex_smul hs0 v).mpr hv_m
        simp [hv_m, hsm]
      · have hsm : s • v ∉ scaledSimplex (k + 1) s := mt (mem_scaledSimplex_smul hs0 v).mp hv_m
        simp [hv_m, hsm]
    let hL2 : L2Simplex (k + 1) :=
      ((MeasureTheory.memLp_two_iff_integrable_sq hh_meas).mpr hh_int_sq).toLp _
    have hh_coe : (hL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] fun v => f (s • v) :=
      MemLp.coeFn_toLp _
    have hI_h : I_func (k + 1) hL2 = s⁻¹ ^ (k + 1) * I_func (k + 1) pf := by
      rw [← hI_scale]
      unfold I_func
      refine integral_congr_ae ?_
      have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hh_coe
      filter_upwards [hc'] with v hv
      by_cases hvm : v ∈ simplex (k + 1) <;> simp [onSimplex, hvm, hv]
    have hJ_scale : ∀ i : Fin (k + 1), J_func i pf = s ^ (k + 2) * J_func i hL2 := by
      intro i
      unfold J_func
      have hch_y := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
        (fun y : Fin k → ℝ => (T_op i pf y) ^ 2) (inv_nonneg.mpr (le_of_lt hs0))
      have hfr_k : Module.finrank ℝ (Fin k → ℝ) = k := by simp
      rw [hfr_k, smul_eq_mul, inv_inv] at hch_y
      have hT_eq : ∀ᵐ w : Fin k → ℝ ∂volume, T_op i pf (s • w) = s * T_op i hL2 w := by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
        have hmp_symm : MeasurePreserving e.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
        have hae_s : ∀ᵐ x : Fin (k + 1) → ℝ ∂volume,
            onSimplex (k + 1) pf (s • x) = onSimplex (k + 1) hL2 x := by
          have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hh_coe
          filter_upwards [hqmp.ae hpf_supp, hc'] with x hxs hxh
          rw [hxs]
          by_cases hxm : x ∈ simplex (k + 1)
          · have hsm : s • x ∈ scaledSimplex (k + 1) s := (mem_scaledSimplex_smul hs0 x).mpr hxm
            simp [onSimplex, hxm, hsm, hxh hxm]
          · have hsm : s • x ∉ scaledSimplex (k + 1) s := mt (mem_scaledSimplex_smul hs0 x).mp hxm
            simp [onSimplex, hxm, hsm]
        have hprod : ∀ᵐ p : (Fin k → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (k + 1) pf (s • (i.insertNth p.2 p.1)) =
            onSimplex (k + 1) hL2 (i.insertNth p.2 p.1) := by
          have h1 : ∀ᵐ p : ℝ × (Fin k → ℝ) ∂volume,
              onSimplex (k + 1) pf (s • (e.symm p)) = onSimplex (k + 1) hL2 (e.symm p) :=
            hmp_symm.quasiMeasurePreserving.ae hae_s
          rw [Measure.volume_eq_prod] at h1
          exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
        filter_upwards [Measure.ae_ae_of_ae_prod hprod] with w hw
        unfold T_op
        have hch_t := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
          (fun t : ℝ => onSimplex (k + 1) pf (i.insertNth t (s • w))) (inv_nonneg.mpr (le_of_lt hs0))
        simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul] at hch_t
        have hins : ∀ r : ℝ, i.insertNth (s * r) (s • w) = s • (i.insertNth r w) := fun r => by
          ext j
          refine Fin.succAboveCases i ?_ ?_ j
          · simp [Fin.insertNth_apply_same]
          · intro l; simp [Fin.insertNth_apply_succAbove]
        have hch_t' : ∫ r : ℝ, onSimplex (k + 1) pf (s • (i.insertNth r w)) =
            s⁻¹ * ∫ t : ℝ, onSimplex (k + 1) pf (i.insertNth t (s • w)) := by
          convert hch_t using 2; ext r; rw [hins r]
        rw [integral_congr_ae hw] at hch_t'
        have hs_ne : s ≠ 0 := ne_of_gt hs0
        calc ∫ t : ℝ, onSimplex (k + 1) pf (i.insertNth t (s • w))
            = s * (s⁻¹ * ∫ t : ℝ, onSimplex (k + 1) pf (i.insertNth t (s • w))) := by field_simp [hs_ne]
          _ = s * ∫ r : ℝ, onSimplex (k + 1) hL2 (i.insertNth r w) := by rw [← hch_t']
      have hsq_eq : (fun w : Fin k → ℝ => (T_op i pf (s • w)) ^ 2) =ᵐ[volume]
          fun w => s ^ 2 * (T_op i hL2 w) ^ 2 := by
        filter_upwards [hT_eq] with w hw; rw [hw, mul_pow]
      rw [integral_congr_ae hsq_eq, integral_const_mul] at hch_y
      have hs_ne : s ≠ 0 := ne_of_gt hs0
      calc ∫ y : Fin k → ℝ, (T_op i pf y) ^ 2
          = s ^ k * (s⁻¹ ^ k * ∫ y : Fin k → ℝ, (T_op i pf y) ^ 2) := by
            rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow, one_mul]
        _ = s ^ k * (s ^ 2 * ∫ w : Fin k → ℝ, (T_op i hL2 w) ^ 2) := by rw [← hch_y]
        _ = s ^ (k + 2) * ∫ w : Fin k → ℝ, (T_op i hL2 w) ^ 2 := by rw [← mul_assoc, ← pow_add]
    rw [inner_A_u_self]
    have hsum_eq : ∑ i : Fin (k + 1), a i * J_func i pf =
        s ^ (k + 2) * ∑ i : Fin (k + 1), a i * J_func i hL2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hJ_scale i]; ring
    rw [hsum_eq]
    have hvar := sum_J_le_M_var_I a hL2
    rw [hI_h] at hvar
    have hs_ne : s ≠ 0 := ne_of_gt hs0
    have hpf_le : I_func (k + 1) pf ≤ ‖f‖ ^ 2 := by
      rw [L2Simplex.I_func_eq_norm_sq]
      calc ‖pf‖ ^ 2 ≤ (‖P_scaled (k + 1) s‖ * ‖f‖) ^ 2 :=
            sq_le_sq' (by nlinarith [norm_nonneg pf, norm_nonneg (P_scaled (k + 1) s), norm_nonneg f])
              (ContinuousLinearMap.le_opNorm _ f)
        _ ≤ (1 * ‖f‖) ^ 2 := by
            gcongr; exact P_scaled_norm_le_one (k + 1) s
        _ = ‖f‖ ^ 2 := by ring
    calc s ^ (k + 2) * ∑ i : Fin (k + 1), a i * J_func i hL2
        ≤ s ^ (k + 2) * (M_var a * (s⁻¹ ^ (k + 1) * I_func (k + 1) pf)) :=
          mul_le_mul_of_nonneg_left hvar (pow_nonneg (le_of_lt hs0) _)
      _ = s * M_var a * I_func (k + 1) pf := by
          have : s ^ (k + 2) * s⁻¹ ^ (k + 1) = s := by
            rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ hs_ne, one_pow, mul_one]
          calc s ^ (k + 2) * (M_var a * (s⁻¹ ^ (k + 1) * I_func (k + 1) pf))
              = (s ^ (k + 2) * s⁻¹ ^ (k + 1)) * M_var a * I_func (k + 1) pf := by ring
            _ = s * M_var a * I_func (k + 1) pf := by rw [this]
      _ ≤ s * M_var a * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hpf_le hC_nn

/-! ### Section 3: Scaled Variational Bound (6), Weighted Deletion (3), Interpolation (4), and `M_n - M_{n-1} ≤ 1/n` (5) -/

/-- Raw pointwise slice operator `(B_raw a s h)(x) = 1_{sΔ}(x) ∑_i a_i ∫_0^{s - ∑_{j≠i} x_j} h(x^{(i↦r)}) dr`. -/
noncomputable def B_raw {k : ℕ} (a : Fin (k + 1) → ℝ) (s : ℝ) (h : (Fin (k + 1) → ℝ) → ℝ)
    (x : Fin (k + 1) → ℝ) : ℝ :=
  (scaledSimplex (k + 1) s).indicator
    (fun x => ∑ i : Fin (k + 1), a i *
      T_op i ((scaledSimplex (k + 1) s).indicator h) (fun j : Fin k => x (i.succAbove j))) x

/-- `B_raw a s` is a pointwise a.e. representative of `B_op a s` for any `f ∈ L²(Δ_{k+1})` and `0 ≤ s ≤ 1`. -/
lemma B_op_coeFn {k : ℕ} (a : Fin (k + 1) → ℝ) {s : ℝ} (_hs1 : s ≤ 1) (f : L2Simplex (k + 1)) :
    (B_op a s f : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] B_raw a s f := by
  have hP1 := P_scaled_coeFn (k + 1) s (A_u a (P_scaled (k + 1) s f))
  have hP2 := P_scaled_coeFn (k + 1) s f
  -- First compute `A_u a (P_s f)` a.e. as `∑_i a_i * A_raw i ((sΔ).indicator f)`
  have hA_raw_i : ∀ i : Fin (k + 1),
      (A_op i (P_scaled (k + 1) s f) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
        fun x => T_op i ((scaledSimplex (k + 1) s).indicator f) (fun j : Fin k => x (i.succAbove j)) := by
    intro i
    have h1 : (A_op i (P_scaled (k + 1) s f) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
        A_raw i (P_scaled (k + 1) s f) := MemLp.coeFn_toLp (A_raw_memLp i (P_scaled (k + 1) s f)).1
    have h2 : A_raw i (P_scaled (k + 1) s f) =ᵐ[μSimplex (k + 1)]
        A_raw i ((scaledSimplex (k + 1) s).indicator f) := A_raw_ae_congr i hP2
    exact h1.trans h2
  have hAu_ae : ∀ S : Finset (Fin (k + 1)),
      (((∑ i ∈ S, a i • A_op i) (P_scaled (k + 1) s f) : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
        fun x => ∑ i ∈ S, a i * T_op i ((scaledSimplex (k + 1) s).indicator f) (fun j : Fin k => x (i.succAbove j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_apply]
      exact Lp.coeFn_zero ℝ 2 (μSimplex (k + 1))
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi, add_apply, smul_apply]
      filter_upwards [Lp.coeFn_add (a i • A_op i (P_scaled (k + 1) s f))
        ((∑ j ∈ S, a j • A_op j) (P_scaled (k + 1) s f)),
        Lp.coeFn_smul (a i) (A_op i (P_scaled (k + 1) s f)), hA_raw_i i, ih] with x hadd hsmul hi_ae hS_ae
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hi_ae, hS_ae]
  have hAu := hAu_ae Finset.univ
  filter_upwards [hP1, hAu] with x hx1 hx2
  change (P_scaled (k + 1) s (A_u a (P_scaled (k + 1) s f)) : (Fin (k + 1) → ℝ) → ℝ) x = B_raw a s f x
  rw [hx1]
  unfold B_raw
  by_cases hxs : x ∈ scaledSimplex (k + 1) s
  · simp only [Set.indicator_of_mem hxs]
    exact hx2
  · simp [hxs]

/-- Pointwise bound on `B_raw a s h` when `h` is uniformly bounded by `M` on `Δ_{k+1}`. -/
lemma B_raw_bound {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s : ℝ} (_hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    {h : (Fin (k + 1) → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h)
    (hh_bound : ∀ x ∈ simplex (k + 1), |h x| ≤ M) (x : Fin (k + 1) → ℝ) :
    |B_raw a s h x| ≤ (∑ i : Fin (k + 1), a i) * M := by
  unfold B_raw
  by_cases hxs : x ∈ scaledSimplex (k + 1) s
  · simp only [Set.indicator_of_mem hxs]
    calc |∑ i : Fin (k + 1), a i *
            T_op i ((scaledSimplex (k + 1) s).indicator h) (fun j : Fin k => x (i.succAbove j))|
        ≤ ∑ i : Fin (k + 1), |a i *
            T_op i ((scaledSimplex (k + 1) s).indicator h) (fun j : Fin k => x (i.succAbove j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (k + 1), a i * M := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_of_nonneg (ha i)]
          refine mul_le_mul_of_nonneg_left ?_ (ha i)
          unfold T_op
          have hsupp : ∀ r : ℝ,
              |onSimplex (k + 1) ((scaledSimplex (k + 1) s).indicator h)
                (i.insertNth r (fun j : Fin k => x (i.succAbove j)))| ≤
              (Icc (0 : ℝ) 1).indicator (fun _ => M) r := by
            intro r
            set z : Fin (k + 1) → ℝ := i.insertNth r (fun j : Fin k => x (i.succAbove j))
            by_cases hz : z ∈ simplex (k + 1)
            · have hr01 : r ∈ Icc (0 : ℝ) 1 := by
                have hz_i : z i = r := Fin.insertNth_apply_same (α := fun _ => ℝ) i r _
                have h0 : 0 ≤ r := hz_i ▸ hz.1 i
                have h1 : r ≤ 1 := le_trans (hz_i ▸ Finset.single_le_sum (fun j _ => hz.1 j) (Finset.mem_univ i)) hz.2
                exact ⟨h0, h1⟩
              simp only [onSimplex, Set.indicator_of_mem hz, Set.indicator_of_mem hr01]
              by_cases hzs : z ∈ scaledSimplex (k + 1) s
              · simp only [Set.indicator_of_mem hzs]; exact hh_bound z hz
              · simp [hzs, hM]
            · simp only [onSimplex, Set.indicator_of_notMem hz, abs_zero]
              by_cases hr : r ∈ Icc (0 : ℝ) 1 <;> simp [hr, hM]
          calc |∫ r : ℝ, onSimplex (k + 1) ((scaledSimplex (k + 1) s).indicator h)
                  (i.insertNth r (fun j : Fin k => x (i.succAbove j)))|
              ≤ ∫ r : ℝ, |onSimplex (k + 1) ((scaledSimplex (k + 1) s).indicator h)
                  (i.insertNth r (fun j : Fin k => x (i.succAbove j)))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ r : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => M) r := by
                have hintM : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => M)) volume :=
                  (integrableOn_const (C := M) (s := Icc (0 : ℝ) 1) (by simp)).integrable_indicator measurableSet_Icc
                refine integral_mono ?_ hintM hsupp
                refine hintM.mono' ?_ ?_
                · have hm : Measurable fun r : ℝ =>
                      onSimplex (k + 1) ((scaledSimplex (k + 1) s).indicator h)
                        (i.insertNth r (fun j : Fin k => x (i.succAbove j))) := by
                    have hins_m : Measurable fun r : ℝ =>
                        i.insertNth (α := fun _ => ℝ) r (fun j : Fin k => x (i.succAbove j)) :=
                      Measurable.of_eval fun l => by
                        refine Fin.succAboveCases i ?_ ?_ l
                        · simp only [Fin.insertNth_apply_same]; exact measurable_id
                        · intro j; simp [Fin.insertNth_apply_succAbove]
                    exact ((hh_meas.indicator (scaledSimplex_measurableSet (k + 1) s)).indicator
                      (simplex_measurableSet (k + 1))).comp hins_m
                  exact (continuous_abs.measurable.comp hm).aestronglyMeasurable
                · exact Eventually.of_forall fun r => by
                    rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hsupp r
            _ = M := by
                rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                  Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
      _ = (∑ i : Fin (k + 1), a i) * M := by rw [Finset.sum_mul]
  · simp only [Set.indicator_of_notMem hxs, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun i _ => ha i) hM

/-- Joint measurability of `(s, x) ↦ B_raw a s (H s) x` on `ℝ × (Fin (k + 1) → ℝ)`. -/
lemma measurable_B_raw_joint {k : ℕ} (a : Fin (k + 1) → ℝ)
    {H : ℝ → (Fin (k + 1) → ℝ) → ℝ} (hH : Measurable (Function.uncurry H)) :
    Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => B_raw a p.1 (H p.1) p.2) := by
  have hS_meas : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ scaledSimplex (k + 1) p.1} := by
    have h1 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | ∀ j : Fin (k + 1), 0 ≤ p.2 j} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
    have h2 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), p.2 j ≤ p.1} :=
      measurableSet_le (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply j).comp measurable_snd) measurable_fst
    exact h1.inter h2
  have hind : ∀ (f : ℝ × (Fin (k + 1) → ℝ) → ℝ), Measurable f →
      Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => (scaledSimplex (k + 1) p.1).indicator (fun x => f (p.1, x)) p.2) := by
    intro f hf
    have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (scaledSimplex (k + 1) p.1).indicator (fun x => f (p.1, x)) p.2) =
        {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ scaledSimplex (k + 1) p.1}.indicator f := by
      ext p; by_cases hp : p.2 ∈ scaledSimplex (k + 1) p.1 <;> simp [hp]
    rw [heq]
    exact hf.indicator hS_meas
  refine hind (fun p => ∑ i : Fin (k + 1), a i *
    T_op i ((scaledSimplex (k + 1) p.1).indicator (H p.1)) (fun j : Fin k => p.2 (i.succAbove j))) ?_
  refine Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul ?_
  -- `T_op` is a parameter integral over `r : ℝ` of a jointly measurable function of `(p, r)`
  have harg : Measurable (fun q : (ℝ × (Fin (k + 1) → ℝ)) × ℝ =>
      (q.1.1, i.insertNth (α := fun _ => ℝ) q.2 (fun j : Fin k => q.1.2 (i.succAbove j)))) := by
    refine Measurable.prodMk (measurable_fst.comp measurable_fst) ?_
    refine measurable_pi_iff.mpr fun l => ?_
    refine Fin.succAboveCases i ?_ ?_ l
    · simp only [Fin.insertNth_apply_same]; exact measurable_snd
    · intro j; simp only [Fin.insertNth_apply_succAbove]
      exact (measurable_pi_apply (i.succAbove j)).comp (measurable_snd.comp measurable_fst)
  have hinner : Measurable (fun q : (ℝ × (Fin (k + 1) → ℝ)) × ℝ =>
      onSimplex (k + 1) ((scaledSimplex (k + 1) q.1.1).indicator (H q.1.1))
        (i.insertNth q.2 (fun j : Fin k => q.1.2 (i.succAbove j)))) := by
    have hf1 : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        onSimplex (k + 1) ((scaledSimplex (k + 1) p.1).indicator (H p.1)) p.2) := by
      have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          onSimplex (k + 1) ((scaledSimplex (k + 1) p.1).indicator (H p.1)) p.2) =
          (Set.univ ×ˢ simplex (k + 1)).indicator
            (fun p => (scaledSimplex (k + 1) p.1).indicator (fun x => H p.1 x) p.2) := by
        ext p
        by_cases h1 : p.2 ∈ simplex (k + 1) <;> simp [onSimplex, h1]
      rw [heq]
      exact (hind (Function.uncurry H) hH).indicator (MeasurableSet.univ.prod (simplex_measurableSet (k + 1)))
    exact hf1.comp harg
  exact hinner.stronglyMeasurable.integral_prod_right'.measurable

/-- Pointwise finite Neumann raw iterate `R_raw_N a s lam N g x`. -/
noncomputable def B_raw_iter {k : ℕ} (a : Fin (k + 1) → ℝ) (s : ℝ) (g : (Fin (k + 1) → ℝ) → ℝ) :
    ℕ → (Fin (k + 1) → ℝ) → ℝ
  | 0 => (scaledSimplex (k + 1) s).indicator g
  | j + 1 => B_raw a s (B_raw_iter a s g j)

noncomputable def R_raw_N {k : ℕ} (a : Fin (k + 1) → ℝ) (s lam : ℝ) (N : ℕ)
    (g : (Fin (k + 1) → ℝ) → ℝ) (x : Fin (k + 1) → ℝ) : ℝ :=
  ∑ j ∈ Finset.range N, (lam ^ (j + 1))⁻¹ * B_raw_iter a s g j x

lemma measurable_B_raw_iter_joint {k : ℕ} (a : Fin (k + 1) → ℝ)
    {g : (Fin (k + 1) → ℝ) → ℝ} (hg : Measurable g) :
    ∀ j : ℕ, Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => B_raw_iter a p.1 g j p.2)
  | 0 => by
    have hS_meas : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ scaledSimplex (k + 1) p.1} := by
      have h1 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | ∀ j : Fin (k + 1), 0 ≤ p.2 j} := by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun j =>
          measurableSet_le measurable_const ((measurable_pi_apply j).comp measurable_snd)
      have h2 : MeasurableSet {p : ℝ × (Fin (k + 1) → ℝ) | ∑ j : Fin (k + 1), p.2 j ≤ p.1} :=
        measurableSet_le (Finset.measurable_sum Finset.univ fun j _ =>
          (measurable_pi_apply j).comp measurable_snd) measurable_fst
      exact h1.inter h2
    have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) => B_raw_iter a p.1 g 0 p.2) =
        {p : ℝ × (Fin (k + 1) → ℝ) | p.2 ∈ scaledSimplex (k + 1) p.1}.indicator (fun p => g p.2) := by
      ext p; unfold B_raw_iter
      by_cases hp : p.2 ∈ scaledSimplex (k + 1) p.1 <;> simp [hp]
    rw [heq]
    exact (hg.comp measurable_snd).indicator hS_meas
  | j + 1 => measurable_B_raw_joint a (H := fun s x => B_raw_iter a s g j x)
      (measurable_B_raw_iter_joint a hg j)

lemma B_raw_iter_bound {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {g : (Fin (k + 1) → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg_meas : Measurable g) (hg_bound : ∀ x ∈ simplex (k + 1), |g x| ≤ M) :
    ∀ (j : ℕ) (x : Fin (k + 1) → ℝ), |B_raw_iter a s g j x| ≤ (∑ i : Fin (k + 1), a i) ^ j * M
  | 0, x => by
    unfold B_raw_iter
    rw [pow_zero, one_mul]
    by_cases hxs : x ∈ scaledSimplex (k + 1) s
    · simp only [Set.indicator_of_mem hxs]
      exact hg_bound x ⟨hxs.1, le_trans hxs.2 hs1⟩
    · simp [hxs, hM]
  | j + 1, x => by
    unfold B_raw_iter
    have hmeas_j : Measurable (B_raw_iter a s g j) :=
      (measurable_B_raw_iter_joint a hg_meas j).comp (measurable_const.prodMk measurable_id)
    have hM_j : 0 ≤ (∑ i : Fin (k + 1), a i) ^ j * M :=
      mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => ha i) j) hM
    have hb := B_raw_bound ha hs0 hs1 hM_j hmeas_j
      (fun y _ => B_raw_iter_bound ha hs0 hs1 hM hg_meas hg_bound j y) x
    simpa [pow_succ', mul_assoc] using hb

lemma B_raw_iter_ae_eq {k : ℕ} (a : Fin (k + 1) → ℝ) {s : ℝ} (hs1 : s ≤ 1)
    {g : (Fin (k + 1) → ℝ) → ℝ} (gL2 : L2Simplex (k + 1))
    (hg : (gL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] g) :
    ∀ j : ℕ, (((B_op a s ^ j) (P_scaled (k + 1) s gL2) : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
      B_raw_iter a s g j
  | 0 => by
    simp only [pow_zero, one_apply_eq_self, B_raw_iter]
    filter_upwards [P_scaled_coeFn (k + 1) s gL2, hg] with x hx1 hx2
    rw [hx1]
    by_cases hxs : x ∈ scaledSimplex (k + 1) s <;> simp [hxs, hx2]
  | j + 1 => by
    have hpow : (B_op a s ^ (j + 1)) (P_scaled (k + 1) s gL2) =
        B_op a s ((B_op a s ^ j) (P_scaled (k + 1) s gL2)) := by rw [pow_succ']; rfl
    rw [hpow]
    have h1 := B_op_coeFn a hs1 ((B_op a s ^ j) (P_scaled (k + 1) s gL2))
    have ih := B_raw_iter_ae_eq a hs1 gL2 hg j
    -- `B_raw a s` respects `=ᵐ[μSimplex (k + 1)]`
    have h2 : B_raw a s ((B_op a s ^ j) (P_scaled (k + 1) s gL2)) =ᵐ[μSimplex (k + 1)]
        B_raw a s (B_raw_iter a s g j) := by
      have hind_ae : (scaledSimplex (k + 1) s).indicator ((B_op a s ^ j) (P_scaled (k + 1) s gL2)) =ᵐ[μSimplex (k + 1)]
          (scaledSimplex (k + 1) s).indicator (B_raw_iter a s g j) := by
        filter_upwards [ih] with x hx
        by_cases hxs : x ∈ scaledSimplex (k + 1) s <;> simp [hxs, hx]
      have hAi : ∀ i : Fin (k + 1),
          A_raw i ((scaledSimplex (k + 1) s).indicator ((B_op a s ^ j) (P_scaled (k + 1) s gL2))) =ᵐ[μSimplex (k + 1)]
          A_raw i ((scaledSimplex (k + 1) s).indicator (B_raw_iter a s g j)) :=
        fun i => A_raw_ae_congr i hind_ae
      have hall : ∀ᵐ x ∂μSimplex (k + 1), ∀ i : Fin (k + 1),
          A_raw i ((scaledSimplex (k + 1) s).indicator ((B_op a s ^ j) (P_scaled (k + 1) s gL2))) x =
          A_raw i ((scaledSimplex (k + 1) s).indicator (B_raw_iter a s g j)) x :=
        ae_all_iff.mpr hAi
      filter_upwards [hall] with x hx
      unfold B_raw
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · simp only [Set.indicator_of_mem hxs]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1; exact hx i
      · simp [hxs]
    exact h1.trans h2

/-- `R_raw_N` is a pointwise a.e. representative of `finiteNeumann (B_op a s) lam N (P_scaled s gL2)`. -/
lemma R_raw_N_ae_eq {k : ℕ} (a : Fin (k + 1) → ℝ) {s : ℝ} (hs1 : s ≤ 1)
    (lam : ℝ) (N : ℕ) {g : (Fin (k + 1) → ℝ) → ℝ} (gL2 : L2Simplex (k + 1))
    (hg : (gL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] g) :
    ((finiteNeumann (B_op a s) lam N (P_scaled (k + 1) s gL2) : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
      R_raw_N a s lam N g := by
  induction N with
  | zero =>
    simp only [finiteNeumann, Finset.range_zero, Finset.sum_empty, zero_apply]
    exact Lp.coeFn_zero ℝ 2 (μSimplex (k + 1))
  | succ N ih =>
    unfold finiteNeumann R_raw_N
    rw [Finset.sum_range_succ, add_apply, smul_apply]
    filter_upwards [Lp.coeFn_add (finiteNeumann (B_op a s) lam N (P_scaled (k + 1) s gL2))
      ((lam ^ (N + 1))⁻¹ • (B_op a s ^ N) (P_scaled (k + 1) s gL2)),
      Lp.coeFn_smul (lam ^ (N + 1))⁻¹ ((B_op a s ^ N) (P_scaled (k + 1) s gL2)),
      ih, B_raw_iter_ae_eq a hs1 gL2 hg N] with x hadd hsmul hih hN
    rw [Finset.sum_range_succ]
    change ((finiteNeumann (B_op a s) lam N (P_scaled (k + 1) s gL2) +
      (lam ^ (N + 1))⁻¹ • (B_op a s ^ N) (P_scaled (k + 1) s gL2) : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) x = _
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, hN]
    rfl

/-- **Finite-Neumann Scaled Variational Inequality (Paper III eq. (6)):**
For `a : Fin (k + 1) → ℝ` (`a ≥ 0`), `b > 0`, `m = M_var (Fin.snoc a b)`, `0 < t ≤ 1`,
`g` measurable & bounded on `Δ_{k+1}` with `L²` element `gL2`, and any `N : ℕ`:
`∫ s in Ioo 0 t, ⟪gL2, finiteNeumann (B_op a s) (t * m) N (P_scaled s gL2)⟫ ≤ ‖gL2‖² / b`. -/
lemma scaled_variational_finiteNeumann_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb : 0 < b) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    {g : (Fin (k + 1) → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg_meas : Measurable g)
    (hg_bound : ∀ x ∈ simplex (k + 1), |g x| ≤ M)
    (gL2 : L2Simplex (k + 1)) (hg_ae : (gL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] g)
    (N : ℕ) :
    let m : ℝ := M_var (Fin.snoc a b)
    ∫ s in Ioo (0 : ℝ) t, ⟪gL2, finiteNeumann (B_op a s) (t * m) N (P_scaled (k + 1) s gL2)⟫ ≤
      ‖gL2‖ ^ 2 / b := by
  intro m
  set u : Fin (k + 2) → ℝ := Fin.snoc a b
  have hu_nn : ∀ i : Fin (k + 2), 0 ≤ u i := fun i =>
    Fin.lastCases (by simp [u, le_of_lt hb]) (fun j => by simp [u, ha j]) i
  have hm_pos : 0 < m := by
    have hct := sum_J_le_M_var_I u (slackPolyL2 (k + 2) 1 0)
    have hI : I_func (k + 2) (slackPolyL2 (k + 2) 1 0) = 1 / (Nat.factorial (k + 2) : ℝ) := by
      simpa using I_func_slackPolyL2 (k + 2) 1 0
    have hJlast : J_func (Fin.last (k + 1)) (slackPolyL2 (k + 2) 1 0) =
        2 / (Nat.factorial (k + 3) : ℝ) := by
      simpa using J_func_slackPolyL2 (Fin.last (k + 1)) 1 0
    have hsum_ge : b * J_func (Fin.last (k + 1)) (slackPolyL2 (k + 2) 1 0) ≤
        ∑ i : Fin (k + 2), u i * J_func i (slackPolyL2 (k + 2) 1 0) := by
      have hmem : Fin.last (k + 1) ∈ (Finset.univ : Finset (Fin (k + 2))) := Finset.mem_univ _
      have hnn_term : ∀ i ∈ (Finset.univ : Finset (Fin (k + 2))),
          0 ≤ u i * J_func i (slackPolyL2 (k + 2) 1 0) :=
        fun i _ => mul_nonneg (hu_nn i) (integral_nonneg fun _ => sq_nonneg _)
      simpa [u] using Finset.single_le_sum hnn_term hmem
    have hpos_lhs : 0 < b * (2 / (Nat.factorial (k + 3) : ℝ)) := by positivity
    have hpos_I : 0 < 1 / (Nat.factorial (k + 2) : ℝ) := by positivity
    rw [hJlast] at hsum_ge
    rw [hI] at hct
    nlinarith
  set lam : ℝ := t * m
  have hlam_pos : 0 < lam := mul_pos ht0 hm_pos
  -- Uniform bound `C_R` for `R_raw_N a s lam N g x` on `s ∈ [0, 1]`
  set C_R : ℝ := ∑ j ∈ Finset.range N, (lam ^ (j + 1))⁻¹ * ((∑ i : Fin (k + 1), a i) ^ j * M)
  have hCR_nn : 0 ≤ C_R := Finset.sum_nonneg fun j _ =>
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
      (mul_nonneg (pow_nonneg (Finset.sum_nonneg fun i _ => ha i) _) hM)
  have hR_bound : ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → ∀ x : Fin (k + 1) → ℝ,
      |R_raw_N a s lam N g x| ≤ C_R := fun {s} hs0 hs1 x => by
    unfold R_raw_N
    calc |∑ j ∈ Finset.range N, (lam ^ (j + 1))⁻¹ * B_raw_iter a s g j x|
        ≤ ∑ j ∈ Finset.range N, |(lam ^ (j + 1))⁻¹ * B_raw_iter a s g j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ C_R := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))]
          exact mul_le_mul_of_nonneg_left (B_raw_iter_bound ha hs0 hs1 hM hg_meas hg_bound j x)
            (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
  have hR_meas : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => R_raw_N a p.1 lam N g p.2) := by
    unfold R_raw_N
    exact Finset.measurable_sum (Finset.range N) fun j _ =>
      measurable_const.mul (measurable_B_raw_iter_joint a hg_meas j)
  -- Build the rescaled trial function `H_raw v = R_raw_N a (t * (1 - v_last)) lam N g (t • init v)` on `Δ_{k+2}`
  let H_raw : (Fin (k + 2) → ℝ) → ℝ := fun v =>
    R_raw_N a (t * (1 - v (Fin.last (k + 1)))) lam N g (t • Fin.init v)
  have hH_meas : Measurable H_raw := by
    refine hR_meas.comp (Measurable.prodMk ?_ ?_)
    · exact measurable_const.mul (measurable_const.sub (measurable_pi_apply (Fin.last (k + 1))))
    · exact measurable_pi_iff.mpr fun j : Fin (k + 1) =>
        measurable_const.mul (show Measurable (fun v : Fin (k + 2) → ℝ => v j.castSucc) from measurable_pi_apply j.castSucc)
  have hH_memLp : MemLp H_raw 2 (μSimplex (k + 2)) := by
    refine MemLp.of_bound hH_meas.aestronglyMeasurable C_R ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet (k + 2))] with v hv
    have hv_last0 : 0 ≤ v (Fin.last (k + 1)) := hv.1 (Fin.last (k + 1))
    have hv_last1 : v (Fin.last (k + 1)) ≤ 1 :=
      le_trans (Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ _)) hv.2
    have hs0 : 0 ≤ t * (1 - v (Fin.last (k + 1))) := mul_nonneg (le_of_lt ht0) (by linarith)
    have hs1 : t * (1 - v (Fin.last (k + 1))) ≤ 1 := by nlinarith
    rw [Real.norm_eq_abs]
    exact hR_bound hs0 hs1 _
  let H_L2 : L2Simplex (k + 2) := hH_memLp.toLp H_raw
  have hH_coe : (H_L2 : (Fin (k + 2) → ℝ) → ℝ) =ᵐ[μSimplex (k + 2)] H_raw := MemLp.coeFn_toLp hH_memLp
  -- Notation for the slice inner-product function `s ↦ R̃_N(s) gL2`
  let RN : ℝ → L2Simplex (k + 1) := fun s =>
    finiteNeumann (B_op a s) lam N (P_scaled (k + 1) s gL2)
  have hRN_coe : ∀ s ∈ Ioo (0 : ℝ) t,
      (RN s : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] R_raw_N a s lam N g := fun s hs =>
    R_raw_N_ae_eq a (le_trans (le_of_lt hs.2) ht1) lam N gL2 hg_ae
  -- Support property: `R_raw_N a s lam N g x = 0` outside `scaledSimplex (k + 1) s`
  have hR_zero_out : ∀ {s : ℝ} {x : Fin (k + 1) → ℝ}, x ∉ scaledSimplex (k + 1) s →
      R_raw_N a s lam N g x = 0 := by
    intro s x hx
    unfold R_raw_N
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : B_raw_iter a s g j x = 0 := by
      cases j with
      | zero => simp [B_raw_iter, hx]
      | succ j => simp [B_raw_iter, B_raw, hx]
    rw [hj, mul_zero]
  -- Helper: slicing `t Δ_{k+2}` via `s = t * (1 - r)` gives `t^(k+2) * I(H_L2) = ∫ s in Ioo 0 t, ‖RN s‖²`
  let eLast := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
  have hmpLast : MeasurePreserving eLast.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (k + 1))).symm
  have hinsert_last : ∀ (r : ℝ) (y : Fin (k + 1) → ℝ),
      (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r y = Fin.snoc y r := fun r y => by
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp [Fin.insertNth_apply_same]
    · intro l; simp
  have hI_H : t ^ (k + 2) * I_func (k + 2) H_L2 = ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2 := by
    have hI_eq : I_func (k + 2) H_L2 = ∫ v in simplex (k + 2), (H_raw v) ^ 2 := by
      unfold I_func
      rw [← integral_indicator (simplex_measurableSet (k + 2))]
      refine integral_congr_ae ?_
      have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 2))).mp hH_coe
      filter_upwards [hc'] with v hv
      by_cases hvm : v ∈ simplex (k + 2) <;> simp [onSimplex, hvm, hv]
    rw [hI_eq]
    have hint_H2 : Integrable (fun v : Fin (k + 2) → ℝ => (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2) v) volume := by
      rw [integrable_indicator_iff (simplex_measurableSet (k + 2))]
      exact ((MemLp.integrable_sq hH_memLp) : IntegrableOn (fun v => (H_raw v) ^ 2) (simplex (k + 2)) volume)
    have hprod_H2 : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2) (eLast.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmpLast.integrable_comp_emb eLast.symm.measurableEmbedding).mpr hint_H2
    rw [← integral_indicator (simplex_measurableSet (k + 2)),
      ← hmpLast.integral_comp' (g := (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2)),
      Measure.volume_eq_prod, integral_prod _ hprod_H2]
    -- Outer integral over `r ∈ (0, 1)`, rescale `x = t • y`, change variable `s = t * (1 - r)`
    have houter : (∫ r : ℝ, ∫ y : Fin (k + 1) → ℝ,
        (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2) (eLast.symm (r, y))) =
        ∫ r in Ioo (0 : ℝ) 1, t⁻¹ ^ (k + 1) * ‖RN (t * (1 - r))‖ ^ 2 := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hbd : ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
      filter_upwards [hbd] with r hr_ne
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hr]
        set s : ℝ := t * (1 - r)
        have hs_mem : s ∈ Ioo (0 : ℝ) t := ⟨mul_pos ht0 (sub_pos.mpr hr.2), by nlinarith [hr.1]⟩
        have hs1 : s ≤ 1 := le_trans (le_of_lt hs_mem.2) ht1
        -- `eLast.symm (r, y) ∈ Δ_{k+2} ↔ t • y ∈ s Δ_{k+1}`
        have hch := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (k + 1) → ℝ)))
          (fun x : Fin (k + 1) → ℝ => (simplex (k + 1)).indicator (fun x => (R_raw_N a s lam N g x) ^ 2) x)
          (inv_nonneg.mpr (le_of_lt ht0))
        have hfr : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := by simp
        rw [hfr, smul_eq_mul, inv_inv] at hch
        have hfun_eq : (fun y : Fin (k + 1) → ℝ =>
            (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2) (eLast.symm (r, y))) =
            fun y => (simplex (k + 1)).indicator (fun x => (R_raw_N a s lam N g x) ^ 2) (t • y) := by
          ext y
          have hsn : eLast.symm (r, y) = Fin.snoc (α := fun _ => ℝ) y r := hinsert_last r y
          have hinit : Fin.init (Fin.snoc (α := fun _ => ℝ) y r) = y := by ext j; simp [Fin.init, Fin.snoc_castSucc]
          have hlast : (Fin.snoc (α := fun _ => ℝ) y r) (Fin.last (k + 1)) = r := by simp [Fin.snoc_last]
          by_cases hm : eLast.symm (r, y) ∈ simplex (k + 2)
          · have hty_s : t • y ∈ scaledSimplex (k + 1) s := by
              have hm' := (mem_simplex_insertNth (Fin.last (k + 1)) r y).mp hm
              refine ⟨fun j => mul_nonneg (le_of_lt ht0) (hm'.1.1 j), ?_⟩
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s]
              nlinarith [hm'.2.2]
            have hty_1 : t • y ∈ simplex (k + 1) := ⟨hty_s.1, le_trans hty_s.2 hs1⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hty_1]
            simp only [H_raw, hsn, hinit, hlast, s]
          · have hty_ns : t • y ∉ scaledSimplex (k + 1) s := by
              intro hty_s; apply hm
              change (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r y ∈ simplex (k + 2)
              rw [mem_simplex_insertNth]
              have hy0 : ∀ j, 0 ≤ y j := fun j =>
                nonneg_of_mul_nonneg_right (hty_s.1 j) ht0
              have hysum : ∑ j : Fin (k + 1), y j ≤ 1 - r := by
                have h1 := hty_s.2
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s] at h1
                exact le_of_mul_le_mul_left h1 ht0
              exact ⟨⟨hy0, by linarith [hr.1]⟩, le_of_lt hr.1, by linarith⟩
            simp only [Set.indicator_of_notMem hm]
            by_cases hty_1 : t • y ∈ simplex (k + 1)
            · simp [Set.indicator_of_mem hty_1, hR_zero_out hty_ns]
            · simp [Set.indicator_of_notMem hty_1]
        rw [hfun_eq, hch, integral_indicator (simplex_measurableSet (k + 1))]
        congr 1
        rw [← L2Simplex.I_func_eq_norm_sq]
        unfold I_func
        rw [← integral_indicator (simplex_measurableSet (k + 1))]
        refine integral_congr_ae ?_
        have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs_mem)
        filter_upwards [hc'] with x hx
        by_cases hxm : x ∈ simplex (k + 1) <;> simp [onSimplex, hxm, hx]
      · simp only [Set.indicator_of_notMem hr]
        have hr_out : r < 0 ∨ 1 < r := by
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr_ne
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hr
          rcases hr with h0 | h1
          · left; exact lt_of_le_of_ne h0 hr_ne.1
          · right; exact lt_of_le_of_ne h1 (Ne.symm hr_ne.2)
        have hzero : (fun y : Fin (k + 1) → ℝ =>
            (simplex (k + 2)).indicator (fun v => (H_raw v) ^ 2) (eLast.symm (r, y))) = fun _ => 0 := by
          ext y
          have hm : eLast.symm (r, y) ∉ simplex (k + 2) := by
            change (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r y ∉ simplex (k + 2)
            rw [mem_simplex_insertNth]
            rintro ⟨hy, hr0, hr1⟩
            have hsum0 : 0 ≤ ∑ j : Fin (k + 1), y j := Finset.sum_nonneg fun j _ => hy.1 j
            rcases hr_out with hlt | hgt <;> linarith
          simp [hm]
        rw [hzero, integral_zero]
    rw [houter, integral_const_mul]
    -- Change variable `r = 1 - s / t` (`s = t * (1 - r)`) on `Ioo 0 1`
    have hsub_ch : ∫ r in Ioo (0 : ℝ) 1, ‖RN (t * (1 - r))‖ ^ 2 =
        t⁻¹ * ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2 := by
      have h1 : ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2 =
          ∫ u in Ioo (0 : ℝ) t, ‖RN (t - u)‖ ^ 2 := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (le_of_lt ht0),
          ← intervalIntegral.integral_of_le (le_of_lt ht0)]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun s => ‖RN s‖ ^ 2) t (a := 0) (b := t)
        simpa using hcomp.symm
      rw [h1]
      have h2 := intervalIntegral.integral_comp_mul_left (fun u => ‖RN (t - u)‖ ^ 2) (a := (0 : ℝ)) (b := 1) (c := t) (ne_of_gt ht0)
      simp only [mul_zero, mul_one, smul_eq_mul] at h2
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (le_of_lt ht0)]
      have heq_f : (fun r : ℝ => ‖RN (t * (1 - r))‖ ^ 2) = fun r => ‖RN (t - t * r)‖ ^ 2 := by
        ext r; rw [show t * (1 - r) = t - t * r by ring]
      rw [heq_f, h2]
    rw [hsub_ch]
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hpow_c : t ^ (k + 2) * (t⁻¹ ^ (k + 1) * t⁻¹) = 1 := by
      rw [← pow_succ, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow]
    calc t ^ (k + 2) * (t⁻¹ ^ (k + 1) * (t⁻¹ * ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2))
        = (t ^ (k + 2) * (t⁻¹ ^ (k + 1) * t⁻¹)) * ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2 := by ring
      _ = ∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2 := by rw [hpow_c, one_mul]
  -- Next: compute `t^(k+3) * ∑_{i : Fin (k + 1)} a i * J_func i.castSucc H_L2`
  -- = `∫ s in Ioo 0 t, ⟪RN s, B_op a s (RN s)⟫`
  have hJa_H : ∀ i : Fin (k + 1),
      t ^ (k + 3) * J_func i.castSucc H_L2 =
        ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) := by
    intro i
    -- Split `Fin (k + 1) → ℝ` (the codomain of `T_op i.castSucc`) into `last` coordinate `r` and `Fin k → ℝ`!
    -- Even simpler: reuse `last_coord_slicing_J`? No, here `H_raw` depends on `r` directly:
    -- `T_op i.castSucc H_raw (Fin.snoc w r) = t⁻¹ * T_op i (R_raw_N a (t*(1-r)) lam N g) (t • w)`!
    unfold J_func
    let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) (Fin.last k)
    have hmpL : MeasurePreserving eL.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last k)).symm
    have hT2_int : Integrable (fun y : Fin (k + 1) → ℝ => (T_op i.castSucc H_L2 y) ^ 2) volume := by
      -- Direct from `A_raw_memLp` / fiber Cauchy–Schwarz: `H_L2` is bounded by `C_R` on `Δ_{k+2}`
      have hH2_vol : Integrable (fun v => (onSimplex (k + 2) H_L2 v) ^ 2) volume :=
        L2Simplex.integrable_sq_onSimplex H_L2
      have hH1_vol : Integrable (fun v => onSimplex (k + 2) H_L2 v) volume :=
        L2Simplex.integrable_onSimplex H_L2
      let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) i.castSucc
      have hmpi : MeasurePreserving ei.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
      have hF1_p : Integrable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
          onSimplex (k + 2) H_L2 (i.castSucc.insertNth p.2 p.1)) (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
            onSimplex (k + 2) H_L2 (ei.symm p)) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hH1_vol
        exact (Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
      have hF2_p : Integrable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
          (onSimplex (k + 2) H_L2 (i.castSucc.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
            (onSimplex (k + 2) H_L2 (ei.symm p)) ^ 2) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hH2_vol
        exact (Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
      refine hF2_p.integral_prod_left.mono' (hF1_p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hF1_p.prod_right_ae, hF2_p.prod_right_ae] with y hy1 hy2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ simplex (k + 1)
      · set Ly : ℝ := 1 - ∑ j : Fin (k + 1), y j
        have hLy0 : 0 ≤ Ly := by simp only [Ly]; linarith [hy.2]
        have hLy1 : Ly ≤ 1 := by
          simp only [Ly]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hy.1 j]
        have hsupp : ∀ r : ℝ, r ∉ Icc 0 Ly → onSimplex (k + 2) H_L2 (i.castSucc.insertNth r y) = 0 :=
          fun r hr => Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hr ⟨h1, h2⟩) _
        exact le_trans (bochner_cauchy_schwarz_Icc hLy0 hsupp hy1 hy2)
          (mul_le_of_le_one_left (integral_nonneg fun _ => sq_nonneg _) hLy1)
      · have hT0 : T_op i.castSucc H_L2 y = 0 := by
          unfold T_op onSimplex
          have : (fun r : ℝ => (simplex (k + 2)).indicator H_L2 (i.castSucc.insertNth r y)) = fun _ => 0 := by
            ext r
            exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') _
          rw [this, integral_zero]
        rw [hT0, zero_pow two_ne_zero]; exact integral_nonneg fun _ => sq_nonneg _
    have hprod_T2 : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (T_op i.castSucc H_L2 (eL.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmpL.integrable_comp_emb eL.symm.measurableEmbedding).mpr hT2_int
    -- Replace `H_L2` by `H_raw` inside `T_op i.castSucc` a.e.
    have hT_congr : ∀ᵐ y : Fin (k + 1) → ℝ ∂volume, T_op i.castSucc H_L2 y = T_op i.castSucc H_raw y := by
      let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) i.castSucc
      have hmpi : MeasurePreserving ei.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
      have hae_v : ∀ᵐ v : Fin (k + 2) → ℝ ∂volume, onSimplex (k + 2) H_L2 v = onSimplex (k + 2) H_raw v := by
        have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 2))).mp hH_coe
        filter_upwards [hc'] with v hv
        by_cases hvm : v ∈ simplex (k + 2) <;> simp [onSimplex, hvm, hv]
      have hpr : ∀ᵐ p : (Fin (k + 1) → ℝ) × ℝ ∂(volume.prod volume),
          onSimplex (k + 2) H_L2 (i.castSucc.insertNth p.2 p.1) =
          onSimplex (k + 2) H_raw (i.castSucc.insertNth p.2 p.1) := by
        have h1 := hmpi.quasiMeasurePreserving.ae hae_v
        rw [Measure.volume_eq_prod] at h1
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      filter_upwards [Measure.ae_ae_of_ae_prod hpr] with y hy
      exact integral_congr_ae hy
    have hT_raw_int : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (T_op i.castSucc H_raw (eL.symm p)) ^ 2) (volume.prod volume) := by
      refine hprod_T2.congr ?_
      have h1 := hmpL.quasiMeasurePreserving.ae hT_congr
      rw [Measure.volume_eq_prod] at h1
      filter_upwards [h1] with p hp; rw [hp]
    rw [integral_congr_ae (by filter_upwards [hT_congr] with y hy; rw [hy]),
      ← hmpL.integral_comp' (g := fun y => (T_op i.castSucc H_raw y) ^ 2),
      Measure.volume_eq_prod, integral_prod _ hT_raw_int]
    -- Evaluate inner `w`-integral for each `r ∈ (0, 1)`
    have houter : (∫ r : ℝ, ∫ w : Fin k → ℝ, (T_op i.castSucc H_raw (eL.symm (r, w))) ^ 2) =
        ∫ r in Ioo (0 : ℝ) 1, t⁻¹ ^ (k + 2) * J_func i (RN (t * (1 - r))) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hbd : ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
      filter_upwards [hbd] with r hr_ne
      by_cases hr : r ∈ Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem hr]
        set s : ℝ := t * (1 - r)
        have hs_mem : s ∈ Ioo (0 : ℝ) t := ⟨mul_pos ht0 (sub_pos.mpr hr.2), by nlinarith [hr.1]⟩
        have hs1 : s ≤ 1 := le_trans (le_of_lt hs_mem.2) ht1
        -- For every `w : Fin k → ℝ`, `T_op i.castSucc H_raw (eL.symm (r, w)) = t⁻¹ * T_op i (R_raw_N a s lam N g) (t • w)`
        have hT_pt : ∀ w : Fin k → ℝ,
            T_op i.castSucc H_raw (eL.symm (r, w)) =
              t⁻¹ * T_op i (R_raw_N a s lam N g) (t • w) := by
          intro w
          unfold T_op
          have hch_u := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
            (fun u : ℝ => onSimplex (k + 1) (R_raw_N a s lam N g) (i.insertNth u (t • w)))
            (inv_nonneg.mpr (le_of_lt ht0))
          simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul] at hch_u
          rw [← hch_u]
          congr 1; ext z
          have hvec : Fin.init (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) =
              i.insertNth (α := fun _ => ℝ) z w := by
            ext j
            refine Fin.succAboveCases i ?_ ?_ j
            · simp [Fin.init, Fin.insertNth_apply_same]
            · intro l
              have hsucc : (i.succAbove l).castSucc = i.castSucc.succAbove l.castSucc := by
                ext
                simp only [Fin.val_castSucc, Fin.succAbove, Fin.lt_def]
                split_ifs <;> simp_all
              simp only [Fin.init, hsucc, Fin.insertNth_apply_succAbove]
              change (Fin.last k).insertNth (α := fun _ => ℝ) r w l.castSucc = _
              simp
          have hlast_v : (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) (Fin.last (k + 1)) = r := by
            have hl : Fin.last (k + 1) = i.castSucc.succAbove (Fin.last k) := by
              have hnot : ¬ (Fin.last k).castSucc < i.castSucc := by
                simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last, not_lt]
                omega
              ext; simp [Fin.succAbove, hnot]
            rw [hl, Fin.insertNth_apply_succAbove]
            exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last k) r w
          have hins_t : i.insertNth (α := fun _ => ℝ) (t * z) (t • w) = t • (i.insertNth (α := fun _ => ℝ) z w) := by
            ext j
            refine Fin.succAboveCases i ?_ ?_ j
            · simp [Fin.insertNth_apply_same]
            · intro l; simp [Fin.insertNth_apply_succAbove]
          rw [hins_t]
          by_cases hm : i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w)) ∈ simplex (k + 2)
          · have hts : t • i.insertNth (α := fun _ => ℝ) z w ∈ scaledSimplex (k + 1) s := by
              rw [← hvec]
              refine ⟨fun j => mul_nonneg (le_of_lt ht0) (hm.1 j.castSucc), ?_⟩
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Fin.init, s]
              have hsum_all := hm.2
              rw [Fin.sum_univ_castSucc, hlast_v] at hsum_all
              nlinarith
            have ht1_m : t • i.insertNth (α := fun _ => ℝ) z w ∈ simplex (k + 1) :=
              ⟨hts.1, le_trans hts.2 hs1⟩
            simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem ht1_m, H_raw,
              hvec, hlast_v, s]
          · have htns : t • i.insertNth (α := fun _ => ℝ) z w ∉ scaledSimplex (k + 1) s := by
              intro hts; apply hm
              have hinit_nn : ∀ j : Fin (k + 1),
                  0 ≤ (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) j.castSucc := by
                intro j
                have hj := hts.1 j
                rw [← hvec] at hj
                exact nonneg_of_mul_nonneg_right hj ht0
              refine ⟨fun l => Fin.lastCases (by rw [hlast_v]; exact le_of_lt hr.1) hinit_nn l, ?_⟩
              rw [Fin.sum_univ_castSucc, hlast_v]
              have hsum_s := hts.2
              rw [← hvec] at hsum_s
              simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, s] at hsum_s
              have hle : ∑ j : Fin (k + 1), (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) j.castSucc ≤ 1 - r :=
                le_of_mul_le_mul_left hsum_s ht0
              linarith
            simp only [onSimplex, Set.indicator_of_notMem hm]
            by_cases ht1_m : t • i.insertNth (α := fun _ => ℝ) z w ∈ simplex (k + 1)
            · simp [Set.indicator_of_mem ht1_m, hR_zero_out htns]
            · simp [Set.indicator_of_notMem ht1_m]
        simp_rw [hT_pt, mul_pow]
        rw [integral_const_mul]
        have hch_w := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
          (fun y : Fin k → ℝ => (T_op i (R_raw_N a s lam N g) y) ^ 2)
          (inv_nonneg.mpr (le_of_lt ht0))
        have hfr_k : Module.finrank ℝ (Fin k → ℝ) = k := by simp
        rw [hfr_k, smul_eq_mul, inv_inv] at hch_w
        rw [hch_w, ← mul_assoc]
        have hpow_t : t⁻¹ ^ 2 * t⁻¹ ^ k = t⁻¹ ^ (k + 2) := by rw [← pow_add, add_comm]
        rw [hpow_t]
        congr 1
        -- `∫ y, (T_op i (R_raw_N a s lam N g) y)^2 = J_func i (RN s)` via `hRN_coe s hs_mem`
        unfold J_func
        refine integral_congr_ae ?_
        let ei' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
        have hmpi' : MeasurePreserving ei'.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
        have hae_s : ∀ᵐ x : Fin (k + 1) → ℝ ∂volume,
            onSimplex (k + 1) (R_raw_N a s lam N g) x = onSimplex (k + 1) (RN s) x := by
          have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs_mem)
          filter_upwards [hc'] with x hx
          by_cases hxm : x ∈ simplex (k + 1) <;> simp [onSimplex, hxm, hx]
        have hpr' : ∀ᵐ p : (Fin k → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (k + 1) (R_raw_N a s lam N g) (i.insertNth p.2 p.1) =
            onSimplex (k + 1) (RN s) (i.insertNth p.2 p.1) := by
          have h1 := hmpi'.quasiMeasurePreserving.ae hae_s
          rw [Measure.volume_eq_prod] at h1
          exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
        filter_upwards [Measure.ae_ae_of_ae_prod hpr'] with y hy
        unfold T_op; rw [integral_congr_ae hy]
      · simp only [Set.indicator_of_notMem hr]
        have hr_out : r < 0 ∨ 1 < r := by
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr_ne
          simp only [Set.mem_Ioo, not_and_or, not_lt] at hr
          rcases hr with h0 | h1
          · left; exact lt_of_le_of_ne h0 hr_ne.1
          · right; exact lt_of_le_of_ne h1 (Ne.symm hr_ne.2)
        have hz : ∀ w : Fin k → ℝ, T_op i.castSucc H_raw (eL.symm (r, w)) = 0 := by
          intro w; unfold T_op
          have h0 : (fun z : ℝ => onSimplex (k + 2) H_raw (i.castSucc.insertNth z (eL.symm (r, w)))) =
              fun _ => 0 := by
            ext z
            have hlast_v : (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) (Fin.last (k + 1)) = r := by
              have hl : Fin.last (k + 1) = i.castSucc.succAbove (Fin.last k) := by
                have hnot : ¬ (Fin.last k).castSucc < i.castSucc := by
                  simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_last, not_lt]
                  omega
                ext; simp [Fin.succAbove, hnot]
              rw [hl, Fin.insertNth_apply_succAbove]
              exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last k) r w
            have hm : i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w)) ∉ simplex (k + 2) := by
              intro hmem
              have h0' := hmem.1 (Fin.last (k + 1))
              have h1' : (i.castSucc.insertNth (α := fun _ => ℝ) z (eL.symm (r, w))) (Fin.last (k + 1)) ≤ 1 :=
                le_trans (Finset.single_le_sum (fun j _ => hmem.1 j) (Finset.mem_univ _)) hmem.2
              rw [hlast_v] at h0' h1'
              rcases hr_out with hlt | hgt <;> linarith
            simp [onSimplex, hm]
          rw [h0, integral_zero]
        simp [hz]
    rw [houter, integral_const_mul]
    have hsub_ch : ∫ r in Ioo (0 : ℝ) 1, J_func i (RN (t * (1 - r))) =
        t⁻¹ * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) := by
      have h1 : ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) =
          ∫ u in Ioo (0 : ℝ) t, J_func i (RN (t - u)) := by
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
          ← intervalIntegral.integral_of_le (le_of_lt ht0),
          ← intervalIntegral.integral_of_le (le_of_lt ht0)]
        have hcomp := intervalIntegral.integral_comp_sub_left (fun s => J_func i (RN s)) t (a := 0) (b := t)
        simpa using hcomp.symm
      rw [h1]
      have h2 := intervalIntegral.integral_comp_mul_left (fun u => J_func i (RN (t - u)))
        (a := (0 : ℝ)) (b := 1) (c := t) (ne_of_gt ht0)
      simp only [mul_zero, mul_one, smul_eq_mul] at h2
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (le_of_lt ht0)]
      have heq_f : (fun r : ℝ => J_func i (RN (t * (1 - r)))) = fun r => J_func i (RN (t - t * r)) := by
        ext r; rw [show t * (1 - r) = t - t * r by ring]
      rw [heq_f, h2]
    rw [hsub_ch]
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hpow_c : t ^ (k + 3) * (t⁻¹ ^ (k + 2) * t⁻¹) = 1 := by
      rw [← pow_succ, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow]
    calc t ^ (k + 3) * (t⁻¹ ^ (k + 2) * (t⁻¹ * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s)))
        = (t ^ (k + 3) * (t⁻¹ ^ (k + 2) * t⁻¹)) * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) := by ring
      _ = ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) := by rw [hpow_c, one_mul]
  -- Next: compute `t^(k+3) * J_func (Fin.last (k + 1)) H_L2 = ∫ x in Δ_{k+1}, (∫ s in Ioo 0 t, R_raw_N a s lam N g x)²`
  have hJlast_H : t ^ (k + 3) * J_func (Fin.last (k + 1)) H_L2 =
      ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2 := by
    unfold J_func
    have hT_congr : ∀ᵐ y : Fin (k + 1) → ℝ ∂volume,
        T_op (Fin.last (k + 1)) H_L2 y = T_op (Fin.last (k + 1)) H_raw y := by
      have hae_v : ∀ᵐ v : Fin (k + 2) → ℝ ∂volume, onSimplex (k + 2) H_L2 v = onSimplex (k + 2) H_raw v := by
        have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 2))).mp hH_coe
        filter_upwards [hc'] with v hv
        by_cases hvm : v ∈ simplex (k + 2) <;> simp [onSimplex, hvm, hv]
      have hpr : ∀ᵐ p : (Fin (k + 1) → ℝ) × ℝ ∂(volume.prod volume),
          onSimplex (k + 2) H_L2 ((Fin.last (k + 1)).insertNth p.2 p.1) =
          onSimplex (k + 2) H_raw ((Fin.last (k + 1)).insertNth p.2 p.1) := by
        have h1 := hmpLast.quasiMeasurePreserving.ae hae_v
        rw [Measure.volume_eq_prod] at h1
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      filter_upwards [Measure.ae_ae_of_ae_prod hpr] with y hy
      exact integral_congr_ae hy
    rw [integral_congr_ae (by filter_upwards [hT_congr] with y hy; rw [hy])]
    -- For every `y : Fin (k + 1) → ℝ`, `T_op (Fin.last (k + 1)) H_raw y = t⁻¹ * (simplex (k+1)).indicator (fun x => ∫ s in Ioo 0 t, R_raw_N a s lam N g x) (t • y)`
    have hT_pt : ∀ y : Fin (k + 1) → ℝ,
        T_op (Fin.last (k + 1)) H_raw y =
          t⁻¹ * (simplex (k + 1)).indicator (fun x => ∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) (t • y) := by
      intro y
      unfold T_op
      by_cases hy : y ∈ simplex (k + 1)
      · have hty_1 : t • y ∈ simplex (k + 1) := by
          have hs := (mem_scaledSimplex_smul ht0 y).mpr hy
          exact ⟨hs.1, le_trans hs.2 ht1⟩
        simp only [Set.indicator_of_mem hty_1]
        have hrew : (fun r : ℝ => onSimplex (k + 2) H_raw ((Fin.last (k + 1)).insertNth r y)) =ᵐ[volume]
            (Ioo (0 : ℝ) 1).indicator (fun r => R_raw_N a (t * (1 - r)) lam N g (t • y)) := by
          have hbd : ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
            rw [mem_ae_iff, compl_compl]
            exact (Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
          filter_upwards [hbd] with r hr_ne
          have hsn := hinsert_last r y
          by_cases hr : r ∈ Ioo (0 : ℝ) 1
          · simp only [Set.indicator_of_mem hr]
            by_cases hm : (Fin.last (k + 1)).insertNth r y ∈ simplex (k + 2)
            · unfold onSimplex
              rw [Set.indicator_of_mem hm]
              simp only [H_raw, hsn, Fin.init_snoc, Fin.snoc_last]
            · have hns : t • y ∉ scaledSimplex (k + 1) (t * (1 - r)) := by
                intro hts; apply hm
                rw [mem_simplex_insertNth]
                have hsum_s := hts.2
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hsum_s
                have hle : ∑ j : Fin (k + 1), y j ≤ 1 - r := le_of_mul_le_mul_left hsum_s ht0
                exact ⟨hy, le_of_lt hr.1, by linarith⟩
              unfold onSimplex
              rw [Set.indicator_of_notMem hm, hR_zero_out hns]
          · simp only [Set.indicator_of_notMem hr]
            have hr_out : r < 0 ∨ 1 < r := by
              simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hr_ne
              simp only [Set.mem_Ioo, not_and_or, not_lt] at hr
              rcases hr with h0 | h1
              · left; exact lt_of_le_of_ne h0 hr_ne.1
              · right; exact lt_of_le_of_ne h1 (Ne.symm hr_ne.2)
            have hm : (Fin.last (k + 1)).insertNth r y ∉ simplex (k + 2) := by
              rw [mem_simplex_insertNth]
              rintro ⟨hy', hr0, hr1⟩
              have hsum0 : 0 ≤ ∑ j : Fin (k + 1), y j := Finset.sum_nonneg fun j _ => hy'.1 j
              rcases hr_out with hlt | hgt <;> linarith
            unfold onSimplex
            rw [Set.indicator_of_notMem hm]
        rw [integral_congr_ae hrew, integral_indicator measurableSet_Ioo]
        have h1 : ∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g (t • y) =
            ∫ u in Ioo (0 : ℝ) t, R_raw_N a (t - u) lam N g (t • y) := by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_set Ioo_ae_eq_Ioc,
            ← intervalIntegral.integral_of_le (le_of_lt ht0),
            ← intervalIntegral.integral_of_le (le_of_lt ht0)]
          have hcomp := intervalIntegral.integral_comp_sub_left
            (fun s => R_raw_N a s lam N g (t • y)) t (a := 0) (b := t)
          simpa using hcomp.symm
        rw [h1]
        have h2 := intervalIntegral.integral_comp_mul_left
          (fun u => R_raw_N a (t - u) lam N g (t • y)) (a := (0 : ℝ)) (b := 1) (c := t) (ne_of_gt ht0)
        simp only [mul_zero, mul_one, smul_eq_mul] at h2
        rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (le_of_lt ht0)]
        have heq_f : (fun r : ℝ => R_raw_N a (t * (1 - r)) lam N g (t • y)) =
            fun r => R_raw_N a (t - t * r) lam N g (t • y) := by ext r; congr 1; ring
        rw [heq_f, h2]
      · -- `y ∉ simplex (k + 1)`
        have h0 : (fun r : ℝ => onSimplex (k + 2) H_raw ((Fin.last (k + 1)).insertNth r y)) = fun _ => 0 := by
          ext r
          have hm : (Fin.last (k + 1)).insertNth r y ∉ simplex (k + 2) := by
            rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy'
          unfold onSimplex
          rw [Set.indicator_of_notMem hm]
        rw [h0, integral_zero]
        by_cases hty_1 : t • y ∈ simplex (k + 1)
        · simp only [Set.indicator_of_mem hty_1]
          have hzero_s : ∀ s ∈ Ioo (0 : ℝ) t, R_raw_N a s lam N g (t • y) = 0 := by
            intro s hs
            apply hR_zero_out
            intro hts; apply hy
            have hty_t : t • y ∈ scaledSimplex (k + 1) t := ⟨hts.1, le_trans hts.2 (le_of_lt hs.2)⟩
            exact (mem_scaledSimplex_smul ht0 y).mp hty_t
          rw [setIntegral_eq_zero_of_forall_eq_zero hzero_s, mul_zero]
        · simp [Set.indicator_of_notMem hty_1]
    simp_rw [hT_pt, mul_pow]
    rw [integral_const_mul]
    have hch_y := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (k + 1) → ℝ)))
      (fun x : Fin (k + 1) → ℝ =>
        (simplex (k + 1)).indicator (fun x => (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2) x)
      (inv_nonneg.mpr (le_of_lt ht0))
    have hfr : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := by simp
    rw [hfr, smul_eq_mul, inv_inv] at hch_y
    have hpow_ind : ∀ y : Fin (k + 1) → ℝ,
        ((simplex (k + 1)).indicator (fun x => ∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) (t • y)) ^ 2 =
        (simplex (k + 1)).indicator (fun x => (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2) (t • y) := by
      intro y; by_cases hm : t • y ∈ simplex (k + 1) <;> simp [hm]
    simp_rw [hpow_ind]
    rw [hch_y, integral_indicator (simplex_measurableSet (k + 1))]
    have ht_ne : t ≠ 0 := ne_of_gt ht0
    have hpow_c : t ^ (k + 3) * (t⁻¹ ^ 2 * t⁻¹ ^ (k + 1)) = 1 := by
      rw [← pow_add, show 2 + (k + 1) = k + 3 by omega, ← mul_pow, mul_inv_cancel₀ ht_ne, one_pow]
    calc t ^ (k + 3) * (t⁻¹ ^ 2 * (t⁻¹ ^ (k + 1) *
            ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2))
        = (t ^ (k + 3) * (t⁻¹ ^ 2 * t⁻¹ ^ (k + 1))) *
            ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2 := by ring
      _ = ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2 := by rw [hpow_c, one_mul]
  -- Combine via `sum_J_le_M_var_I u H_L2`!
  have hvar := sum_J_le_M_var_I u H_L2
  rw [Fin.sum_univ_castSucc] at hvar
  simp only [u, Fin.snoc_castSucc, Fin.snoc_last] at hvar
  have hvar_scaled : (∑ i : Fin (k + 1), a i * (t ^ (k + 3) * J_func i.castSucc H_L2)) +
      b * (t ^ (k + 3) * J_func (Fin.last (k + 1)) H_L2) ≤
      lam * (t ^ (k + 2) * I_func (k + 2) H_L2) := by
    have hmul := mul_le_mul_of_nonneg_left hvar (pow_nonneg (le_of_lt ht0) (k + 3))
    rw [mul_add, Finset.mul_sum] at hmul
    have heqL : ∑ i : Fin (k + 1), t ^ (k + 3) * (a i * J_func i.castSucc H_L2) =
        ∑ i : Fin (k + 1), a i * (t ^ (k + 3) * J_func i.castSucc H_L2) :=
      Finset.sum_congr rfl fun i _ => by ring
    have heqR : t ^ (k + 3) * (m * I_func (k + 2) H_L2) = lam * (t ^ (k + 2) * I_func (k + 2) H_L2) := by
      simp only [lam, pow_succ]; ring
    linarith [hmul, heqL, heqR]
  rw [hI_H, hJlast_H] at hvar_scaled
  simp_rw [hJa_H] at hvar_scaled
  -- Every slice `s ∈ (0, t)` satisfies `⟪RN s, (lam • 1 - B_op a s) (RN s)⟫ ≤ ⟪gL2, RN s⟫`!
  have hB_slice : ∀ s ∈ Ioo (0 : ℝ) t,
      ∑ i : Fin (k + 1), a i * J_func i (RN s) = ⟪RN s, B_op a s (RN s)⟫ := by
    intro s hs
    have hP_RN : P_scaled (k + 1) s (RN s) = RN s := by
      apply Lp.ext
      filter_upwards [P_scaled_coeFn (k + 1) s (RN s), hRN_coe s hs] with x h1 h2
      rw [h1]
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · simp [hxs]
      · simp [hxs, h2, hR_zero_out hxs]
    rw [inner_B_op_eq, hP_RN, inner_A_u_self]
  -- Integrability of the bounded measurable slice functions `s ↦ ‖RN s‖²`, `s ↦ J_func i (RN s)`, `s ↦ ⟪gL2, RN s⟫` on `Ioo 0 t`
  have hnorm_RN_le : ∀ s ∈ Ioo (0 : ℝ) t, ‖RN s‖ ≤ C_R := by
    intro s hs
    rw [← sq_le_sq₀ (norm_nonneg _) hCR_nn, ← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs)
    have hle1 : ∫ x : Fin (k + 1) → ℝ, (onSimplex (k + 1) (RN s) x) ^ 2 ≤
        ∫ x in simplex (k + 1), C_R ^ 2 := by
      rw [← integral_indicator (simplex_measurableSet (k + 1))]
      refine integral_mono_ae (L2Simplex.integrable_sq_onSimplex (RN s))
        ((integrableOn_const (C := C_R ^ 2) (ne_of_lt (volume_simplex_lt_top (k + 1)))).integrable_indicator (simplex_measurableSet (k + 1))) ?_
      filter_upwards [hc'] with x hx
      by_cases hxm : x ∈ simplex (k + 1)
      · simp only [onSimplex, Set.indicator_of_mem hxm, hx hxm]
        exact sq_le_sq' (by linarith [abs_le.mp (hR_bound (le_of_lt hs.1) (le_trans (le_of_lt hs.2) ht1) x)])
          (abs_le.mp (hR_bound (le_of_lt hs.1) (le_trans (le_of_lt hs.2) ht1) x)).2
      · simp [onSimplex, hxm]
    have hvol_le : ∫ _x in simplex (k + 1), C_R ^ 2 ≤ C_R ^ 2 := by
      rw [setIntegral_const, smul_eq_mul, Measure.real]
      have hvol_eq : (volume (simplex (k + 1))).toReal = 1 / (Nat.factorial (k + 1) : ℝ) := by
        have h1 := integral_one_simplex (k + 1)
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at h1
        exact h1
      rw [hvol_eq]
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (k + 1))
      exact mul_le_of_le_one_left (sq_nonneg C_R) ((div_le_one (by positivity)).mpr hfac1)
    exact le_trans hle1 hvol_le
  -- Express `⟪gL2, RN s⟫`, `‖RN s‖²`, and `J_func i (RN s)` as integrals of `R_raw_N` to get measurability on `Ioo 0 t`
  have hgR_prod : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
      (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) p)
      (volume.prod volume) := by
    have hmeas : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) p) :=
      ((hg_meas.comp measurable_snd).mul hR_meas).indicator
        (measurableSet_Ioo.prod (simplex_measurableSet (k + 1)))
    refine ((integrableOn_const (C := M * C_R) (s := Ioo (0 : ℝ) t ×ˢ simplex (k + 1)) (by
      rw [Measure.prod_prod]
      exact ne_of_lt (ENNReal.mul_lt_top (by simp) (volume_simplex_lt_top (k + 1))))).integrable_indicator
      (measurableSet_Ioo.prod (simplex_measurableSet (k + 1)))).mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with p
    by_cases hp : p ∈ Ioo (0 : ℝ) t ×ˢ simplex (k + 1)
    · simp only [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg_bound p.2 hp.2)
        (hR_bound (le_of_lt hp.1.1) (le_trans (le_of_lt hp.1.2) ht1) p.2)
        (abs_nonneg _) hM
    · simp [hp]
  -- Fubini: `∫ s in Ioo 0 t, ⟪gL2, RN s⟫ = ∫ x in Δ_{k+1}, g x * (∫ s in Ioo 0 t, R_raw_N a s lam N g x)`
  set S_val : ℝ := ∫ s in Ioo (0 : ℝ) t, ⟪gL2, RN s⟫
  have hS_eq_fub : S_val =
      ∫ x in simplex (k + 1), g x * (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) := by
    have hlhs : S_val = ∫ p : ℝ × (Fin (k + 1) → ℝ),
        (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) p
          ∂(volume.prod volume) := by
      rw [integral_prod _ hgR_prod]
      unfold S_val
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioo (0 : ℝ) t
      · simp only [Set.indicator_of_mem hs]
        have heq_in : (fun x : Fin (k + 1) → ℝ =>
            (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) (s, x)) =
            (simplex (k + 1)).indicator (fun x => g x * R_raw_N a s lam N g x) := by
          ext x; by_cases hx : x ∈ simplex (k + 1) <;> simp [hs, hx]
        rw [heq_in, L2Simplex.inner_eq_integral_onSimplex]
        refine integral_congr_ae ?_
        have h1 := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hg_ae
        have h2 := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs)
        filter_upwards [h1, h2] with x hx1 hx2
        by_cases hxm : x ∈ simplex (k + 1)
        · simp [onSimplex, hxm, hx1 hxm, hx2 hxm]
        · simp [onSimplex, hxm]
      · simp only [Set.indicator_of_notMem hs]
        have hz : (fun x : Fin (k + 1) → ℝ =>
            (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) (s, x)) =
            fun _ => 0 := by ext x; simp [hs]
        rw [hz, integral_zero]
    rw [hlhs, integral_prod_symm _ hgR_prod, ← integral_indicator (simplex_measurableSet (k + 1))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ simplex (k + 1)
    · simp only [Set.indicator_of_mem hx, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs : s ∈ Ioo (0 : ℝ) t <;> simp [hs, hx]
    · simp only [Set.indicator_of_notMem hx]
      have hz : (fun s : ℝ =>
          (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) (s, x)) =
          fun _ => 0 := by ext s; simp [hx]
      rw [hz, integral_zero]
  -- Cauchy–Schwarz on `Δ_{k+1}`: `S_val^2 ≤ ‖gL2‖^2 * ∫ x in Δ_{k+1}, (∫ s in Ioo 0 t, R_raw_N a s lam N g x)^2`
  have hCS_S : S_val ^ 2 ≤
      ‖gL2‖ ^ 2 * ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2 := by
    let psi : (Fin (k + 1) → ℝ) → ℝ := fun x => ∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x
    have hpsi_meas : Measurable psi := by
      have hm : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
          (Ioo (0 : ℝ) t).indicator (fun s => R_raw_N a s lam N g p.1) p.2) := by
        have heq : (fun p : (Fin (k + 1) → ℝ) × ℝ =>
            (Ioo (0 : ℝ) t).indicator (fun s => R_raw_N a s lam N g p.1) p.2) =
            (Set.univ ×ˢ Ioo (0 : ℝ) t).indicator (fun p => R_raw_N a p.2 lam N g p.1) := by
          ext p; by_cases hs : p.2 ∈ Ioo (0 : ℝ) t <;> simp [hs]
        rw [heq]
        exact (hR_meas.comp measurable_swap).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
      simpa only [psi, ← integral_indicator measurableSet_Ioo] using hm.stronglyMeasurable.integral_prod_right'.measurable
    have hpsi_memLp : MemLp psi 2 (μSimplex (k + 1)) := by
      refine MemLp.of_bound hpsi_meas.aestronglyMeasurable (t * C_R) ?_
      filter_upwards [ae_restrict_mem (simplex_measurableSet (k + 1))] with x _
      rw [Real.norm_eq_abs]
      calc |∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x|
          ≤ ∫ s in Ioo (0 : ℝ) t, |R_raw_N a s lam N g x| := abs_integral_le_integral_abs
        _ ≤ ∫ _s in Ioo (0 : ℝ) t, C_R := by
            refine setIntegral_mono_on ?_ (integrableOn_const (C := C_R) (by simp)) measurableSet_Ioo
              fun s hs => hR_bound (le_of_lt hs.1) (le_trans (le_of_lt hs.2) ht1) x
            refine (integrableOn_const (C := C_R) (by simp)).mono' ?_ ?_
            · exact (continuous_abs.measurable.comp (hR_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
            · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
              rw [Real.norm_of_nonneg (abs_nonneg _)]
              exact hR_bound (le_of_lt hs.1) (le_trans (le_of_lt hs.2) ht1) x
        _ = t * C_R := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
              ENNReal.toReal_ofReal (le_of_lt ht0)]
    let psiL2 : L2Simplex (k + 1) := hpsi_memLp.toLp psi
    have hpsi_coe : (psiL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] psi := MemLp.coeFn_toLp hpsi_memLp
    have hinner : ⟪gL2, psiL2⟫ = S_val := by
      rw [hS_eq_fub, L2Simplex.inner_eq_integral_onSimplex, ← integral_indicator (simplex_measurableSet (k + 1))]
      refine integral_congr_ae ?_
      have h1 := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hg_ae
      have h2 := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hpsi_coe
      filter_upwards [h1, h2] with x hx1 hx2
      by_cases hxm : x ∈ simplex (k + 1)
      · simp [onSimplex, hxm, hx1 hxm, hx2 hxm, psi]
      · simp [onSimplex, hxm]
    have hnorm_psi : ‖psiL2‖ ^ 2 = ∫ x in simplex (k + 1), (psi x) ^ 2 := by
      rw [← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      rw [← integral_indicator (simplex_measurableSet (k + 1))]
      refine integral_congr_ae ?_
      have h2 := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hpsi_coe
      filter_upwards [h2] with x hx2
      by_cases hxm : x ∈ simplex (k + 1) <;> simp [onSimplex, hxm, hx2]
    have hcs := abs_real_inner_le_norm gL2 psiL2
    rw [hinner] at hcs
    have hsq := sq_le_sq' (by linarith [abs_nonneg S_val, mul_nonneg (norm_nonneg gL2) (norm_nonneg psiL2)]) hcs
    rw [sq_abs, mul_pow, hnorm_psi] at hsq
    exact hsq
  -- Now show `lam * ∫ ‖RN s‖² - ∑ a_i ∫ J_i(RN s) ≤ S_val` using `finiteNeumann_form_le` pointwise!
  have hS_int : IntegrableOn (fun s : ℝ => ⟪gL2, RN s⟫) (Ioo (0 : ℝ) t) volume := by
    have h1 := hgR_prod.integral_prod_left
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine h1.congr ?_
    filter_upwards with s
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · simp only [Set.indicator_of_mem hs]
      rw [L2Simplex.inner_eq_integral_onSimplex]
      refine integral_congr_ae ?_
      have h1' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hg_ae
      have h2' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs)
      filter_upwards [h1', h2'] with x hx1 hx2
      by_cases hxm : x ∈ simplex (k + 1)
      · simp [onSimplex, hs, hxm, hx1 hxm, hx2 hxm]
      · simp [onSimplex, hs, hxm]
    · simp only [Set.indicator_of_notMem hs]
      have hz : (fun x : Fin (k + 1) → ℝ =>
          (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => g p.2 * R_raw_N a p.1 lam N g p.2) (s, x)) =
          fun _ => 0 := by ext x; simp [hs]
      rw [hz, integral_zero]
  have hN2_int : IntegrableOn (fun s : ℝ => ‖RN s‖ ^ 2) (Ioo (0 : ℝ) t) volume := by
    have hR2_prod : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
        (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => (R_raw_N a p.1 lam N g p.2) ^ 2) p)
        (volume.prod volume) := by
      have hm : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => (R_raw_N a p.1 lam N g p.2) ^ 2) p) :=
        (hR_meas.pow_const 2).indicator (measurableSet_Ioo.prod (simplex_measurableSet (k + 1)))
      refine ((integrableOn_const (C := C_R ^ 2) (s := Ioo (0 : ℝ) t ×ˢ simplex (k + 1)) (by
        rw [Measure.prod_prod]
        exact ne_of_lt (ENNReal.mul_lt_top (by simp) (volume_simplex_lt_top (k + 1))))).integrable_indicator
        (measurableSet_Ioo.prod (simplex_measurableSet (k + 1)))).mono' hm.aestronglyMeasurable ?_
      filter_upwards with p
      by_cases hp : p ∈ Ioo (0 : ℝ) t ×ˢ simplex (k + 1)
      · simp only [Set.indicator_of_mem hp, Real.norm_of_nonneg (sq_nonneg _)]
        have hb := abs_le.mp (hR_bound (le_of_lt hp.1.1) (le_trans (le_of_lt hp.1.2) ht1) p.2)
        exact sq_le_sq' (by linarith) hb.2
      · simp [hp]
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine hR2_prod.integral_prod_left.congr ?_
    filter_upwards with s
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · simp only [Set.indicator_of_mem hs, ← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      refine integral_congr_ae ?_
      have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs)
      filter_upwards [hc'] with x hx
      by_cases hxm : x ∈ simplex (k + 1) <;> simp [onSimplex, hs, hxm, hx]
    · simp only [Set.indicator_of_notMem hs]
      have hz : (fun x : Fin (k + 1) → ℝ =>
          (Ioo (0 : ℝ) t ×ˢ simplex (k + 1)).indicator (fun p => (R_raw_N a p.1 lam N g p.2) ^ 2) (s, x)) =
          fun _ => 0 := by ext x; simp [hs]
      rw [hz, integral_zero]
  have hJi_int : ∀ i : Fin (k + 1), IntegrableOn (fun s : ℝ => J_func i (RN s)) (Ioo (0 : ℝ) t) volume := by
    intro i
    -- `J_func i (RN s) = ∫ y in Δ_k, (T_op i (R_raw_N a s lam N g) y)^2` is measurable and `≤ C_R^2`
    have hT_meas : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        T_op i (R_raw_N a p.1 lam N g) p.2) := by
      have harg : Measurable (fun q : (ℝ × (Fin k → ℝ)) × ℝ =>
          (q.1.1, i.insertNth (α := fun _ => ℝ) q.2 q.1.2)) :=
        Measurable.prodMk (measurable_fst.comp measurable_fst)
          (measurable_pi_iff.mpr fun l => Fin.succAboveCases i
            (by simp only [Fin.insertNth_apply_same]; exact measurable_snd)
            (fun j => by simp only [Fin.insertNth_apply_succAbove]; exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)) l)
      have hinner : Measurable (fun q : (ℝ × (Fin k → ℝ)) × ℝ =>
          onSimplex (k + 1) (R_raw_N a q.1.1 lam N g) (i.insertNth q.2 q.1.2)) := by
        have hf : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) => onSimplex (k + 1) (R_raw_N a p.1 lam N g) p.2) := by
          have heq : (fun p : ℝ × (Fin (k + 1) → ℝ) => onSimplex (k + 1) (R_raw_N a p.1 lam N g) p.2) =
              (Set.univ ×ˢ simplex (k + 1)).indicator (fun p => R_raw_N a p.1 lam N g p.2) := by
            ext p; by_cases hm : p.2 ∈ simplex (k + 1) <;> simp [onSimplex, hm]
          rw [heq]
          exact hR_meas.indicator (MeasurableSet.univ.prod (simplex_measurableSet (k + 1)))
        exact hf.comp harg
      exact hinner.stronglyMeasurable.integral_prod_right'.measurable
    have hJ_meas : Measurable (fun s : ℝ => ∫ y : Fin k → ℝ, (T_op i (R_raw_N a s lam N g) y) ^ 2) :=
      (hT_meas.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
    have hJ_eq_ae : ∀ s ∈ Ioo (0 : ℝ) t,
        J_func i (RN s) = ∫ y : Fin k → ℝ, (T_op i (R_raw_N a s lam N g) y) ^ 2 := fun s hs => by
      unfold J_func
      refine integral_congr_ae ?_
      let ei' := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
      have hmpi' : MeasurePreserving ei'.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
      have hae_s : ∀ᵐ x : Fin (k + 1) → ℝ ∂volume,
          onSimplex (k + 1) (RN s) x = onSimplex (k + 1) (R_raw_N a s lam N g) x := by
        have hc' := (ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hRN_coe s hs)
        filter_upwards [hc'] with x hx
        by_cases hxm : x ∈ simplex (k + 1) <;> simp [onSimplex, hxm, hx]
      have hpr' : ∀ᵐ p : (Fin k → ℝ) × ℝ ∂(volume.prod volume),
          onSimplex (k + 1) (RN s) (i.insertNth p.2 p.1) =
          onSimplex (k + 1) (R_raw_N a s lam N g) (i.insertNth p.2 p.1) := by
        have h1 := hmpi'.quasiMeasurePreserving.ae hae_s
        rw [Measure.volume_eq_prod] at h1
        exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
      filter_upwards [Measure.ae_ae_of_ae_prod hpr'] with y hy
      unfold T_op; rw [integral_congr_ae hy]
    refine (integrableOn_const (C := C_R ^ 2) (by simp)).mono' ?_ ?_
    · exact hJ_meas.aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (hJ_eq_ae s hs).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (by unfold J_func; exact integral_nonneg fun _ => sq_nonneg _)]
      have hJle : J_func i (RN s) ≤ ‖RN s‖ ^ 2 := by
        rw [← inner_A_op_self]
        calc ⟪RN s, A_op i (RN s)⟫ ≤ |⟪RN s, A_op i (RN s)⟫| := le_abs_self _
          _ = ‖⟪RN s, A_op i (RN s)⟫‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖RN s‖ * ‖A_op i (RN s)‖ := norm_inner_le_norm _ _
          _ ≤ ‖RN s‖ * (‖A_op i‖ * ‖RN s‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ ‖RN s‖ * (1 * ‖RN s‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (A_op_norm_le_one i) (norm_nonneg _)) (norm_nonneg _)
          _ = ‖RN s‖ ^ 2 := by ring
      exact le_trans hJle (sq_le_sq' (by linarith [norm_nonneg (RN s), hCR_nn]) (hnorm_RN_le s hs))
  have hsum_Ji_eq : ∑ i : Fin (k + 1), a i * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) =
      ∫ s in Ioo (0 : ℝ) t, ∑ i : Fin (k + 1), a i * J_func i (RN s) := by
    have haux : ∀ S : Finset (Fin (k + 1)),
        IntegrableOn (fun s => ∑ i ∈ S, a i * J_func i (RN s)) (Ioo (0 : ℝ) t) volume ∧
        (∫ s in Ioo (0 : ℝ) t, ∑ i ∈ S, a i * J_func i (RN s)) =
        ∑ i ∈ S, a i * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact ⟨integrableOn_zero, integral_zero _ _⟩
      | @insert i S hi ih =>
        refine ⟨?_, ?_⟩
        · simp_rw [Finset.sum_insert hi]; exact ((hJi_int i).const_mul (a i)).add ih.1
        · simp_rw [Finset.sum_insert hi]
          rw [integral_add ((hJi_int i).const_mul (a i)) ih.1, integral_const_mul, ih.2]
    exact (haux Finset.univ).2.symm
  have hsum_Ji_int : IntegrableOn (fun s => ∑ i : Fin (k + 1), a i * J_func i (RN s))
      (Ioo (0 : ℝ) t) volume := by
    have haux : ∀ S : Finset (Fin (k + 1)),
        IntegrableOn (fun s => ∑ i ∈ S, a i * J_func i (RN s)) (Ioo (0 : ℝ) t) volume := by
      intro S; induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact integrableOn_zero
      | @insert i S hi ih => simp_rw [Finset.sum_insert hi]; exact ((hJi_int i).const_mul (a i)).add ih
    exact haux Finset.univ
  have hform_bound : lam * (∫ s in Ioo (0 : ℝ) t, ‖RN s‖ ^ 2) -
      (∑ i : Fin (k + 1), a i * ∫ s in Ioo (0 : ℝ) t, J_func i (RN s)) ≤ S_val := by
    rw [hsum_Ji_eq, ← integral_const_mul, ← integral_sub (hN2_int.const_mul lam) hsum_Ji_int]
    refine setIntegral_mono_on ((hN2_int.const_mul lam).sub hsum_Ji_int) hS_int measurableSet_Ioo
      fun s hs => ?_
    rw [hB_slice s hs]
    have hform := finiteNeumann_form_le (B_op_isSymmetric a s) (inner_B_op_nonneg ha s) hlam_pos N
      (P_scaled (k + 1) s gL2)
    have hrewL : ⟪RN s, (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) (RN s)⟫ =
        lam * ‖RN s‖ ^ 2 - ⟪RN s, B_op a s (RN s)⟫ := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, inner_sub_right, inner_smul_right,
        real_inner_self_eq_norm_sq]
    have hrewR : ⟪P_scaled (k + 1) s gL2, RN s⟫ = ⟪gL2, RN s⟫ := by
      have hP_RN : P_scaled (k + 1) s (RN s) = RN s := by
        apply Lp.ext
        filter_upwards [P_scaled_coeFn (k + 1) s (RN s), hRN_coe s hs] with x h1 h2
        rw [h1]
        by_cases hxs : x ∈ scaledSimplex (k + 1) s
        · simp [hxs]
        · simp [hxs, h2, hR_zero_out hxs]
      calc ⟪P_scaled (k + 1) s gL2, RN s⟫ = ⟪gL2, P_scaled (k + 1) s (RN s)⟫ :=
            P_scaled_isSymmetric (k + 1) s gL2 (RN s)
        _ = ⟪gL2, RN s⟫ := by rw [hP_RN]
    change lam * ‖RN s‖ ^ 2 - ⟪RN s, B_op a s (RN s)⟫ ≤ ⟪gL2, RN s⟫
    linarith [hform, hrewL, hrewR]
  -- Combine `b * S_val^2 ≤ ‖gL2‖^2 * S_val` and cancel `S_val`!
  have hS_nn : 0 ≤ S_val := by
    refine setIntegral_nonneg measurableSet_Ioo fun s hs => ?_
    have hP_RN : P_scaled (k + 1) s (RN s) = RN s := by
      apply Lp.ext
      filter_upwards [P_scaled_coeFn (k + 1) s (RN s), hRN_coe s hs] with x h1 h2
      rw [h1]
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · simp [hxs]
      · simp [hxs, h2, hR_zero_out hxs]
    have hrew : ⟪gL2, RN s⟫ = ⟪P_scaled (k + 1) s gL2, RN s⟫ := by
      calc ⟪gL2, RN s⟫ = ⟪gL2, P_scaled (k + 1) s (RN s)⟫ := by rw [hP_RN]
        _ = ⟪P_scaled (k + 1) s gL2, RN s⟫ := (P_scaled_isSymmetric (k + 1) s gL2 (RN s)).symm
    rw [hrew]
    unfold RN finiteNeumann
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      inner_sum, inner_smul_right]
    exact Finset.sum_nonneg fun j _ =>
      mul_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
        (inner_symm_nonneg_pow_nonneg (B_op_isSymmetric a s) (inner_B_op_nonneg ha s) j _)
  have hb_J_le : b * ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2 ≤ S_val := by
    linarith [hvar_scaled, hform_bound]
  have hquad_S : b * S_val ^ 2 ≤ ‖gL2‖ ^ 2 * S_val := by
    calc b * S_val ^ 2
        ≤ b * (‖gL2‖ ^ 2 * ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2) :=
          mul_le_mul_of_nonneg_left hCS_S (le_of_lt hb)
      _ = ‖gL2‖ ^ 2 * (b * ∫ x in simplex (k + 1), (∫ s in Ioo (0 : ℝ) t, R_raw_N a s lam N g x) ^ 2) := by ring
      _ ≤ ‖gL2‖ ^ 2 * S_val := mul_le_mul_of_nonneg_left hb_J_le (sq_nonneg _)
  by_cases hS0 : S_val = 0
  · rw [hS0]; exact div_nonneg (sq_nonneg _) (le_of_lt hb)
  · have hS_pos : 0 < S_val := lt_of_le_of_ne hS_nn (Ne.symm hS0)
    have hmul_le : b * S_val ≤ ‖gL2‖ ^ 2 := by
      have : (b * S_val) * S_val ≤ ‖gL2‖ ^ 2 * S_val := by linarith [hquad_S]
      exact le_of_mul_le_mul_right this hS_pos
    rw [le_div_iff₀ hb, mul_comm]
    exact hmul_le

/-! ### Section 4: Resolvent `resolventB`, Weighted Deletion (3), Exponential Interpolation (4),
Threshold Interpolation (I2), Sharp Increment Bound `M_n - M_{n-1} ≤ 1/n` (5), and `γ_k ≤ 1/k` -/

/-- Exact operator resolvent `(λ I - B_op a s)⁻¹ = ∑_{j=0}^∞ λ^{-(j+1)} (B_op a s)^j`. -/
noncomputable def resolventB {k : ℕ} (a : Fin (k + 1) → ℝ) (s lam : ℝ) :
    L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1) :=
  ∑' j : ℕ, (lam ^ (j + 1))⁻¹ • (B_op a s ^ j)

lemma resolventB_summable_norm {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s lam : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : s * M_var a < lam) :
    Summable (fun j : ℕ => ‖(lam ^ (j + 1))⁻¹ • (B_op a s ^ j)‖) := by
  have hM_nn : 0 ≤ M_var a := M_var_nonneg a
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg (le_of_lt hs0) hM_nn) hlam
  set r := s * M_var a / lam
  have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) (le_of_lt hlam_pos)
  have hr_lt : r < 1 := (div_lt_one hlam_pos).mpr hlam
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_)
    ((summable_geometric_of_lt_one hr_nn hr_lt).mul_left lam⁻¹)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))]
  have hpow : ‖B_op a s ^ j‖ ≤ (s * M_var a) ^ j := by
    induction j with
    | zero =>
      rw [pow_zero, pow_zero]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    | succ m ih =>
      rw [pow_succ, pow_succ]
      exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
        (mul_le_mul ih (norm_B_op_le ha hs0 hs1) (norm_nonneg _) (pow_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) _))
  calc (lam ^ (j + 1))⁻¹ * ‖B_op a s ^ j‖
      ≤ (lam ^ (j + 1))⁻¹ * (s * M_var a) ^ j :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
    _ = lam⁻¹ * r ^ j := by
        rw [pow_succ', mul_inv, div_pow]; ring

lemma resolventB_norm_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s lam : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : s * M_var a < lam) :
    ‖resolventB a s lam‖ ≤ (lam - s * M_var a)⁻¹ := by
  have hM_nn : 0 ≤ M_var a := M_var_nonneg a
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg (le_of_lt hs0) hM_nn) hlam
  set r := s * M_var a / lam
  have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) (le_of_lt hlam_pos)
  have hr_lt : r < 1 := (div_lt_one hlam_pos).mpr hlam
  have hsum_norm := resolventB_summable_norm ha hs0 hs1 hlam
  have hgeom : Summable (fun j : ℕ => lam⁻¹ * r ^ j) :=
    (summable_geometric_of_lt_one hr_nn hr_lt).mul_left lam⁻¹
  calc ‖resolventB a s lam‖
      ≤ ∑' j : ℕ, ‖(lam ^ (j + 1))⁻¹ • (B_op a s ^ j)‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' j : ℕ, lam⁻¹ * r ^ j := by
        refine hsum_norm.tsum_le_tsum (fun j => ?_) hgeom
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))]
        have hpow : ‖B_op a s ^ j‖ ≤ (s * M_var a) ^ j := by
          induction j with
          | zero =>
            rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
          | succ m ih =>
            rw [pow_succ, pow_succ]
            exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
              (mul_le_mul ih (norm_B_op_le ha hs0 hs1) (norm_nonneg _) (pow_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) _))
        calc (lam ^ (j + 1))⁻¹ * ‖B_op a s ^ j‖
            ≤ (lam ^ (j + 1))⁻¹ * (s * M_var a) ^ j :=
              mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
          _ = lam⁻¹ * r ^ j := by rw [pow_succ', mul_inv, div_pow]; ring
    _ = lam⁻¹ * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nn hr_lt]
    _ = (lam - s * M_var a)⁻¹ := by
        have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
        rw [← mul_inv, mul_sub, mul_one]
        congr 1; dsimp only [r]; field_simp

lemma resolventB_left_inv {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {s lam : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hlam : s * M_var a < lam) :
    resolventB a s lam * (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) = 1 := by
  have hM_nn : 0 ≤ M_var a := M_var_nonneg a
  have hlam_pos : 0 < lam := lt_of_le_of_lt (mul_nonneg (le_of_lt hs0) hM_nn) hlam
  have hsum : HasSum (fun j : ℕ => (lam ^ (j + 1))⁻¹ • (B_op a s ^ j)) (resolventB a s lam) :=
    (resolventB_summable_norm ha hs0 hs1 hlam).of_norm.hasSum
  have htend_R : Tendsto (fun N : ℕ => finiteNeumann (B_op a s) lam N) atTop (nhds (resolventB a s lam)) :=
    hsum.tendsto_sum_nat
  have htend_L : Tendsto (fun N : ℕ => finiteNeumann (B_op a s) lam N *
      (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s)) atTop
      (nhds (resolventB a s lam * (lam • 1 - B_op a s))) :=
    htend_R.mul tendsto_const_nhds
  have hcomm : ∀ N : ℕ, finiteNeumann (B_op a s) lam N *
      (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) =
      (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - (lam ^ N)⁻¹ • (B_op a s ^ N) := by
    intro N
    have htele := finiteNeumann_telescoping (B_op a s) (ne_of_gt hlam_pos) N
    have hcomm_op : (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) *
        finiteNeumann (B_op a s) lam N =
        finiteNeumann (B_op a s) lam N * (lam • 1 - B_op a s) := by
      unfold finiteNeumann
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      apply ContinuousLinearMap.ext; intro f
      change (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s)
          (((lam ^ (j + 1))⁻¹ • (B_op a s ^ j)) f) =
        ((lam ^ (j + 1))⁻¹ • (B_op a s ^ j))
          ((lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) f)
      simp only [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul]
      have hpow_c : B_op a s ((B_op a s ^ j) f) = (B_op a s ^ j) (B_op a s f) := by
        have hc : B_op a s * (B_op a s ^ j) = (B_op a s ^ j) * B_op a s := by rw [← pow_succ, ← pow_succ']
        exact congrArg (fun T => T f) hc
      rw [hpow_c, smul_comm, smul_sub]
    rw [← hcomm_op, htele]
  have htend_rem : Tendsto (fun N : ℕ => (lam ^ N)⁻¹ • (B_op a s ^ N)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set r := s * M_var a / lam
    have hr_nn : 0 ≤ r := div_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) (le_of_lt hlam_pos)
    have hr_lt : r < 1 := (div_lt_one hlam_pos).mpr hlam
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))]
    have hpow : ‖B_op a s ^ N‖ ≤ (s * M_var a) ^ N := by
      induction N with
      | zero =>
        rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
      | succ m ih =>
        rw [pow_succ, pow_succ]
        exact le_trans (ContinuousLinearMap.opNorm_comp_le _ _)
          (mul_le_mul ih (norm_B_op_le ha hs0 hs1) (norm_nonneg _) (pow_nonneg (mul_nonneg (le_of_lt hs0) hM_nn) _))
    calc (lam ^ N)⁻¹ * ‖B_op a s ^ N‖
        ≤ (lam ^ N)⁻¹ * (s * M_var a) ^ N :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg (le_of_lt hlam_pos) _))
      _ = r ^ N := by rw [div_pow, div_eq_mul_inv, mul_comm]
  have htend_one : Tendsto (fun N : ℕ => (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) -
      (lam ^ N)⁻¹ • (B_op a s ^ N)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htend_rem
  have htend_L' : Tendsto (fun N : ℕ => finiteNeumann (B_op a s) lam N *
      (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s)) atTop (nhds 1) := by
    simpa only [hcomm] using htend_one
  exact tendsto_nhds_unique htend_L htend_L'

/-- Exact elementary integral `∫_0^1 (λ - s m)⁻² ds = (λ (λ - m))⁻¹` for `0 ≤ m < λ`. -/
lemma integral_inv_linear_sq {m lam : ℝ} (hm : 0 ≤ m) (hml : m < lam) :
    ∫ s in Ioo (0 : ℝ) 1, (lam - s * m)⁻¹ ^ 2 = (lam * (lam - m))⁻¹ := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt hm hml
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  rcases eq_or_lt_of_le hm with rfl | hm_pos
  · simp only [mul_zero, sub_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      sq, mul_inv]
  · have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (m * (lam - t * m))⁻¹) ((lam - s * m)⁻¹ ^ 2) s := by
      intro s hs
      rw [Set.uIcc_of_le zero_le_one] at hs
      have hpos : 0 < lam - s * m := by nlinarith [hs.1, hs.2]
      have hne : m * (lam - s * m) ≠ 0 := ne_of_gt (mul_pos hm_pos hpos)
      have hlin : HasDerivAt (fun t : ℝ => m * (lam - t * m)) (-(m ^ 2)) s := by
        have h1 : HasDerivAt (fun t : ℝ => t * m) m s := by simpa using (hasDerivAt_id s).mul_const m
        have h2 : HasDerivAt (fun t : ℝ => lam - t * m) (-m) s := h1.const_sub lam
        convert h2.const_mul m using 1; ring
      convert hlin.inv hne using 1
      have hne1 : lam - s * m ≠ 0 := ne_of_gt hpos
      have hm_ne : m ≠ 0 := ne_of_gt hm_pos
      field_simp
    have hcont : ContinuousOn (fun s : ℝ => (lam - s * m)⁻¹ ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.pow (ContinuousOn.inv₀ (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun s hs => ne_of_gt (by change 0 < lam - s * m; nlinarith [hs.1, hs.2])) 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    have hsub_ne : lam - m ≠ 0 := ne_of_gt (sub_pos.mpr hml)
    have hm_ne : m ≠ 0 := ne_of_gt hm_pos
    simp only [one_mul, zero_mul, sub_zero]
    field_simp
    ring

/-- Coordinate commutation for `Fin.snoc` and `Fin.insertNth`:
inserting `r` at index `i.castSucc` into `Fin.snoc x t` equals `Fin.snoc (i.insertNth r ...) t`. -/
lemma insertNth_castSucc_snoc {k : ℕ} (i : Fin (k + 1)) (r t : ℝ) (x : Fin (k + 1) → ℝ) :
    i.castSucc.insertNth r (fun j : Fin (k + 1) => Fin.snoc x t (i.castSucc.succAbove j)) =
      Fin.snoc (α := fun _ : Fin (k + 2) => ℝ)
        (i.insertNth (α := fun _ : Fin (k + 1) => ℝ) r (fun j : Fin k => x (i.succAbove j))) t := by
  ext m
  refine Fin.lastCases ?_ ?_ m
  · simp only [Fin.snoc_last]
    have hne : Fin.last (k + 1) ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
    have hlast : i.castSucc.succAbove (Fin.last k) = Fin.last (k + 1) := by
      unfold Fin.succAbove
      have hnot : ¬ (Fin.last k).castSucc < i.castSucc :=
        not_lt.mpr (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i))
      simp only [hnot, ↓reduceIte, Fin.succ_last]
    rw [← hlast, Fin.insertNth_apply_succAbove, hlast, Fin.snoc_last]
  · intro j
    simp only [Fin.snoc_castSucc]
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · have h1 : i.succAbove (j.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i)))) = j := by
        unfold Fin.succAbove
        simp [Fin.castSucc_castPred, hlt]
      have h2 : i.castSucc.succAbove (j.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i)))).castSucc =
          j.castSucc := by
        unfold Fin.succAbove
        simp only [Fin.castSucc_lt_castSucc_iff]
        have : (j.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last i)))).castSucc = j := Fin.castSucc_castPred _ _
        simp [this, hlt]
      rw [← h2, Fin.insertNth_apply_succAbove, h2, Fin.snoc_castSucc]
      conv_rhs => rw [← h1, Fin.insertNth_apply_succAbove]
      rw [h1]
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hj0 : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hgt)
      have h1 : i.succAbove (j.pred hj0) = j := by
        unfold Fin.succAbove
        have hnot : ¬ (j.pred hj0).castSucc < i := by
          intro hlt'
          have : j.val - 1 < i.val := hlt'
          have : i.val < j.val := hgt
          omega
        simp [hnot, Fin.succ_pred]
      have h2 : i.castSucc.succAbove (j.pred hj0).castSucc = j.castSucc := by
        unfold Fin.succAbove
        have hnot : ¬ (j.pred hj0).castSucc.castSucc < i.castSucc := by
          intro hlt'
          have : j.val - 1 < i.val := hlt'
          have : i.val < j.val := hgt
          omega
        simp [hnot]
        ext; simp; omega
      rw [← h2, Fin.insertNth_apply_succAbove, h2, Fin.snoc_castSucc]
      conv_rhs => rw [← h1, Fin.insertNth_apply_succAbove]
      rw [h1]

/-- A nonzero vector cannot retain its norm under almost every shrinking cutoff.
Equality for a projection forces support in the corresponding scaled simplex. -/
lemma eq_zero_of_ae_scaled_norm_eq {k : ℕ} (g : L2Simplex (k + 1))
    (heq : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), ‖P_scaled (k + 1) s g‖ = ‖g‖) :
    g = 0 := by
  have hex : ∀ n : ℕ, ∃ s, s < 1 / ((n : ℝ) + 1) ∧ P_scaled (k + 1) s g = g := by
    intro n
    have hsub : Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) ⊆ Ioo (0 : ℝ) 1 :=
      Ioo_subset_Ioo le_rfl (div_le_self zero_le_one (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    obtain ⟨s, hs, h⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioo (0 : ℝ) (1 / ((n : ℝ) + 1))) ≠ 0 by
        rw [Real.volume_Ioo, sub_zero]; positivity)
      (ae_mono (Measure.restrict_mono_set volume hsub) heq)
    refine ⟨s, hs.2, ?_⟩
    let P := P_scaled (k + 1) s
    have hid : P (P g) = P g := by
      apply Lp.ext
      filter_upwards [P_scaled_coeFn _ s (P g), P_scaled_coeFn _ s g] with x hx hx'
      rw [hx]
      by_cases hm : x ∈ scaledSimplex (k + 1) s
      · exact Set.indicator_of_mem hm _
      · rw [Set.indicator_of_notMem hm, hx', Set.indicator_of_notMem hm]
    have hp : ⟪P (P g), g⟫ = ⟪P g, P g⟫ := P_scaled_isSymmetric _ s (P g) g
    rw [hid, real_inner_self_eq_norm_sq] at hp
    change ‖P g‖ = ‖g‖ at h
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    change ‖P g - g‖ ^ 2 = 0
    rw [norm_sub_sq_real, hp, h]; ring
  choose s hs hfix using hex
  have hall : ∀ᵐ x ∂μSimplex (k + 1), ∀ n, g x = (scaledSimplex (k + 1) (s n)).indicator g x := by
    rw [ae_all_iff]
    intro n
    have h := P_scaled_coeFn _ (s n) g
    rwa [hfix n] at h
  have hnz : ∀ᵐ x ∂μSimplex (k + 1), x ≠ 0 := ae_restrict_of_ae (by
    simp [ae_iff])
  apply Lp.ext
  filter_upwards [hall, hnz, ae_restrict_mem (simplex_measurableSet (k + 1)),
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μSimplex (k + 1))] with x hx hne hm h0
  have hpos : 0 < ∑ i, x i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hm.1 i) fun he => hne ?_
    ext i
    exact (sum_eq_zero_iff_of_nonneg fun j _ => hm.1 j).mp he.symm i (mem_univ i)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  have hnot : x ∉ scaledSimplex (k + 1) (s n) := fun h => (hs n).not_ge (hn.le.trans h.2)
  exact (hx n).trans ((Set.indicator_of_notMem hnot g).trans h0.symm)

/-- **Weighted Deletion Inequality (Paper III, eq. (3)):**
For strictly positive weights `a : Fin (k + 1) → ℝ` and `b > 0`, the unit maximizer `Fhat hu`
of `u = Fin.snoc a b` satisfies
`M(a, b) * (M(a, b) - M(a)) / b² < J_{last}(Fhat hu)`. -/
theorem weighted_deletion_strict_pos {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {b : ℝ} (hb : 0 < b) :
    let u : Fin (k + 2) → ℝ := Fin.snoc a b
    let hu : ∀ i, 0 < u i := Fin.lastCases (by simpa [u] using hb) (fun i => by simpa [u] using ha i)
    M_var u * (M_var u - M_var a) / b ^ 2 < J_func (Fin.last (k + 1)) (Fhat hu) := by
  intro u hu
  have ha_nn : ∀ i, 0 ≤ a i := fun i => le_of_lt (ha i)
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  set m := M_var a
  set lam := M_var u
  have hm_nn : 0 ≤ m := M_var_nonneg a
  have hm_lt_lam : m < lam := by
    have hsnoc0 : M_var (Fin.snoc a 0) = m := M_var_snoc_zero ha_nn
    rw [← hsnoc0]
    exact strict_coord_mono_all
      (Fin.lastCases (by simp) (fun i => by simpa using ha_nn i))
      (Fin.lastCases (by simpa [u] using le_of_lt hb) (fun i => by simp [u]))
      ⟨Fin.last (k + 1), by simp [u, hb]⟩
  have hlam_pos : 0 < lam := lt_of_le_of_lt hm_nn hm_lt_lam
  -- Obtain the continuous positive pointwise eigenfunction `gC` of `A_u_C u`
  obtain ⟨gC, hgC_pos, hgC_eig, _, htoL2_ne, htoL2_eig⟩ :=
    maximizer_continuous_pos_lipschitz (k + 1) u hu
  set F_L2 : L2Simplex (k + 2) := toL2 gC
  have hF_norm_pos : 0 < ‖F_L2‖ := norm_pos_iff.mpr htoL2_ne
  -- Show `J_func (Fin.last (k + 1)) F_L2 / ‖F_L2‖^2 = J_func (Fin.last (k + 1)) (Fhat hu)` via uniqueness
  have hJ_eq_Fhat : J_func (Fin.last (k + 1)) F_L2 / ‖F_L2‖ ^ 2 = J_func (Fin.last (k + 1)) (Fhat hu) := by
    have hFhat_eig : A_u u (Fhat hu) = M_var u • Fhat hu := (Fhat_spec hu).2.2
    have hFhat_norm : ‖Fhat hu‖ = 1 := (Fhat_spec hu).1
    have hFhat_ne : Fhat hu ≠ 0 := by intro h0; rw [h0, norm_zero] at hFhat_norm; linarith
    obtain ⟨c, hc⟩ := maximizer_unique hu hFhat_ne htoL2_eig hFhat_eig
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact htoL2_ne hc
    rw [hc, norm_smul, hFhat_norm, mul_one, Real.norm_eq_abs, sq_abs]
    have hJ_smul : J_func (Fin.last (k + 1)) ((c • Fhat hu : L2Simplex (k + 2)) : (Fin (k + 2) → ℝ) → ℝ) =
        c ^ 2 * J_func (Fin.last (k + 1)) (Fhat hu) := by
      rw [← inner_A_op_self, ← inner_A_op_self, map_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial]; ring
    rw [hJ_smul, mul_div_cancel_left₀ _ (pow_ne_zero 2 hc_ne)]
  rw [← hJ_eq_Fhat]
  -- Define last-coordinate marginal `g_raw` and its `L²(Δ_{k+1})` element `gL2`
  let g_raw : (Fin (k + 1) → ℝ) → ℝ := T_op (Fin.last (k + 1)) (extSimplex gC)
  have hg_ext_meas : Measurable (extSimplex gC) := by
    refine measurable_of_isOpen fun U hU => ?_
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (hU.preimage gC.continuous)
    have hpre : extSimplex gC ⁻¹' U = (V ∩ simplex (k + 2)) ∪ if (0 : ℝ) ∈ U then (simplex (k + 2))ᶜ else ∅ := by
      ext y; simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
      by_cases hy : y ∈ simplex (k + 2)
      · simp only [extSimplex_of_mem gC hy, hy, and_true]
        have hmem : (⟨y, hy⟩ : simplex (k + 2)) ∈ gC ⁻¹' U ↔ y ∈ V := by
          rw [← hV_eq]; rfl
        have hnot : y ∉ if (0 : ℝ) ∈ U then (simplex (k + 2))ᶜ else ∅ := by
          split_ifs <;> simp [hy]
        simp [hnot, ← hmem]
      · simp only [extSimplex_of_notMem gC hy, hy, and_false, false_or]
        split_ifs with h0 <;> simp [h0, hy]
    rw [hpre]
    refine (hV_open.measurableSet.inter (simplex_measurableSet (k + 2))).union ?_
    split_ifs
    · exact (simplex_measurableSet (k + 2)).compl
    · exact MeasurableSet.empty
  have hg_raw_meas : Measurable g_raw := by
    unfold g_raw T_op
    have hm : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
        onSimplex (k + 2) (extSimplex gC) ((Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1)) := by
      have harg : Measurable (fun p : (Fin (k + 1) → ℝ) × ℝ =>
          (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) := by
        refine measurable_pi_iff.mpr fun j => ?_
        refine Fin.lastCases ?_ ?_ j
        · simpa [Fin.insertNth_apply_same] using measurable_snd
        · intro i
          have h1 : (Fin.last (k + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
          have h2 : (fun p : (Fin (k + 1) → ℝ) × ℝ =>
              (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1 i.castSucc) =
              (fun f : Fin (k + 1) → ℝ => f i) ∘ Prod.fst := by
            ext p; simp only [← h1, Fin.insertNth_apply_succAbove, Function.comp_apply]
          rw [h2]; exact (measurable_pi_apply i).comp measurable_fst
      exact (hg_ext_meas.indicator (simplex_measurableSet (k + 2))).comp harg
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hg_raw_bound : ∀ x : Fin (k + 1) → ℝ, |g_raw x| ≤ ‖gC‖ := fun x => by
    unfold g_raw T_op
    have hsupp : ∀ r : ℝ, (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r x ∈ simplex (k + 2) → r ∈ Icc (0 : ℝ) 1 :=
      fun r hr => by
      have hr0 : 0 ≤ r := by simpa [Fin.insertNth_apply_same] using hr.1 (Fin.last (k + 1))
      have hr1 : r ≤ 1 := by
        have hle := Finset.single_le_sum (fun j _ => hr.1 j) (Finset.mem_univ (Fin.last (k + 1)))
        simpa [Fin.insertNth_apply_same] using le_trans hle hr.2
      exact ⟨hr0, hr1⟩
    calc |∫ r : ℝ, onSimplex (k + 2) (extSimplex gC) ((Fin.last (k + 1)).insertNth r x)|
        ≤ ∫ r : ℝ, |onSimplex (k + 2) (extSimplex gC) ((Fin.last (k + 1)).insertNth r x)| := abs_integral_le_integral_abs
      _ ≤ ∫ r : ℝ, (Icc (0 : ℝ) 1).indicator (fun _ => ‖gC‖) r := by
          refine integral_mono ?_ ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := ‖gC‖) (by simp)).integrable_indicator measurableSet_Icc) fun r => ?_
          · refine ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := ‖gC‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
            · have harg : Measurable (fun r : ℝ => (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r x) := by
                refine measurable_pi_iff.mpr fun j => ?_
                refine Fin.lastCases ?_ ?_ j
                · have hlast : (fun r : ℝ => (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r x (Fin.last (k + 1))) = id := by
                    ext r; exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last (k + 1)) r x
                  rw [hlast]; exact measurable_id
                · intro i
                  have h1 : (Fin.last (k + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
                  simpa only [← h1, Fin.insertNth_apply_succAbove] using measurable_const
              exact (continuous_abs.measurable.comp ((hg_ext_meas.indicator (simplex_measurableSet (k + 2))).comp harg)).aestronglyMeasurable
            · filter_upwards with r
              by_cases hr : (Fin.last (k + 1)).insertNth r x ∈ simplex (k + 2)
              · rw [Set.indicator_of_mem (hsupp r hr), Real.norm_of_nonneg (abs_nonneg _),
                  onSimplex_extSimplex]
                exact extSimplex_abs_le gC _
              · rw [onSimplex, Set.indicator_of_notMem hr, abs_zero, norm_zero]
                exact Set.indicator_nonneg (fun _ _ => norm_nonneg gC) r
          · by_cases hr : (Fin.last (k + 1)).insertNth r x ∈ simplex (k + 2)
            · rw [Set.indicator_of_mem (hsupp r hr), onSimplex_extSimplex]
              exact extSimplex_abs_le gC _
            · rw [onSimplex, Set.indicator_of_notMem hr, abs_zero]
              exact Set.indicator_nonneg (fun _ _ => norm_nonneg gC) r
      _ = ‖gC‖ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
            Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
  have hg_raw_memLp : MemLp g_raw 2 (μSimplex (k + 1)) :=
    MemLp.of_bound hg_raw_meas.aestronglyMeasurable ‖gC‖ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact hg_raw_bound x)
  let gL2 : L2Simplex (k + 1) := hg_raw_memLp.toLp g_raw
  have hgL2_coe : (gL2 : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] g_raw := MemLp.coeFn_toLp hg_raw_memLp
  -- `‖gL2‖^2 = J_func (Fin.last (k + 1)) F_L2`
  have hgL2_norm_sq : ‖gL2‖ ^ 2 = J_func (Fin.last (k + 1)) F_L2 := by
    rw [← L2Simplex.I_func_eq_norm_sq]
    unfold I_func J_func
    have hzero_out : ∀ x : Fin (k + 1) → ℝ, x ∉ simplex (k + 1) → g_raw x = 0 := fun x hx => by
      unfold g_raw T_op
      have h0 : ∀ r : ℝ, onSimplex (k + 2) (extSimplex gC) ((Fin.last (k + 1)).insertNth r x) = 0 := fun r => by
        have hnot : (Fin.last (k + 1)).insertNth r x ∉ simplex (k + 2) := fun hm => hx ⟨fun i => by
          have h1 := hm.1 i.castSucc
          have hs : (Fin.last (k + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
          simpa only [← hs, Fin.insertNth_apply_succAbove] using h1, by
          have hsum := hm.2
          rw [Fin.sum_univ_castSucc] at hsum
          have hlast : 0 ≤ (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r x (Fin.last (k + 1)) :=
            hm.1 (Fin.last (k + 1))
          have hcast : ∀ i : Fin (k + 1), (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) r x i.castSucc = x i := fun i => by
            have hs : (Fin.last (k + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
            rw [← hs, Fin.insertNth_apply_succAbove]
          simp_rw [hcast] at hsum; linarith⟩
        rw [onSimplex, Set.indicator_of_notMem hnot]
      simp_rw [h0, integral_zero]
    have hT_eq_ae : ∀ᵐ x : Fin (k + 1) → ℝ ∂volume,
        T_op (Fin.last (k + 1)) F_L2 x = g_raw x := by
      have hae : ∀ᵐ y : Fin (k + 2) → ℝ ∂volume, onSimplex (k + 2) F_L2 y = extSimplex gC y := by
        have hc := (ae_restrict_iff' (simplex_measurableSet (k + 2))).mp (toL2_ae_eq gC)
        filter_upwards [hc] with y hy
        by_cases hym : y ∈ simplex (k + 2)
        · rw [onSimplex, Set.indicator_of_mem hym, hy hym]
        · rw [onSimplex, Set.indicator_of_notMem hym, extSimplex_of_notMem gC hym]
      let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
      have hmp : MeasurePreserving el.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (k + 1))).symm
      have hpr : ∀ᵐ p : (Fin (k + 1) → ℝ) × ℝ ∂(volume.prod volume),
          onSimplex (k + 2) F_L2 ((Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) =
          onSimplex (k + 2) (extSimplex gC) ((Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1) := by
        have h1 := hmp.quasiMeasurePreserving.ae hae
        rw [Measure.volume_eq_prod] at h1
        filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
        have hel_p : el.symm p.swap = (Fin.last (k + 1)).insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
        rw [hel_p] at hp
        simpa only [onSimplex_extSimplex] using hp
      filter_upwards [Measure.ae_ae_of_ae_prod hpr] with x hx
      unfold T_op g_raw; exact integral_congr_ae hx
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet (k + 1))).mp hgL2_coe, hT_eq_ae] with x hx hTx
    rw [hTx]
    by_cases hxm : x ∈ simplex (k + 1)
    · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
    · rw [onSimplex, Set.indicator_of_notMem hxm, hzero_out x hxm]
  -- Define for each `s ∈ Ioo 0 1` the slice `f_raw s x = extSimplex gC (Fin.snoc x (1 - s))`
  let f_raw : ℝ → (Fin (k + 1) → ℝ) → ℝ := fun s x =>
    extSimplex gC (Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) x (1 - s))
  have hf_raw_meas : ∀ s : ℝ, Measurable (f_raw s) := fun s => by
    have hsnoc : Measurable (fun x : Fin (k + 1) → ℝ =>
        Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) x (1 - s)) := by
      refine measurable_pi_iff.mpr fun j => ?_
      refine Fin.lastCases ?_ ?_ j
      · simpa only [Fin.snoc_last] using measurable_const
      · intro i; simpa only [Fin.snoc_castSucc] using measurable_pi_apply i
    exact hg_ext_meas.comp hsnoc
  have hf_memLp : ∀ s : ℝ, MemLp (f_raw s) 2 (μSimplex (k + 1)) := fun s =>
    MemLp.of_bound (hf_raw_meas s).aestronglyMeasurable ‖gC‖ (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]; exact extSimplex_abs_le gC _)
  let f_L2 : ℝ → L2Simplex (k + 1) := fun s => (hf_memLp s).toLp (f_raw s)
  have hf_coe : ∀ s : ℝ, (f_L2 s : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)] f_raw s :=
    fun s => MemLp.coeFn_toLp (hf_memLp s)
  -- Key slice resolvent identity: for `s ∈ Ioo 0 1`, `(lam • 1 - B_op a s) (f_L2 s) = b • P_scaled (k + 1) s gL2`
  have hslice_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      (lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) (f_L2 s) =
        b • P_scaled (k + 1) s gL2 := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hs1 : s < 1 := hs.2
    have h1ms : 0 ≤ 1 - s := by linarith
    have hsnoc_mem : ∀ x : Fin (k + 1) → ℝ,
        Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) x (1 - s) ∈ simplex (k + 2) ↔ x ∈ scaledSimplex (k + 1) s := fun x => by
      constructor
      · intro h
        refine ⟨fun i => by simpa only [Fin.snoc_castSucc] using h.1 i.castSucc, ?_⟩
        have hsum := h.2
        rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum
        linarith
      · intro h
        refine ⟨Fin.lastCases (by simpa using h1ms) (fun i => by simpa using h.1 i), ?_⟩
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        linarith [h.2]
    -- Show `P_scaled (k + 1) s (f_L2 s) = f_L2 s`
    have hP_f : P_scaled (k + 1) s (f_L2 s) = f_L2 s := by
      apply Lp.ext
      filter_upwards [P_scaled_coeFn (k + 1) s (f_L2 s), hf_coe s] with x h1 h2
      rw [h1]
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · rw [Set.indicator_of_mem hxs]
      · rw [Set.indicator_of_notMem hxs, h2]
        exact (extSimplex_of_notMem gC (fun hm => hxs ((hsnoc_mem x).mp hm))).symm
    -- Show `B_op a s (f_L2 s)` equals `∑ i, a i • (A_raw i (f_raw s) on scaledSimplex s)` a.e.
    have hB_ae : (B_op a s (f_L2 s) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
        fun x => if x ∈ scaledSimplex (k + 1) s then
          ∑ i : Fin (k + 1), a i * A_raw i.castSucc (extSimplex gC) (Fin.snoc x (1 - s)) else 0 := by
      have hB_def : B_op a s (f_L2 s) = P_scaled (k + 1) s (A_u a (f_L2 s)) := by
        unfold B_op; simp only [ContinuousLinearMap.comp_apply, hP_f]
      rw [hB_def]
      have hAu_ae : (A_u a (f_L2 s) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
          fun x => ∑ i : Fin (k + 1), a i * A_raw i (f_raw s) x := by
        have haux : ∀ S : Finset (Fin (k + 1)),
            ((∑ i ∈ S, a i • A_op i) (f_L2 s) : (Fin (k + 1) → ℝ) → ℝ) =ᵐ[μSimplex (k + 1)]
            fun x => ∑ i ∈ S, a i * A_raw i (f_raw s) x := by
          intro S; induction S using Finset.induction_on with
          | empty =>
            filter_upwards [Lp.coeFn_zero (E := ℝ) 2 (μSimplex (k + 1))] with x hx
            simpa only [Finset.sum_empty, zero_apply, Pi.zero_apply] using hx
          | @insert i S hi ih =>
            simp only [Finset.sum_insert hi, add_apply, smul_apply]
            filter_upwards [Lp.coeFn_add (a i • A_op i (f_L2 s)) ((∑ j ∈ S, a j • A_op j) (f_L2 s)),
              Lp.coeFn_smul (a i) (A_op i (f_L2 s)), A_op_ae_eq i (f_L2 s),
              A_raw_ae_congr i (hf_coe s), ih] with x hadd hsm hAi hcongr hS
            rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hAi, hcongr, hS]
        exact haux Finset.univ
      filter_upwards [P_scaled_coeFn (k + 1) s (A_u a (f_L2 s)), hAu_ae] with x hP hAu
      rw [hP]
      by_cases hxs : x ∈ scaledSimplex (k + 1) s
      · simp only [Set.indicator_of_mem hxs, hAu, hxs, ↓reduceIte]
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        unfold A_raw T_op
        refine integral_congr_ae (Eventually.of_forall fun r => ?_)
        dsimp only
        rw [insertNth_castSucc_snoc, onSimplex_extSimplex]
        have hsub : scaledSimplex (k + 1) s ⊆ simplex (k + 1) :=
          fun y hy => ⟨hy.1, le_trans hy.2 (le_of_lt hs1)⟩
        by_cases hmem : i.insertNth (α := fun _ => ℝ) r (fun j => x (i.succAbove j)) ∈ scaledSimplex (k + 1) s
        · rw [onSimplex, Set.indicator_of_mem (hsub hmem)]
        · have hnot : Fin.snoc (α := fun _ => ℝ) (i.insertNth (α := fun _ => ℝ) r (fun j => x (i.succAbove j))) (1 - s) ∉ simplex (k + 2) :=
            fun hm => hmem ((hsnoc_mem _).mp hm)
          rw [extSimplex_of_notMem gC hnot]
          by_cases hmem1 : i.insertNth (α := fun _ => ℝ) r (fun j => x (i.succAbove j)) ∈ simplex (k + 1)
          · rw [onSimplex, Set.indicator_of_mem hmem1]
            dsimp only [f_raw]
            rw [extSimplex_of_notMem gC hnot]
          · rw [onSimplex, Set.indicator_of_notMem hmem1]
      · simp only [Set.indicator_of_notMem hxs, hxs, ↓reduceIte]
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (lam • f_L2 s) (B_op a s (f_L2 s)),
      Lp.coeFn_smul lam (f_L2 s), hf_coe s, hB_ae,
      Lp.coeFn_smul b (P_scaled (k + 1) s gL2), P_scaled_coeFn (k + 1) s gL2,
      hgL2_coe] with x hsub hsm1 hf hB hsm2 hPg hg
    change ((lam • f_L2 s - B_op a s (f_L2 s) : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) x =
      ((b • P_scaled (k + 1) s gL2 : L2Simplex (k + 1)) : (Fin (k + 1) → ℝ) → ℝ) x
    rw [hsub, Pi.sub_apply, hsm1, Pi.smul_apply, smul_eq_mul, hf, hB,
      hsm2, Pi.smul_apply, smul_eq_mul, hPg]
    by_cases hxs : x ∈ scaledSimplex (k + 1) s
    · simp only [Set.indicator_of_mem hxs, hg, hxs, ↓reduceIte]
      have hxm : Fin.snoc (α := fun _ => ℝ) x (1 - s) ∈ simplex (k + 2) := (hsnoc_mem x).mpr hxs
      have heig_pt := congrArg (fun h : CSimplex (k + 2) => h ⟨Fin.snoc x (1 - s), hxm⟩) hgC_eig
      unfold A_u_C at heig_pt
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at heig_pt
      rw [Fin.sum_univ_castSucc] at heig_pt
      simp only [u, Fin.snoc_castSucc, Fin.snoc_last, A_C_op_apply] at heig_pt
      have hlast_eq : A_raw (Fin.last (k + 1)) (extSimplex gC) (Fin.snoc x (1 - s)) = g_raw x := by
        unfold A_raw g_raw T_op
        congr 1; ext r; congr 1
        have hsucc : (fun j : Fin (k + 1) =>
            Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) x (1 - s) ((Fin.last (k + 1)).succAbove j)) = x := by
          ext j; rw [congrFun Fin.succAbove_last j, Fin.snoc_castSucc]
        rw [hsucc]
      rw [hlast_eq] at heig_pt
      have hf_eq : f_raw s x = gC ⟨Fin.snoc x (1 - s), hxm⟩ := extSimplex_of_mem gC hxm
      rw [hf_eq]; linarith
    · simp only [Set.indicator_of_notMem hxs, hxs, ↓reduceIte, sub_zero, mul_zero]
      dsimp only [f_raw]
      rw [extSimplex_of_notMem gC (fun hm => hxs ((hsnoc_mem x).mp hm)), mul_zero]
  -- Hence `f_L2 s = b • resolventB a s lam (P_scaled (k + 1) s gL2)` and `‖f_L2 s‖^2 ≤ b^2 (lam - s*m)⁻² ‖gL2‖^2`
  have hf_norm_projected : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖f_L2 s‖ ^ 2 ≤ b ^ 2 * ‖P_scaled (k + 1) s gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2 := by
    intro s hs
    have hslam : s * m < lam := by nlinarith [hs.1, hs.2, hm_nn, hm_lt_lam]
    have hf_sol : f_L2 s = b • resolventB a s lam (P_scaled (k + 1) s gL2) := by
      have hinv := congrArg (fun T => T (f_L2 s)) (resolventB_left_inv ha_nn hs.1 (le_of_lt hs.2) hslam)
      change resolventB a s lam ((lam • (1 : L2Simplex (k + 1) →L[ℝ] L2Simplex (k + 1)) - B_op a s) (f_L2 s)) =
        f_L2 s at hinv
      rw [← hinv, hslice_eq s hs, map_smul]
    rw [hf_sol, norm_smul, Real.norm_of_nonneg (le_of_lt hb)]
    have hR_le : ‖resolventB a s lam (P_scaled (k + 1) s gL2)‖ ≤ (lam - s * m)⁻¹ * ‖P_scaled (k + 1) s gL2‖ := by
      calc ‖resolventB a s lam (P_scaled (k + 1) s gL2)‖
          ≤ ‖resolventB a s lam‖ * ‖P_scaled (k + 1) s gL2‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ (lam - s * m)⁻¹ * ‖P_scaled (k + 1) s gL2‖ :=
            mul_le_mul (resolventB_norm_le ha_nn hs.1 (le_of_lt hs.2) hslam)
              le_rfl (norm_nonneg _)
              (inv_nonneg.mpr (le_of_lt (sub_pos.mpr hslam)))
    have hmul := mul_le_mul_of_nonneg_left hR_le (le_of_lt hb)
    have hsq := mul_self_le_mul_self (mul_nonneg (le_of_lt hb) (norm_nonneg _)) hmul
    calc (b * ‖resolventB a s lam (P_scaled (k + 1) s gL2)‖) ^ 2
        = (b * ‖resolventB a s lam (P_scaled (k + 1) s gL2)‖) *
          (b * ‖resolventB a s lam (P_scaled (k + 1) s gL2)‖) := sq _
      _ ≤ (b * ((lam - s * m)⁻¹ * ‖P_scaled (k + 1) s gL2‖)) * (b * ((lam - s * m)⁻¹ * ‖P_scaled (k + 1) s gL2‖)) := hsq
      _ = b ^ 2 * ‖P_scaled (k + 1) s gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2 := by ring
  have hP_le (s : ℝ) : ‖P_scaled (k + 1) s gL2‖ ≤ ‖gL2‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (P_scaled_norm_le_one (k + 1) s) (norm_nonneg gL2))
  have hf_norm_bound : ∀ s ∈ Ioo (0 : ℝ) 1,
      ‖f_L2 s‖ ^ 2 ≤ b ^ 2 * ‖gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2 := by
    intro s hs
    exact (hf_norm_projected s hs).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hP_le s) 2)
        (sq_nonneg b)) (sq_nonneg _))
  -- Integrate `‖f_L2 s‖^2` over `s ∈ Ioo 0 1` and equate with `‖F_L2‖^2` via Fubini
  have hF_sq_eq : ‖F_L2‖ ^ 2 = ∫ s in Ioo (0 : ℝ) 1, ‖f_L2 s‖ ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    have hF_ext : ∫ y : Fin (k + 2) → ℝ, (onSimplex (k + 2) F_L2 y) ^ 2 =
        ∫ y : Fin (k + 2) → ℝ, (extSimplex gC y) ^ 2 := by
      have hc := (ae_restrict_iff' (simplex_measurableSet (k + 2))).mp (toL2_ae_eq gC)
      refine integral_congr_ae (hc.mono fun y hy => ?_)
      dsimp only
      by_cases hym : y ∈ simplex (k + 2)
      · rw [onSimplex, Set.indicator_of_mem hym, hy hym]
      · rw [onSimplex, Set.indicator_of_notMem hym, extSimplex_of_notMem gC hym]
    rw [hF_ext]
    let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) => ℝ) (Fin.last (k + 1))
    have hmp : MeasurePreserving el.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (k + 1))).symm
    have hcomp := hmp.integral_comp' (g := fun y : Fin (k + 2) → ℝ => (extSimplex gC y) ^ 2)
    rw [← hcomp, Measure.volume_eq_prod]
    have hint_prod : Integrable (fun p : ℝ × (Fin (k + 1) → ℝ) => (extSimplex gC (el.symm p)) ^ 2)
        (volume.prod volume) := by
      have h1 : Integrable (fun y : Fin (k + 2) → ℝ => (extSimplex gC y) ^ 2) volume := by
        have hmem := extSimplex_memLp gC
        have hsq := (MeasureTheory.memLp_two_iff_integrable_sq (extSimplex_aestronglyMeasurable gC)).mp hmem
        have heq : (fun y : Fin (k + 2) → ℝ => (extSimplex gC y) ^ 2) =
            (simplex (k + 2)).indicator (fun y => (extSimplex gC y) ^ 2) := by
          ext y; by_cases hy : y ∈ simplex (k + 2)
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, extSimplex_of_notMem gC hy, zero_pow two_ne_zero]
        rw [heq]; exact (integrable_indicator_iff (simplex_measurableSet (k + 2))).mpr hsq
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb el.symm.measurableEmbedding).mpr h1
    rw [integral_prod _ hint_prod]
    have hel_snoc : ∀ (t : ℝ) (x : Fin (k + 1) → ℝ), el.symm (t, x) = Fin.snoc x t := fun t x => by
      ext j; refine Fin.lastCases ?_ ?_ j
      · simp only [el, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, Fin.snoc_last]
      · intro i
        have h1 : (Fin.last (k + 1)).succAbove i = i.castSucc := congrFun Fin.succAbove_last i
        simp only [el, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          ← h1, Fin.insertNth_apply_succAbove]
        rw [h1, Fin.snoc_castSucc]
    simp_rw [hel_snoc]
    -- Restrict outer `t` integral to `Ioo 0 1` and reflect `t = 1 - s`
    have hzero_t : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 →
        (∫ x : Fin (k + 1) → ℝ, (extSimplex gC (Fin.snoc x t)) ^ 2) = 0 := fun t ht => by
      have h0 : ∀ x : Fin (k + 1) → ℝ, (extSimplex gC (Fin.snoc x t)) ^ 2 = 0 := fun x => by
        have hnot : Fin.snoc (α := fun _ => ℝ) x t ∉ simplex (k + 2) := fun hm => ht ⟨by
          simpa [Fin.snoc_last] using hm.1 (Fin.last (k + 1)), by
          have hle := Finset.single_le_sum (fun j _ => hm.1 j) (Finset.mem_univ (Fin.last (k + 1)))
          simpa [Fin.snoc_last] using le_trans hle hm.2⟩
        rw [extSimplex_of_notMem gC hnot, zero_pow two_ne_zero]
      simp_rw [h0, integral_zero]
    have hIcc_eq : (∫ t : ℝ, ∫ x : Fin (k + 1) → ℝ, (extSimplex gC (Fin.snoc x t)) ^ 2) =
        ∫ t in Ioo (0 : ℝ) 1, ∫ x : Fin (k + 1) → ℝ, (extSimplex gC (Fin.snoc x t)) ^ 2 := by
      symm
      rw [setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht]; exact (hzero_t t ht).symm
    rw [hIcc_eq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hrefl := intervalIntegral.integral_comp_sub_left
      (fun t => ∫ x : Fin (k + 1) → ℝ, (extSimplex gC (Fin.snoc x t)) ^ 2) (a := (0 : ℝ)) (b := 1) 1
    simp only [sub_zero, sub_self] at hrefl
    rw [← hrefl, intervalIntegral.integral_of_le zero_le_one, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    rw [← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    refine integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hf_coe s)] with x hx
    by_cases hxm : x ∈ simplex (k + 1)
    · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
    · rw [onSimplex, Set.indicator_of_notMem hxm]
      have hnot : Fin.snoc (α := fun _ => ℝ) x (1 - s) ∉ simplex (k + 2) := fun hm => hxm ⟨fun i => by
        simpa [Fin.snoc_castSucc] using hm.1 i.castSucc, by
        have hsum := hm.2; rw [Fin.sum_univ_castSucc] at hsum
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum; linarith [hs.2]⟩
      rw [extSimplex_of_notMem gC hnot]
  -- Integrate `hf_norm_bound` over `s ∈ Ioo 0 1`
  have hf_int : IntegrableOn (fun s : ℝ => ‖f_L2 s‖ ^ 2) (Ioo (0 : ℝ) 1) volume := by
    have hmeas_f : Measurable (fun s : ℝ => ∫ x : Fin (k + 1) → ℝ, (f_raw s x) ^ 2) := by
      have hm : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
          (extSimplex gC (Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) p.2 (1 - p.1))) ^ 2) := by
        have harg : Measurable (fun p : ℝ × (Fin (k + 1) → ℝ) =>
            Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) p.2 (1 - p.1)) := by
          refine measurable_pi_iff.mpr fun j => ?_
          refine Fin.lastCases ?_ ?_ j
          · have h1 : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
                Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) p.2 (1 - p.1) (Fin.last (k + 1))) =
                (fun _ => (1 : ℝ)) - Prod.fst := by ext p; simp [Fin.snoc_last]
            rw [h1]; exact measurable_const.sub measurable_fst
          · intro i
            have h1 : (fun p : ℝ × (Fin (k + 1) → ℝ) =>
                Fin.snoc (α := fun _ : Fin (k + 2) => ℝ) p.2 (1 - p.1) i.castSucc) =
                (fun f : Fin (k + 1) → ℝ => f i) ∘ Prod.snd := by ext p; simp [Fin.snoc_castSucc]
            rw [h1]; exact (measurable_pi_apply i).comp measurable_snd
        exact (hg_ext_meas.comp harg).pow_const 2
      exact hm.stronglyMeasurable.integral_prod_right'.measurable
    have heq_f : ∀ s ∈ Ioo (0 : ℝ) 1, ‖f_L2 s‖ ^ 2 = ∫ x : Fin (k + 1) → ℝ, (f_raw s x) ^ 2 := fun s hs => by
      rw [← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' (simplex_measurableSet (k + 1))).mp (hf_coe s)] with x hx
      by_cases hxm : x ∈ simplex (k + 1)
      · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
      · rw [onSimplex, Set.indicator_of_notMem hxm]
        have hnot : Fin.snoc (α := fun _ => ℝ) x (1 - s) ∉ simplex (k + 2) := fun hm => hxm ⟨fun i => by
          simpa [Fin.snoc_castSucc] using hm.1 i.castSucc, by
          have hsum := hm.2; rw [Fin.sum_univ_castSucc] at hsum
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsum; linarith [hs.2]⟩
        simp [f_raw, extSimplex_of_notMem gC hnot]
    refine (integrableOn_const (C := b ^ 2 * ‖gL2‖ ^ 2 * (lam - m)⁻¹ ^ 2) (by simp)).mono' ?_ ?_
    · exact hmeas_f.aestronglyMeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs; exact (heq_f s hs).symm)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsm_pos : 0 < lam - s * m := by nlinarith [hs.1, hs.2, hm_nn, hm_lt_lam]
      have hle : (lam - s * m)⁻¹ ≤ (lam - m)⁻¹ :=
        inv_anti₀ (sub_pos.mpr hm_lt_lam) (by nlinarith [hs.1, hs.2, hm_nn])
      have hsq_le : (lam - s * m)⁻¹ ^ 2 ≤ (lam - m)⁻¹ ^ 2 :=
        sq_le_sq' (by linarith [inv_pos.mpr (sub_pos.mpr hm_lt_lam), inv_pos.mpr hsm_pos]) hle
      exact le_trans (hf_norm_bound s hs)
        (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hrhs_int : IntegrableOn (fun s : ℝ => b ^ 2 * ‖gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2) (Ioo (0 : ℝ) 1) volume := by
    have hcont : ContinuousOn (fun s : ℝ => b ^ 2 * ‖gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2) (Icc 0 1) :=
      continuousOn_const.mul (ContinuousOn.pow (ContinuousOn.inv₀
        (continuousOn_const.sub (continuousOn_id.mul continuousOn_const))
        fun s hs => ne_of_gt (by change 0 < lam - s * m; nlinarith [hs.1, hs.2, hm_nn, hm_lt_lam])) 2)
    exact (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hmain : ‖F_L2‖ ^ 2 ≤ b ^ 2 * ‖gL2‖ ^ 2 * (lam * (lam - m))⁻¹ := by
    calc ‖F_L2‖ ^ 2 = ∫ s in Ioo (0 : ℝ) 1, ‖f_L2 s‖ ^ 2 := hF_sq_eq
      _ ≤ ∫ s in Ioo (0 : ℝ) 1, b ^ 2 * ‖gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2 :=
          setIntegral_mono_on hf_int hrhs_int measurableSet_Ioo hf_norm_bound
      _ = b ^ 2 * ‖gL2‖ ^ 2 * ∫ s in Ioo (0 : ℝ) 1, (lam - s * m)⁻¹ ^ 2 := integral_const_mul _ _
      _ = b ^ 2 * ‖gL2‖ ^ 2 * (lam * (lam - m))⁻¹ := by rw [integral_inv_linear_sq hm_nn hm_lt_lam]
  have hstrict : ‖F_L2‖ ^ 2 < b ^ 2 * ‖gL2‖ ^ 2 * (lam * (lam - m))⁻¹ := by
    refine lt_of_le_of_ne hmain fun he => ?_
    let D (s : ℝ) := b ^ 2 * ‖gL2‖ ^ 2 * (lam - s * m)⁻¹ ^ 2 - ‖f_L2 s‖ ^ 2
    have hzero : ∫ s in Ioo (0 : ℝ) 1, D s = 0 := by
      unfold D
      rw [integral_sub hrhs_int hf_int, integral_const_mul, integral_inv_linear_sq hm_nn hm_lt_lam,
        ← hF_sq_eq, he, sub_self]
    have hae : D =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact sub_nonneg.mpr (hf_norm_bound s hs)) (hrhs_int.integrable.sub hf_int.integrable)).mp hzero
    have hg0 : gL2 = 0 := by
      apply eq_zero_of_ae_scaled_norm_eq
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hz hs
      refine (hP_le s).eq_or_lt.resolve_right fun hlt => ?_
      have hpos : 0 < lam - s * m := by nlinarith [hs.2]
      have hlt' := (hf_norm_projected s hs).trans_lt (mul_lt_mul_of_pos_right
        (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero)
          (sq_pos_of_pos hb)) (sq_pos_of_pos (inv_pos.mpr hpos)))
      exact (sub_pos.mpr hlt').ne' hz
    rw [hg0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_mul] at he
    exact (sq_pos_of_pos hF_norm_pos).ne' he
  rw [← hgL2_norm_sq, div_lt_div_iff₀ (pow_pos hb 2) (pow_pos hF_norm_pos 2)]
  have hmul := mul_lt_mul_of_pos_left hstrict (mul_pos hlam_pos (sub_pos.mpr hm_lt_lam))
  have hprod_ne : lam * (lam - m) ≠ 0 := ne_of_gt (mul_pos hlam_pos (sub_pos.mpr hm_lt_lam))
  have hrew : lam * (lam - m) * (b ^ 2 * ‖gL2‖ ^ 2 * (lam * (lam - m))⁻¹) = b ^ 2 * ‖gL2‖ ^ 2 := by
    field_simp
  linarith [hmul, hrew]

theorem weighted_deletion_ineq_pos {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {b : ℝ} (hb : 0 < b) :
    let u : Fin (k + 2) → ℝ := Fin.snoc a b
    let hu : ∀ i, 0 < u i := Fin.lastCases (by simpa [u] using hb) (fun i => by simpa [u] using ha i)
    M_var u * (M_var u - M_var a) / b ^ 2 ≤ J_func (Fin.last (k + 1)) (Fhat hu) := by
  exact (weighted_deletion_strict_pos ha hb).le

/-- Lipschitz continuity of `M_var` in the `ℓ¹` norm: `|M_var u - M_var v| ≤ ∑ i, |u i - v i|`. -/
lemma abs_M_var_sub_le {n : ℕ} {u v : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    |M_var u - M_var v| ≤ ∑ i : Fin (n + 1), |u i - v i| := by
  have h1 : ∀ {w₁ w₂ : Fin (n + 1) → ℝ}, (∀ i, 0 ≤ w₁ i) →
      M_var w₁ - M_var w₂ ≤ ∑ i : Fin (n + 1), |w₁ i - w₂ i| := by
    intro w₁ w₂ hw₁
    have hsub : M_var w₁ ≤ M_var w₂ + ∑ i : Fin (n + 1), |w₁ i - w₂ i| := by
      have hle_ray : ∀ f : L2Simplex (n + 1),
          ∑ i : Fin (n + 1), w₁ i * J_func i f ≤
            (M_var w₂ + ∑ i : Fin (n + 1), |w₁ i - w₂ i|) * I_func (n + 1) f := by
        intro f
        have hJ_le : ∀ i : Fin (n + 1), J_func i f ≤ I_func (n + 1) f := fun i => by
          rw [← inner_A_op_self, L2Simplex.I_func_eq_norm_sq]
          calc ⟪f, A_op i f⟫ ≤ |⟪f, A_op i f⟫| := le_abs_self _
            _ = ‖⟪f, A_op i f⟫‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖f‖ * ‖A_op i f‖ := norm_inner_le_norm _ _
            _ ≤ ‖f‖ * (‖A_op i‖ * ‖f‖) :=
                mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ ≤ ‖f‖ * (1 * ‖f‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (A_op_norm_le_one i) (norm_nonneg _)) (norm_nonneg _)
            _ = ‖f‖ ^ 2 := by ring
        have hJ_nn : ∀ i : Fin (n + 1), 0 ≤ J_func i f := fun i => by
          unfold J_func; exact integral_nonneg fun _ => sq_nonneg _
        have h2 := sum_J_le_M_var_I w₂ f
        have hdiff : ∑ i : Fin (n + 1), (w₁ i - w₂ i) * J_func i f ≤
            (∑ i : Fin (n + 1), |w₁ i - w₂ i|) * I_func (n + 1) f := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (hJ_nn i))
            (mul_le_mul_of_nonneg_left (hJ_le i) (abs_nonneg _))
        have hsplit : ∑ i : Fin (n + 1), w₁ i * J_func i f =
            (∑ i : Fin (n + 1), w₂ i * J_func i f) + ∑ i : Fin (n + 1), (w₁ i - w₂ i) * J_func i f := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      rw [M_var_eq_iSup_rayleigh hw₁]
      refine ciSup_le fun f => ?_
      by_cases hf : f = 0
      · subst hf
        simp only [norm_zero, zero_pow two_ne_zero, div_zero]
        exact add_nonneg (M_var_nonneg w₂) (Finset.sum_nonneg fun i _ => abs_nonneg (w₁ i - w₂ i))
      · have hI_pos : 0 < I_func (n + 1) f := by
          rw [L2Simplex.I_func_eq_norm_sq]; exact pow_pos (norm_pos_iff.mpr hf) 2
        rw [← L2Simplex.I_func_eq_norm_sq, div_le_iff₀ hI_pos]
        exact hle_ray f
    linarith
  have hswap : ∑ i : Fin (n + 1), |v i - u i| = ∑ i : Fin (n + 1), |u i - v i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm _ _
  exact abs_le.mpr ⟨by linarith [h1 (w₂ := u) hv, hswap], h1 hu⟩

/-- **Weighted Exponential Interpolation (Paper III, eq. (4)):**
For any nonnegative core `a : Fin (k + 1) → ℝ` and `0 < b ≤ 1`,
`M(a, b) - M(a) ≤ exp(-M(a) * (b⁻¹ - 1)) * (M(a, 1) - M(a))`. -/
theorem weighted_interpolation_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    M_var (Fin.snoc a b) - M_var a ≤
      Real.exp (-M_var a * (b⁻¹ - 1)) * (M_var (Fin.snoc a 1) - M_var a) := by
  -- First prove for strictly positive core `a`
  have hpos_case : ∀ {a' : Fin (k + 1) → ℝ}, (∀ i, 0 < a' i) →
      M_var (Fin.snoc a' b) - M_var a' ≤
        Real.exp (-M_var a' * (b⁻¹ - 1)) * (M_var (Fin.snoc a' 1) - M_var a') := by
    intro a' ha'
    set m := M_var a'
    have hm_nn : 0 ≤ m := M_var_nonneg a'
    let φ : ℝ → ℝ := fun t => (M_var (Fin.snoc a' t) - m) * Real.exp (m / t)
    have hderiv_φ : ∀ t ∈ Icc b 1, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hb0 ht.1
      have hu : ∀ i : Fin (k + 2), 0 < Fin.snoc (α := fun _ => ℝ) a' t i :=
        Fin.lastCases (by simpa using ht_pos) (fun i => by simpa using ha' i)
      have hhf := (hellmann_feynman_partial hu (Fin.last (k + 1))).1
      have hM_deriv : HasDerivAt (fun s : ℝ => M_var (Fin.snoc a' s))
          (J_func (Fin.last (k + 1)) (Fhat hu)) t := by
        have hhf' : HasDerivAt (fun t₁ : ℝ => M_var (Function.update (Fin.snoc (α := fun _ => ℝ) a' t) (Fin.last (k + 1))
            (Fin.snoc (α := fun _ => ℝ) a' t (Fin.last (k + 1)) + t₁)))
            (J_func (Fin.last (k + 1)) (Fhat hu)) (t - t) := by
          rwa [sub_self]
        have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
        have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t hhf' hs
        rw [mul_one] at hcomp
        refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        dsimp only [Function.comp_apply]
        congr 1; ext j
        refine Fin.lastCases ?_ ?_ j
        · rw [Fin.snoc_last, Function.update_self, Fin.snoc_last]; ring
        · intro i; rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
      have hexp_deriv : HasDerivAt (fun s : ℝ => Real.exp (m / s))
          (Real.exp (m / t) * (-m / t ^ 2)) t := by
        have hdiv : HasDerivAt (fun s : ℝ => m / s) (-m / t ^ 2) t := by
          have h1 := (hasDerivAt_inv (ne_of_gt ht_pos)).const_mul m
          convert h1 using 1
          · ext s; rw [div_eq_mul_inv]
          · ring
        simpa [mul_comm] using hdiv.exp
      have hprod := (hM_deriv.sub_const m).mul hexp_deriv
      refine ⟨_, ?_, hprod⟩
      have hdel := weighted_deletion_ineq_pos ha' ht_pos
      have hm_le : m ≤ M_var (Fin.snoc a' t) := by
        change M_var a' ≤ M_var (Fin.snoc a' t)
        rw [← M_var_snoc_zero (fun i => le_of_lt (ha' i))]
        exact M_var_mono (Fin.lastCases (by simp) (fun i => by simpa using le_of_lt (ha' i)))
          (Fin.lastCases (by simpa using le_of_lt ht_pos) (fun i => by simp))
      have hJ_ge : m * (M_var (Fin.snoc a' t) - m) / t ^ 2 ≤ J_func (Fin.last (k + 1)) (Fhat hu) := by
        calc m * (M_var (Fin.snoc a' t) - m) / t ^ 2
            ≤ M_var (Fin.snoc a' t) * (M_var (Fin.snoc a' t) - m) / t ^ 2 :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm_le (sub_nonneg.mpr hm_le)) (sq_nonneg t)
          _ ≤ J_func (Fin.last (k + 1)) (Fhat hu) := hdel
      have hfac : J_func (Fin.last (k + 1)) (Fhat hu) * Real.exp (m / t) +
          (M_var (Fin.snoc a' t) - m) * (Real.exp (m / t) * (-m / t ^ 2)) =
          Real.exp (m / t) * (J_func (Fin.last (k + 1)) (Fhat hu) - m * (M_var (Fin.snoc a' t) - m) / t ^ 2) := by
        ring
      rw [hfac]
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hJ_ge)
    have hmono : MonotoneOn φ (Icc b 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc b 1)
        (fun t ht => (hderiv_φ t ht).choose_spec.2.continuousAt.continuousWithinAt)
        (fun t ht => (hderiv_φ t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
        (fun t ht => by
          obtain ⟨d, hd0, hd⟩ := hderiv_φ t (interior_subset ht)
          rw [hd.deriv]; exact hd0)
    have hle := hmono ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1
    dsimp only [φ] at hle
    rw [div_one] at hle
    have hpos_e : 0 < Real.exp (m / b) := Real.exp_pos _
    have hdiv := (le_div_iff₀ hpos_e).mpr hle
    have hexp_eq : Real.exp m / Real.exp (m / b) = Real.exp (-m * (b⁻¹ - 1)) := by
      rw [← Real.exp_sub]; congr 1; rw [div_eq_mul_inv]; ring
    calc M_var (Fin.snoc a' b) - m
        ≤ (M_var (Fin.snoc a' 1) - m) * Real.exp m / Real.exp (m / b) := hdiv
      _ = (Real.exp m / Real.exp (m / b)) * (M_var (Fin.snoc a' 1) - m) := by ring
      _ = Real.exp (-m * (b⁻¹ - 1)) * (M_var (Fin.snoc a' 1) - m) := by rw [hexp_eq]
  -- Pass from `a_ε = fun i => a i + ε` to `a` as `ε → 0⁺` via Lipschitz continuity
  have ha_eps : ∀ n : ℕ, ∀ i : Fin (k + 1), 0 < a i + 1 / ((n + 1 : ℕ) : ℝ) := fun n i =>
    add_pos_of_nonneg_of_pos (ha i) (by positivity)
  have hseq : ∀ n : ℕ,
      let a_n : Fin (k + 1) → ℝ := fun i => a i + 1 / ((n + 1 : ℕ) : ℝ)
      M_var (Fin.snoc a_n b) - M_var a_n ≤
        Real.exp (-M_var a_n * (b⁻¹ - 1)) * (M_var (Fin.snoc a_n 1) - M_var a_n) :=
    fun n => hpos_case (ha_eps n)
  have htend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend_a : Tendsto (fun n : ℕ => M_var (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)))
      atTop (nhds (M_var a)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε := by
      have h1 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
        simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
      exact (tendsto_order.mp h1).2 ε hε
    filter_upwards [hsmall] with n hn
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_M_var_sub_le (fun i => le_of_lt (ha_eps n i)) ha) ?_
    have hsum : ∑ i : Fin (k + 1), |a i + 1 / ((n + 1 : ℕ) : ℝ) - a i| =
        ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by
      simp only [add_sub_cancel_left, abs_of_pos (show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity),
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]; exact hn
  have htend_snoc : ∀ {c : ℝ}, 0 ≤ c →
      Tendsto (fun n : ℕ => M_var (Fin.snoc (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)) c))
        atTop (nhds (M_var (Fin.snoc a c))) := fun {c} hc => by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε := by
      have h1 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
        simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
      exact (tendsto_order.mp h1).2 ε hε
    filter_upwards [hsmall] with n hn
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_M_var_sub_le
      (Fin.lastCases (by simpa using hc) (fun i => by simpa using le_of_lt (ha_eps n i)))
      (Fin.lastCases (by simpa using hc) (fun i => by simpa using ha i))) ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, abs_zero, add_zero, add_sub_cancel_left,
      abs_of_pos (show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hn
  have htend_L := (htend_snoc (le_of_lt hb0)).sub htend_a
  have htend_R := ((Real.continuous_exp.tendsto _).comp (htend_a.neg.mul_const (b⁻¹ - 1))).mul
    ((htend_snoc zero_le_one).sub htend_a)
  exact le_of_tendsto_of_tendsto htend_L htend_R (Eventually.of_forall hseq)

/-- **Threshold Interpolation Inequality (Paper III, eq. (I2)):**
For any nonnegative core `a`, `0 < b ≤ 1`, and threshold `T ≥ 0`, with `q_T(b) = exp(-T(b⁻¹ - 1))`:
`max 0 (M(a, b) - T) ≤ (1 - q_T(b)) * max 0 (M(a) - T) + q_T(b) * max 0 (M(a, 1) - T)`. -/
theorem threshold_interpolation_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b T : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hT : 0 ≤ T) :
    let q := Real.exp (-T * (b⁻¹ - 1))
    max 0 (M_var (Fin.snoc a b) - T) ≤
      (1 - q) * max 0 (M_var a - T) + q * max 0 (M_var (Fin.snoc a 1) - T) := by
  intro q
  have hbinv : 0 ≤ b⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hb0).mpr hb1)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_le1 : q ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hM_le_b : M_var a ≤ M_var (Fin.snoc a b) := by
    rw [← M_var_snoc_zero ha]
    exact M_var_mono (Fin.lastCases (by simp) (fun i => by simpa using ha i))
      (Fin.lastCases (by simpa using le_of_lt hb0) (fun i => by simp))
  have hMb_le_1 : M_var (Fin.snoc a b) ≤ M_var (Fin.snoc a 1) :=
    M_var_mono (Fin.lastCases (by simpa using le_of_lt hb0) (fun i => by simpa using ha i))
      (Fin.lastCases (by simpa using hb1) (fun i => by simp))
  by_cases hTa : T ≤ M_var a
  · -- Case `M(a) ≥ T`: follows directly from `weighted_interpolation_le` since `q_{M(a)}(b) ≤ q_T(b)`
    have hq_mono : Real.exp (-M_var a * (b⁻¹ - 1)) ≤ q :=
      Real.exp_le_exp.mpr (by nlinarith)
    have h4 := weighted_interpolation_le ha hb0 hb1
    rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    have hdiff_nn : 0 ≤ M_var (Fin.snoc a 1) - M_var a := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hq_mono hdiff_nn]
  · -- Case `M(a) < T`: if `M(a, b) ≤ T` trivial; else differentiate `(M(a, t) - T) * exp(T / t)` on `[b, 1]`
    push Not at hTa
    rw [max_eq_left (by linarith : M_var a - T ≤ 0), mul_zero, zero_add]
    by_cases hMb : M_var (Fin.snoc a b) ≤ T
    · rw [max_eq_left (by linarith)]; exact mul_nonneg hq_pos.le (le_max_left _ _)
    · push Not at hMb
      rw [max_eq_right (by linarith : 0 ≤ M_var (Fin.snoc a b) - T),
        max_eq_right (by linarith : 0 ≤ M_var (Fin.snoc a 1) - T)]
      -- Prove for strictly positive perturbation `a_n = a + 1/(n+1)` where `M(a_n) < T < M(a_n, b)` eventually
      have hpos_T : ∀ {a' : Fin (k + 1) → ℝ}, (∀ i, 0 < a' i) →
          M_var a' ≤ T → T ≤ M_var (Fin.snoc a' b) →
          M_var (Fin.snoc a' b) - T ≤ q * (M_var (Fin.snoc a' 1) - T) := by
        intro a' ha' hMa' hMab'
        let ψ : ℝ → ℝ := fun t => (M_var (Fin.snoc a' t) - T) * Real.exp (T / t)
        have hderiv_ψ : ∀ t ∈ Icc b 1, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt ψ d t := by
          intro t ht
          have ht_pos : 0 < t := lt_of_lt_of_le hb0 ht.1
          have hu : ∀ i : Fin (k + 2), 0 < Fin.snoc (α := fun _ => ℝ) a' t i :=
        Fin.lastCases (by simpa using ht_pos) (fun i => by simpa using ha' i)
          have hhf := (hellmann_feynman_partial hu (Fin.last (k + 1))).1
          have hM_deriv : HasDerivAt (fun s : ℝ => M_var (Fin.snoc a' s))
              (J_func (Fin.last (k + 1)) (Fhat hu)) t := by
            have hhf' : HasDerivAt (fun t₁ : ℝ => M_var (Function.update (Fin.snoc (α := fun _ => ℝ) a' t) (Fin.last (k + 1))
                (Fin.snoc (α := fun _ => ℝ) a' t (Fin.last (k + 1)) + t₁)))
                (J_func (Fin.last (k + 1)) (Fhat hu)) (t - t) := by
              rwa [sub_self]
            have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
            have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t hhf' hs
            rw [mul_one] at hcomp
            refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
            dsimp only [Function.comp_apply]
            congr 1; ext j
            refine Fin.lastCases ?_ ?_ j
            · rw [Fin.snoc_last, Function.update_self, Fin.snoc_last]; ring
            · intro i; rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
          have hexp_deriv : HasDerivAt (fun s : ℝ => Real.exp (T / s))
              (Real.exp (T / t) * (-T / t ^ 2)) t := by
            have hdiv : HasDerivAt (fun s : ℝ => T / s) (-T / t ^ 2) t := by
              have h1 := (hasDerivAt_inv (ne_of_gt ht_pos)).const_mul T
              convert h1 using 1
              · ext s; rw [div_eq_mul_inv]
              · ring
            simpa [mul_comm] using hdiv.exp
          have hprod := (hM_deriv.sub_const T).mul hexp_deriv
          refine ⟨_, ?_, hprod⟩
          have hdel := weighted_deletion_ineq_pos ha' ht_pos
          have hMt_ge_T : T ≤ M_var (Fin.snoc a' t) :=
            le_trans hMab' (M_var_mono (Fin.lastCases (by simpa using le_of_lt hb0) (fun i => by simpa using le_of_lt (ha' i)))
              (Fin.lastCases (by simpa using ht.1) (fun i => by simp)))
          have hJ_ge : T * (M_var (Fin.snoc a' t) - T) / t ^ 2 ≤ J_func (Fin.last (k + 1)) (Fhat hu) := by
            calc T * (M_var (Fin.snoc a' t) - T) / t ^ 2
                ≤ M_var (Fin.snoc a' t) * (M_var (Fin.snoc a' t) - M_var a') / t ^ 2 := by
                  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
                  exact mul_le_mul hMt_ge_T (by linarith) (sub_nonneg.mpr hMt_ge_T) (le_trans hT hMt_ge_T)
              _ ≤ J_func (Fin.last (k + 1)) (Fhat hu) := hdel
          have hfac : J_func (Fin.last (k + 1)) (Fhat hu) * Real.exp (T / t) +
              (M_var (Fin.snoc a' t) - T) * (Real.exp (T / t) * (-T / t ^ 2)) =
              Real.exp (T / t) * (J_func (Fin.last (k + 1)) (Fhat hu) - T * (M_var (Fin.snoc a' t) - T) / t ^ 2) := by
            ring
          rw [hfac]
          exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hJ_ge)
        have hmono : MonotoneOn ψ (Icc b 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc b 1)
            (fun t ht => (hderiv_ψ t ht).choose_spec.2.continuousAt.continuousWithinAt)
            (fun t ht => (hderiv_ψ t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
            (fun t ht => by
              obtain ⟨d, hd0, hd⟩ := hderiv_ψ t (interior_subset ht)
              rw [hd.deriv]; exact hd0)
        have hle := hmono ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1
        dsimp only [ψ] at hle
        rw [div_one] at hle
        have hdiv := (le_div_iff₀ (Real.exp_pos (T / b))).mpr hle
        have hexp_eq : Real.exp T / Real.exp (T / b) = q := by
          dsimp only [q]; rw [← Real.exp_sub]; congr 1; rw [div_eq_mul_inv]; ring
        calc M_var (Fin.snoc a' b) - T
            ≤ (M_var (Fin.snoc a' 1) - T) * Real.exp T / Real.exp (T / b) := hdiv
          _ = (Real.exp T / Real.exp (T / b)) * (M_var (Fin.snoc a' 1) - T) := by ring
          _ = q * (M_var (Fin.snoc a' 1) - T) := by rw [hexp_eq]
      have htend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have htend_a : Tendsto (fun n : ℕ => M_var (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)))
          atTop (nhds (M_var a)) := by
        rw [Metric.tendsto_nhds]; intro ε hε
        have h0 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
          simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
        have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε :=
          (tendsto_order.mp h0).2 ε hε
        filter_upwards [hsmall] with n hn
        rw [Real.dist_eq]
        refine lt_of_le_of_lt (abs_M_var_sub_le (fun i => add_nonneg (ha i) (by positivity)) ha) ?_
        simpa only [add_sub_cancel_left, abs_of_pos (show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hn
      have htend_snoc : ∀ {c : ℝ}, 0 ≤ c →
          Tendsto (fun n : ℕ => M_var (Fin.snoc (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)) c))
            atTop (nhds (M_var (Fin.snoc a c))) := fun {c} hc => by
        rw [Metric.tendsto_nhds]; intro ε hε
        have h0 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
          simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
        have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε :=
          (tendsto_order.mp h0).2 ε hε
        filter_upwards [hsmall] with n hn
        rw [Real.dist_eq]
        refine lt_of_le_of_lt (abs_M_var_sub_le
          (Fin.lastCases (by simpa using hc) (fun i => by simpa using add_nonneg (ha i) (by positivity)))
          (Fin.lastCases (by simpa using hc) (fun i => by simpa using ha i))) ?_
        rw [Fin.sum_univ_castSucc]
        simpa only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, abs_zero, add_zero, add_sub_cancel_left,
          abs_of_pos (show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hn
      have hev_a : ∀ᶠ n : ℕ in atTop,
          M_var (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)) < T :=
        (tendsto_order.mp htend_a).2 T hTa
      have hev_ineq : ∀ᶠ n : ℕ in atTop,
          M_var (Fin.snoc (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)) b) - T ≤
            q * (M_var (Fin.snoc (fun i : Fin (k + 1) => a i + 1 / ((n + 1 : ℕ) : ℝ)) 1) - T) := by
        filter_upwards [hev_a] with n hn
        refine hpos_T (fun i => add_pos_of_nonneg_of_pos (ha i) (by positivity)) (le_of_lt hn) ?_
        exact le_trans (le_of_lt hMb) (M_var_mono (Fin.lastCases (by simpa using le_of_lt hb0) (fun i => by simpa using ha i))
          (Fin.lastCases (by simp) (fun i => by
            simp only [Fin.snoc_castSucc]
            exact le_add_of_nonneg_right (by positivity))))
      exact le_of_tendsto_of_tendsto ((htend_snoc (le_of_lt hb0)).sub_const T)
        (((htend_snoc zero_le_one).sub_const T).const_mul q) hev_ineq

theorem weighted_unit_addition_lt_pos {k : ℕ} {a' : Fin (k + 1) → ℝ} (ha' : ∀ i, 0 < a' i)
    (S : Finset (Fin (k + 1))) (hS' : ∀ i ∈ S, a' i = 1) :
    M_var (Fin.snoc a' 1) - M_var a' < 1 / ((S.card + 1 : ℕ) : ℝ) := by
  set u : Fin (k + 2) → ℝ := Fin.snoc a' 1
  have hu : ∀ i, 0 < u i := Fin.lastCases (by simp [u]) (fun i => by simpa [u] using ha' i)
  let S' : Finset (Fin (k + 2)) := insert (Fin.last (k + 1)) (S.map Fin.castSuccEmb)
  have hS'_card : S'.card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_map]
    simp only [Finset.mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
    intro i _; exact Fin.castSucc_ne_last i
  have hS'_ne : S'.Nonempty := ⟨Fin.last (k + 1), Finset.mem_insert_self _ _⟩
  have hS'_one : ∀ j ∈ S', u j = 1 := fun j hj => by
    rcases Finset.mem_insert.mp hj with rfl | hm
    · simp [u]
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hm
      simp [u, hS' i hi]
  obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image S' (fun j => J_func j (Fhat hu)) hS'_ne
  have hsum_le : ((S.card + 1 : ℕ) : ℝ) * J_func j₀ (Fhat hu) ≤ M_var u := by
    have h1 : ((S.card + 1 : ℕ) : ℝ) * J_func j₀ (Fhat hu) ≤ ∑ j ∈ S', J_func j (Fhat hu) := by
      rw [← hS'_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => hj₀_min j hj
    have h2 : ∑ j ∈ S', J_func j (Fhat hu) ≤ ∑ j : Fin (k + 2), u j * J_func j (Fhat hu) := by
      have hrew : ∑ j ∈ S', J_func j (Fhat hu) = ∑ j ∈ S', u j * J_func j (Fhat hu) :=
        Finset.sum_congr rfl fun j hj => by rw [hS'_one j hj, one_mul]
      rw [hrew]
      exact Finset.sum_le_univ_sum_of_nonneg fun j =>
        mul_nonneg (le_of_lt (hu j)) (by unfold J_func; exact integral_nonneg fun _ => sq_nonneg _)
    have h3 : ∑ j : Fin (k + 2), u j * J_func j (Fhat hu) = M_var u := by
      have heig := (Fhat_spec hu).2.2
      have hnorm := (Fhat_spec hu).1
      have hform : ⟪Fhat hu, A_u u (Fhat hu)⟫ = ∑ j : Fin (k + 2), u j * J_func j (Fhat hu) := by
        unfold A_u; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          inner_sum, inner_smul_right, inner_A_op_self]
      rw [← hform, heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    linarith
  -- Swap `j₀` with `Fin.last (k + 1)`: since `u j₀ = 1 = u (last)`, `u ∘ swap = u`!
  let σ : Equiv.Perm (Fin (k + 2)) := Equiv.swap j₀ (Fin.last (k + 1))
  have hu_perm : u ∘ σ = u := by
    ext j; simp only [Function.comp_apply, σ]
    by_cases h1 : j = j₀
    · subst h1; simp only [Equiv.swap_apply_left, hS'_one j hj₀_mem, u, Fin.snoc_last]
    · by_cases h2 : j = Fin.last (k + 1)
      · subst h2; simp only [Equiv.swap_apply_right, hS'_one j₀ hj₀_mem, u, Fin.snoc_last]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hJ_swap : J_func j₀ (Fhat hu) = J_func (Fin.last (k + 1)) (Fhat hu) := by
    -- Since `u ∘ σ = u`, `Fhat hu` is invariant under `σ` by `maximizer_perm_invariant`
    have hinv := maximizer_perm_invariant hu hu_perm (by
      intro h0; have := (Fhat_spec hu).1; rw [h0, norm_zero] at this; linarith)
      (Fhat_spec hu).2.1 (Fhat_spec hu).2.2
    have hJ_perm := J_func_permL2 (Fin.last (k + 1)) σ (Fhat hu)
    have hσ_last : σ.symm (Fin.last (k + 1)) = j₀ := by
      simp [σ, Equiv.symm_swap]
    rw [hinv, hσ_last] at hJ_perm
    exact hJ_perm.symm
  have hdel := weighted_deletion_strict_pos ha' zero_lt_one
  simp only [one_pow, div_one] at hdel
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (M_var_nonneg a') (by
    rw [← M_var_snoc_zero (fun i => le_of_lt (ha' i))]
    exact strict_coord_mono_all
      (Fin.lastCases (by simp) (fun i => by simp [le_of_lt (ha' i)]))
      (Fin.lastCases (by simp [u]) (fun i => by simp [u]))
      ⟨Fin.last (k + 1), by simp [u]⟩)
  rw [← hJ_swap] at hdel
  have hmul : M_var u * (M_var u - M_var a') < M_var u / ((S.card + 1 : ℕ) : ℝ) := by
    have h1 : J_func j₀ (Fhat hu) ≤ M_var u / ((S.card + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((S.card + 1 : ℕ) : ℝ)), mul_comm]
      exact hsum_le
    exact lt_of_lt_of_le hdel h1
  rw [div_eq_mul_inv] at hmul
  have h1 := lt_of_mul_lt_mul_left hmul hM_pos.le
  simpa only [one_div] using h1

/-- **Generalized Unit-Addition Increment Bound (Paper III, weighted deletion corollary):**
If a nonnegative weight vector `a : Fin (k + 1) → ℝ` has `S ⊆ Fin (k + 1)` of cardinality `r`
with `a i = 1` for all `i ∈ S`, then `M(a, 1) - M(a) ≤ 1 / (r + 1)`. -/
theorem weighted_unit_addition_le {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    (S : Finset (Fin (k + 1))) (hS : ∀ i ∈ S, a i = 1) :
    M_var (Fin.snoc a 1) - M_var a ≤ 1 / ((S.card + 1 : ℕ) : ℝ) := by
  have hpos_case : ∀ {a' : Fin (k + 1) → ℝ}, (∀ i, 0 < a' i) → (∀ i ∈ S, a' i = 1) →
      M_var (Fin.snoc a' 1) - M_var a' ≤ 1 / ((S.card + 1 : ℕ) : ℝ) := by
    intro a' ha' hS'
    exact (weighted_unit_addition_lt_pos ha' S hS').le
  -- Approximate `a` by `a_n(i) = if i ∈ S then 1 else a i + 1/(n+1)` so `S` stays identically `1`!
  let a_seq : ℕ → Fin (k + 1) → ℝ := fun n i => if i ∈ S then 1 else a i + 1 / ((n + 1 : ℕ) : ℝ)
  have hseq : ∀ n : ℕ, M_var (Fin.snoc (a_seq n) 1) - M_var (a_seq n) ≤ 1 / ((S.card + 1 : ℕ) : ℝ) :=
    fun n => hpos_case (fun i => by
      dsimp only [a_seq]; split_ifs
      · exact zero_lt_one
      · exact add_pos_of_nonneg_of_pos (ha i) (by positivity))
      (fun i hi => by simp [a_seq, hi])
  have htend_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hdiff_le : ∀ n : ℕ, ∑ i : Fin (k + 1), |a_seq n i - a i| ≤
      ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := fun n => by
    calc ∑ i : Fin (k + 1), |a_seq n i - a i|
        ≤ ∑ _i : Fin (k + 1), (1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          dsimp only [a_seq]; split_ifs with hi
          · rw [hS i hi, sub_self, abs_zero]; positivity
          · rw [add_sub_cancel_left, abs_of_pos (by positivity)]
      _ = ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have htend_a : Tendsto (fun n : ℕ => M_var (a_seq n)) atTop (nhds (M_var a)) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h0 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
    have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε :=
      (tendsto_order.mp h0).2 ε hε
    filter_upwards [hsmall] with n hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (le_trans (abs_M_var_sub_le (fun i => by
      dsimp only [a_seq]; split_ifs
      · exact zero_le_one
      · exact add_nonneg (ha i) (by positivity)) ha) (hdiff_le n)) hn
  have htend_snoc : Tendsto (fun n : ℕ => M_var (Fin.snoc (a_seq n) 1)) atTop (nhds (M_var (Fin.snoc a 1))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h0 : Tendsto (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
      simpa using htend_inv.const_mul ((k + 1 : ℕ) : ℝ)
    have hsmall : ∀ᶠ n : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * (1 / ((n + 1 : ℕ) : ℝ)) < ε :=
      (tendsto_order.mp h0).2 ε hε
    filter_upwards [hsmall] with n hn
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_M_var_sub_le
      (Fin.lastCases (by simp) (fun i => by
        simp only [Fin.snoc_castSucc, a_seq]; split_ifs
        · exact zero_le_one
        · exact add_nonneg (ha i) (by positivity)))
      (Fin.lastCases (by simp) (fun i => by simpa using ha i))) ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, abs_zero, add_zero]
    exact lt_of_le_of_lt (hdiff_le n) hn
  exact le_of_tendsto (htend_snoc.sub htend_a) (Eventually.of_forall hseq)

/-- **Sharp Adjacent-Increment Upper Bound (Paper III, eq. (5)):**
For every `n ≥ 0` (i.e. dimension `k = n + 2 ≥ 2`),
`0 < M_{n+2} - M_{n+1} ≤ 1 / (n + 2)`. -/
theorem Mk_increment_le_inv (n : ℕ) :
    0 < M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)) ∧
    M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)) ≤
      1 / ((n + 2 : ℕ) : ℝ) := by
  have hsnoc : Fin.snoc (fun _ : Fin (n + 1) => (1 : ℝ)) (1 : ℝ) = fun _ : Fin (n + 2) => (1 : ℝ) := by
    ext j; refine Fin.lastCases ?_ ?_ j <;> simp
  refine ⟨sub_pos.mpr (Mk_strict_mono n), ?_⟩
  have h := weighted_unit_addition_le (a := fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => zero_le_one)
    Finset.univ (fun _ _ => rfl)
  rw [hsnoc, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Paper III, Lemma 2.5(c). Strictness follows from loss under the slice cutoffs. -/
theorem Mk_increment_lt_inv (n : ℕ) :
    0 < M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)) ∧
    M_var (fun _ : Fin (n + 2) => (1 : ℝ)) - M_var (fun _ : Fin (n + 1) => (1 : ℝ)) <
      1 / ((n + 2 : ℕ) : ℝ) := by
  have hsnoc : Fin.snoc (fun _ : Fin (n + 1) => (1 : ℝ)) (1 : ℝ) = fun _ : Fin (n + 2) => (1 : ℝ) := by
    ext j; refine Fin.lastCases ?_ ?_ j <;> simp
  have h := weighted_unit_addition_lt_pos (a' := fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => zero_lt_one)
    Finset.univ (fun _ _ => rfl)
  rw [hsnoc, Finset.card_univ, Fintype.card_fin] at h
  exact ⟨(Mk_increment_le_inv n).1, h⟩

/-- **Spectral-Gap Ceiling (Paper III, eq. (5) corollary):**
For every dimension `k = n + 2 ≥ 2`, the spectral gap of the unweighted operator satisfies
`0 < γ_k ≤ M_k - M_{k-1} ≤ 1 / k`. -/
theorem spectralGap_Mk_le_inv (n : ℕ) :
    0 < spectralGap (u := fun _ : Fin (n + 2) => (1 : ℝ)) (fun _ => zero_lt_one) ∧
    spectralGap (u := fun _ : Fin (n + 2) => (1 : ℝ)) (fun _ => zero_lt_one) ≤
      1 / ((n + 2 : ℕ) : ℝ) := by
  have hsp := spectralGap_pos (u := fun _ : Fin (n + 2) => (1 : ℝ)) (fun _ => zero_lt_one)
  refine ⟨hsp.1, ?_⟩
  have hB_eq : B_const (fun _ : Fin (n + 2) => (1 : ℝ)) = M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := by
    unfold B_const
    have hdel : ∀ m : Fin (n + 2), delWeight (fun _ : Fin (n + 2) => (1 : ℝ)) m =
        fun _ : Fin (n + 1) => (1 : ℝ) := fun _ => rfl
    simp_rw [hdel]
    have hne : (Finset.univ : Finset (Fin (n + 2))).Nonempty := ⟨0, Finset.mem_univ 0⟩
    rw [Finset.sup'_const hne]
  linarith [hsp.2, hB_eq, (Mk_increment_le_inv n).2]

end MaynardTaoAnalytic

