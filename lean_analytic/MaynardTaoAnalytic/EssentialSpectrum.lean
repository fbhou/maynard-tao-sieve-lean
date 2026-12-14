module

public import MaynardTaoAnalytic.PositivityLipschitz
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

@[expose] public section

/-!
# Exact Essential Spectrum, Spectral Gap, Exponential Power Iteration & Universal Gap Upper Bound (Phase B, Module 4)

This module completes **Phase B** of the continuous-analysis formalization in Mathlib4, establishing
Paper I Theorem 1.2(a)–(b), eq. (1.6)–(1.7), and Corollary 5.1:
1. Weyl essential spectrum `weylEssSpectrum T` via singular Weyl sequences, closedness
   `weylEssSpectrum_isClosed`, compact-operator weak-to-norm continuity
   `isCompactOperator_tendsto_zero_of_weak_null`, and Bessel weak-nullness `orthonormal_weak_null`.
2. Linear-isometry intertwining of coordinate permutations `permL2` with `A_op` and `A_u`.
3. **Exact Essential Spectrum (Paper I Theorem 1.2(a)):**
   `weylEssSpectrum_A_u`: for every `n : ℕ` and strictly positive `u : Fin (n + 2) → ℝ`,
   `weylEssSpectrum (A_u u) = Set.Icc 0 (B_const u)`,
   and classical specialization `weylEssSpectrum_Ak`:
   `weylEssSpectrum (A_u (fun _ : Fin (k + 2) => 1)) = Set.Icc 0 (Mk (k + 1))`.
4. **Discrete Spectrum Above `B(u)` & Strictly Positive Spectral Gap (Paper I Theorem 1.2(b)):**
   `approx_eigen_is_eigen_above_B`, `eigenspace_finiteDim_above_B`, normalized top eigenfunction
   `Fhat u`, invariant orthogonal complement `H_perp u`, subleading norm `lambda2 u`,
   `B_const_le_lambda2`, `lambda2_lt_M_var`, and `spectralGap_pos` (`0 < γ(u) ≤ M(u) - B(u)`).
5. **Exact Exponential Power-Iteration Convergence (Paper I eq. (1.7)):**
   `power_iteration_exp_convergence`:
   `‖((A_u u)^m f) / ‖((A_u u)^m f)‖ - Fhat u‖ ≤ (‖f_perp‖ / ⟪f, Fhat u⟫) * (lambda2 u / M_var u)^m`.
6. **Universal Spectral-Gap Upper Bound & Strict Decay of `M_k / k` (Paper I Corollary 5.1):**
   `cor51_weighted_gap_upper` and `cor51_unweighted_Mk_decay`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction Pointwise

/-! ### Section 1: Weyl Essential Spectrum & General Hilbert-Space Tools -/

/-- The Weyl essential spectrum `σ_ess(T)` of a bounded operator `T` on a real Hilbert space,
defined as the set of `t ∈ ℝ` admitting a singular Weyl sequence (`‖f_k‖ = 1`, `f_k ⇀ 0`,
`‖T f_k - t f_k‖ → 0`). -/
def weylEssSpectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : Set ℝ :=
  {t : ℝ | ∃ f : ℕ → E,
    (∀ k, ‖f k‖ = 1) ∧
    (∀ ψ : E, Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0)) ∧
    Tendsto (fun k => ‖T (f k) - t • f k‖) atTop (𝓝 0)}

/-- On a separable real Hilbert space, the Weyl essential spectrum `weylEssSpectrum T` is closed. -/
theorem weylEssSpectrum_isClosed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeparableSpace E] (T : E →L[ℝ] E) :
    IsClosed (weylEssSpectrum T) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro t ht_not
  by_contra hnot
  push Not at hnot
  have ht : ∀ ε > 0, ∃ s ∈ weylEssSpectrum T, dist t s < ε := fun ε hε => by
    have hsub := hnot ε hε
    rw [Set.not_subset] at hsub
    obtain ⟨s, hs_ball, hs_in⟩ := hsub
    have hs_mem : s ∈ weylEssSpectrum T := by
      by_contra hs_out; exact hs_in hs_out
    exact ⟨s, hs_mem, by simpa only [Metric.mem_ball, dist_comm] using hs_ball⟩
  apply ht_not
  have : Nonempty E := ⟨0⟩
  let d : ℕ → E := TopologicalSpace.denseSeq E
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq E
  have hstep : ∀ m : ℕ, ∃ g : E, ‖g‖ = 1 ∧
      (∀ j ≤ m, |⟪g, d j⟫| < 1 / (m + 1 : ℝ)) ∧
      ‖T g - t • g‖ < 2 / (m + 1 : ℝ) := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
    obtain ⟨s, hs_mem, hs_dist⟩ := ht (1 / (m + 1 : ℝ)) hm_pos
    obtain ⟨f, hf_norm, hf_weak, hf_app⟩ := hs_mem
    have hev_all : ∀ j ≤ m, ∀ᶠ k in atTop, |⟪f k, d j⟫| < 1 / (m + 1 : ℝ) := by
      intro j _
      have h1 := Metric.tendsto_atTop.mp (hf_weak (d j)) (1 / (m + 1 : ℝ)) hm_pos
      obtain ⟨N, hN⟩ := h1
      exact Filter.eventually_atTop.mpr ⟨N, fun k hk => by
        simpa only [Real.dist_eq, sub_zero] using hN k hk⟩
    have hev_fin : ∀ᶠ k in atTop, ∀ j ∈ Finset.range (m + 1), |⟪f k, d j⟫| < 1 / (m + 1 : ℝ) :=
      (Finset.eventually_all (Finset.range (m + 1))).mpr fun j hj =>
        hev_all j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hev_app : ∀ᶠ k in atTop, ‖T (f k) - s • f k‖ < 1 / (m + 1 : ℝ) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf_app (1 / (m + 1 : ℝ)) hm_pos
      exact Filter.eventually_atTop.mpr ⟨N, fun k hk => by
        have h1 := hN k hk
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        exact h1⟩
    obtain ⟨k, hk_weak, hk_app⟩ := (hev_fin.and hev_app).exists
    refine ⟨f k, hf_norm k, fun j hj => hk_weak j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), ?_⟩
    have hsplit : T (f k) - t • f k = (T (f k) - s • f k) + (s - t) • f k := by
      rw [sub_smul]; abel
    calc ‖T (f k) - t • f k‖
        = ‖(T (f k) - s • f k) + (s - t) • f k‖ := by rw [hsplit]
      _ ≤ ‖T (f k) - s • f k‖ + ‖(s - t) • f k‖ := norm_add_le _ _
      _ = ‖T (f k) - s • f k‖ + |s - t| * ‖f k‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖T (f k) - s • f k‖ + |t - s| := by rw [hf_norm k, mul_one, abs_sub_comm]
      _ < 1 / (m + 1 : ℝ) + 1 / (m + 1 : ℝ) := by
          rw [Real.dist_eq] at hs_dist; exact add_lt_add hk_app hs_dist
      _ = 2 / (m + 1 : ℝ) := by ring
  choose g hg_norm hg_weak hg_app using hstep
  refine ⟨g, hg_norm, ?_, ?_⟩
  · intro ψ
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj_dist⟩ := Metric.denseRange_iff.mp hd ψ (ε / 2) (half_pos hε)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨max j N₀, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hjm : j ≤ m := le_trans (le_max_left j N₀) hm
    have hNm : N₀ ≤ m := le_trans (le_max_right j N₀) hm
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv_lt : 1 / ((m : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ hm1_pos]
      have h1 : 2 / ε < (m : ℝ) + 1 := by
        have hcast : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hNm
        linarith
      have h2 := (div_lt_iff₀ hε).mp h1
      linarith
    have hcs : |⟪g m, ψ - d j⟫| ≤ ‖g m‖ * ‖ψ - d j‖ := abs_real_inner_le_norm (g m) (ψ - d j)
    have hsplit : ⟪g m, ψ⟫ = ⟪g m, d j⟫ + ⟪g m, ψ - d j⟫ := by
      rw [← inner_add_right, add_sub_cancel]
    rw [hsplit]
    calc |⟪g m, d j⟫ + ⟪g m, ψ - d j⟫|
        ≤ |⟪g m, d j⟫| + |⟪g m, ψ - d j⟫| := abs_add_le _ _
      _ ≤ |⟪g m, d j⟫| + ‖g m‖ * ‖ψ - d j‖ := add_le_add le_rfl hcs
      _ = |⟪g m, d j⟫| + dist ψ (d j) := by rw [hg_norm m, one_mul, dist_eq_norm]
      _ < 1 / ((m : ℝ) + 1) + ε / 2 := add_lt_add (hg_weak m j hjm) hj_dist
      _ < ε / 2 + ε / 2 := add_lt_add_of_lt_of_le hinv_lt le_rfl
      _ = ε := add_halves ε
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
    refine ⟨N₀, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h1 : 2 / ε < (m : ℝ) + 1 := by
      have hcast : (N₀ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have h2 : 2 / ((m : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hm1_pos]
      have := (div_lt_iff₀ hε).mp h1
      linarith
    exact lt_trans (hg_app m) h2

/-- A compact operator on a complete real Hilbert space maps bounded weakly null sequences to
norm-null sequences. -/
theorem isCompactOperator_tendsto_zero_of_weak_null {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : E →L[ℝ] E} (hK : IsCompactOperator K)
    {f : ℕ → E} (hbdd : ∀ k, ‖f k‖ ≤ 1)
    (hweak : ∀ ψ : E, Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0)) :
    Tendsto (fun k => ‖K (f k)‖) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ k ≥ N, ε ≤ ‖K (f k)‖ := fun N => by
    obtain ⟨k, hkN, hkle⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hkle
    exact ⟨k, hkN, hkle⟩
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0)) (fun _ prev => Classical.choose (hstep (prev + 1)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j =>
    Nat.lt_of_succ_le (Classical.choose_spec (hstep (φ j + 1))).1
  have hφ_ge : ∀ j, ε ≤ ‖K (f (φ j))‖ := fun j => by
    cases j with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ j => exact (Classical.choose_spec (hstep (φ j + 1))).2
  have hcomp : IsCompact (closure (K '' Metric.closedBall (0 : E) 1)) :=
    hK.isCompact_closure_image_closedBall (1 : ℝ)
  have hmem : ∀ j, K (f (φ j)) ∈ closure (K '' Metric.closedBall (0 : E) 1) := fun j =>
    subset_closure ⟨f (φ j), by simpa [Metric.mem_closedBall, dist_zero_right] using hbdd (φ j), rfl⟩
  obtain ⟨z, _, ψ, hψ_strict, hψ_lim⟩ := hcomp.tendsto_subseq hmem
  have hz_ge : ε ≤ ‖z‖ :=
    ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hψ_lim)
      (Filter.Eventually.of_forall fun j => hφ_ge (ψ j))
  -- Show `‖z‖ ^ 2 = 0` via Riesz representation of `v ↦ ⟪z, K v⟫`!
  let ℓ : StrongDual ℝ E := (InnerProductSpace.toDual ℝ E z).comp K
  let w : E := (InnerProductSpace.toDual ℝ E).symm ℓ
  have hw_eq : ∀ v : E, ⟪v, w⟫ = ⟪z, K v⟫ := fun v => by
    rw [real_inner_comm]
    exact InnerProductSpace.toDual_symm_apply (x := v) (y := ℓ)
  have hlim1 : Tendsto (fun j => ⟪z, K (f (φ (ψ j)))⟫) atTop (𝓝 0) := by
    have hsub : Tendsto (fun j => ⟪f (φ (ψ j)), w⟫) atTop (𝓝 0) :=
      (hweak w).comp (hφ_strict.comp hψ_strict).tendsto_atTop
    simpa only [hw_eq] using hsub
  have hlim2 : Tendsto (fun j => ⟪z, K (f (φ (ψ j)))⟫) atTop (𝓝 ⟪z, z⟫) :=
    (continuous_const.inner continuous_id).continuousAt.tendsto.comp hψ_lim
  have hzz0 : ⟪z, z⟫ = 0 := tendsto_nhds_unique hlim2 hlim1
  rw [real_inner_self_eq_norm_sq] at hzz0
  nlinarith

/-- Finite Bessel inequality for an orthonormal sequence in a real Hilbert space. -/
lemma orthonormal_bessel_sq_sum_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ℕ → E} (he_norm : ∀ i, ‖e i‖ = 1) (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0)
    (ψ : E) (N : ℕ) :
    ∑ i ∈ Finset.range N, ⟪e i, ψ⟫ ^ 2 ≤ ‖ψ‖ ^ 2 := by
  let s : E := ∑ i ∈ Finset.range N, ⟪e i, ψ⟫ • e i
  have hinner_s : ⟪ψ, s⟫ = ∑ i ∈ Finset.range N, ⟪e i, ψ⟫ ^ 2 := by
    simp only [s, inner_sum, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => by rw [real_inner_comm, sq]
  have hnorm_s : ‖s‖ ^ 2 = ∑ i ∈ Finset.range N, ⟪e i, ψ⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [s, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq, he_norm i, one_pow, mul_one, sq]
    · intro j _ hji; rw [he_orth j i hji, mul_zero, mul_zero]
    · intro hni; exact absurd hi hni
  have hnn : 0 ≤ ‖ψ - s‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, hinner_s, hnorm_s] at hnn
  linarith

/-- Every orthonormal sequence in a real Hilbert space converges weakly to `0`. -/
lemma orthonormal_weak_null {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {e : ℕ → E} (he_norm : ∀ i, ‖e i‖ = 1) (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0) :
    ∀ ψ : E, Tendsto (fun k => ⟪e k, ψ⟫) atTop (𝓝 0) := by
  intro ψ
  have hsumm : Summable (fun k => ⟪e k, ψ⟫ ^ 2) :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (orthonormal_bessel_sq_sum_le he_norm he_orth ψ)
  have hsq0 : Tendsto (fun k => ⟪e k, ψ⟫ ^ 2) atTop (𝓝 0) := hsumm.tendsto_atTop_zero
  have habs0 : Tendsto (fun k => |⟪e k, ψ⟫|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq0)
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsqrt
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using habs0)

/-- Approximate eigenvector propagation to powers `T^N`. -/
lemma approx_eigen_pow_tendsto {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) {t : ℝ} {f : ℕ → E}
    (happ : Tendsto (fun k => ‖T (f k) - t • f k‖) atTop (𝓝 0)) :
    ∀ N : ℕ, Tendsto (fun k => ‖(T ^ N) (f k) - (t ^ N) • f k‖) atTop (𝓝 0) := by
  intro N
  induction N with
  | zero =>
    have h0 : (fun k => ‖(T ^ 0) (f k) - (t ^ 0) • f k‖) = fun _ => (0 : ℝ) := by
      funext k
      simp only [pow_zero, one_smul]
      change ‖f k - f k‖ = 0
      rw [sub_self, norm_zero]
    rw [h0]; exact tendsto_const_nhds
  | succ N ih =>
    have hbd : ∀ k, ‖(T ^ (N + 1)) (f k) - (t ^ (N + 1)) • f k‖ ≤
        ‖T‖ * ‖(T ^ N) (f k) - (t ^ N) • f k‖ + |t ^ N| * ‖T (f k) - t • f k‖ := by
      intro k
      have hsplit : (T ^ (N + 1)) (f k) - (t ^ (N + 1)) • f k =
          T ((T ^ N) (f k) - (t ^ N) • f k) + (t ^ N) • (T (f k) - t • f k) := by
        rw [pow_succ', pow_succ', map_sub, map_smul, smul_sub, smul_smul]
        change T ((T ^ N) (f k)) - (t * t ^ N) • f k =
          T ((T ^ N) (f k)) - t ^ N • T (f k) + (t ^ N • T (f k) - (t ^ N * t) • f k)
        rw [mul_comm (t ^ N) t]; abel
      calc ‖(T ^ (N + 1)) (f k) - (t ^ (N + 1)) • f k‖
          = ‖T ((T ^ N) (f k) - (t ^ N) • f k) + (t ^ N) • (T (f k) - t • f k)‖ := by rw [hsplit]
        _ ≤ ‖T ((T ^ N) (f k) - (t ^ N) • f k)‖ + ‖(t ^ N) • (T (f k) - t • f k)‖ := norm_add_le _ _
        _ ≤ ‖T‖ * ‖(T ^ N) (f k) - (t ^ N) • f k‖ + |t ^ N| * ‖T (f k) - t • f k‖ := by
            rw [norm_smul, Real.norm_eq_abs]
            exact add_le_add (ContinuousLinearMap.le_opNorm T _) le_rfl
    have hlim_rhs : Tendsto (fun k => ‖T‖ * ‖(T ^ N) (f k) - (t ^ N) • f k‖ +
        |t ^ N| * ‖T (f k) - t • f k‖) atTop (𝓝 0) := by
      have h1 := ih.const_mul ‖T‖
      have h2 := happ.const_mul |t ^ N|
      simpa only [mul_zero, add_zero] using h1.add h2
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hlim_rhs

/-- Reid's inequality for bounded symmetric positive operators:
if `T` is symmetric, `0 ≤ ⟪v, T v⟫` for all `v`, and `‖T‖ ≤ M`, then `‖T f‖ ^ 2 ≤ M * ⟪f, T f⟫`. -/
lemma symmetric_pos_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hsym : T.IsSymmetric) (hpos : ∀ v : E, 0 ≤ ⟪v, T v⟫)
    {M : ℝ} (hM : ‖T‖ ≤ M) (f : E) :
    ‖T f‖ ^ 2 ≤ M * ⟪f, T f⟫ := by
  have hB : ∀ t : ℝ, 0 ≤ t ^ 2 * ⟪f, T f⟫ + 2 * t * ‖T f‖ ^ 2 + ⟪T f, T (T f)⟫ := fun t => by
    have h0 := hpos (t • f + T f)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right] at h0
    have hcross1 : ⟪f, T (T f)⟫ = ‖T f‖ ^ 2 := by
      have h1 := hsym f (T f)
      change ⟪T f, T f⟫ = ⟪f, T (T f)⟫ at h1
      rw [← h1, real_inner_self_eq_norm_sq]
    have hcross2 : ⟪T f, T f⟫ = ‖T f‖ ^ 2 := real_inner_self_eq_norm_sq (T f)
    rw [hcross1, hcross2] at h0
    linarith
  have hdisc : (‖T f‖ ^ 2) ^ 2 ≤ ⟪f, T f⟫ * ⟪T f, T (T f)⟫ := by
    by_cases hA : ⟪f, T f⟫ = 0
    · by_contra hgt; push Not at hgt
      have hnz : ‖T f‖ ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero, zero_pow two_ne_zero, hA, zero_mul] at hgt; exact lt_irrefl 0 hgt
      have h1 := hB (-(⟪T f, T (T f)⟫ + 1) / (2 * ‖T f‖ ^ 2))
      rw [hA, mul_zero, zero_add] at h1
      have hc : 2 * (-(⟪T f, T (T f)⟫ + 1) / (2 * ‖T f‖ ^ 2)) * ‖T f‖ ^ 2 = -(⟪T f, T (T f)⟫ + 1) := by
        field_simp [hnz]
      linarith
    · have hA_pos : 0 < ⟪f, T f⟫ := lt_of_le_of_ne (hpos f) (Ne.symm hA)
      have h1 := hB (-(‖T f‖ ^ 2) / ⟪f, T f⟫)
      have hc : (-(‖T f‖ ^ 2) / ⟪f, T f⟫) ^ 2 * ⟪f, T f⟫ + 2 * (-(‖T f‖ ^ 2) / ⟪f, T f⟫) * ‖T f‖ ^ 2 =
          -(‖T f‖ ^ 2) ^ 2 / ⟪f, T f⟫ := by field_simp [ne_of_gt hA_pos]; ring
      rw [hc, neg_div] at h1
      have h2 : (‖T f‖ ^ 2) ^ 2 / ⟪f, T f⟫ ≤ ⟪T f, T (T f)⟫ := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ hA_pos).mp h2
  have hTT : ⟪T f, T (T f)⟫ ≤ M * ‖T f‖ ^ 2 := by
    calc ⟪T f, T (T f)⟫ ≤ |⟪T f, T (T f)⟫| := le_abs_self _
      _ ≤ ‖T f‖ * ‖T (T f)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖T f‖ * (‖T‖ * ‖T f‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T (T f)) (norm_nonneg _)
      _ ≤ ‖T f‖ * (M * ‖T f‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hM (norm_nonneg _)) (norm_nonneg _)
      _ = M * ‖T f‖ ^ 2 := by ring
  have h4 : (‖T f‖ ^ 2) ^ 2 ≤ (M * ⟪f, T f⟫) * ‖T f‖ ^ 2 := by
    calc (‖T f‖ ^ 2) ^ 2 ≤ ⟪f, T f⟫ * ⟪T f, T (T f)⟫ := hdisc
      _ ≤ ⟪f, T f⟫ * (M * ‖T f‖ ^ 2) := mul_le_mul_of_nonneg_left hTT (hpos f)
      _ = (M * ⟪f, T f⟫) * ‖T f‖ ^ 2 := by ring
  by_cases hTf : ‖T f‖ = 0
  · rw [hTf, zero_pow two_ne_zero]
    exact mul_nonneg (le_trans (norm_nonneg T) hM) (hpos f)
  · have hpos2 : 0 < ‖T f‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hTf))
    nlinarith

/-- Immediate corollary of Reid's inequality: `‖A_op i f‖ ^ 2 ≤ J_func i f` for all `f ∈ L²(Δ_{n+1})`. -/
lemma norm_A_op_sq_le_J_func {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    ‖A_op i f‖ ^ 2 ≤ J_func i f := by
  have h := symmetric_pos_norm_sq_le (A_op_isSymmetric i)
    (fun v => by rw [inner_A_op_self]; exact integral_nonneg fun _ => sq_nonneg _)
    (A_op_norm_le_one i) f
  rwa [one_mul, inner_A_op_self] at h

/-! ### Section 2: `permL2` Linear Isometry & Intertwining with `A_op` and `A_u` -/

lemma permL2_add {m : ℕ} (σ : Equiv.Perm (Fin m)) (f g : L2Simplex m) :
    permL2 σ (f + g) = permL2 σ f + permL2 σ g := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := fun v => by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' simplex m = simplex m := by
    ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
  have hmp : MeasurePreserving e (μSimplex m) (μSimplex m) := by
    have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet m)
    rwa [hpre] at h
  have hadd_comp : ∀ᵐ v ∂(μSimplex m), ((f + g : L2Simplex m) : (Fin m → ℝ) → ℝ) (v ∘ σ) =
      (f : (Fin m → ℝ) → ℝ) (v ∘ σ) + (g : (Fin m → ℝ) → ℝ) (v ∘ σ) := by
    have h1 := hmp.quasiMeasurePreserving.ae (Lp.coeFn_add f g)
    filter_upwards [h1] with v hv
    simpa only [he_eq, Pi.add_apply] using hv
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (f + g), Lp.coeFn_add (permL2 σ f) (permL2 σ g),
    permL2_ae_eq σ f, permL2_ae_eq σ g, hadd_comp] with v h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4, h5]

lemma permL2_smul {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℝ) (f : L2Simplex m) :
    permL2 σ (c • f) = c • permL2 σ f := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := fun v => by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' simplex m = simplex m := by
    ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
  have hmp : MeasurePreserving e (μSimplex m) (μSimplex m) := by
    have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet m)
    rwa [hpre] at h
  have hsm_comp : ∀ᵐ v ∂(μSimplex m), ((c • f : L2Simplex m) : (Fin m → ℝ) → ℝ) (v ∘ σ) =
      c * (f : (Fin m → ℝ) → ℝ) (v ∘ σ) := by
    have h1 := hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
    filter_upwards [h1] with v hv
    simpa only [he_eq, Pi.smul_apply, smul_eq_mul] using hv
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (c • f), Lp.coeFn_smul c (permL2 σ f),
    permL2_ae_eq σ f, hsm_comp] with v h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

lemma permL2_sub {m : ℕ} (σ : Equiv.Perm (Fin m)) (f g : L2Simplex m) :
    permL2 σ (f - g) = permL2 σ f - permL2 σ g := by
  rw [sub_eq_add_neg, permL2_add, ← neg_one_smul ℝ g, permL2_smul, neg_one_smul, ← sub_eq_add_neg]

lemma permL2_symm_apply {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : L2Simplex m) :
    permL2 σ (permL2 σ.symm f) = f := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := fun v => by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' simplex m = simplex m := by
    ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
  have hmp : MeasurePreserving e (μSimplex m) (μSimplex m) := by
    have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet m)
    rwa [hpre] at h
  have hcomp : ∀ᵐ v ∂(μSimplex m), (permL2 σ.symm f : (Fin m → ℝ) → ℝ) (v ∘ σ) =
      (f : (Fin m → ℝ) → ℝ) v := by
    have h1 := hmp.quasiMeasurePreserving.ae (permL2_ae_eq σ.symm f)
    filter_upwards [h1] with v hv
    have hcomp_id : (v ∘ σ) ∘ σ.symm = v := by ext i; simp
    simpa only [he_eq, hcomp_id] using hv
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (permL2 σ.symm f), hcomp] with v h1 h2
  rw [h1, h2]

lemma permL2_inner {m : ℕ} (σ : Equiv.Perm (Fin m)) (f g : L2Simplex m) :
    ⟪permL2 σ f, permL2 σ g⟫ = ⟪f, g⟫ := by
  have h1 := permL2_norm σ (f + g)
  have h2 := permL2_norm σ f
  have h3 := permL2_norm σ g
  rw [permL2_add] at h1
  have hsq1 : ‖permL2 σ f + permL2 σ g‖ ^ 2 = ‖f + g‖ ^ 2 := by rw [h1]
  rw [norm_add_sq_real, norm_add_sq_real, h2, h3] at hsq1
  linarith

lemma A_op_permL2 {n : ℕ} (i : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (f : L2Simplex (n + 1)) :
    A_op i (permL2 σ f) = permL2 σ (A_op (σ.symm i) f) := by
  -- Prove by polarization against all `permL2 σ g` (which range over all of `L2Simplex (n + 1)`)!
  have hquad : ∀ h : L2Simplex (n + 1), ⟪permL2 σ h, A_op i (permL2 σ h)⟫ = ⟪h, A_op (σ.symm i) h⟫ := fun h => by
    rw [inner_A_op_self, inner_A_op_self, J_func_permL2]
  have hbil : ∀ g : L2Simplex (n + 1), ⟪permL2 σ g, A_op i (permL2 σ f)⟫ = ⟪g, A_op (σ.symm i) f⟫ := fun g => by
    have hfg := hquad (f + g)
    have hf := hquad f
    have hg := hquad g
    rw [permL2_add, map_add, inner_add_left, inner_add_right, inner_add_right,
      map_add, inner_add_left, inner_add_right, inner_add_right] at hfg
    have hs1 : ⟪permL2 σ f, A_op i (permL2 σ g)⟫ = ⟪permL2 σ g, A_op i (permL2 σ f)⟫ := by
      have hsym := A_op_isSymmetric i (permL2 σ f) (permL2 σ g)
      change ⟪A_op i (permL2 σ f), permL2 σ g⟫ = ⟪permL2 σ f, A_op i (permL2 σ g)⟫ at hsym
      rw [← hsym, real_inner_comm]
    have hs2 : ⟪f, A_op (σ.symm i) g⟫ = ⟪g, A_op (σ.symm i) f⟫ := by
      have hsym := A_op_isSymmetric (σ.symm i) f g
      change ⟪A_op (σ.symm i) f, g⟫ = ⟪f, A_op (σ.symm i) g⟫ at hsym
      rw [← hsym, real_inner_comm]
    linarith
  have horth : ∀ w : L2Simplex (n + 1), ⟪w, A_op i (permL2 σ f) - permL2 σ (A_op (σ.symm i) f)⟫ = 0 := fun w => by
    have hw : w = permL2 σ (permL2 σ.symm w) := (permL2_symm_apply σ w).symm
    rw [hw, inner_sub_right, hbil (permL2 σ.symm w), permL2_inner, sub_self]
  have h0 := horth (A_op i (permL2 σ f) - permL2 σ (A_op (σ.symm i) f))
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

lemma permL2_sum {m : ℕ} {ι : Type*} (σ : Equiv.Perm (Fin m)) (s : Finset ι) (F : ι → L2Simplex m) :
    permL2 σ (∑ i ∈ s, F i) = ∑ i ∈ s, permL2 σ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : permL2 σ (0 : L2Simplex m) = 0 := by
      have := permL2_smul σ 0 (0 : L2Simplex m)
      simpa using this
    exact h0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, permL2_add, ih]

lemma A_u_permL2 {n : ℕ} (u : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) (f : L2Simplex (n + 1)) :
    A_u u (permL2 σ f) = permL2 σ (A_u (u ∘ σ) f) := by
  simp only [A_u, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  rw [permL2_sum]
  calc ∑ i : Fin (n + 1), u i • A_op i (permL2 σ f)
      = ∑ i : Fin (n + 1), permL2 σ (u i • A_op (σ.symm i) f) := by
          refine Finset.sum_congr rfl fun i _ => by rw [A_op_permL2, permL2_smul]
    _ = ∑ j : Fin (n + 1), permL2 σ (u (σ j) • A_op j f) := by
          refine Fintype.sum_equiv σ.symm _ _ fun i => by simp

lemma weylEssSpectrum_A_u_perm {n : ℕ} (u : Fin (n + 1) → ℝ) (σ : Equiv.Perm (Fin (n + 1))) :
    weylEssSpectrum (A_u (u ∘ σ)) = weylEssSpectrum (A_u u) := by
  ext t
  constructor
  · rintro ⟨f, hf_norm, hf_weak, hf_app⟩
    refine ⟨fun k => permL2 σ (f k), fun k => by rw [permL2_norm, hf_norm k], fun ψ => ?_, ?_⟩
    · have h1 : ∀ k, ⟪permL2 σ (f k), ψ⟫ = ⟪f k, permL2 σ.symm ψ⟫ := fun k => by
        conv_lhs => rw [← permL2_symm_apply σ ψ]
        exact permL2_inner σ (f k) (permL2 σ.symm ψ)
      simp_rw [h1]
      exact hf_weak (permL2 σ.symm ψ)
    · have h1 : ∀ k, ‖A_u u (permL2 σ (f k)) - t • permL2 σ (f k)‖ =
          ‖A_u (u ∘ σ) (f k) - t • f k‖ := fun k => by
        rw [A_u_permL2, ← permL2_smul, ← permL2_sub, permL2_norm]
      simp_rw [h1]
      exact hf_app
  · rintro ⟨f, hf_norm, hf_weak, hf_app⟩
    refine ⟨fun k => permL2 σ.symm (f k), fun k => by rw [permL2_norm, hf_norm k], fun ψ => ?_, ?_⟩
    · have h1 : ∀ k, ⟪permL2 σ.symm (f k), ψ⟫ = ⟪f k, permL2 σ ψ⟫ := fun k => by
        conv_lhs => rw [← permL2_symm_apply σ.symm ψ]
        exact permL2_inner σ.symm (f k) (permL2 σ ψ)
      simp_rw [h1]
      exact hf_weak (permL2 σ ψ)
    · have h1 : ∀ k, ‖A_u (u ∘ σ) (permL2 σ.symm (f k)) - t • permL2 σ.symm (f k)‖ =
          ‖A_u u (f k) - t • f k‖ := fun k => by
        have hcomp : (u ∘ σ) ∘ σ.symm = u := by ext i; simp
        rw [A_u_permL2, hcomp, ← permL2_smul, ← permL2_sub, permL2_norm]
      simp_rw [h1]
      exact hf_app

/-! ### Section 3: Exact Essential Spectrum `σ_ess(A_u) = [0, B(u)]` (Paper I Theorem 1.2(a)) -/

/-- Upper inclusion `weylEssSpectrum (A_u u) ⊆ [0, B_const u]` via compactness of `C_op u N`
and norm bound `‖R_op u N‖ ≤ (n + 2) * B(u)^N`. -/
theorem weylEssSpectrum_A_u_subset {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    weylEssSpectrum (A_u u) ⊆ Icc 0 (B_const u) := by
  intro t ⟨f, hf_norm, hf_weak, hf_app⟩
  have ht_nn : 0 ≤ t := by
    by_contra hneg; push Not at hneg
    have hdiff : Tendsto (fun k => ⟪f k, A_u u (f k) - t • f k⟫) atTop (𝓝 0) := by
      have hbd : ∀ k, |⟪f k, A_u u (f k) - t • f k⟫| ≤ ‖A_u u (f k) - t • f k‖ := fun k => by
        calc |⟪f k, A_u u (f k) - t • f k⟫| ≤ ‖f k‖ * ‖A_u u (f k) - t • f k‖ := abs_real_inner_le_norm _ _
          _ = ‖A_u u (f k) - t • f k‖ := by rw [hf_norm k, one_mul]
      exact tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hbd k) hf_app)
    have hge : ∀ k, -t ≤ ⟪f k, A_u u (f k) - t • f k⟫ := fun k => by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hf_norm k, one_pow, mul_one]
      linarith [inner_A_u_nonneg hu (f k)]
    have hlim_ge := ge_of_tendsto hdiff (Filter.Eventually.of_forall hge)
    linarith
  refine ⟨ht_nn, ?_⟩
  -- For every `N : ℕ`, `t^N ≤ (n + 2) * (B_const u)^N`
  have hpow_le : ∀ N : ℕ, t ^ N ≤ ((n + 2 : ℕ) : ℝ) * (B_const u) ^ N := by
    intro N
    have hC0 : Tendsto (fun k => ‖C_op u N (f k)‖) atTop (𝓝 0) :=
      isCompactOperator_tendsto_zero_of_weak_null (isCompactOperator_C_op u N)
        (fun k => le_of_eq (hf_norm k)) hf_weak
    have hAN0 := approx_eigen_pow_tendsto (A_u u) hf_app N
    have hR_bd : ‖R_op u N‖ ≤ ((n + 2 : ℕ) : ℝ) * (B_const u) ^ N := by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using R_op_norm_le hu N
    have hle_k : ∀ k, t ^ N ≤ ((n + 2 : ℕ) : ℝ) * (B_const u) ^ N +
        ‖C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖ := fun k => by
      have hsplit : (t ^ N) • f k = (R_op u N (f k) + C_op u N (f k)) - (((A_u u) ^ N) (f k) - (t ^ N) • f k) := by
        have hCR : ((A_u u) ^ N) (f k) = C_op u N (f k) + R_op u N (f k) := by
          rw [A_u_pow_eq_C_add_R]; rfl
        rw [hCR]; abel
      have htN_norm : ‖(t ^ N) • f k‖ = t ^ N := by
        rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_nn N), hf_norm k, mul_one]
      calc t ^ N = ‖(t ^ N) • f k‖ := htN_norm.symm
        _ = ‖(R_op u N (f k) + C_op u N (f k)) - (((A_u u) ^ N) (f k) - (t ^ N) • f k)‖ := congrArg norm hsplit
        _ ≤ ‖R_op u N (f k) + C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖ := norm_sub_le _ _
        _ ≤ ‖R_op u N (f k)‖ + ‖C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖R_op u N‖ * ‖f k‖ + ‖C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖ :=
            add_le_add (add_le_add (ContinuousLinearMap.le_opNorm (R_op u N) (f k)) le_rfl) le_rfl
        _ ≤ ((n + 2 : ℕ) : ℝ) * (B_const u) ^ N + ‖C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖ := by
            rw [hf_norm k, mul_one]; linarith
    have hlim : Tendsto (fun k => ((n + 2 : ℕ) : ℝ) * (B_const u) ^ N +
        ‖C_op u N (f k)‖ + ‖((A_u u) ^ N) (f k) - (t ^ N) • f k‖) atTop
        (𝓝 (((n + 2 : ℕ) : ℝ) * (B_const u) ^ N)) := by
      simpa only [add_zero] using ((tendsto_const_nhds.add hC0).add hAN0)
    exact ge_of_tendsto hlim (Filter.Eventually.of_forall hle_k)
  by_contra hgt; push Not at hgt
  have ht_pos : 0 < t := lt_of_le_of_lt (B_const_nonneg u) hgt
  have hq_nn : 0 ≤ B_const u / t := div_nonneg (B_const_nonneg u) (le_of_lt ht_pos)
  have hq_lt1 : B_const u / t < 1 := (div_lt_one ht_pos).mpr hgt
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
  have hden_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hmem := hlim (Iio_mem_nhds (show (0 : ℝ) < 1 / ((n + 2 : ℕ) : ℝ) by positivity))
  rw [Filter.mem_map, Filter.mem_atTop_sets] at hmem
  obtain ⟨N, hN⟩ := hmem
  have hlt1 : (B_const u / t) ^ N < 1 / ((n + 2 : ℕ) : ℝ) := hN N le_rfl
  rw [div_pow, div_lt_div_iff₀ (pow_pos ht_pos N) hden_pos, one_mul] at hlt1
  linarith [hpow_le N]

/-- Lower inclusion on the open interval `(0, M(w))` for a snoc weight `Fin.snoc w b`
via explicit shrinking coordinate-slice Weyl sequences built from the continuous maximizer of `w`. -/
lemma exists_localized_weyl_sequence {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (ht0 : 0 < t) (htM : t < M_var w) :
    ∃ f : ℕ → L2Simplex (n + 2), (∀ k, ‖f k‖ = 1) ∧
      (∀ ψ, Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0)) ∧
      Tendsto (fun k => ‖A_op (Fin.last (n + 1)) (f k)‖) atTop (𝓝 0) ∧
      Tendsto (fun k => ‖A_u (Fin.snoc w b) (f k) - t • f k‖) atTop (𝓝 0) := by
  -- Step 1: Normalized continuous eigenfunction `gC ∈ C(Δ_{n+1})` for `w` with `‖toL2 gC‖ = 1`
  obtain ⟨g0, hg0_pos, hg0_eig_C, _, hg0_ne, _⟩ := maximizer_continuous_pos_lipschitz n w hw
  have hnorm_pos : 0 < ‖toL2 g0‖ := norm_pos_iff.mpr hg0_ne
  let gC : CSimplex (n + 1) := (‖toL2 g0‖)⁻¹ • g0
  have hgC_nn : ∀ y : simplex (n + 1), 0 ≤ gC y := fun y =>
    mul_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos)) (le_of_lt (hg0_pos y))
  have hgC_norm : ‖toL2 gC‖ = 1 := by
    simp only [gC, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hnorm_pos))]
    exact inv_mul_cancel₀ (ne_of_gt hnorm_pos)
  have hgC_eig_C : A_u_C w gC = M_var w • gC := by
    change A_u_C w ((‖toL2 g0‖)⁻¹ • g0) = M_var w • ((‖toL2 g0‖)⁻¹ • g0)
    rw [map_smul, hg0_eig_C, smul_comm]
  have hMw_pos : 0 < M_var w := lt_trans ht0 htM
  -- Step 2: Shrinking intervals `I_k = [z₀ - r_k, z₀ + r_k] ⊆ (0, 1)` around `z₀ = 1 - t / M(w)`
  let z₀ : ℝ := 1 - t / M_var w
  have hz₀_pos : 0 < z₀ := sub_pos.mpr ((div_lt_one hMw_pos).mpr htM)
  have hz₀_lt1 : z₀ < 1 := by simp only [z₀]; linarith [div_pos ht0 hMw_pos]
  let δ : ℝ := min (z₀ / 2) ((1 - z₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hz₀_pos) (half_pos (sub_pos.mpr hz₀_lt1))
  let r : ℕ → ℝ := fun k => δ / ((k : ℝ) + 1)
  have hr_pos : ∀ k, 0 < r k := fun k => by positivity
  have hr_le_δ : ∀ k, r k ≤ δ := fun k => by
    simp only [r]; exact div_le_self (le_of_lt hδ_pos) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  let Ik : ℕ → Set ℝ := fun k => Icc (z₀ - r k) (z₀ + r k)
  have hIk_sub : ∀ k, Ik k ⊆ Ioo (0 : ℝ) 1 := fun k z hz => by
    have h1 : r k ≤ z₀ / 2 := le_trans (hr_le_δ k) (min_le_left _ _)
    have h2 : r k ≤ (1 - z₀) / 2 := le_trans (hr_le_δ k) (min_le_right _ _)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hIk_vol : ∀ k, volume (Ik k) = ENNReal.ofReal (2 * r k) := fun k => by
    simp only [Ik, Real.volume_Icc]; congr 1; ring
  -- Useful coordinate equivalence splitting off the last coordinate `Fin.last (n + 1)`
  let eL := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
  have hmp_eL : MeasurePreserving eL volume volume :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))
  have hmp_eL_symm : MeasurePreserving eL.symm volume volume := hmp_eL.symm
  have heL_symm_mem : ∀ (z : ℝ) (y : Fin (n + 1) → ℝ),
      eL.symm (z, y) ∈ simplex (n + 2) ↔ y ∈ simplex (n + 1) ∧ 0 ≤ z ∧ z ≤ 1 - ∑ j, y j := by
    intro z y
    change (Fin.last (n + 1)).insertNth z y ∈ simplex (n + 2) ↔ _
    exact mem_simplex_insertNth (Fin.last (n + 1)) z y
  have heL_symm_mem_scale : ∀ {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) (y : Fin (n + 1) → ℝ),
      eL.symm (z, y) ∈ simplex (n + 2) ↔ (1 - z)⁻¹ • y ∈ simplex (n + 1) := by
    intro z hz y
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    rw [heL_symm_mem]
    conv_rhs => rw [← mem_scaledSimplex_smul h1z, smul_inv_smul₀ (ne_of_gt h1z)]
    constructor
    · rintro ⟨hy, _, hle⟩; exact ⟨hy.1, by linarith⟩
    · rintro ⟨hy0, hsum⟩; exact ⟨⟨hy0, by linarith [hz.1]⟩, le_of_lt hz.1, by linarith⟩
  -- Step 3: Define the raw slice function `φ k : (Fin (n + 2) → ℝ) → ℝ`
  let φ : ℕ → (Fin (n + 2) → ℝ) → ℝ := fun k x =>
    let z := x (Fin.last (n + 1))
    if z ∈ Ik k then
      (2 * r k) ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-((n + 1 : ℝ) / 2)) *
        extSimplex gC ((1 - z)⁻¹ • fun j : Fin (n + 1) => x j.castSucc)
    else 0
  have hφ_supp : ∀ k x, x ∉ simplex (n + 2) → φ k x = 0 := by
    intro k x hx
    simp only [φ]
    split_ifs with hz
    · have hz_ioo := hIk_sub k hz
      have hx_eq : eL.symm (x (Fin.last (n + 1)), fun j : Fin (n + 1) => x j.castSucc) = x := by
        ext i; refine Fin.lastCases ?_ ?_ i
        · simp [eL, MeasurableEquiv.piFinSuccAbove]
        · intro j; simp [eL, MeasurableEquiv.piFinSuccAbove]
      have hnot : (1 - x (Fin.last (n + 1)))⁻¹ • (fun j : Fin (n + 1) => x j.castSucc) ∉ simplex (n + 1) := by
        intro hmem; apply hx; rw [← hx_eq]; exact (heL_symm_mem_scale hz_ioo _).mpr hmem
      rw [extSimplex_of_notMem gC hnot, mul_zero]
    · rfl
  have hφ_onSimplex : ∀ k, onSimplex (n + 2) (φ k) = φ k := fun k => by
    ext x; by_cases hx : x ∈ simplex (n + 2)
    · rw [onSimplex, Set.indicator_of_mem hx]
    · rw [onSimplex, Set.indicator_of_notMem hx, hφ_supp k x hx]
  -- Continuity on the closed set `S_k := {x ∈ simplex (n+2) | x (last) ∈ Ik k}` gives `MemLp 2`!
  have hφ_memLp : ∀ k, MemLp (φ k) 2 (μSimplex (n + 2)) := by
    intro k
    let Sk : Set (Fin (n + 2) → ℝ) := {x | x ∈ simplex (n + 2) ∧ x (Fin.last (n + 1)) ∈ Ik k}
    have hSk_meas : MeasurableSet Sk :=
      (simplex_measurableSet (n + 2)).inter (measurableSet_Icc.preimage (continuous_apply _).measurable)
    have hφ_ind : φ k = Sk.indicator (φ k) := by
      ext x; by_cases hx : x ∈ Sk
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        by_cases hsm : x ∈ simplex (n + 2)
        · have hz : x (Fin.last (n + 1)) ∉ Ik k := fun hz => hx ⟨hsm, hz⟩
          simp only [φ, hz, ↓reduceIte]
        · exact hφ_supp k x hsm
    have hcont_on : ContinuousOn (φ k) Sk := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h1z_ne : ∀ x : Sk, 1 - x.1 (Fin.last (n + 1)) ≠ 0 := fun x =>
        ne_of_gt (sub_pos.mpr (hIk_sub k x.2.2).2)
      have hmap_pt : Continuous (fun x : Sk =>
          (1 - x.1 (Fin.last (n + 1)))⁻¹ • fun j : Fin (n + 1) => x.1 j.castSucc) := by
        have hinv_cont : Continuous (fun x : Sk => (1 - x.1 (Fin.last (n + 1)))⁻¹) :=
          Continuous.inv₀ (continuous_const.sub ((continuous_apply (Fin.last (n + 1))).comp
            (continuous_subtype_val : Continuous (fun x : Sk => x.1)))) h1z_ne
        exact hinv_cont.smul
          (continuous_pi fun j : Fin (n + 1) =>
            (continuous_apply j.castSucc).comp (continuous_subtype_val : Continuous (fun x : Sk => x.1)))
      have hmem_pt : ∀ x : Sk, (1 - x.1 (Fin.last (n + 1)))⁻¹ • (fun j : Fin (n + 1) => x.1 j.castSucc) ∈ simplex (n + 1) := by
        intro x
        have hx_eq : eL.symm (x.1 (Fin.last (n + 1)), fun j : Fin (n + 1) => x.1 j.castSucc) = x.1 := by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp [eL, MeasurableEquiv.piFinSuccAbove]
          · intro j; simp [eL, MeasurableEquiv.piFinSuccAbove]
        exact (heL_symm_mem_scale (hIk_sub k x.2.2) _).mp (by rw [hx_eq]; exact x.2.1)
      have hcomp : Continuous (fun x : Sk =>
          (2 * r k) ^ (-(1 / 2 : ℝ)) * (1 - x.1 (Fin.last (n + 1))) ^ (-((n + 1 : ℝ) / 2)) *
            gC ⟨(1 - x.1 (Fin.last (n + 1)))⁻¹ • fun j : Fin (n + 1) => x.1 j.castSucc, hmem_pt x⟩) := by
        refine (continuous_const.mul ?_).mul (gC.continuous.comp (hmap_pt.subtype_mk hmem_pt))
        exact Continuous.rpow_const (continuous_const.sub ((continuous_apply _).comp continuous_subtype_val))
          (fun x => Or.inl (h1z_ne x))
      exact hcomp.congr fun x => by
        change _ = φ k x.1
        simp only [φ, x.2.2, ↓reduceIte, extSimplex_of_mem gC (hmem_pt x)]
    have haesm : AEStronglyMeasurable (φ k) (μSimplex (n + 2)) := by
      rw [hφ_ind]
      exact ((aestronglyMeasurable_indicator_iff hSk_meas).mpr
        (hcont_on.aestronglyMeasurable hSk_meas)).mono_measure Measure.restrict_le_self
    let Mbd : ℝ := (2 * r k) ^ (-(1 / 2 : ℝ)) * ((1 - z₀) / 2) ^ (-((n + 1 : ℝ) / 2)) * ‖gC‖
    have hbd_pt : ∀ x, |φ k x| ≤ Mbd := fun x => by
      simp only [φ]
      split_ifs with hz
      · have h1z_ge : (1 - z₀) / 2 ≤ 1 - x (Fin.last (n + 1)) := by
          have := le_trans (hr_le_δ k) (min_le_right _ _); linarith [hz.2]
        have h1z_pos : 0 < (1 - z₀) / 2 := half_pos (sub_pos.mpr hz₀_lt1)
        have hpow_le : (1 - x (Fin.last (n + 1))) ^ (-((n + 1 : ℝ) / 2)) ≤
            ((1 - z₀) / 2) ^ (-((n + 1 : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_nonpos h1z_pos h1z_ge (by linarith [Nat.cast_nonneg (α := ℝ) n])
        have h1 : 0 ≤ (2 * r k) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith [hr_pos k]) _
        have h2 : 0 ≤ (1 - x (Fin.last (n + 1))) ^ (-((n + 1 : ℝ) / 2)) :=
          Real.rpow_nonneg (by linarith) _
        rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le h1) (extSimplex_abs_le gC _)
          (abs_nonneg _) (mul_nonneg h1 (Real.rpow_nonneg (le_of_lt h1z_pos) _))
      · rw [abs_zero]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr_pos k]) _)
          (Real.rpow_nonneg (le_of_lt (half_pos (sub_pos.mpr hz₀_lt1))) _)) (norm_nonneg gC)
    rw [MeasureTheory.memLp_two_iff_integrable_sq haesm]
    refine (integrableOn_const (by simp [ne_of_lt (volume_simplex_lt_top (n + 2))]) (C := Mbd ^ 2)).mono'
      (haesm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := mul_self_le_mul_self (abs_nonneg _) (hbd_pt x)
    simpa only [← sq, sq_abs] using h1
  let f : ℕ → L2Simplex (n + 2) := fun k => (hφ_memLp k).toLp (φ k)
  have hf_ae : ∀ k, (f k : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)] φ k :=
    fun k => MemLp.coeFn_toLp (hφ_memLp k)
  have hf_onSimplex_ae : ∀ k, onSimplex (n + 2) (f k) =ᵐ[volume] φ k := fun k => by
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp (hf_ae k)
    filter_upwards [h1] with x hx
    by_cases hsm : x ∈ simplex (n + 2)
    · rw [onSimplex, Set.indicator_of_mem hsm, hx hsm]
    · rw [onSimplex, Set.indicator_of_notMem hsm, hφ_supp k x hsm]
  -- Step 4: Prove `‖f k‖ = 1` by Fubini + `(1 - z)` rescaling!
  have hf_norm : ∀ k, ‖f k‖ = 1 := by
    intro k
    have hsq : ‖f k‖ ^ 2 = 1 := by
      rw [← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      rw [integral_congr_ae (by filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx])]
      have hint_sq : Integrable (fun x : Fin (n + 2) → ℝ => (φ k x) ^ 2) volume := by
        refine (L2Simplex.integrable_sq_onSimplex (f k)).congr ?_
        filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx]
      have hprod_int : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (φ k (eL.symm p)) ^ 2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_eL_symm.integrable_comp_emb eL.symm.measurableEmbedding).mpr hint_sq
      rw [← hmp_eL_symm.integral_comp' (g := fun x => (φ k x) ^ 2),
        Measure.volume_eq_prod, integral_prod _ hprod_int]
      have hinner : ∀ z : ℝ, (∫ y : Fin (n + 1) → ℝ, (φ k (eL.symm (z, y))) ^ 2) =
          (Ik k).indicator (fun _ => (2 * r k)⁻¹) z := by
        intro z
        have heL_last : ∀ y : Fin (n + 1) → ℝ, (eL.symm (z, y)) (Fin.last (n + 1)) = z := fun y => by
          simp [eL, MeasurableEquiv.piFinSuccAbove]
        have heL_init : ∀ y : Fin (n + 1) → ℝ, (fun j : Fin (n + 1) => (eL.symm (z, y)) j.castSucc) = y := fun y => by
          ext j; simp [eL, MeasurableEquiv.piFinSuccAbove]
        by_cases hz : z ∈ Ik k
        · rw [Set.indicator_of_mem hz]
          have h1z : 0 < 1 - z := sub_pos.mpr (hIk_sub k hz).2
          have h2r : 0 < 2 * r k := by linarith [hr_pos k]
          have hpt : ∀ y : Fin (n + 1) → ℝ, (φ k (eL.symm (z, y))) ^ 2 =
              ((2 * r k)⁻¹ * (1 - z) ^ (-((n + 1 : ℕ) : ℝ))) * (extSimplex gC ((1 - z)⁻¹ • y)) ^ 2 := fun y => by
            simp only [φ, heL_last, heL_init, hz, ↓reduceIte, mul_pow]
            have hpow1 : ((2 * r k) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * r k)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h2r)]
              have hexp : -(1 / 2 : ℝ) * (2 : ℕ) = (-1 : ℝ) := by norm_num
              rw [hexp, Real.rpow_neg_one]
            have hpow2 : ((1 - z) ^ (-((n + 1 : ℝ) / 2))) ^ 2 = (1 - z) ^ (-((n + 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1z)]
              congr 1; push_cast; ring
            rw [hpow1, hpow2]
          simp_rw [hpt]
          rw [integral_const_mul]
          have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
            (fun y : Fin (n + 1) → ℝ => (extSimplex gC y) ^ 2) (le_of_lt h1z)
          have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
          rw [hfin, smul_eq_mul] at hscale
          rw [hscale]
          have hgC_I : ∫ y : Fin (n + 1) → ℝ, (extSimplex gC y) ^ 2 = 1 := by
            have h1 : (fun y => (onSimplex (n + 1) (toL2 gC) y) ^ 2) =ᵐ[volume] fun y => (extSimplex gC y) ^ 2 := by
              have hae := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp (toL2_ae_eq gC)
              filter_upwards [hae] with y hy
              by_cases hsm : y ∈ simplex (n + 1)
              · rw [onSimplex, Set.indicator_of_mem hsm, hy hsm]
              · rw [onSimplex, Set.indicator_of_notMem hsm, extSimplex_of_notMem gC hsm]
            rw [← integral_congr_ae h1]
            change I_func (n + 1) (toL2 gC) = 1
            rw [L2Simplex.I_func_eq_norm_sq, hgC_norm, one_pow]
          rw [hgC_I, mul_one, ← Real.rpow_natCast (1 - z) (n + 1), mul_assoc,
            ← Real.rpow_add h1z, neg_add_cancel, Real.rpow_zero, mul_one]
        · rw [Set.indicator_of_notMem hz]
          have h0 : (fun y : Fin (n + 1) → ℝ => (φ k (eL.symm (z, y))) ^ 2) = fun _ => 0 := by
            ext y; simp [φ, heL_last, hz]
          rw [h0, integral_zero]
      simp_rw [hinner]
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
        hIk_vol k, ENNReal.toReal_ofReal (by linarith [hr_pos k])]
      exact mul_inv_cancel₀ (by linarith [hr_pos k])
    nlinarith [norm_nonneg (f k)]
  -- Step 5: Prove weak convergence `f k ⇀ 0` via Cauchy–Schwarz + Dominated Convergence!
  have hf_weak : ∀ ψ : L2Simplex (n + 2), Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0) := by
    intro ψ
    have hzero_slice : volume {x : Fin (n + 2) → ℝ | x (Fin.last (n + 1)) = z₀} = 0 := by
      have hpre : eL ⁻¹' ({z₀} ×ˢ Set.univ) = {x : Fin (n + 2) → ℝ | x (Fin.last (n + 1)) = z₀} := by
        ext x; simp [eL, MeasurableEquiv.piFinSuccAbove]
      rw [← hpre, hmp_eL.measure_preimage_emb eL.measurableEmbedding, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hae_ne : ∀ᵐ x : Fin (n + 2) → ℝ ∂volume, x (Fin.last (n + 1)) ≠ z₀ := by
      rw [ae_iff]
      have heq : {x : Fin (n + 2) → ℝ | ¬ x (Fin.last (n + 1)) ≠ z₀} =
          {x : Fin (n + 2) → ℝ | x (Fin.last (n + 1)) = z₀} := by ext x; simp
      rw [heq]; exact hzero_slice
    let F : ℕ → (Fin (n + 2) → ℝ) → ℝ := fun k x =>
      if x (Fin.last (n + 1)) ∈ Ik k then (onSimplex (n + 2) ψ x) ^ 2 else 0
    have hF_lim : Tendsto (fun k => ∫ x : Fin (n + 2) → ℝ, F k x) atTop (𝓝 0) := by
      have hmeas : ∀ k, AEStronglyMeasurable (F k) volume := fun k => by
        have heq : F k = {x : Fin (n + 2) → ℝ | x (Fin.last (n + 1)) ∈ Ik k}.indicator
            (fun x => (onSimplex (n + 2) ψ x) ^ 2) := by
          ext x; by_cases h : x (Fin.last (n + 1)) ∈ Ik k <;> simp [F, h]
        rw [heq]
        exact (L2Simplex.integrable_sq_onSimplex ψ).aestronglyMeasurable.indicator
          (measurableSet_Icc.preimage (continuous_apply _).measurable)
      have hdom : ∀ k, ∀ᵐ x ∂volume, ‖F k x‖ ≤ (onSimplex (n + 2) ψ x) ^ 2 := fun k =>
        Filter.Eventually.of_forall fun x => by
          simp only [F]; split_ifs
          · rw [Real.norm_of_nonneg (sq_nonneg _)]
          · rw [norm_zero]; exact sq_nonneg _
      have hpt0 : ∀ᵐ x ∂volume, Tendsto (fun k => F k x) atTop (𝓝 0) := by
        filter_upwards [hae_ne] with x hx
        have hpos : 0 < |x (Fin.last (n + 1)) - z₀| := abs_pos.mpr (sub_ne_zero.mpr hx)
        obtain ⟨N, hN⟩ := exists_nat_gt (δ / |x (Fin.last (n + 1)) - z₀|)
        refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
        have hr_lt : r k < |x (Fin.last (n + 1)) - z₀| := by
          simp only [r]
          have h1 : δ / |x (Fin.last (n + 1)) - z₀| < (k : ℝ) + 1 := by
            have hcast : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            linarith
          have h2 := (div_lt_iff₀ hpos).mp h1
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
          linarith
        have hnot : x (Fin.last (n + 1)) ∉ Ik k := fun hm => by
          have habs : |x (Fin.last (n + 1)) - z₀| ≤ r k := abs_le.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩
          linarith
        simp [F, hnot]
      have h := MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => (onSimplex (n + 2) ψ x) ^ 2)
        hmeas (L2Simplex.integrable_sq_onSimplex ψ) hdom hpt0
      simpa only [integral_zero] using h
    have hcs_bd : ∀ k, |⟪f k, ψ⟫| ≤ Real.sqrt (∫ x : Fin (n + 2) → ℝ, F k x) := by
      intro k
      rw [L2Simplex.inner_eq_integral_onSimplex]
      let u_k : (Fin (n + 2) → ℝ) → ℝ := fun x => φ k x
      let v_k : (Fin (n + 2) → ℝ) → ℝ := fun x => if x (Fin.last (n + 1)) ∈ Ik k then onSimplex (n + 2) ψ x else 0
      have heq_uv : (fun x => onSimplex (n + 2) (f k) x * onSimplex (n + 2) ψ x) =ᵐ[volume]
          fun x => u_k x * v_k x := by
        filter_upwards [hf_onSimplex_ae k] with x hx
        rw [hx]
        by_cases hz : x (Fin.last (n + 1)) ∈ Ik k
        · simp [u_k, v_k, hz]
        · simp [u_k, v_k, φ, hz]
      have hu2 : Integrable (fun x => (u_k x) ^ 2) volume :=
        (L2Simplex.integrable_sq_onSimplex (f k)).congr (by filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx])
      have hv2_eq : (fun x => (v_k x) ^ 2) = F k := by
        ext x; by_cases hz : x (Fin.last (n + 1)) ∈ Ik k <;> simp [v_k, F, hz]
      have hv2 : Integrable (fun x => (v_k x) ^ 2) volume := by
        rw [hv2_eq]
        have heq : F k = {x : Fin (n + 2) → ℝ | x (Fin.last (n + 1)) ∈ Ik k}.indicator
            (fun x => (onSimplex (n + 2) ψ x) ^ 2) := by
          ext x; by_cases h : x (Fin.last (n + 1)) ∈ Ik k <;> simp [F, h]
        rw [heq]
        exact (L2Simplex.integrable_sq_onSimplex ψ).indicator
          (measurableSet_Icc.preimage (continuous_apply _).measurable)
      have huv : Integrable (fun x => u_k x * v_k x) volume := by
        have hfg : Integrable (fun x => onSimplex (n + 2) (f k) x * onSimplex (n + 2) ψ x) volume := by
          have hprod := (Lp.memLp (f k)).integrable_mul (Lp.memLp ψ)
          have heq : (fun x => onSimplex (n + 2) (f k) x * onSimplex (n + 2) ψ x) =
              (simplex (n + 2)).indicator (fun x => (f k : (Fin (n + 2) → ℝ) → ℝ) x * (ψ : (Fin (n + 2) → ℝ) → ℝ) x) := by
            ext x; by_cases h : x ∈ simplex (n + 2) <;> simp [onSimplex, h]
          rw [heq]
          exact (integrable_indicator_iff (simplex_measurableSet (n + 2))).mpr hprod
        exact hfg.congr heq_uv
      rw [integral_congr_ae heq_uv]
      have hcs := bochner_L2_cauchy_schwarz hu2 hv2 huv
      have hu2_val : ∫ x, (u_k x) ^ 2 = 1 := by
        have h1 : (fun x => (onSimplex (n + 2) (f k) x) ^ 2) =ᵐ[volume] fun x => (u_k x) ^ 2 := by
          filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx]
        rw [← integral_congr_ae h1]
        change I_func (n + 2) (f k) = 1
        rw [L2Simplex.I_func_eq_norm_sq, hf_norm k, one_pow]
      rw [hu2_val, Real.sqrt_one, one_mul, hv2_eq] at hcs
      exact hcs
    have hsqrt0 : Tendsto (fun k => Real.sqrt (∫ x : Fin (n + 2) → ℝ, F k x)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp hF_lim
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun k => by simpa [Real.norm_eq_abs] using hcs_bd k) hsqrt0)
  -- Step 6: Prove `‖A_u (snoc w b) (f k) - t • f k‖ → 0`!
  -- Split `A_u (snoc w b) = T0 + b • A_op (Fin.last (n + 1))`
  let T0 : L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2) := ∑ j : Fin (n + 1), w j • A_op j.castSucc
  have hA_split : A_u (Fin.snoc (α := fun _ => ℝ) w b) = T0 + b • A_op (Fin.last (n + 1)) := by
    apply ContinuousLinearMap.ext; intro h
    simp only [A_u, T0, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  -- Part 6a: `‖T0 (f k) - t • f k‖ ≤ M_var w * r k` via exact slicewise eigen-equation!
  have hT0_bd : ∀ k, ‖T0 (f k) - t • f k‖ ≤ M_var w * r k := by
    intro k
    -- Pointwise computation of `A_raw j.castSucc (φ k) x` for `x ∈ simplex (n + 2)`!
    have hA_raw_pt : ∀ (j : Fin (n + 1)) (x : Fin (n + 2) → ℝ), x ∈ simplex (n + 2) →
        A_raw j.castSucc (φ k) x =
          if x (Fin.last (n + 1)) ∈ Ik k then
            (2 * r k) ^ (-(1 / 2 : ℝ)) * (1 - x (Fin.last (n + 1))) ^ (-((n + 1 : ℝ) / 2)) *
              (1 - x (Fin.last (n + 1))) *
              A_raw j (extSimplex gC) ((1 - x (Fin.last (n + 1)))⁻¹ • fun q : Fin (n + 1) => x q.castSucc)
          else 0 := by
      intro j x hx
      unfold A_raw T_op
      rw [hφ_onSimplex k]
      set z : ℝ := x (Fin.last (n + 1))
      have hlast_ins : ∀ s : ℝ, (j.castSucc.insertNth (α := fun _ => ℝ) s (fun q => x (j.castSucc.succAbove q)))
          (Fin.last (n + 1)) = z := fun s => by
        have hupd : j.castSucc.insertNth (α := fun _ => ℝ) s (fun q => x (j.castSucc.succAbove q)) =
            Function.update x j.castSucc s := by
          ext i; refine j.castSucc.succAboveCases ?_ ?_ i
          · simp
          · intro q; simp [Fin.succAbove_ne]
        rw [hupd, Function.update_of_ne (Fin.castSucc_lt_last j).ne']
      by_cases hz : z ∈ Ik k
      · simp only [hz, ↓reduceIte]
        have h1z : 0 < 1 - z := sub_pos.mpr (hIk_sub k hz).2
        let y : Fin (n + 1) → ℝ := fun q => x q.castSucc
        let v : Fin (n + 1) → ℝ := (1 - z)⁻¹ • y
        have hvec_eq : ∀ s : ℝ,
            (1 - z)⁻¹ • (fun q : Fin (n + 1) =>
              (j.castSucc.insertNth (α := fun _ => ℝ) s (fun p => x (j.castSucc.succAbove p))) q.castSucc) =
            j.insertNth ((1 - z)⁻¹ * s) (fun p => v (j.succAbove p)) := fun s => by
          ext q
          have hupd : j.castSucc.insertNth (α := fun _ => ℝ) s (fun p => x (j.castSucc.succAbove p)) =
              Function.update x j.castSucc s := by
            ext i; refine j.castSucc.succAboveCases ?_ ?_ i
            · simp
            · intro p; simp [Fin.succAbove_ne]
          rw [hupd]
          refine j.succAboveCases ?_ ?_ q
          · simp [Function.update]
          · intro p
            simp [Function.update, v, y]
        have hpt : ∀ s : ℝ, φ k (j.castSucc.insertNth s (fun p => x (j.castSucc.succAbove p))) =
            ((2 * r k) ^ (-(1 / 2 : ℝ)) * (1 - z) ^ (-((n + 1 : ℝ) / 2))) *
              onSimplex (n + 1) (extSimplex gC) (j.insertNth ((1 - z)⁻¹ * s) (fun p => v (j.succAbove p))) := fun s => by
          rw [onSimplex_extSimplex]
          simp only [φ, hlast_ins s, hz, ↓reduceIte, hvec_eq s]
        simp_rw [hpt]
        rw [integral_const_mul]
        have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
          (fun s : ℝ => onSimplex (n + 1) (extSimplex gC) (j.insertNth s (fun p => v (j.succAbove p))))
          (le_of_lt h1z)
        simp only [Module.finrank_self, pow_one, smul_eq_mul] at hscale
        rw [hscale]
        ring
      · simp only [hz, ↓reduceIte]
        have h0 : (fun s : ℝ => φ k (j.castSucc.insertNth s (fun p => x (j.castSucc.succAbove p)))) = fun _ => 0 := by
          ext s; simp only [φ, hlast_ins s, hz, ↓reduceIte]
        rw [h0, integral_zero]
    -- Combine across `j : Fin (n + 1)` to get `(T0 (f k) - t • f k) x = ((1 - z) * M_var w - t) * φ k x` a.e.!
    have hT0_ae : ((T0 (f k) - t • f k : L2Simplex (n + 2)) : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)]
        fun x => ((1 - x (Fin.last (n + 1))) * M_var w - t) * φ k x := by
      have hsum_ae : (T0 (f k) : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)]
          fun x => ∑ j : Fin (n + 1), w j * A_raw j.castSucc (φ k) x := by
        have hterm : ∀ j : Fin (n + 1),
            ((w j • A_op j.castSucc (f k) : L2Simplex (n + 2)) : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)]
            fun x => w j * A_raw j.castSucc (φ k) x := fun j => by
          filter_upwards [Lp.coeFn_smul (w j) (A_op j.castSucc (f k)),
            A_op_ae_eq j.castSucc (f k), A_raw_ae_congr j.castSucc (hf_ae k)] with x h1 h2 h3
          rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]
        have hT0_eq : T0 (f k) = ∑ j : Fin (n + 1), w j • A_op j.castSucc (f k) := by
          simp only [T0, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
        rw [hT0_eq]
        filter_upwards [sum_L2_ae_eq Finset.univ (fun j : Fin (n + 1) => w j • A_op j.castSucc (f k)),
          ae_all_iff.mpr hterm] with x h1 h2
        rw [h1]
        exact Finset.sum_congr rfl fun j _ => h2 j
      filter_upwards [Lp.coeFn_sub (T0 (f k)) (t • f k), hsum_ae,
        Lp.coeFn_smul t (f k), hf_ae k, ae_restrict_mem (simplex_measurableSet (n + 2))] with x hsub hT0 hsm hf hxs
      rw [hsub, Pi.sub_apply, hT0, hsm, Pi.smul_apply, smul_eq_mul, hf]
      by_cases hz : x (Fin.last (n + 1)) ∈ Ik k
      · have hx_eq : eL.symm (x (Fin.last (n + 1)), fun j : Fin (n + 1) => x j.castSucc) = x := by
          ext i; refine Fin.lastCases ?_ ?_ i
          · simp [eL, MeasurableEquiv.piFinSuccAbove]
          · intro j; simp [eL, MeasurableEquiv.piFinSuccAbove]
        have hv_mem : (1 - x (Fin.last (n + 1)))⁻¹ • (fun j : Fin (n + 1) => x j.castSucc) ∈ simplex (n + 1) :=
          (heL_symm_mem_scale (hIk_sub k hz) _).mp (by rwa [hx_eq])
        let vx : simplex (n + 1) := ⟨_, hv_mem⟩
        have heig_pt : ∑ j : Fin (n + 1), w j * A_raw j (extSimplex gC) vx.1 = M_var w * gC vx := by
          have h1 := congrArg (fun h : CSimplex (n + 1) => h vx) hgC_eig_C
          simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply] at h1
          simpa only [A_C_op_apply, smul_eq_mul] using h1
        have hsum_val : ∑ j : Fin (n + 1), w j * A_raw j.castSucc (φ k) x =
            (1 - x (Fin.last (n + 1))) * M_var w * φ k x := by
          have hterms : ∀ j : Fin (n + 1), w j * A_raw j.castSucc (φ k) x =
              ((2 * r k) ^ (-(1 / 2 : ℝ)) * (1 - x (Fin.last (n + 1))) ^ (-((n + 1 : ℝ) / 2)) *
                (1 - x (Fin.last (n + 1)))) * (w j * A_raw j (extSimplex gC) vx.1) := fun j => by
            rw [hA_raw_pt j x hxs]; simp only [hz, ↓reduceIte, vx]; ring
          simp_rw [hterms, ← Finset.mul_sum, heig_pt]
          simp only [φ, hz, ↓reduceIte, extSimplex_of_mem gC hv_mem, vx]
          ring
        rw [hsum_val]; ring
      · have hsum0 : ∑ j : Fin (n + 1), w j * A_raw j.castSucc (φ k) x = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hA_raw_pt j x hxs]; simp [hz]
        rw [hsum0]; simp [φ, hz]
    have habs_le : ∀ᵐ x ∂(μSimplex (n + 2)),
        |((T0 (f k) - t • f k : L2Simplex (n + 2)) : (Fin (n + 2) → ℝ) → ℝ) x| ≤
          ((M_var w * r k) • f k : L2Simplex (n + 2)) x := by
      have hφ_nn : ∀ x, 0 ≤ φ k x := fun x => by
        simp only [φ]; split_ifs with hz
        · have h1z : 0 < 1 - x (Fin.last (n + 1)) := sub_pos.mpr (hIk_sub k hz).2
          have hg_nn : 0 ≤ extSimplex gC ((1 - x (Fin.last (n + 1)))⁻¹ • fun j : Fin (n + 1) => x j.castSucc) := by
            by_cases hm : (1 - x (Fin.last (n + 1)))⁻¹ • (fun j : Fin (n + 1) => x j.castSucc) ∈ simplex (n + 1)
            · rw [extSimplex_of_mem gC hm]; exact hgC_nn _
            · rw [extSimplex_of_notMem gC hm]
          exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [hr_pos k]) _)
            (Real.rpow_nonneg (le_of_lt h1z) _)) hg_nn
        · exact le_rfl
      filter_upwards [hT0_ae, Lp.coeFn_smul (M_var w * r k) (f k), hf_ae k] with x h1 h2 h3
      rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      by_cases hz : x (Fin.last (n + 1)) ∈ Ik k
      · have hdiff : |(1 - x (Fin.last (n + 1))) * M_var w - t| ≤ M_var w * r k := by
          have ht_eq : t = (1 - z₀) * M_var w := by simp only [z₀]; field_simp [ne_of_gt hMw_pos]; ring
          have hfac : (1 - x (Fin.last (n + 1))) * M_var w - t = M_var w * (z₀ - x (Fin.last (n + 1))) := by
            rw [ht_eq]; ring
          rw [hfac, abs_mul, abs_of_pos hMw_pos]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩) (le_of_lt hMw_pos)
        rw [abs_mul, abs_of_nonneg (hφ_nn x)]
        exact mul_le_mul_of_nonneg_right hdiff (hφ_nn x)
      · simp [φ, hz]
    have hnorm := L2Simplex.norm_le_of_abs_le_ae (f := T0 (f k) - t • f k) (g := (M_var w * r k) • f k)
      (by filter_upwards [habs_le] with x hx; exact hx)
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (le_of_lt hMw_pos) (le_of_lt (hr_pos k))),
      hf_norm k, mul_one] at hnorm
    exact hnorm
  -- Part 6b: `‖A_op (Fin.last (n + 1)) (f k)‖ ≤ √(2 * r k)` via Reid's inequality + 1D Cauchy–Schwarz!
  have hAlast_bd : ∀ k, ‖A_op (Fin.last (n + 1)) (f k)‖ ≤ Real.sqrt (2 * r k) := by
    intro k
    have hJ_le : J_func (Fin.last (n + 1)) (f k) ≤ 2 * r k := by
      unfold J_func T_op
      have hcongr_J : ∀ᵐ y : Fin (n + 1) → ℝ ∂volume,
          (∫ s : ℝ, onSimplex (n + 2) (f k) ((Fin.last (n + 1)).insertNth s y)) ^ 2 =
          (∫ s : ℝ, φ k (eL.symm (s, y))) ^ 2 := by
        have hprod_ae : ∀ᵐ p : ℝ × (Fin (n + 1) → ℝ) ∂(volume.prod volume),
            onSimplex (n + 2) (f k) (eL.symm p) = φ k (eL.symm p) := by
          rw [← Measure.volume_eq_prod]
          exact hmp_eL_symm.quasiMeasurePreserving.ae (hf_onSimplex_ae k)
        have hswap := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_ae)
        filter_upwards [hswap] with y hy
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hy] with s hs
        exact hs
      rw [integral_congr_ae hcongr_J]
      have hsq_int_prod : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (φ k (eL.symm p)) ^ 2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_eL_symm.integrable_comp_emb eL.symm.measurableEmbedding).mpr
          ((L2Simplex.integrable_sq_onSimplex (f k)).congr
            (by filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx]))
      have hswap_int : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ => (φ k (eL.symm (p.2, p.1))) ^ 2)
          (volume.prod volume) := hsq_int_prod.swap
      have hφ_int_prod : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ => φ k (eL.symm (p.2, p.1)))
          (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => φ k (eL.symm p)) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmp_eL_symm.integrable_comp_emb eL.symm.measurableEmbedding).mpr
            ((L2Simplex.integrable_onSimplex (f k)).congr (hf_onSimplex_ae k))
        exact h1.swap
      have hcs_y : ∀ᵐ y : Fin (n + 1) → ℝ ∂volume,
          (∫ s : ℝ, φ k (eL.symm (s, y))) ^ 2 ≤
            (2 * r k) * ∫ s : ℝ, (φ k (eL.symm (s, y))) ^ 2 := by
        filter_upwards [hswap_int.prod_right_ae, hφ_int_prod.prod_right_ae] with y hy_sq hy_v1
        let u1 : ℝ → ℝ := (Ik k).indicator (fun _ => (1 : ℝ))
        let v1 : ℝ → ℝ := fun s => φ k (eL.symm (s, y))
        have hu1_sq : Integrable (fun s => (u1 s) ^ 2) volume := by
          have heq : (fun s => (u1 s) ^ 2) = u1 := by
            ext s; by_cases hs : s ∈ Ik k <;> simp [u1, hs]
          rw [heq]; exact (integrableOn_const (μ := volume) (s := Ik k) (C := (1 : ℝ)) (by rw [hIk_vol k]; exact ENNReal.ofReal_ne_top)).integrable_indicator measurableSet_Icc
        have huv_eq : (fun s => u1 s * v1 s) = v1 := by
          ext s
          have hlast : (eL.symm (s, y)) (Fin.last (n + 1)) = s := by simp [eL, MeasurableEquiv.piFinSuccAbove]
          by_cases hs : s ∈ Ik k
          · simp [u1, v1, hs]
          · simp [u1, v1, φ, hlast, hs]
        have huv : Integrable (fun s => u1 s * v1 s) volume := by
          rw [huv_eq]; exact hy_v1
        have hcs := bochner_L2_cauchy_schwarz hu1_sq hy_sq huv
        rw [huv_eq] at hcs
        have hu1_val : ∫ s : ℝ, (u1 s) ^ 2 = 2 * r k := by
          have heq : (fun s => (u1 s) ^ 2) = (Ik k).indicator (fun _ => (1 : ℝ)) := by
            ext s; by_cases hs : s ∈ Ik k <;> simp [u1, hs]
          rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
            Measure.real, hIk_vol k, ENNReal.toReal_ofReal (by linarith [hr_pos k])]
        rw [hu1_val] at hcs
        have hsq := mul_self_le_mul_self (abs_nonneg _) hcs
        have hnn1 : 0 ≤ 2 * r k := by linarith [hr_pos k]
        have hnn2 : 0 ≤ ∫ s : ℝ, (v1 s) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        calc (∫ s, v1 s) ^ 2 = |∫ s, v1 s| ^ 2 := (sq_abs _).symm
          _ ≤ (Real.sqrt (2 * r k) * Real.sqrt (∫ s, (v1 s) ^ 2)) ^ 2 := by simpa only [← sq] using hsq
          _ = (2 * r k) * ∫ s, (v1 s) ^ 2 := by rw [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
      have hJ_int : Integrable (fun y : Fin (n + 1) → ℝ => (∫ s : ℝ, φ k (eL.symm (s, y))) ^ 2) volume := by
        refine (hswap_int.integral_prod_left.const_mul (2 * r k)).mono'
          ((hφ_int_prod.integral_prod_left.aestronglyMeasurable).pow 2) ?_
        filter_upwards [hcs_y] with y hy
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hy
      calc ∫ y : Fin (n + 1) → ℝ, (∫ s : ℝ, φ k (eL.symm (s, y))) ^ 2
          ≤ ∫ y : Fin (n + 1) → ℝ, (2 * r k) * ∫ s : ℝ, (φ k (eL.symm (s, y))) ^ 2 :=
            integral_mono_ae hJ_int (hswap_int.integral_prod_left.const_mul _) hcs_y
        _ = (2 * r k) * ∫ y : Fin (n + 1) → ℝ, ∫ s : ℝ, (φ k (eL.symm (s, y))) ^ 2 := integral_const_mul _ _
        _ = (2 * r k) * ∫ s : ℝ, ∫ y : Fin (n + 1) → ℝ, (φ k (eL.symm (s, y))) ^ 2 := by
            rw [integral_integral_swap hswap_int]
        _ = (2 * r k) * ∫ p : ℝ × (Fin (n + 1) → ℝ), (φ k (eL.symm p)) ^ 2 ∂(volume.prod volume) := by
            rw [← integral_prod _ hsq_int_prod]
        _ = (2 * r k) * ∫ x : Fin (n + 2) → ℝ, (φ k x) ^ 2 := by
            rw [← Measure.volume_eq_prod, hmp_eL_symm.integral_comp' (g := fun x => (φ k x) ^ 2)]
        _ = 2 * r k := by
            have h1 : ∫ x : Fin (n + 2) → ℝ, (φ k x) ^ 2 = 1 := by
              rw [← integral_congr_ae (f := fun x => (onSimplex (n + 2) (f k) x) ^ 2)
                (by filter_upwards [hf_onSimplex_ae k] with x hx; rw [hx])]
              change I_func (n + 2) (f k) = 1
              rw [L2Simplex.I_func_eq_norm_sq, hf_norm k, one_pow]
            rw [h1, mul_one]
    have hnorm_sq := le_trans (norm_A_op_sq_le_J_func (Fin.last (n + 1)) (f k)) hJ_le
    calc ‖A_op (Fin.last (n + 1)) (f k)‖ = Real.sqrt (‖A_op (Fin.last (n + 1)) (f k)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (2 * r k) := Real.sqrt_le_sqrt hnorm_sq
  -- Step 7: Combine Parts 6a & 6b and send `k → ∞`!
  have htot_bd : ∀ k, ‖A_u (Fin.snoc (α := fun _ => ℝ) w b) (f k) - t • f k‖ ≤
      M_var w * r k + b * Real.sqrt (2 * r k) := fun k => by
    have hsplit : A_u (Fin.snoc (α := fun _ => ℝ) w b) (f k) - t • f k =
        (T0 (f k) - t • f k) + b • A_op (Fin.last (n + 1)) (f k) := by
      rw [hA_split]; simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply]; abel
    calc ‖A_u (Fin.snoc (α := fun _ => ℝ) w b) (f k) - t • f k‖
        = ‖(T0 (f k) - t • f k) + b • A_op (Fin.last (n + 1)) (f k)‖ := by rw [hsplit]
      _ ≤ ‖T0 (f k) - t • f k‖ + ‖b • A_op (Fin.last (n + 1)) (f k)‖ := norm_add_le _ _
      _ = ‖T0 (f k) - t • f k‖ + b * ‖A_op (Fin.last (n + 1)) (f k)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hb]
      _ ≤ M_var w * r k + b * Real.sqrt (2 * r k) :=
          add_le_add (hT0_bd k) (mul_le_mul_of_nonneg_left (hAlast_bd k) hb)
  have hr_lim : Tendsto r atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [r, div_eq_mul_inv, mul_zero] using hinv.const_mul δ
  have hlim_rhs : Tendsto (fun k => M_var w * r k + b * Real.sqrt (2 * r k)) atTop (𝓝 0) := by
    have h1 := hr_lim.const_mul (M_var w)
    have h2 := (Real.continuous_sqrt.continuousAt.tendsto.comp (hr_lim.const_mul 2)).const_mul b
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero, add_zero] using h1.add h2
  refine ⟨f, hf_norm, hf_weak, ?_, squeeze_zero (fun _ => norm_nonneg _) htot_bd hlim_rhs⟩
  refine squeeze_zero (fun _ => norm_nonneg _) hAlast_bd ?_
  simpa only [Function.comp_def, mul_zero, Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp (hr_lim.const_mul 2)

/-- Forget the localization estimate to obtain the usual Weyl inclusion. -/
lemma weylEssSpectrum_snoc_Ioo {n : ℕ} {w : Fin (n + 1) → ℝ} (hw : ∀ j, 0 < w j)
    {b : ℝ} (hb : 0 ≤ b) {t : ℝ} (ht0 : 0 < t) (htM : t < M_var w) :
    t ∈ weylEssSpectrum (A_u (Fin.snoc (α := fun _ => ℝ) w b)) := by
  obtain ⟨f, hn, hwk, _, he⟩ := exists_localized_weyl_sequence hw hb ht0 htM
  exact ⟨f, hn, hwk, he⟩


/-- **Paper I Theorem 1.2(a): Exact Essential Spectrum of `A_u`:**
For every dimension `n + 2 ≥ 2` and strictly positive weight vector `u : Fin (n + 2) → ℝ`,
`weylEssSpectrum (A_u u) = Set.Icc 0 (B_const u)` where `B_const u = max_m M(u_{\setminus m})`. -/
theorem weylEssSpectrum_A_u {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    weylEssSpectrum (A_u u) = Icc 0 (B_const u) := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  refine Set.Subset.antisymm (weylEssSpectrum_A_u_subset hu_nn) ?_
  obtain ⟨m, hm⟩ := exists_delWeight_eq_B_const u
  have hB_pos : 0 < B_const u := by
    rw [← hm]
    have h0 : M_var (fun _ : Fin (n + 1) => (0 : ℝ)) = 0 := by
      unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => zero_smul ℝ (A_op i), norm_zero]
    rw [← h0]
    exact strict_coord_mono_all (fun _ => le_rfl) (fun j => le_of_lt (hu (m.succAbove j)))
      ⟨0, hu (m.succAbove 0)⟩
  have hIoo_sub : Ioo 0 (B_const u) ⊆ weylEssSpectrum (A_u u) := by
    intro t ⟨ht0, htB⟩
    rw [← weylEssSpectrum_A_u_perm u (delPerm m), comp_delPerm_eq_snoc u m]
    exact weylEssSpectrum_snoc_Ioo (fun j => hu (m.succAbove j)) (le_of_lt (hu m)) ht0
      (by change t < M_var (delWeight u m); rwa [hm])
  have hcl : closure (Ioo 0 (B_const u)) ⊆ weylEssSpectrum (A_u u) :=
    closure_minimal hIoo_sub (weylEssSpectrum_isClosed (A_u u))
  rwa [closure_Ioo (ne_of_lt hB_pos)] at hcl

/-- **Paper I eq. (1.6): Classical Exact Essential Spectrum `σ_ess(A_{k+2}) = [0, M_{k+1}]`:** -/
theorem weylEssSpectrum_Ak (k : ℕ) :
    weylEssSpectrum (A_u (fun _ : Fin (k + 2) => (1 : ℝ))) = Icc 0 (Mk (k + 1)) := by
  rw [weylEssSpectrum_A_u (fun _ => zero_lt_one)]
  congr 1
  obtain ⟨m, hm⟩ := exists_delWeight_eq_B_const (fun _ : Fin (k + 2) => (1 : ℝ))
  rw [← hm, Mk_succ]
  rfl

/-! ### Section 4: Discrete Spectrum Above `B(u)`, Spectral Gap `γ(u) > 0` & Exponential Power Iteration -/

/-- Above `B(u)`, every approximate eigenvalue sequence admits a weakly convergent subsequence
whose limit is a nonzero eigenfunction of `A_u u`. -/
theorem approx_eigen_is_eigen_above_B {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    {t : ℝ} (ht : B_const u < t) {f : ℕ → L2Simplex (n + 2)}
    (hf_norm : ∀ k, ‖f k‖ = 1)
    (hf_app : Tendsto (fun k => ‖A_u u (f k) - t • f k‖) atTop (𝓝 0)) :
    ∃ (g : L2Simplex (n + 2)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ ψ : L2Simplex (n + 2), Tendsto (fun j => ⟪f (φ j), ψ⟫) atTop (𝓝 ⟪g, ψ⟫)) ∧
      g ≠ 0 ∧ A_u u g = t • g := by
  obtain ⟨g, φ, hφ_strict, _, hφ_weak⟩ := hilbert_weak_seq_compact (f := f) (fun k => le_of_eq (hf_norm k))
  -- Step 1: `A_u u g = t • g` by testing against every `ψ` via self-adjointness!
  have hg_eig : A_u u g = t • g := by
    have horth : ∀ ψ : L2Simplex (n + 2), ⟪A_u u g - t • g, ψ⟫ = 0 := fun ψ => by
      have h1 : Tendsto (fun j => ⟪A_u u (f (φ j)) - t • f (φ j), ψ⟫) atTop (𝓝 ⟪A_u u g - t • g, ψ⟫) := by
        have ha : ∀ h : L2Simplex (n + 2), ⟪A_u u h - t • h, ψ⟫ = ⟪h, A_u u ψ - t • ψ⟫ := fun h => by
          have hsym := A_u_isSymmetric u h ψ
          change ⟪A_u u h, ψ⟫ = ⟪h, A_u u ψ⟫ at hsym
          rw [inner_sub_left, inner_sub_right, hsym, real_inner_smul_left, real_inner_smul_right]
        simp_rw [ha]
        exact hφ_weak (A_u u ψ - t • ψ)
      have h2 : Tendsto (fun j => ⟪A_u u (f (φ j)) - t • f (φ j), ψ⟫) atTop (𝓝 0) := by
        have hbd : ∀ j, |⟪A_u u (f (φ j)) - t • f (φ j), ψ⟫| ≤ ‖A_u u (f (φ j)) - t • f (φ j)‖ * ‖ψ‖ :=
          fun j => abs_real_inner_le_norm _ _
        have hlim : Tendsto (fun j => ‖A_u u (f (φ j)) - t • f (φ j)‖ * ‖ψ‖) atTop (𝓝 0) := by
          simpa only [Function.comp_def, zero_mul] using (hf_app.comp hφ_strict.tendsto_atTop).mul_const ‖ψ‖
        exact tendsto_zero_iff_norm_tendsto_zero.mpr
          (squeeze_zero (fun _ => norm_nonneg _) (fun j => by simpa [Real.norm_eq_abs] using hbd j) hlim)
      exact tendsto_nhds_unique h1 h2
    have h0 := horth (A_u u g - t • g)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact h0
  -- Step 2: `g ≠ 0` because otherwise `f ∘ φ` is a singular Weyl sequence for `t > B(u)`!
  have hg_ne : g ≠ 0 := by
    intro hg0
    have hmem : t ∈ weylEssSpectrum (A_u u) := by
      refine ⟨fun j => f (φ j), fun j => hf_norm (φ j), fun ψ => ?_, hf_app.comp hφ_strict.tendsto_atTop⟩
      simpa only [hg0, inner_zero_left] using hφ_weak ψ
    rw [weylEssSpectrum_A_u hu] at hmem
    linarith [hmem.2]
  exact ⟨g, φ, hφ_strict, hφ_weak, hg_ne, hg_eig⟩

/-- Above `B(u)`, every eigenspace of `A_u u` is finite-dimensional. -/
theorem eigenspace_finiteDim_above_B {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    {t : ℝ} (ht : B_const u < t) :
    FiniteDimensional ℝ (LinearMap.ker (A_u u - t • ContinuousLinearMap.id ℝ (L2Simplex (n + 2))).toLinearMap) := by
  set V : Submodule ℝ (L2Simplex (n + 2)) :=
    LinearMap.ker (A_u u - t • ContinuousLinearMap.id ℝ (L2Simplex (n + 2))).toLinearMap
  by_contra hinf
  -- Construct an infinite orthonormal sequence inside `V` via finite-dimensional orthogonal projection!
  have hstep : ∀ (m : ℕ) (prev : Fin m → L2Simplex (n + 2)),
      (∀ i : Fin m, prev i ∈ V) →
      ∃ v : L2Simplex (n + 2), v ∈ V ∧ ‖v‖ = 1 ∧ ∀ i : Fin m, ⟪v, prev i⟫ = 0 := by
    intro m prev hprev_mem
    let S : Submodule ℝ (L2Simplex (n + 2)) := Submodule.span ℝ (Set.range prev)
    have hS_fd : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range prev)
    have hS_le : S ≤ V := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hprev_mem i)
    have hnot_le : ¬ V ≤ S := fun hle => hinf (Submodule.finiteDimensional_of_le hle)
    have hex_x : ∃ x : L2Simplex (n + 2), x ∈ V ∧ x ∉ S := by
      by_contra hall; push Not at hall
      exact hnot_le hall
    obtain ⟨x, hxV, hxS⟩ := hex_x
    have : CompleteSpace S := FiniteDimensional.completeSpace ℝ S
    let y : L2Simplex (n + 2) := x - S.starProjection x
    have hyV : y ∈ V := V.sub_mem hxV (hS_le (Submodule.starProjection_apply_mem S x))
    have hy_ne : y ≠ 0 := by
      intro h0
      have hxeq : x = S.starProjection x := sub_eq_zero.mp h0
      exact hxS (hxeq ▸ Submodule.starProjection_apply_mem S x)
    have hy_orth : y ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal x
    let v : L2Simplex (n + 2) := (‖y‖)⁻¹ • y
    refine ⟨v, V.smul_mem _ hyV, ?_, fun i => ?_⟩
    · simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg y))]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy_ne)
    · simp only [v, real_inner_smul_left]
      have hiS : prev i ∈ S := Submodule.subset_span ⟨i, rfl⟩
      rw [real_inner_comm, hy_orth (prev i) hiS, mul_zero]
  -- Build the orthonormal sequence `e : ℕ → L2Simplex (n + 2)` by strong recursion on `m`
  let build : ∀ m : ℕ, {fseq : Fin m → L2Simplex (n + 2) //
      (∀ i, fseq i ∈ V) ∧ (∀ i, ‖fseq i‖ = 1) ∧ (∀ i j : Fin m, i ≠ j → ⟪fseq i, fseq j⟫ = 0)} :=
    Nat.rec
      ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      fun m ⟨fseq, hmem, hnorm, horth⟩ =>
        let h := hstep m fseq hmem
        let v := Classical.choose h
        let hv := Classical.choose_spec h
        ⟨Fin.snoc fseq v,
         fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using hv.1)
           (fun j => by simpa only [Fin.snoc_castSucc] using hmem j) i,
         fun i => Fin.lastCases (by simpa only [Fin.snoc_last] using hv.2.1)
           (fun j => by simpa only [Fin.snoc_castSucc] using hnorm j) i,
         fun i j hij => by
           revert hij
           refine Fin.lastCases ?_ (fun i' => ?_) i
           · refine Fin.lastCases (fun h0 => absurd rfl h0) (fun j' _ => ?_) j
             simp only [Fin.snoc_last, Fin.snoc_castSucc]
             exact hv.2.2 j'
           · refine Fin.lastCases (fun _ => ?_) (fun j' hij' => ?_) j
             · simp only [Fin.snoc_castSucc, Fin.snoc_last]
               rw [real_inner_comm]; exact hv.2.2 i'
             · simp only [Fin.snoc_castSucc]
               exact horth i' j' (fun heq => hij' (congrArg Fin.castSucc heq))⟩
  have hbuild_prefix : ∀ (m : ℕ) (k : ℕ) (hk : k < m),
      (build (m + 1)).1 ⟨k, Nat.lt_succ_of_lt hk⟩ = (build m).1 ⟨k, hk⟩ := fun m k hk =>
    Fin.snoc_castSucc (α := fun _ => L2Simplex (n + 2))
      (Classical.choose (hstep m (build m).1 (build m).2.1)) (build m).1 ⟨k, hk⟩
  have hbuild_mono : ∀ (a b : ℕ) (hab : a ≤ b) (k : ℕ) (hk : k < a),
      (build b).1 ⟨k, lt_of_lt_of_le hk hab⟩ = (build a).1 ⟨k, hk⟩ := by
    intro a b hab
    induction b with
    | zero => intro k hk; omega
    | succ b ih =>
      intro k hk
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rfl
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [hbuild_prefix b k (lt_of_lt_of_le hk hab'), ih hab' k hk]
  let e : ℕ → L2Simplex (n + 2) := fun k => (build (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
  have he_mem : ∀ k, e k ∈ V := fun k => (build (k + 1)).2.1 ⟨k, Nat.lt_succ_self k⟩
  have he_norm : ∀ k, ‖e k‖ = 1 := fun k => (build (k + 1)).2.2.1 ⟨k, Nat.lt_succ_self k⟩
  have he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0 := fun i j hij => by
    let M := max i j + 1
    have hiM : i < M := Nat.lt_succ_of_le (le_max_left i j)
    have hjM : j < M := Nat.lt_succ_of_le (le_max_right i j)
    have hei : e i = (build M).1 ⟨i, hiM⟩ := (hbuild_mono (i + 1) M (Nat.succ_le_of_lt hiM) i (Nat.lt_succ_self i)).symm
    have hej : e j = (build M).1 ⟨j, hjM⟩ := (hbuild_mono (j + 1) M (Nat.succ_le_of_lt hjM) j (Nat.lt_succ_self j)).symm
    rw [hei, hej]
    exact (build M).2.2.2 ⟨i, hiM⟩ ⟨j, hjM⟩ (fun h => hij (congrArg Fin.val h))
  have hmem_ess : t ∈ weylEssSpectrum (A_u u) := by
    refine ⟨e, he_norm, orthonormal_weak_null he_norm he_orth, ?_⟩
    have h0 : (fun k => ‖A_u u (e k) - t • e k‖) = fun _ => (0 : ℝ) := by
      funext k
      have hk := he_mem k
      change (A_u u - t • ContinuousLinearMap.id ℝ (L2Simplex (n + 2))) (e k) = 0 at hk
      simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply] at hk
      rw [hk, norm_zero]
    rw [h0]; exact tendsto_const_nhds
  rw [weylEssSpectrum_A_u hu] at hmem_ess
  linarith [hmem_ess.2]

/-- Canonical unit positive top eigenfunction `Fhat u ∈ L²(Δ_{n+2})` for strictly positive `u`. -/
noncomputable def Fhat {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) : L2Simplex (n + 2) :=
  let g := Classical.choose (maximizer_exists_all_dim (n + 1) u hu)
  (‖g‖)⁻¹ • g

lemma Fhat_spec {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    ‖Fhat hu‖ = 1 ∧
    0 ≤ᵐ[μSimplex (n + 2)] (Fhat hu : (Fin (n + 2) → ℝ) → ℝ) ∧
    A_u u (Fhat hu) = M_var u • Fhat hu := by
  let h := Classical.choose_spec (maximizer_exists_all_dim (n + 1) u hu)
  set g := Classical.choose (maximizer_exists_all_dim (n + 1) u hu)
  have hgn : 0 < ‖g‖ := norm_pos_iff.mpr h.1
  refine ⟨?_, ?_, ?_⟩
  · change ‖(‖g‖)⁻¹ • g‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hgn))]
    exact inv_mul_cancel₀ (ne_of_gt hgn)
  · filter_upwards [Lp.coeFn_smul (‖g‖)⁻¹ g, h.2.1] with x hx1 hx2
    change (0 : ℝ) ≤ (Fhat hu : (Fin (n + 2) → ℝ) → ℝ) x
    have hgx : (0 : ℝ) ≤ (g : (Fin (n + 2) → ℝ) → ℝ) x := hx2
    rw [show (Fhat hu : (Fin (n + 2) → ℝ) → ℝ) x = (‖g‖)⁻¹ * (g : (Fin (n + 2) → ℝ) → ℝ) x from by
      simpa [Fhat, Pi.smul_apply, smul_eq_mul] using hx1]
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt hgn)) hgx
  · change A_u u ((‖g‖)⁻¹ • g) = M_var u • ((‖g‖)⁻¹ • g)
    rw [map_smul, h.2.2, smul_comm]

/-- The orthogonal complement `H_perp hu := (span {Fhat hu})ᗮ ⊆ L²(Δ_{n+2})`. -/
noncomputable def H_perp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    Submodule ℝ (L2Simplex (n + 2)) :=
  (Submodule.span ℝ {Fhat hu})ᗮ

lemma mem_H_perp_iff {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (h : L2Simplex (n + 2)) :
    h ∈ H_perp hu ↔ ⟪h, Fhat hu⟫ = 0 := by
  rw [H_perp, Submodule.mem_orthogonal]
  constructor
  · intro horth; rw [real_inner_comm]; exact horth (Fhat hu) (Submodule.subset_span (Set.mem_singleton _))
  · intro h0 y hy
    rw [Submodule.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    rw [real_inner_smul_left, real_inner_comm, h0, mul_zero]

lemma A_u_maps_H_perp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    {h : L2Simplex (n + 2)} (hh : h ∈ H_perp hu) :
    A_u u h ∈ H_perp hu := by
  rw [mem_H_perp_iff] at hh ⊢
  have hsym := A_u_isSymmetric u h (Fhat hu)
  change ⟪A_u u h, Fhat hu⟫ = ⟪h, A_u u (Fhat hu)⟫ at hsym
  rw [hsym, (Fhat_spec hu).2.2, real_inner_smul_right, hh, mul_zero]

/-- Restriction `A_u_perp hu : H_perp hu →L[ℝ] H_perp hu` of `A_u u` to `H_perp hu`. -/
noncomputable def A_u_perp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    H_perp hu →L[ℝ] H_perp hu :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨A_u u h.1, A_u_maps_H_perp hu h.2⟩
      map_add' := fun h₁ h₂ => Subtype.ext (map_add (A_u u) h₁.1 h₂.1)
      map_smul' := fun c h => Subtype.ext (map_smul (A_u u) c h.1) }
    (M_var u)
    (fun h => ContinuousLinearMap.le_opNorm (A_u u) h.1)

/-- Subleading spectral norm `λ₂(u) := ‖A_u|_{F_u^⊥}‖`. -/
noncomputable def lambda2 {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) : ℝ :=
  ‖A_u_perp hu‖

/-- Spectral gap `γ(u) := M(u) - λ₂(u)`. -/
noncomputable def spectralGap {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) : ℝ :=
  M_var u - lambda2 hu

/-- `B(u) ≤ λ₂(u)` (every point of `σ_ess(A_u) = [0, B(u)]` contributes to `‖A_u|_{F_u^⊥}‖`). -/
theorem B_const_le_lambda2 {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    B_const u ≤ lambda2 hu := by
  by_contra hgt; push Not at hgt
  have hlam_nn : 0 ≤ lambda2 hu := norm_nonneg (A_u_perp hu)
  have hB_pos : 0 < B_const u := lt_of_le_of_lt hlam_nn hgt
  let t : ℝ := (lambda2 hu + B_const u) / 2
  have ht0 : 0 < t := by simp only [t]; linarith
  have ht_gt : lambda2 hu < t := by simp only [t]; linarith
  have ht_lt : t < B_const u := by simp only [t]; linarith
  have hmem : t ∈ weylEssSpectrum (A_u u) := by
    rw [weylEssSpectrum_A_u hu]; exact ⟨le_of_lt ht0, le_of_lt ht_lt⟩
  obtain ⟨f, hf_norm, hf_weak, hf_app⟩ := hmem
  let c : ℕ → ℝ := fun k => ⟪f k, Fhat hu⟫
  let h_vec : ℕ → H_perp hu := fun k =>
    ⟨f k - c k • Fhat hu, by
      rw [mem_H_perp_iff, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, (Fhat_spec hu).1, one_pow, mul_one, sub_self]⟩
  have hc0 : Tendsto c atTop (𝓝 0) := hf_weak (Fhat hu)
  have hh_norm : Tendsto (fun k => ‖h_vec k‖) atTop (𝓝 1) := by
    have hsq : ∀ k, ‖h_vec k‖ ^ 2 = 1 - (c k) ^ 2 := fun k => by
      change ‖f k - c k • Fhat hu‖ ^ 2 = 1 - (c k) ^ 2
      rw [norm_sub_sq_real, hf_norm k, one_pow, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, (Fhat_spec hu).1, mul_one, sq_abs]
      change 1 - 2 * (c k * c k) + (c k) ^ 2 = 1 - (c k) ^ 2; ring
    have hlim_sq : Tendsto (fun k => ‖h_vec k‖ ^ 2) atTop (𝓝 1) := by
      simp_rw [hsq]
      have h1 : Tendsto (fun k => (c k) ^ 2) atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero] using hc0.pow 2
      simpa only [sub_zero] using tendsto_const_nhds.sub h1
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hlim_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] using hsqrt
  have hh_app : Tendsto (fun k => ‖A_u_perp hu (h_vec k) - t • h_vec k‖) atTop (𝓝 0) := by
    have hbd : ∀ k, ‖A_u_perp hu (h_vec k) - t • h_vec k‖ ≤
        ‖A_u u (f k) - t • f k‖ + |M_var u - t| * |c k| := fun k => by
      change ‖A_u u (f k - c k • Fhat hu) - t • (f k - c k • Fhat hu)‖ ≤ _
      have hsplit : A_u u (f k - c k • Fhat hu) - t • (f k - c k • Fhat hu) =
          (A_u u (f k) - t • f k) - ((M_var u - t) * c k) • Fhat hu := by
        rw [map_sub, map_smul, (Fhat_spec hu).2.2, smul_sub, smul_smul, smul_smul, sub_mul, sub_smul]
        rw [mul_comm (c k) (M_var u)]; abel
      calc ‖A_u u (f k - c k • Fhat hu) - t • (f k - c k • Fhat hu)‖
          = ‖(A_u u (f k) - t • f k) - ((M_var u - t) * c k) • Fhat hu‖ := by rw [hsplit]
        _ ≤ ‖A_u u (f k) - t • f k‖ + ‖((M_var u - t) * c k) • Fhat hu‖ := norm_sub_le _ _
        _ = ‖A_u u (f k) - t • f k‖ + |M_var u - t| * |c k| := by
            rw [norm_smul, Real.norm_eq_abs, abs_mul, (Fhat_spec hu).1, mul_one]
    have hlim : Tendsto (fun k => ‖A_u u (f k) - t • f k‖ + |M_var u - t| * |c k|) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k => |c k|) atTop (𝓝 0) := by
        simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp hc0
      simpa only [mul_zero, add_zero] using hf_app.add (h1.const_mul _)
    exact squeeze_zero (fun _ => norm_nonneg _) hbd hlim
  -- For every `k`, `t * ‖h_vec k‖ ≤ lambda2 hu * ‖h_vec k‖ + ‖A_u_perp hu (h_vec k) - t • h_vec k‖`!
  have hineq : ∀ k, t * ‖h_vec k‖ ≤ lambda2 hu * ‖h_vec k‖ + ‖A_u_perp hu (h_vec k) - t • h_vec k‖ := fun k => by
    have h1 : t * ‖h_vec k‖ = ‖t • h_vec k‖ := by rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
    have h2 : ‖t • h_vec k‖ ≤ ‖A_u_perp hu (h_vec k)‖ + ‖A_u_perp hu (h_vec k) - t • h_vec k‖ := by
      have : t • h_vec k = A_u_perp hu (h_vec k) - (A_u_perp hu (h_vec k) - t • h_vec k) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    have h3 : ‖A_u_perp hu (h_vec k)‖ ≤ lambda2 hu * ‖h_vec k‖ := ContinuousLinearMap.le_opNorm (A_u_perp hu) (h_vec k)
    linarith
  have hlim_L : Tendsto (fun k => t * ‖h_vec k‖) atTop (𝓝 t) := by
    simpa only [mul_one] using hh_norm.const_mul t
  have hlim_R : Tendsto (fun k => lambda2 hu * ‖h_vec k‖ + ‖A_u_perp hu (h_vec k) - t • h_vec k‖)
      atTop (𝓝 (lambda2 hu)) := by
    simpa only [mul_one, add_zero] using (hh_norm.const_mul (lambda2 hu)).add hh_app
  have htle := le_of_tendsto_of_tendsto hlim_L hlim_R (Filter.Eventually.of_forall hineq)
  linarith

/-- **Paper I Theorem 1.2(b): Strictly Positive Spectral Gap (`λ₂(u) < M(u)`, `0 < γ(u) ≤ M(u) - B(u)`):** -/
theorem lambda2_lt_M_var {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    lambda2 hu < M_var u := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hle : lambda2 hu ≤ M_var u :=
    ContinuousLinearMap.opNorm_le_bound (A_u_perp hu) (M_var_nonneg u) fun h =>
      ContinuousLinearMap.le_opNorm (A_u u) h.1
  refine lt_of_le_of_ne hle fun heq => ?_
  have hgap : B_const u < M_var u := by
    rw [B_const_lt_iff]
    intro m
    have h1 := strict_dim_mono_all (fun j => hu (m.succAbove j)) (hu m)
    change M_var (delWeight u m) < M_var (Fin.snoc (delWeight u m) (u m)) at h1
    rwa [← comp_delPerm_eq_snoc u m, M_var_perm hu_nn (delPerm m)] at h1
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u) hgap
  -- Extract unit sequence `h_k ∈ H_perp hu` with `‖A_u u h_k‖ → M_var u`!
  have hex_seq : ∀ k : ℕ, ∃ h : H_perp hu, ‖h‖ = 1 ∧ M_var u - 1 / ((k : ℝ) + 1) ≤ ‖A_u_perp hu h‖ := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have hnot : ¬ ‖A_u_perp hu‖ ≤ M_var u - 1 / ((k : ℝ) + 1) := by
      change ¬ lambda2 hu ≤ M_var u - 1 / ((k : ℝ) + 1); linarith
    by_cases hbound : M_var u - 1 / ((k : ℝ) + 1) < 0
    · -- Even if negative, pick ANY unit vector in `H_perp hu` (which exists since `B(u) ≤ lambda2 hu` and `M_var u > 0`!)
      have hne_perp : ∃ v : H_perp hu, v ≠ 0 := by
        by_contra htriv; push Not at htriv
        have h0 : lambda2 hu = 0 := by
          unfold lambda2
          refine le_antisymm ?_ (norm_nonneg (A_u_perp hu))
          exact ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => by rw [htriv v, map_zero, norm_zero, zero_mul]
        linarith
      obtain ⟨v, hv⟩ := hne_perp
      refine ⟨(‖v‖)⁻¹ • v, ?_, le_trans (le_of_lt hbound) (norm_nonneg _)⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · push Not at hbound
      have hex_v : ∃ v : H_perp hu, (M_var u - 1 / ((k : ℝ) + 1)) * ‖v‖ < ‖A_u_perp hu v‖ := by
        by_contra hall; push Not at hall
        exact hnot (ContinuousLinearMap.opNorm_le_bound (A_u_perp hu) hbound hall)
      obtain ⟨v, hv⟩ := hex_v
      have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero, mul_zero] at hv; exact lt_irrefl 0 hv
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine ⟨(‖v‖)⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn)), inv_mul_cancel₀ (ne_of_gt hvn)]
      · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn))]
        have hlt := (lt_div_iff₀ hvn).mpr hv
        rw [div_eq_inv_mul ‖A_u_perp hu v‖ ‖v‖] at hlt
        linarith
  choose hseq hh_norm hh_lb using hex_seq
  -- By Reid's inequality `‖A_u u h_k‖^2 ≤ M(u) * ⟪h_k, A_u u h_k⟫`, we get `‖A_u u h_k - M(u) h_k‖ → 0`!
  have hh_app : Tendsto (fun k => ‖A_u u (hseq k).1 - M_var u • (hseq k).1‖) atTop (𝓝 0) := by
    have hsq_bd : ∀ k, ‖A_u u (hseq k).1 - M_var u • (hseq k).1‖ ^ 2 ≤
        (M_var u) ^ 2 - ‖A_u u (hseq k).1‖ ^ 2 := fun k => by
      have hreid := symmetric_pos_norm_sq_le (A_u_isSymmetric u) (inner_A_u_nonneg hu_nn) (le_rfl : ‖A_u u‖ ≤ M_var u) (hseq k).1
      change ‖A_u u (hseq k).1‖ ^ 2 ≤ M_var u * ⟪(hseq k).1, A_u u (hseq k).1⟫ at hreid
      have hmid : ⟪A_u u (hseq k).1, M_var u • (hseq k).1⟫ = M_var u * ⟪(hseq k).1, A_u u (hseq k).1⟫ := by
        rw [real_inner_smul_right, real_inner_comm]
      have hnorm_rhs : ‖M_var u • (hseq k).1‖ = M_var u := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hM_pos), show ‖(hseq k).1‖ = 1 from hh_norm k, mul_one]
      rw [norm_sub_sq_real, hmid, hnorm_rhs]
      linarith
    have hnorm_lim : Tendsto (fun k => ‖A_u u (hseq k).1‖) atTop (𝓝 (M_var u)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by
          have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using tendsto_const_nhds.sub hinv)
        tendsto_const_nhds
        (fun k => hh_lb k)
        (fun k => by
          have := ContinuousLinearMap.le_opNorm (A_u u) (hseq k).1
          rwa [show ‖(hseq k).1‖ = 1 from hh_norm k, mul_one] at this)
    have hrhs0 : Tendsto (fun k => (M_var u) ^ 2 - ‖A_u u (hseq k).1‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (M_var u) ^ 2)).sub (hnorm_lim.pow 2)
      rwa [sub_self] at h1
    have hsq0 : Tendsto (fun k => ‖A_u u (hseq k).1 - M_var u • (hseq k).1‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_bd hrhs0
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨g, φ, _, hφ_weak, hg_ne, hg_eig⟩ :=
    approx_eigen_is_eigen_above_B hu hgap (f := fun k => (hseq k).1) (fun k => hh_norm k) hh_app
  -- `g ∈ H_perp hu` because `⟪hseq (φ j), Fhat hu⟫ = 0` for all `j`!
  have hg_orth : ⟪g, Fhat hu⟫ = 0 := by
    have h0 : (fun j => ⟪(hseq (φ j)).1, Fhat hu⟫) = fun _ => (0 : ℝ) := by
      funext j; exact (mem_H_perp_iff hu (hseq (φ j)).1).mp (hseq (φ j)).2
    have hlim := hφ_weak (Fhat hu)
    rw [h0] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  -- Yet by `maximizer_unique`, `g` is a nonzero scalar multiple of `Fhat hu`!
  have hFhat_ne : Fhat hu ≠ 0 := by
    intro h0; have := (Fhat_spec hu).1; rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨c, hc_eq⟩ := maximizer_unique hu hFhat_ne hg_eig (Fhat_spec hu).2.2
  have hc_ne : c ≠ 0 := fun h0 => hg_ne (by rw [hc_eq, h0, zero_smul])
  rw [hc_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, (Fhat_spec hu).1, one_pow, mul_one] at hg_orth
  exact hc_ne hg_orth

theorem spectralGap_pos {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    0 < spectralGap hu ∧ spectralGap hu ≤ M_var u - B_const u := by
  unfold spectralGap
  exact ⟨sub_pos.mpr (lambda2_lt_M_var hu), sub_le_sub_left (B_const_le_lambda2 hu) (M_var u)⟩

/-! ### Section 5: Exact Exponential Power-Iteration Convergence (Paper I eq. (1.7)) -/

lemma A_u_pow_Fhat {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (m : ℕ) :
    ((A_u u) ^ m) (Fhat hu) = ((M_var u) ^ m) • Fhat hu := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change A_u u (((A_u u) ^ m) (Fhat hu)) = _
    rw [ih, map_smul, (Fhat_spec hu).2.2, smul_smul, pow_succ']
    congr 1; ring

lemma A_u_pow_H_perp {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) (m : ℕ) (h : H_perp hu) :
    ((A_u u) ^ m) h.1 = (((A_u_perp hu) ^ m) h).1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ']
    change A_u u (((A_u u) ^ m) h.1) = A_u u (((A_u_perp hu) ^ m) h).1
    rw [ih]

/-- **Paper I eq. (1.7): Exact Exponential Power-Iteration Convergence:**
For every `u ∈ (0, ∞)^{n+2}` and `f ∈ L²(Δ_{n+2})` with `c := ⟪f, Fhat hu⟫ > 0`, writing
`f_perp := f - c • Fhat hu`, every iterate `m : ℕ` satisfies `((A_u u)^m) f ≠ 0` and
`‖(‖((A_u u)^m) f‖)⁻¹ • (((A_u u)^m) f) - Fhat hu‖ ≤ (‖f_perp‖ / c) * (lambda2 hu / M_var u)^m`. -/
theorem power_iteration_exp_convergence {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (f : L2Simplex (n + 2)) (hc : 0 < ⟪f, Fhat hu⟫) (m : ℕ) :
    ((A_u u) ^ m) f ≠ 0 ∧
    ‖(‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) - Fhat hu‖ ≤
      (‖f - ⟪f, Fhat hu⟫ • Fhat hu‖ / ⟪f, Fhat hu⟫) * (lambda2 hu / M_var u) ^ m := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  set c : ℝ := ⟪f, Fhat hu⟫
  let f_perp : H_perp hu := ⟨f - c • Fhat hu, by
    rw [mem_H_perp_iff, inner_sub_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, (Fhat_spec hu).1, one_pow, mul_one, sub_self]⟩
  have hf_decomp : f = c • Fhat hu + f_perp.1 := by simp [f_perp]
  have hpow_decomp : ((A_u u) ^ m) f = (c * (M_var u) ^ m) • Fhat hu + (((A_u_perp hu) ^ m) f_perp).1 := by
    conv_lhs => rw [hf_decomp]
    rw [map_add, map_smul, A_u_pow_Fhat hu m, smul_smul, A_u_pow_H_perp hu m f_perp]
  have hα_pos : 0 < c * (M_var u) ^ m := mul_pos hc (pow_pos hM_pos m)
  let v : L2Simplex (n + 2) := (c * (M_var u) ^ m)⁻¹ • (((A_u_perp hu) ^ m) f_perp).1
  have hv_orth : ⟪v, Fhat hu⟫ = 0 := by
    simp only [v, real_inner_smul_left]
    rw [(mem_H_perp_iff hu _).mp (((A_u_perp hu) ^ m) f_perp).2, mul_zero]
  have hxm_eq : ((A_u u) ^ m) f = (c * (M_var u) ^ m) • (Fhat hu + v) := by
    rw [hpow_decomp, smul_add, smul_inv_smul₀ (ne_of_gt hα_pos)]
  have hpyth : ‖Fhat hu + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, (Fhat_spec hu).1, one_pow, real_inner_comm, hv_orth, mul_zero, add_zero]
  have hFv_pos : 0 < ‖Fhat hu + v‖ := by
    have h1 : 1 ≤ ‖Fhat hu + v‖ ^ 2 := by linarith [sq_nonneg ‖v‖]
    nlinarith [norm_nonneg (Fhat hu + v)]
  have hxm_norm : ‖((A_u u) ^ m) f‖ = (c * (M_var u) ^ m) * ‖Fhat hu + v‖ := by
    rw [hxm_eq, norm_smul, Real.norm_of_nonneg (le_of_lt hα_pos)]
  have hxm_ne : ((A_u u) ^ m) f ≠ 0 := by
    rw [← norm_pos_iff, hxm_norm]; exact mul_pos hα_pos hFv_pos
  refine ⟨hxm_ne, ?_⟩
  -- Normalize: `((A_u u)^m f) / ‖...‖ = ‖Fhat + v‖⁻¹ • (Fhat + v)`
  have hnorm_unit : (‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) = (‖Fhat hu + v‖)⁻¹ • (Fhat hu + v) := by
    rw [hxm_norm, hxm_eq, smul_smul]
    congr 1; field_simp [ne_of_gt hα_pos, ne_of_gt hFv_pos]
  -- Exact distance identity: `‖‖Fhat + v‖⁻¹ • (Fhat + v) - Fhat‖ ^ 2 = 2 * (1 - ‖Fhat + v‖⁻¹) ≤ ‖v‖ ^ 2`!
  have hdist_le_v : ‖(‖Fhat hu + v‖)⁻¹ • (Fhat hu + v) - Fhat hu‖ ≤ ‖v‖ := by
    set R : ℝ := ‖Fhat hu + v‖
    have hR_ge1 : 1 ≤ R := by nlinarith [hpyth, sq_nonneg ‖v‖, norm_nonneg (Fhat hu + v)]
    have hsq_eq : ‖R⁻¹ • (Fhat hu + v) - Fhat hu‖ ^ 2 = 2 * (1 - R⁻¹) := by
      have hunit_norm : ‖R⁻¹ • (Fhat hu + v)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hFv_pos)),
          inv_mul_cancel₀ (ne_of_gt hFv_pos)]
      rw [norm_sub_sq_real, hunit_norm, (Fhat_spec hu).1, one_pow,
        real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, (Fhat_spec hu).1,
        one_pow, hv_orth, add_zero, mul_one]
      ring
    have h2le : 2 * (1 - R⁻¹) ≤ ‖v‖ ^ 2 := by
      have hR2 : R ^ 2 = 1 + ‖v‖ ^ 2 := hpyth
      have hR_inv : 1 - R⁻¹ = (R - 1) / R := by field_simp [ne_of_gt hFv_pos]
      rw [hR_inv]
      have hdiff : (R - 1) * (R + 1) = ‖v‖ ^ 2 := by nlinarith
      rw [mul_div_assoc', div_le_iff₀ hFv_pos]
      nlinarith
    have hsq_le : ‖R⁻¹ • (Fhat hu + v) - Fhat hu‖ ^ 2 ≤ ‖v‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (R⁻¹ • (Fhat hu + v) - Fhat hu), norm_nonneg v]
  -- Bound `‖v‖ ≤ (‖f_perp‖ / c) * (lambda2 hu / M_var u)^m`
  have hv_bd : ‖v‖ ≤ (‖f_perp.1‖ / c) * (lambda2 hu / M_var u) ^ m := by
    have hpow_norm : ‖((A_u_perp hu) ^ m) f_perp‖ ≤ (lambda2 hu) ^ m * ‖f_perp‖ := by
      have h1 : ‖(A_u_perp hu) ^ m‖ ≤ (lambda2 hu) ^ m := by
        cases m with
        | zero =>
          rw [pow_zero, pow_zero]
          exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
        | succ m => exact norm_pow_le' (A_u_perp hu) (Nat.succ_pos m)
      exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hα_pos))]
    calc (c * (M_var u) ^ m)⁻¹ * ‖(((A_u_perp hu) ^ m) f_perp).1‖
        ≤ (c * (M_var u) ^ m)⁻¹ * ((lambda2 hu) ^ m * ‖f_perp.1‖) :=
          mul_le_mul_of_nonneg_left hpow_norm (inv_nonneg.mpr (le_of_lt hα_pos))
      _ = (‖f_perp.1‖ / c) * (lambda2 hu / M_var u) ^ m := by
          rw [div_pow]; field_simp [ne_of_gt hc, ne_of_gt (pow_pos hM_pos m)]
  rw [hnorm_unit]
  exact le_trans hdist_le_v hv_bd

/-! ### Section 6: Paper I Corollary 5.1 (Universal Spectral-Gap Upper Bound & Strict Decay of `M_k / k`) -/

/-- **Paper I Corollary 5.1 (Weighted Universal Spectral-Gap Upper Bound):**
For every `u ∈ (0, ∞)^{n+2}` (`n + 2 ≥ 2`), writing `g := Fhat hu` (so `J_func j g = ∂_{u_j} M(u)`):
1. `0 < spectralGap hu ≤ M_var u - B_const u`;
2. `∀ j, M_var u - B_const u < u j * J_func j (Fhat hu)`;
3. `∃ j, u j * J_func j (Fhat hu) ≤ M_var u / (n + 2 : ℝ)`;
4. `M_var u / (n + 2 : ℝ) < B_const u / (n + 1 : ℝ)`. -/
theorem cor51_weighted_gap_upper {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    0 < spectralGap hu ∧
    spectralGap hu ≤ M_var u - B_const u ∧
    (∀ j : Fin (n + 2), M_var u - B_const u < u j * J_func j (Fhat hu)) ∧
    (∃ j : Fin (n + 2), u j * J_func j (Fhat hu) ≤ M_var u / ((n + 2 : ℕ) : ℝ)) ∧
    M_var u / ((n + 2 : ℕ) : ℝ) < B_const u / ((n + 1 : ℕ) : ℝ) := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hF_norm : ‖Fhat hu‖ = 1 := (Fhat_spec hu).1
  have hF_ne : Fhat hu ≠ 0 := by intro h0; rw [h0, norm_zero] at hF_norm; norm_num at hF_norm
  have hF_eig : A_u u (Fhat hu) = M_var u • Fhat hu := (Fhat_spec hu).2.2
  -- Total Euler identity: `∑ j, u j * J_func j (Fhat hu) = M_var u`
  have heuler : ∑ j : Fin (n + 2), u j * J_func j (Fhat hu) = M_var u := by
    rw [← inner_A_u_self, hF_eig, real_inner_smul_right, real_inner_self_eq_norm_sq, hF_norm, one_pow, mul_one]
  -- Coordinate slicing inequality for each `j`: `M(u) - u_j J_j(Fhat) < M(u_{\setminus j}) ≤ B(u)`!
  have hstrict_j : ∀ j : Fin (n + 2), M_var u - B_const u < u j * J_func j (Fhat hu) := by
    intro j
    have hMdel_pos : 0 < M_var (delWeight u j) := by
      have h0 : M_var (fun _ : Fin (n + 1) => (0 : ℝ)) = 0 := by
        unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => zero_smul ℝ (A_op i), norm_zero]
      rw [← h0]
      exact strict_coord_mono_all (fun _ => le_rfl) (fun k => le_of_lt (hu (j.succAbove k)))
        ⟨0, hu (j.succAbove 0)⟩
    have hslice := (L2_strict_coord_slicing hu_nn j (Fhat hu)).2 hMdel_pos hF_ne
    rw [hF_norm, one_pow, mul_one] at hslice
    have hTdel_eq : ⟪Fhat hu, T_del u j (Fhat hu)⟫ = M_var u - u j * J_func j (Fhat hu) := by
      rw [T_del, inner_A_u_self]
      have hsum_zeroAt : ∑ i : Fin (n + 2), zeroAt u j i * J_func i (Fhat hu) =
          (∑ i : Fin (n + 2), u i * J_func i (Fhat hu)) - u j * J_func j (Fhat hu) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        simp only [zeroAt, ↓reduceIte, zero_mul, zero_add, add_sub_cancel_left]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp only [hne, ↓reduceIte]
      rw [hsum_zeroAt, heuler]
    have hB_ge : M_var (delWeight u j) ≤ B_const u := M_var_delWeight_le_B_const u j
    linarith
  -- Pigeonhole on `heuler`: some `j` satisfies `u j * J_func j (Fhat hu) ≤ M_var u / (n + 2)`!
  have hex_min : ∃ j : Fin (n + 2), u j * J_func j (Fhat hu) ≤ M_var u / ((n + 2 : ℕ) : ℝ) := by
    by_contra hall; push Not at hall
    have hsum_gt : ∑ _j : Fin (n + 2), (M_var u / ((n + 2 : ℕ) : ℝ)) <
        ∑ j : Fin (n + 2), u j * J_func j (Fhat hu) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => hall j
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_gt
    have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    rw [mul_div_cancel₀ _ (ne_of_gt hpos)] at hsum_gt
    linarith
  obtain ⟨j₀, hj₀⟩ := hex_min
  have hfinal : M_var u / ((n + 2 : ℕ) : ℝ) < B_const u / ((n + 1 : ℕ) : ℝ) := by
    have hlt := lt_of_lt_of_le (hstrict_j j₀) hj₀
    have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_div_iff₀ h1 h2]
    have hmul := (lt_div_iff₀ h1).mp (by linarith : M_var u - B_const u < M_var u / ((n + 2 : ℕ) : ℝ))
    push_cast at hmul ⊢
    nlinarith
  exact ⟨(spectralGap_pos hu).1, (spectralGap_pos hu).2, hstrict_j, ⟨j₀, hj₀⟩, hfinal⟩

/-- **Paper I Corollary 5.1 (Unweighted Strict Decay of `M_k / k` & Gap Upper Bound):**
For every `k : ℕ` (dimension `k + 2 ≥ 2`):
1. `Mk (k + 2) / (k + 2) < Mk (k + 1) / (k + 1)` (strict decrease of `M_k / k`);
2. `0 < γ_{k+2} ≤ M_{k+2} - M_{k+1} < M_{k+2} / (k + 2)`. -/
theorem cor51_unweighted_Mk_decay (k : ℕ) :
    Mk (k + 2) / ((k + 2 : ℕ) : ℝ) < Mk (k + 1) / ((k + 1 : ℕ) : ℝ) ∧
    0 < spectralGap (fun _ : Fin (k + 2) => (zero_lt_one : (0 : ℝ) < 1)) ∧
    spectralGap (fun _ : Fin (k + 2) => (zero_lt_one : (0 : ℝ) < 1)) ≤ Mk (k + 2) - Mk (k + 1) ∧
    Mk (k + 2) - Mk (k + 1) < Mk (k + 2) / ((k + 2 : ℕ) : ℝ) := by
  have hcor := cor51_weighted_gap_upper (u := fun _ : Fin (k + 2) => (1 : ℝ)) (fun _ => zero_lt_one)
  have hB_eq : B_const (fun _ : Fin (k + 2) => (1 : ℝ)) = Mk (k + 1) := by
    obtain ⟨m, hm⟩ := exists_delWeight_eq_B_const (fun _ : Fin (k + 2) => (1 : ℝ))
    rw [← hm, Mk_succ]; rfl
  have hM_eq : M_var (fun _ : Fin (k + 2) => (1 : ℝ)) = Mk (k + 2) := rfl
  obtain ⟨hgap_pos, hgap_le, hstrict_j, ⟨j₀, hj₀⟩, hdecay⟩ := hcor
  rw [hM_eq] at hgap_le hstrict_j hj₀ hdecay
  rw [hB_eq] at hgap_le hstrict_j hdecay
  exact ⟨hdecay, hgap_pos, hgap_le, lt_of_lt_of_le (hstrict_j j₀) hj₀⟩

/-- **Paper I Theorem 1.3(a) (Strict Convexity on the Normalized Weight Simplex `Σ_k`):**
For any distinct nonzero nonnegative weight vectors `u, v ∈ ℝ_{\ge 0}^{n+1}` with
`∑ i, u i = 1` and `∑ i, v i = 1`, and any `θ ∈ (0, 1)`,
`M_var ((1 - θ) • u + θ • v) < (1 - θ) * M_var u + θ * M_var v`. -/
theorem strict_convexity_on_weight_simplex {n : ℕ} {u v : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu_sum : ∑ i, u i = 1) (hv_sum : ∑ i, v i = 1) (hne : u ≠ v)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    M_var ((1 - θ) • u + θ • v) < (1 - θ) * M_var u + θ * M_var v := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ1
  have hu_pos : ∃ i, 0 < u i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, u i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  have hv_pos : ∃ i, 0 < v i := by
    by_contra hall; push Not at hall
    have h0 : ∑ i, v i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
    linarith
  have hle : M_var ((1 - θ) • u + θ • v) ≤ (1 - θ) * M_var u + θ * M_var v := by
    calc M_var ((1 - θ) • u + θ • v)
        ≤ M_var ((1 - θ) • u) + M_var (θ • v) := M_var_add_le _ _
      _ = (1 - θ) * M_var u + θ * M_var v := by
          rw [M_var_smul (le_of_lt h1θ), M_var_smul (le_of_lt hθ0)]
  refine lt_of_le_of_ne hle fun heq => hne ?_
  have heq' : M_var ((1 - θ) • u + θ • v) = M_var ((1 - θ) • u) + M_var (θ • v) := by
    rw [M_var_smul (le_of_lt h1θ), M_var_smul (le_of_lt hθ0)]; exact heq
  obtain ⟨c, hc_pos, hprop⟩ := (strict_subadditivity_iff_proportional
    (fun i => mul_nonneg (le_of_lt h1θ) (hu i))
    (fun i => mul_nonneg (le_of_lt hθ0) (hv i))
    (by obtain ⟨i, hi⟩ := hu_pos; exact ⟨i, mul_pos h1θ hi⟩)
    (by obtain ⟨i, hi⟩ := hv_pos; exact ⟨i, mul_pos hθ0 hi⟩)).mp heq'
  have hsum_eq : 1 - θ = c * θ := by
    have h1 : ∑ i : Fin (n + 1), (1 - θ) * u i = ∑ i : Fin (n + 1), c * (θ * v i) :=
      Finset.sum_congr rfl fun i _ => by
        simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hprop i
    simp only [← Finset.mul_sum, hu_sum, hv_sum, mul_one] at h1
    exact h1
  ext i
  have hi : (1 - θ) * u i = c * (θ * v i) := by
    simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hprop i
  have hi' : c * θ * u i = c * θ * v i :=
    calc c * θ * u i = (1 - θ) * u i := by rw [hsum_eq]
      _ = c * (θ * v i) := hi
      _ = c * θ * v i := by ring
  exact mul_left_cancel₀ (ne_of_gt (mul_pos hc_pos hθ0)) hi'

end MaynardTaoAnalytic

