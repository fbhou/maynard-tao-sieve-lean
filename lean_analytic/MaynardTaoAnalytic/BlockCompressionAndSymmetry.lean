module

public import MaynardTaoAnalytic.FiberAndRadiusBounds
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

@[expose] public section

/-!
# Block Compression of Simplex Coordinates and Transposition Antisymmetry

This module formalizes two structural pillars of Paper III:
1. `exists_symm_sqrt_one_sub`: elementary norm-convergent binomial-series square root
   `S = I - ∑_{n≥1} c_n T^n` satisfying `S^2 = I - T` and symmetry for any symmetric
   contraction `T : E →L[ℝ] E` (`‖T‖ ≤ 1`) on any real Hilbert space `E`.
2. `block_compression_subspace_le` & `block_compression_le`: Paper III's Block Compression Lemma
   `M(b, v) ≤ M(M(b), v)` (and its subspace version for `H ⊆ L²(Δ_d)` invariant under block-sum
   cutoffs `1_{∑ x_i ≤ L}`), proved via the finite-grid piecewise-constant isometry
   `U : H → PiLp 2 (Fin n → K')` and countable orthonormal basis expansion (Parseval).
3. `transposition_antisymmetric_norm_eq` & `eigenspace_above_Mk_prev_symmetric`: Paper III's
   Transposition Antisymmetry Proposition, showing `‖A_k|_{odd}‖ = M_{k-1}` and that every
   eigenfunction of `A_k` with eigenvalue `λ > M_{k-1}` is fully symmetric under all permutations.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Symmetric Operator Square Root of `I - T` via Binomial Series -/

/-- Recursive central binomial ratio `b_n = (2n choose n) / 4^n`. -/
noncomputable def centralBinomRatio : ℕ → ℝ
  | 0 => 1
  | n + 1 => centralBinomRatio n * ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2))

lemma centralBinomRatio_pos : ∀ n : ℕ, 0 < centralBinomRatio n
  | 0 => zero_lt_one
  | n + 1 => mul_pos (centralBinomRatio_pos n) (by positivity)

/-- Binomial-series coefficients `c_n` of `1 - √(1 - x) = ∑_{n≥1} c_n x^n`, with `c_0 = 0`. -/
noncomputable def sqrtSubCoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 => centralBinomRatio n - centralBinomRatio (n + 1)

lemma sqrtSubCoeff_succ_eq (n : ℕ) :
    sqrtSubCoeff (n + 1) = centralBinomRatio n / (2 * (n : ℝ) + 2) := by
  simp only [sqrtSubCoeff, centralBinomRatio]
  have hne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  field_simp [hne]; ring

lemma sqrtSubCoeff_nonneg : ∀ n : ℕ, 0 ≤ sqrtSubCoeff n
  | 0 => le_rfl
  | n + 1 => by
    rw [sqrtSubCoeff_succ_eq]
    exact div_nonneg (le_of_lt (centralBinomRatio_pos n)) (by positivity)

lemma sum_sqrtSubCoeff_le_one (N : ℕ) :
    ∑ n ∈ Finset.range N, sqrtSubCoeff n ≤ 1 := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [sqrtSubCoeff, add_zero]
    have htel : ∑ k ∈ Finset.range N, (centralBinomRatio k - centralBinomRatio (k + 1)) =
        centralBinomRatio 0 - centralBinomRatio N := by
      induction N with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    rw [htel, centralBinomRatio]
    linarith [centralBinomRatio_pos N]

lemma summable_sqrtSubCoeff : Summable sqrtSubCoeff :=
  summable_of_sum_range_le sqrtSubCoeff_nonneg sum_sqrtSubCoeff_le_one

/-- Signed series coefficients `a_0 = 1`, `a_n = -c_n` (`n ≥ 1`) of `√(1 - x)`. -/
noncomputable def sqrtSignedCoeff (n : ℕ) : ℝ :=
  if n = 0 then 1 else -sqrtSubCoeff n

/-- Exact first-order recurrence `2 * (j + 1) * a_{j+1} = (2 * j - 1) * a_j` for all `j : ℕ`. -/
lemma sqrtSignedCoeff_rec (j : ℕ) :
    2 * ((j + 1 : ℕ) : ℝ) * sqrtSignedCoeff (j + 1) =
      (2 * (j : ℝ) - 1) * sqrtSignedCoeff j := by
  cases j with
  | zero =>
    simp only [sqrtSignedCoeff, Nat.succ_ne_zero, ↓reduceIte, sqrtSubCoeff_succ_eq,
      centralBinomRatio, Nat.cast_zero, mul_zero, zero_add, Nat.cast_one]
    norm_num
  | succ m =>
    simp only [sqrtSignedCoeff, Nat.succ_ne_zero, ↓reduceIte]
    rw [sqrtSubCoeff_succ_eq (m + 1), sqrtSubCoeff_succ_eq m, centralBinomRatio]
    push_cast
    have h1 : (2 * (m : ℝ) + 2) ≠ 0 := by positivity
    have h2 : (2 * ((m : ℝ) + 1) + 2) ≠ 0 := by positivity
    field_simp [h1, h2]; ring

/-- Exact Cauchy-product identity `∑_{j=0}^n a_j a_{n-j} = 1` (`n=0`), `-1` (`n=1`), `0` (`n≥2`),
proved purely algebraically from the recurrence `n * C_n = (n - 2) * C_{n-1}`. -/
lemma cauchy_sqrtSignedCoeff (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, sqrtSignedCoeff p.1 * sqrtSignedCoeff p.2 =
      if n = 0 then 1 else if n = 1 then -1 else 0 := by
  let C : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), sqrtSignedCoeff j * sqrtSignedCoeff (m - j)
  have hanti : ∀ m : ℕ, ∑ p ∈ Finset.antidiagonal m, sqrtSignedCoeff p.1 * sqrtSignedCoeff p.2 = C m :=
    fun m => Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => sqrtSignedCoeff i * sqrtSignedCoeff j) m
  rw [hanti n]
  -- Key algebraic identity: `m * C m = (m - 2) * C (m - 1)` for all `m ≥ 1`!
  have hstep : ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) * C (m + 1) = ((m : ℝ) - 1) * C m := by
    intro m
    let D : ℕ → ℝ := fun r => ∑ j ∈ Finset.range (r + 1), (j : ℝ) * (sqrtSignedCoeff j * sqrtSignedCoeff (r - j))
    -- Symmetry `2 * D r = r * C r`
    have h2D : ∀ r : ℕ, 2 * D r = (r : ℝ) * C r := by
      intro r
      have hrefl : D r = ∑ j ∈ Finset.range (r + 1), ((r - j : ℕ) : ℝ) *
          (sqrtSignedCoeff j * sqrtSignedCoeff (r - j)) := by
        dsimp only [D]
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have h1 : r + 1 - 1 - j = r - j := by omega
        have h2 : r - (r - j) = j := Nat.sub_sub_self hle
        rw [h1, h2, mul_comm (sqrtSignedCoeff (r - j))]
      have hadd : D r + D r = ∑ j ∈ Finset.range (r + 1),
          ((j : ℝ) + ((r - j : ℕ) : ℝ)) * (sqrtSignedCoeff j * sqrtSignedCoeff (r - j)) := by
        nth_rw 2 [hrefl]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hsimp : ∑ j ∈ Finset.range (r + 1),
          ((j : ℝ) + ((r - j : ℕ) : ℝ)) * (sqrtSignedCoeff j * sqrtSignedCoeff (r - j)) =
          (r : ℝ) * C r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hcast : (j : ℝ) + ((r - j : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast Nat.add_sub_of_le hle
        rw [hcast]
      linarith
    -- Recurrence `2 * D (m + 1) = 2 * D m - C m`
    have hrecD : 2 * D (m + 1) = 2 * D m - C m := by
      dsimp only [D, C]
      rw [Finset.mul_sum, Finset.sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
      have hrew : ∑ j ∈ Finset.range (m + 1),
          2 * (((j + 1 : ℕ) : ℝ) * (sqrtSignedCoeff (j + 1) * sqrtSignedCoeff (m + 1 - (j + 1)))) =
          ∑ j ∈ Finset.range (m + 1),
            (2 * (j : ℝ) - 1) * (sqrtSignedCoeff j * sqrtSignedCoeff (m - j)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : m + 1 - (j + 1) = m - j := by omega
        rw [hsub]
        have hr := sqrtSignedCoeff_rec j
        calc 2 * (((j + 1 : ℕ) : ℝ) * (sqrtSignedCoeff (j + 1) * sqrtSignedCoeff (m - j)))
            = (2 * ((j + 1 : ℕ) : ℝ) * sqrtSignedCoeff (j + 1)) * sqrtSignedCoeff (m - j) := by ring
          _ = ((2 * (j : ℝ) - 1) * sqrtSignedCoeff j) * sqrtSignedCoeff (m - j) := by rw [hr]
          _ = (2 * (j : ℝ) - 1) * (sqrtSignedCoeff j * sqrtSignedCoeff (m - j)) := by ring
      rw [hrew, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    linarith [h2D (m + 1), h2D m, hrecD]
  -- Evaluate `C n` inductively from `C 0 = 1`!
  induction n with
  | zero => simp [C, sqrtSignedCoeff]
  | succ k ih =>
    have hs := hstep k
    cases k with
    | zero =>
      simp only [Nat.cast_zero, zero_sub, zero_add, Nat.cast_one, one_mul] at hs
      simp only [↓reduceIte] at ih
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      linarith
    | succ m =>
      cases m with
      | zero =>
        change ((0 + 1 + 1 : ℕ) : ℝ) * C (0 + 1 + 1) = (((0 + 1 : ℕ) : ℝ) - 1) * C (0 + 1) at hs
        simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul] at hs
        have hne : ((1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h0 : C (1 + 1) = 0 := (mul_eq_zero.mp hs).resolve_left hne
        rw [h0]; rfl
      | succ r =>
        have ih0 : C (r + 2) = 0 := by
          have h1 : r + 2 ≠ 0 := by omega
          have h2 : r + 2 ≠ 1 := by omega
          simpa [h1, h2] using ih
        rw [ih0, mul_zero] at hs
        have hne : ((r + 2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have h0 : C (r + 2 + 1) = 0 := (mul_eq_zero.mp hs).resolve_left hne
        have h1 : r + 2 + 1 ≠ 0 := by omega
        have h2 : r + 2 + 1 ≠ 1 := by omega
        simpa [h1, h2] using h0

private lemma clm_pow_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) : ∀ n : ℕ, ‖T ^ n‖ ≤ 1
  | 0 => ContinuousLinearMap.norm_id_le
  | n + 1 => by
    rw [pow_succ']
    calc ‖T * T ^ n‖ ≤ ‖T‖ * ‖T ^ n‖ := ContinuousLinearMap.opNorm_comp_le T (T ^ n)
      _ ≤ 1 * 1 := mul_le_mul hT (clm_pow_norm_le_one hT n) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- Elementary symmetric operator square root: for any real Hilbert space `E` and any symmetric
bounded linear operator `T : E →L[ℝ] E` with `‖T‖ ≤ 1`, there exists a symmetric bounded linear
operator `S : E →L[ℝ] E` satisfying `S * S = 1 - T` (equivalently `‖S x‖² = ‖x‖² - ⟪x, T x⟫`). -/
theorem exists_symm_sqrt_one_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E}
    (hT_symm : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫) (hT_norm : ‖T‖ ≤ 1) :
    ∃ S : E →L[ℝ] E,
      (∀ x y : E, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
      S * S = 1 - T ∧
      (∀ x : E, ‖S x‖ ^ 2 = ‖x‖ ^ 2 - ⟪x, T x⟫) := by
  let term : ℕ → (E →L[ℝ] E) := fun n => sqrtSignedCoeff n • (T ^ n)
  have hnorm_le : ∀ n : ℕ, ‖term n‖ ≤ |sqrtSignedCoeff n| := fun n => by
    dsimp only [term]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (clm_pow_norm_le_one hT_norm n)
  have hsumm_abs : Summable (fun n : ℕ => |sqrtSignedCoeff n|) := by
    have heq : (fun n : ℕ => |sqrtSignedCoeff (n + 1)|) = fun n => sqrtSubCoeff (n + 1) := by
      ext n
      simp [sqrtSignedCoeff, abs_of_nonneg (sqrtSubCoeff_nonneg (n + 1))]
    rw [← summable_nat_add_iff 1, heq]
    exact (summable_nat_add_iff 1).mpr summable_sqrtSubCoeff
  have hsumm_norm : Summable (fun n : ℕ => ‖term n‖) :=
    hsumm_abs.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_le
  have hsumm : Summable term := hsumm_norm.of_norm
  set S : E →L[ℝ] E := ∑' n : ℕ, term n
  -- Step 1: `S` is symmetric because every `T^n` is symmetric
  have hTpow_symm : ∀ (n : ℕ) (x y : E), ⟪(T ^ n) x, y⟫ = ⟪x, (T ^ n) y⟫ := by
    intro n
    induction n with
    | zero => intro x y; simp [one_apply_eq_self]
    | succ n ih =>
      intro x y
      have h1 : (T ^ (n + 1)) x = T ((T ^ n) x) := by rw [pow_succ']; rfl
      have h2 : (T ^ (n + 1)) y = (T ^ n) (T y) := by rw [pow_succ]; rfl
      rw [h1, hT_symm, ih, ← h2]
  have hS_symm : ∀ x y : E, ⟪S x, y⟫ = ⟪x, S y⟫ := by
    intro x y
    let L1 : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (innerSL ℝ y).comp (ContinuousLinearMap.apply ℝ E x)
    let L2 : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (innerSL ℝ x).comp (ContinuousLinearMap.apply ℝ E y)
    have hL1 : ⟪S x, y⟫ = ∑' n, ⟪term n x, y⟫ := by
      have h1 := L1.map_tsum hsumm
      simp only [L1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        innerSL_apply_apply] at h1
      simpa only [real_inner_comm] using h1
    have hL2 : ⟪x, S y⟫ = ∑' n, ⟪x, term n y⟫ := by
      simpa [L2, S] using L2.map_tsum hsumm
    rw [hL1, hL2]
    refine tsum_congr fun n => ?_
    simp only [term, smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [hTpow_symm n x y]
  -- Step 2: `S * S = 1 - T` via norm-convergent Cauchy product (`tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm`)
  have hSS : S * S = 1 - T := by
    have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsumm_norm hsumm_norm
    rw [hprod]
    have hterm_anti : ∀ n : ℕ,
        (∑ p ∈ Finset.antidiagonal n, term p.1 * term p.2) =
          (if n = 0 then (1 : E →L[ℝ] E) else if n = 1 then -T else 0) := by
      intro n
      have h1 : ∑ p ∈ Finset.antidiagonal n, term p.1 * term p.2 =
          (∑ p ∈ Finset.antidiagonal n, sqrtSignedCoeff p.1 * sqrtSignedCoeff p.2) • (T ^ n) := by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        dsimp only [term]
        rw [smul_mul_smul_comm, ← pow_add, hsum]
      rw [h1, cauchy_sqrtSignedCoeff n]
      match n with
      | 0 => simp
      | 1 => simp
      | n + 2 => simp
    simp_rw [hterm_anti]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ))]
    · simp [sub_eq_add_neg]
    · intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [hn.1, hn.2]
  -- Step 3: `‖S x‖² = ⟪S x, S x⟫ = ⟪x, (S * S) x⟫ = ‖x‖² - ⟪x, T x⟫`
  refine ⟨S, hS_symm, hSS, fun x => ?_⟩
  rw [← real_inner_self_eq_norm_sq, hS_symm x (S x)]
  have hmul : S (S x) = (S * S) x := rfl
  rw [hmul, hSS, sub_apply, one_apply_eq_self, inner_sub_right, real_inner_self_eq_norm_sq]

/-- For a bounded linear operator `B : E →L[ℝ] F` between real Hilbert spaces with `‖B‖ ≤ 1`,
`T = B ∘L B† : F →L[ℝ] F` is symmetric with `‖T‖ ≤ 1` and `⟪x, T x⟫ = ‖B† x‖²`. -/
lemma contraction_self_adjoint_sqrt {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (B : E →L[ℝ] F) (hB : ‖B‖ ≤ 1) :
    ∃ S : F →L[ℝ] F,
      (∀ x y : F, ⟪S x, y⟫ = ⟪x, S y⟫) ∧
      (∀ x : F, ‖S x‖ ^ 2 + ‖B.adjoint x‖ ^ 2 = ‖x‖ ^ 2) := by
  let T : F →L[ℝ] F := B.comp B.adjoint
  have hT_symm : ∀ x y : F, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => by
    change ⟪B (B.adjoint x), y⟫ = ⟪x, B (B.adjoint y)⟫
    calc ⟪B (B.adjoint x), y⟫ = ⟪B.adjoint x, B.adjoint y⟫ :=
          (ContinuousLinearMap.adjoint_inner_right B (B.adjoint x) y).symm
      _ = ⟪x, B (B.adjoint y)⟫ := ContinuousLinearMap.adjoint_inner_left B (B.adjoint y) x
  have hT_norm : ‖T‖ ≤ 1 := by
    calc ‖B.comp B.adjoint‖ ≤ ‖B‖ * ‖B.adjoint‖ := ContinuousLinearMap.opNorm_comp_le B B.adjoint
      _ = ‖B‖ * ‖B‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * 1 := mul_le_mul hB hB (norm_nonneg B) zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨S, hS_symm, _, hS_sq⟩ := exists_symm_sqrt_one_sub hT_symm hT_norm
  refine ⟨S, hS_symm, fun x => ?_⟩
  have hTx : ⟪x, T x⟫ = ‖B.adjoint x‖ ^ 2 := by
    change ⟪x, B (B.adjoint x)⟫ = ‖B.adjoint x‖ ^ 2
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  linarith [hS_sq x, hTx]

/-! ### Section 2: Finite-Grid Hilbert-Space Compression Isometry (`exists_grid_compression_isometry`) -/

/-- Auxiliary finite-grid target space `Z(n, H, K) = ℓ²(Fin n; K ⊕₂ ℓ²(Fin n; H))`. -/
abbrev GridTarget (n : ℕ) (H K : Type*) :=
  PiLp 2 (fun _ : Fin n => WithLp 2 (K × PiLp 2 (fun _ : Fin n => H)))

/-- Normalized `K`-component time integral `I_K v = (√n)⁻¹ • ∑_r (v r).1` on `GridTarget n H K`. -/
noncomputable def gridTimeIntegral (n : ℕ) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] :
    GridTarget n H K →L[ℝ] K :=
  LinearMap.mkContinuous
    { toFun := fun v => (Real.sqrt (n : ℝ))⁻¹ • ∑ r : Fin n, (WithLp.ofLp (v r)).1
      map_add' := fun v₁ v₂ => by
        simp only [PiLp.add_apply, WithLp.ofLp_add, Prod.fst_add, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c v => by
        simp only [PiLp.smul_apply, WithLp.ofLp_smul, Prod.smul_fst, ← Finset.smul_sum, RingHom.id_apply]
        rw [smul_comm] }
    1
    (fun v => by
      change ‖(Real.sqrt (n : ℝ))⁻¹ • ∑ r : Fin n, (WithLp.ofLp (v r)).1‖ ≤ 1 * ‖v‖
      rw [one_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt_pos.le)]
        have hsum_le : ‖∑ r : Fin n, (WithLp.ofLp (v r)).1‖ ≤ ∑ r : Fin n, ‖v r‖ := by
          calc ‖∑ r : Fin n, (WithLp.ofLp (v r)).1‖
              ≤ ∑ r : Fin n, ‖(WithLp.ofLp (v r)).1‖ := norm_sum_le _ _
            _ ≤ ∑ r : Fin n, ‖v r‖ := Finset.sum_le_sum fun r _ => by
                have hsq : ‖(WithLp.ofLp (v r)).1‖ ^ 2 ≤ ‖v r‖ ^ 2 := by
                  rw [WithLp.prod_norm_sq_eq_of_L2]
                  change ‖(v r).fst‖ ^ 2 ≤ ‖(v r).fst‖ ^ 2 + ‖(v r).snd‖ ^ 2
                  linarith [sq_nonneg ‖(v r).snd‖]
                exact le_of_sq_le_sq hsq (norm_nonneg _)
        have hcs : (∑ r : Fin n, ‖v r‖) ^ 2 ≤ (n : ℝ) * ∑ r : Fin n, ‖v r‖ ^ 2 := by
          have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) (fun r => ‖v r‖)
          simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] using h1
        have hnorm_sq : ‖v‖ ^ 2 = ∑ r : Fin n, ‖v r‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
        have hsum_bound : ∑ r : Fin n, ‖v r‖ ≤ Real.sqrt (n : ℝ) * ‖v‖ := by
          have hsq : (∑ r : Fin n, ‖v r‖) ^ 2 ≤ (Real.sqrt (n : ℝ) * ‖v‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hn_pos), hnorm_sq]; exact hcs
          exact le_of_sq_le_sq hsq (mul_nonneg hsqrt_pos.le (norm_nonneg _))
        calc (Real.sqrt (n : ℝ))⁻¹ * ‖∑ r : Fin n, (WithLp.ofLp (v r)).1‖
            ≤ (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ) * ‖v‖) :=
              mul_le_mul_of_nonneg_left (le_trans hsum_le hsum_bound) (inv_nonneg.mpr hsqrt_pos.le)
          _ = ‖v‖ := by rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt_pos), one_mul])

/-- First-`j`-slots indicator vector in `GridTarget n H K` with `K`-value `(√n)⁻¹ • g`. -/
noncomputable def gridSlotVec (n j : ℕ) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] :
    K →L[ℝ] GridTarget n H K :=
  LinearMap.mkContinuous
    { toFun := fun g => WithLp.toLp 2 fun r : Fin n =>
        WithLp.toLp 2 (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, 0) else (0, 0))
      map_add' := fun g₁ g₂ => by
        apply WithLp.ofLp_injective 2; funext r
        apply WithLp.ofLp_injective 2
        change (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • (g₁ + g₂), (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)) =
          (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g₁, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)) +
          (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g₂, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0))
        by_cases hr : r.val < j
        · simp only [hr, ↓reduceIte, Prod.mk_add_mk, add_zero, smul_add]
        · simp only [hr, ↓reduceIte, Prod.mk_add_mk, add_zero]
      map_smul' := fun c g => by
        apply WithLp.ofLp_injective 2; funext r
        apply WithLp.ofLp_injective 2
        change (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • (c • g), (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)) =
          c • (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0))
        by_cases hr : r.val < j
        · simp only [hr, ↓reduceIte, Prod.smul_mk, smul_zero]; rw [smul_comm]
        · simp only [hr, ↓reduceIte, Prod.smul_mk, smul_zero] }
    1
    (fun g => by
      change ‖WithLp.toLp 2 fun r : Fin n =>
          WithLp.toLp 2 (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H)))
            else (0, 0))‖ ≤ 1 * ‖g‖
      rw [one_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h0 : (WithLp.toLp 2 fun r : Fin 0 =>
            WithLp.toLp 2 (if r.val < j then ((Real.sqrt ((0 : ℕ) : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin 0 => H)))
              else (0, 0))) = 0 := by
          apply WithLp.ofLp_injective 2; funext r; exact Fin.elim0 r
        rw [h0, norm_zero]; exact norm_nonneg g
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        have hsq : ‖WithLp.toLp 2 fun r : Fin n =>
            WithLp.toLp 2 (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H)))
              else (0, 0))‖ ^ 2 ≤ ‖g‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          calc ∑ r : Fin n, ‖WithLp.toLp 2 (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H)))
                else (0, 0))‖ ^ 2
              ≤ ∑ _r : Fin n, (n : ℝ)⁻¹ * ‖g‖ ^ 2 := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [WithLp.prod_norm_sq_eq_of_L2]
                by_cases hr : r.val < j
                · simp only [hr, ↓reduceIte]
                  change ‖(Real.sqrt (n : ℝ))⁻¹ • g‖ ^ 2 + ‖(0 : PiLp 2 (fun _ : Fin n => H))‖ ^ 2 ≤ _
                  rw [norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
                    Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
                    Real.sq_sqrt (le_of_lt hn_pos)]
                · simp only [hr, ↓reduceIte]
                  change ‖(0 : K)‖ ^ 2 + ‖(0 : PiLp 2 (fun _ : Fin n => H))‖ ^ 2 ≤ _
                  rw [norm_zero, norm_zero, zero_pow two_ne_zero, add_zero]
                  exact mul_nonneg (inv_nonneg.mpr (le_of_lt hn_pos)) (sq_nonneg _)
            _ = (n : ℝ) * ((n : ℝ)⁻¹ * ‖g‖ ^ 2) := by
                simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ = ‖g‖ ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hn_pos), one_mul]
        exact le_of_sq_le_sq hsq (norm_nonneg _))

lemma gridSlotVec_norm_sq (n j : ℕ) (hj : j ≤ n) (hn : 0 < n) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] (g : K) :
    ‖(gridSlotVec n j (H := H) g)‖ ^ 2 = ((j : ℝ) / (n : ℝ)) * ‖g‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ r : Fin n,
      ‖(gridSlotVec n j (H := H) g) r‖ ^ 2 = if r.val < j then (n : ℝ)⁻¹ * ‖g‖ ^ 2 else 0 := fun r => by
    have hval : (gridSlotVec n j (H := H) g) r =
        WithLp.toLp 2 (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H)))
          else (0, 0)) := rfl
    rw [hval, WithLp.prod_norm_sq_eq_of_L2]
    by_cases hr : r.val < j
    · simp only [hr, ↓reduceIte]
      change ‖(Real.sqrt (n : ℝ))⁻¹ • g‖ ^ 2 + ‖(0 : PiLp 2 (fun _ : Fin n => H))‖ ^ 2 = _
      rw [norm_zero, zero_pow two_ne_zero, add_zero, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
        Real.sq_sqrt (le_of_lt hn_pos)]
    · simp only [hr, ↓reduceIte]
      change ‖(0 : K)‖ ^ 2 + ‖(0 : PiLp 2 (fun _ : Fin n => H))‖ ^ 2 = 0
      rw [norm_zero, norm_zero, zero_pow two_ne_zero, add_zero]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun r : Fin n => r.val < j)).card = j := by
    have heq : Finset.univ.filter (fun r : Fin n => r.val < j) =
        (Finset.range j).attach.image (fun ⟨m, hm⟩ => ⟨m, lt_of_lt_of_le (Finset.mem_range.mp hm) hj⟩) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · intro hr; exact ⟨⟨r.val, Finset.mem_range.mpr hr⟩, rfl⟩
      · rintro ⟨⟨m, hm⟩, hrm⟩; rw [← hrm]; exact Finset.mem_range.mp hm
    rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
      Finset.card_attach, Finset.card_range]
  rw [hcard, div_eq_mul_inv, mul_assoc]

lemma inner_gridSlotVec_eq_timeIntegral (n j : ℕ) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (g : K) (v : GridTarget n H K) (hsupp : ∀ r : Fin n, j ≤ r.val → v r = 0) :
    ⟪gridSlotVec n j (H := H) g, v⟫ = ⟪g, gridTimeIntegral n v⟫ := by
  rw [PiLp.inner_apply]
  have hterm : ∀ r : Fin n,
      ⟪(gridSlotVec n j (H := H) g) r, v r⟫ = (Real.sqrt (n : ℝ))⁻¹ * ⟪(WithLp.ofLp (v r)).1, g⟫ := fun r => by
    by_cases hr : r.val < j
    · rw [WithLp.prod_inner_apply]
      have h1 : (WithLp.ofLp ((gridSlotVec n j (H := H) g) r)).1 = (Real.sqrt (n : ℝ))⁻¹ • g := by
        change (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)).1 = _
        simp [hr]
      have h2 : (WithLp.ofLp ((gridSlotVec n j (H := H) g) r)).2 = 0 := by
        change (if r.val < j then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)).2 = _
        simp [hr]
      change ⟪(WithLp.ofLp ((gridSlotVec n j (H := H) g) r)).1, (WithLp.ofLp (v r)).1⟫ +
        ⟪(WithLp.ofLp ((gridSlotVec n j (H := H) g) r)).2, (WithLp.ofLp (v r)).2⟫ = _
      rw [h1, h2, inner_zero_left, add_zero, real_inner_smul_left, real_inner_comm]
    · have hv0 : v r = 0 := hsupp r (Nat.le_of_not_lt hr)
      rw [hv0, inner_zero_right]
      simp [inner_zero_left]
  simp_rw [hterm, ← Finset.mul_sum]
  change (Real.sqrt (n : ℝ))⁻¹ * ∑ r : Fin n, ⟪(WithLp.ofLp (v r)).1, g⟫ =
    ⟪g, (Real.sqrt (n : ℝ))⁻¹ • ∑ r : Fin n, (WithLp.ofLp (v r)).1⟫
  rw [real_inner_smul_right, inner_sum]
  congr 1; refine Finset.sum_congr rfl fun r _ => real_inner_comm _ _

/-- Fresh extra `H`-summand injection at slot `0` and extra copy index `j₀ : Fin n`. -/
noncomputable def gridFreshVec (n : ℕ) (hn : 0 < n) (j₀ : Fin n) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] :
    H →L[ℝ] GridTarget n H K :=
  LinearMap.mkContinuous
    { toFun := fun x => WithLp.toLp 2 fun r : Fin n =>
        WithLp.toLp 2 (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x else 0)
          else (0, 0))
      map_add' := fun x₁ x₂ => by
        apply WithLp.ofLp_injective 2; funext r
        apply WithLp.ofLp_injective 2
        change (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x₁ + x₂ else 0) else (0, 0)) =
          (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x₁ else 0) else (0, 0)) +
          (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x₂ else 0) else (0, 0))
        by_cases hr : r = ⟨0, hn⟩
        · simp only [hr, ↓reduceIte, Prod.mk_add_mk, add_zero]
          congr 1; apply WithLp.ofLp_injective 2; funext m
          change (if m = j₀ then x₁ + x₂ else 0) = (if m = j₀ then x₁ else 0) + (if m = j₀ then x₂ else 0)
          by_cases hm : m = j₀ <;> simp [hm]
        · simp only [hr, ↓reduceIte, Prod.mk_add_mk, add_zero]
      map_smul' := fun c x => by
        apply WithLp.ofLp_injective 2; funext r
        apply WithLp.ofLp_injective 2
        change (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then c • x else 0) else (0, 0)) =
          c • (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x else 0) else (0, 0))
        by_cases hr : r = ⟨0, hn⟩
        · simp only [hr, ↓reduceIte, Prod.smul_mk, smul_zero]
          congr 1; apply WithLp.ofLp_injective 2; funext m
          change (if m = j₀ then c • x else 0) = c • (if m = j₀ then x else 0)
          by_cases hm : m = j₀ <;> simp [hm]
        · simp only [hr, ↓reduceIte, Prod.smul_mk, smul_zero] }
    1
    (fun x => by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 fun r : Fin n =>
          WithLp.toLp 2 (if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m : Fin n => if m = j₀ then x else 0)
            else (0, 0))‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp only [↓reduceIte, WithLp.prod_norm_sq_eq_of_L2]
          change ‖(0 : K)‖ ^ 2 + ‖WithLp.toLp 2 (fun m : Fin n => if m = j₀ then x else 0)‖ ^ 2 = ‖x‖ ^ 2
          rw [norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j₀]
          · simp
          · intro m _ hm; simp [hm]
          · intro h; exact (h (Finset.mem_univ j₀)).elim
        · intro r _ hr; simp [hr]
        · intro h; exact (h (Finset.mem_univ _)).elim
      exact le_of_sq_le_sq (le_of_eq hsq) (norm_nonneg x))

lemma gridFreshVec_norm_sq (n : ℕ) (hn : 0 < n) (j₀ : Fin n) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] (x : H) :
    ‖gridFreshVec n hn j₀ (K := K) x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [gridFreshVec, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
      ↓reduceIte, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0 : K)‖ ^ 2 + ‖WithLp.toLp 2 (fun m : Fin n => if m = j₀ then x else 0)‖ ^ 2 = ‖x‖ ^ 2
    rw [norm_zero, zero_pow two_ne_zero, zero_add, PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j₀]
    · simp
    · intro m _ hm; simp [hm]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  · intro r _ hr; simp [gridFreshVec, hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma gridFreshVec_inner_zero (n : ℕ) (hn : 0 < n) (j₀ : Fin n) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (v : GridTarget n H K) (hv : ∀ r : Fin n, (WithLp.ofLp (v r)).2 j₀ = 0) (x : H) :
    ⟪v, gridFreshVec n hn j₀ (K := K) x⟫ = 0 := by
  rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, hn⟩]
  · rw [WithLp.prod_inner_apply]
    have h1 : (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) ⟨0, hn⟩)).1 = 0 := by
      change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then ((0 : K), _) else (0, 0)).1 = 0
      simp
    have h2 : (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) ⟨0, hn⟩)).2 =
        WithLp.toLp 2 (fun m : Fin n => if m = j₀ then x else 0) := by
      change (if (⟨0, hn⟩ : Fin n) = ⟨0, hn⟩ then ((0 : K), _) else (0, 0)).2 = _
      simp
    change ⟪(WithLp.ofLp (v ⟨0, hn⟩)).1, (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) ⟨0, hn⟩)).1⟫ +
      ⟪(WithLp.ofLp (v ⟨0, hn⟩)).2, (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) ⟨0, hn⟩)).2⟫ = 0
    rw [h1, h2, inner_zero_right, zero_add, PiLp.inner_apply, Finset.sum_eq_single j₀]
    · change ⟪(WithLp.ofLp (v ⟨0, hn⟩)).2 j₀, if j₀ = j₀ then x else 0⟫ = 0
      rw [hv ⟨0, hn⟩, inner_zero_left]
    · intro m _ hm
      change ⟪(WithLp.ofLp (v ⟨0, hn⟩)).2 m, if m = j₀ then x else 0⟫ = 0
      simp [hm]
    · intro h; exact (h (Finset.mem_univ j₀)).elim
  · intro r _ hr
    have h0 : (gridFreshVec n hn j₀ (K := K) x) r = 0 := by
      apply WithLp.ofLp_injective 2
      change (if r = ⟨0, hn⟩ then ((0 : K), _) else (0, 0)) = (0, 0)
      simp [hr]
    rw [h0, inner_zero_right]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma gridTimeIntegral_freshVec (n : ℕ) (hn : 0 < n) (j₀ : Fin n) {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K] (x : H) :
    gridTimeIntegral n (gridFreshVec n hn j₀ (K := K) x) = 0 := by
  change (Real.sqrt (n : ℝ))⁻¹ • ∑ r : Fin n, (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) r)).1 = 0
  have h0 : ∀ r : Fin n, (WithLp.ofLp ((gridFreshVec n hn j₀ (K := K) x) r)).1 = 0 := fun r => by
    change (if r = ⟨0, hn⟩ then ((0 : K), _) else (0, 0)).1 = 0
    by_cases hr : r = ⟨0, hn⟩ <;> simp [hr]
  rw [Finset.sum_eq_zero (fun r _ => h0 r), smul_zero]

set_option maxHeartbeats 400000 in
/-- **Finite-Grid Hilbert-Space Compression Isometry (Paper III, Block Compression Lemma core):**
Given a filtration of orthogonal projections `E : Fin (n + 1) → (H →L[ℝ] H)` with `E 0 = 0`,
`E (Fin.last n) = 1`, and a bounded linear map `W : H →L[ℝ] K` satisfying
`‖W (E j f)‖² ≤ (j / n) * ‖E j f‖²` for all `j` and `f`,
there exists a linear isometry `U : H →L[ℝ] GridTarget n H K` such that:
1. `‖U f‖ = ‖f‖` for all `f : H`,
2. for every `j : Fin (n + 1)` and `r : Fin n` with `j.val ≤ r.val`, `(U (E j f)) r = 0`,
3. `gridTimeIntegral n (U f) = W f` for all `f : H`. -/
theorem exists_grid_compression_isometry {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (n : ℕ) (hn : 0 < n)
    (E : Fin (n + 1) → (H →L[ℝ] H))
    (hE0 : E 0 = 0)
    (hEn : E (Fin.last n) = 1)
    (hE_symm : ∀ j x y, ⟪E j x, y⟫ = ⟪x, E j y⟫)
    (hE_nested : ∀ i j : Fin (n + 1), i ≤ j → E i * E j = E i)
    (W : H →L[ℝ] K)
    (hW : ∀ (j : Fin (n + 1)) (f : H), ‖W (E j f)‖ ^ 2 ≤ ((j.val : ℝ) / (n : ℝ)) * ‖E j f‖ ^ 2) :
    ∃ U : H →L[ℝ] GridTarget n H K,
      (∀ f : H, ‖U f‖ = ‖f‖) ∧
      (∀ (j : Fin (n + 1)) (f : H) (r : Fin n), j.val ≤ r.val → (U (E j f)) r = 0) ∧
      (∀ f : H, gridTimeIntegral n (U f) = W f) := by
  have hE_comm : ∀ i j : Fin (n + 1), i ≤ j → E j * E i = E i := fun i j hij => by
    apply ContinuousLinearMap.ext; intro f
    apply ext_inner_right ℝ; intro y
    have h3 : (E i * E j) y = E i y := congrArg (fun T => T y) (hE_nested i j hij)
    change ⟪E j (E i f), y⟫ = ⟪E i f, y⟫
    rw [hE_symm j (E i f) y, hE_symm i f (E j y)]
    change ⟪f, (E i * E j) y⟫ = ⟪E i f, y⟫
    rw [h3, ← hE_symm i f y]
  -- Induct on `k ≤ n` constructing partial isometry `U_k` on `E ⟨k, hk⟩ H`
  have hstep : ∀ k : ℕ, (hk : k ≤ n) →
      ∃ U : H →L[ℝ] GridTarget n H K,
        (U.comp (E ⟨k, Nat.lt_succ_of_le hk⟩) = U) ∧
        (∀ f : H, ‖U f‖ ^ 2 = ‖E ⟨k, Nat.lt_succ_of_le hk⟩ f‖ ^ 2) ∧
        (∀ (j : Fin (n + 1)), j.val ≤ k → ∀ (f : H) (r : Fin n), j.val ≤ r.val → (U (E j f)) r = 0) ∧
        (∀ (f : H) (r m : Fin n), k ≤ m.val → (WithLp.ofLp ((U f) r)).2 m = 0) ∧
        (∀ f : H, gridTimeIntegral n (U f) = W (E ⟨k, Nat.lt_succ_of_le hk⟩ f)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, by simp, fun f => by simp [hE0], fun j hj f r _ => by simp,
        fun f r m _ => by simp, fun f => by simp [hE0]⟩
    | succ k ih =>
      intro hk1
      have hk : k ≤ n := Nat.le_of_succ_le hk1
      have hk_lt : k < n := hk1
      obtain ⟨U₀, hU₀_E, hU₀_iso, hU₀_supp, hU₀_extra, hU₀_int⟩ := ih hk
      set Ek : H →L[ℝ] H := E ⟨k, Nat.lt_succ_of_le hk⟩
      set Ek1 : H →L[ℝ] H := E ⟨k + 1, Nat.lt_succ_of_le hk1⟩
      set D : H →L[ℝ] H := Ek1 - Ek
      have hEk_le : (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) ≤ ⟨k + 1, Nat.lt_succ_of_le hk1⟩ :=
        Nat.le_succ k
      have hEk_idem : Ek * Ek = Ek := hE_nested _ _ le_rfl
      have hEk1_idem : Ek1 * Ek1 = Ek1 := hE_nested _ _ le_rfl
      have hEk_Ek1 : Ek * Ek1 = Ek := hE_nested _ _ hEk_le
      have hEk1_Ek : Ek1 * Ek = Ek := hE_comm _ _ hEk_le
      have hD_symm : ∀ x y : H, ⟪D x, y⟫ = ⟪x, D y⟫ := fun x y => by
        change ⟪Ek1 x - Ek x, y⟫ = ⟪x, Ek1 y - Ek y⟫
        rw [inner_sub_left, inner_sub_right, hE_symm _ x y, hE_symm _ x y]
      have hD_idem : D * D = D := by
        dsimp only [D]; rw [sub_mul, mul_sub, mul_sub, hEk1_idem, hEk_Ek1, hEk1_Ek, hEk_idem]; abel
      have hEk_D : Ek * D = 0 := by dsimp only [D]; rw [mul_sub, hEk_Ek1, hEk_idem, sub_self]
      have hD_Ek : D * Ek = 0 := by dsimp only [D]; rw [sub_mul, hEk1_Ek, hEk_idem, sub_self]
      have hD_Ek1 : D * Ek1 = D := by dsimp only [D]; rw [sub_mul, hEk1_idem, hEk_Ek1]
      have hPyth_E : ∀ x : H, ‖Ek1 x‖ ^ 2 = ‖Ek x‖ ^ 2 + ‖D x‖ ^ 2 := fun x => by
        have hsplit : Ek1 x = Ek x + D x := by simp [D]
        have horth : ⟪Ek x, D x⟫ = 0 := by
          rw [hE_symm _ x (D x)]
          change ⟪x, (Ek * D) x⟫ = 0
          rw [hEk_D]; simp
        rw [hsplit, norm_add_sq_real, horth]; ring
      -- Polarization gives `⟪U₀ x, U₀ y⟫ = ⟪Ek x, Ek y⟫`
      have hU₀_inner : ∀ x y : H, ⟪U₀ x, U₀ y⟫ = ⟪Ek x, Ek y⟫ := fun x y => by
        have h1 := hU₀_iso (x + y)
        have h2 := hU₀_iso x
        have h3 := hU₀_iso y
        rw [map_add, map_add, norm_add_sq_real, norm_add_sq_real] at h1
        linarith
      -- Define `C : K →L[ℝ] GridTarget n H K` by `C g = gridSlotVec n (k + 1) g - U₀ (Ek (W† g))`
      let C : K →L[ℝ] GridTarget n H K :=
        gridSlotVec n (k + 1) - U₀.comp (Ek.comp W.adjoint)
      -- Orthogonality `⟪U₀ f, C g⟫ = 0` for all `f : H, g : K`
      have hU₀_orth_C : ∀ (f : H) (g : K), ⟪U₀ f, C g⟫ = 0 := fun f g => by
        have hUf_supp : ∀ r : Fin n, k + 1 ≤ r.val → (U₀ f) r = 0 := fun r hr => by
          have h1 : U₀ f = U₀ (Ek f) := (congrArg (fun T => T f) hU₀_E).symm
          rw [h1]
          exact hU₀_supp ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl f r (Nat.le_of_succ_le hr)
        have hinner1 : ⟪U₀ f, gridSlotVec n (k + 1) (H := H) g⟫ = ⟪Ek f, Ek (W.adjoint g)⟫ := by
          rw [real_inner_comm, inner_gridSlotVec_eq_timeIntegral n (k + 1) g (U₀ f) hUf_supp,
            hU₀_int f, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_right]
          have h1 : Ek (Ek f) = Ek f := congrArg (fun T => T f) hEk_idem
          conv_lhs => rw [← h1]
          exact hE_symm _ (Ek f) (W.adjoint g)
        have hinner2 : ⟪U₀ f, U₀ (Ek (W.adjoint g))⟫ = ⟪Ek f, Ek (W.adjoint g)⟫ := by
          rw [hU₀_inner]
          have h1 : Ek (Ek (W.adjoint g)) = Ek (W.adjoint g) := congrArg (fun T => T (W.adjoint g)) hEk_idem
          rw [h1]
        change ⟪U₀ f, gridSlotVec n (k + 1) (H := H) g - U₀ (Ek (W.adjoint g))⟫ = 0
        rw [inner_sub_right, hinner1, hinner2, sub_self]
      -- Norm bound `‖D (W† g)‖ ≤ ‖C g‖`
      have hC_ge : ∀ g : K, ‖D (W.adjoint g)‖ ≤ ‖C g‖ := fun g => by
        have hC_sq : ‖C g‖ ^ 2 = ((k + 1 : ℝ) / (n : ℝ)) * ‖g‖ ^ 2 - ‖Ek (W.adjoint g)‖ ^ 2 := by
          have hsplit : gridSlotVec n (k + 1) (H := H) g = C g + U₀ (Ek (W.adjoint g)) :=
            (sub_add_cancel (gridSlotVec n (k + 1) (H := H) g) (U₀ (Ek (W.adjoint g)))).symm
          have hpyth := congrArg (fun v => ‖v‖ ^ 2) hsplit
          have h1 : Ek (Ek (W.adjoint g)) = Ek (W.adjoint g) := congrArg (fun T => T (W.adjoint g)) hEk_idem
          have horth' : ⟪C g, U₀ (Ek (W.adjoint g))⟫ = 0 := by
            rw [real_inner_comm]; exact hU₀_orth_C _ g
          rw [norm_add_sq_real, horth', gridSlotVec_norm_sq n (k + 1) hk1 hn g, hU₀_iso, h1] at hpyth
          push_cast at hpyth ⊢
          linarith
        have hWE_bound : ‖Ek1 (W.adjoint g)‖ ^ 2 ≤ ((k + 1 : ℝ) / (n : ℝ)) * ‖g‖ ^ 2 := by
          have hnorm_WE : ‖W.comp Ek1‖ ≤ Real.sqrt ((k + 1 : ℝ) / (n : ℝ)) := by
            refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
            have h1 := hW ⟨k + 1, Nat.lt_succ_of_le hk1⟩ f
            have hEk1_norm : ‖Ek1 f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
              have hdiff : ‖f‖ ^ 2 = ‖Ek1 f‖ ^ 2 + ‖f - Ek1 f‖ ^ 2 := by
                have horth : ⟪Ek1 f, f - Ek1 f⟫ = 0 := by
                  rw [inner_sub_right, hE_symm _ f (Ek1 f)]
                  have h1' : Ek1 (Ek1 f) = Ek1 f := congrArg (fun T => T f) hEk1_idem
                  rw [h1', hE_symm _ f f, sub_self]
                have hsp : f = Ek1 f + (f - Ek1 f) := by abel
                conv_lhs => rw [hsp]
                rw [norm_add_sq_real, horth]; ring
              linarith [sq_nonneg ‖f - Ek1 f‖]
            have hsq : ‖W (Ek1 f)‖ ^ 2 ≤ (Real.sqrt ((k + 1 : ℝ) / (n : ℝ)) * ‖f‖) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by positivity)]
              push_cast at h1 ⊢
              exact le_trans h1 (mul_le_mul_of_nonneg_left hEk1_norm (by positivity))
            exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))
          have hadj_eq : (W.comp Ek1).adjoint = Ek1.comp W.adjoint := by
            apply ContinuousLinearMap.ext; intro y
            apply ext_inner_right ℝ; intro x
            rw [ContinuousLinearMap.adjoint_inner_left]
            change ⟪y, W (Ek1 x)⟫ = ⟪Ek1 (W.adjoint y), x⟫
            rw [hE_symm _ (W.adjoint y) x, ContinuousLinearMap.adjoint_inner_left]
          have hnorm_adj : ‖Ek1.comp W.adjoint‖ ≤ Real.sqrt ((k + 1 : ℝ) / (n : ℝ)) := by
            rw [← hadj_eq, ContinuousLinearMap.adjoint.norm_map]; exact hnorm_WE
          have hle := ContinuousLinearMap.le_opNorm (Ek1.comp W.adjoint) g
          have hmul := le_trans hle (mul_le_mul_of_nonneg_right hnorm_adj (norm_nonneg g))
          have hsq := mul_self_le_mul_self (norm_nonneg _) hmul
          calc ‖Ek1 (W.adjoint g)‖ ^ 2
              = ‖(Ek1.comp W.adjoint) g‖ * ‖(Ek1.comp W.adjoint) g‖ := sq _
            _ ≤ (Real.sqrt ((k + 1 : ℝ) / (n : ℝ)) * ‖g‖) * (Real.sqrt ((k + 1 : ℝ) / (n : ℝ)) * ‖g‖) := hsq
            _ = (Real.sqrt ((k + 1 : ℝ) / (n : ℝ))) ^ 2 * ‖g‖ ^ 2 := by ring
            _ = ((k + 1 : ℝ) / (n : ℝ)) * ‖g‖ ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        have hsq : ‖D (W.adjoint g)‖ ^ 2 ≤ ‖C g‖ ^ 2 := by
          linarith [hPyth_E (W.adjoint g), hWE_bound, hC_sq]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      -- Construct contraction `B : GridTarget n H K →L[ℝ] H` via `LinearMap.extendOfNorm`!
      let R_sub : Submodule ℝ (GridTarget n H K) := LinearMap.range C.toLinearMap
      let M_sub : Submodule ℝ (GridTarget n H K) := R_sub.topologicalClosure
      have hM_cl : IsClosed (M_sub : Set (GridTarget n H K)) := R_sub.isClosed_topologicalClosure
      have : CompleteSpace M_sub := hM_cl.completeSpace_coe
      let C_to_M : K →ₗ[ℝ] M_sub :=
        C.toLinearMap.codRestrict M_sub fun g => R_sub.le_topologicalClosure ⟨g, rfl⟩
      have hC_to_M_dense : DenseRange C_to_M := by
        rw [DenseRange, Dense]
        intro ⟨x, hx⟩
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨z, hzR, hdz⟩ := Metric.mem_closure_iff.mp hx ε hε
        obtain ⟨g, rfl⟩ := hzR
        exact ⟨C_to_M g, ⟨g, rfl⟩, hdz⟩
      have hC_norm_1 : ∀ g : K, ‖(D.comp W.adjoint).toLinearMap g‖ ≤ 1 * ‖C_to_M g‖ := fun g => by
        rw [one_mul]; exact hC_ge g
      let B_on_M : M_sub →L[ℝ] H := (D.comp W.adjoint).toLinearMap.extendOfNorm C_to_M
      have hB_on_M_norm : ‖B_on_M‖ ≤ 1 :=
        LinearMap.opNorm_extendOfNorm_le hC_to_M_dense zero_le_one hC_norm_1
      let projM : GridTarget n H K →L[ℝ] M_sub := M_sub.orthogonalProjectionOnto
      let B : GridTarget n H K →L[ℝ] H := B_on_M.comp projM
      have hB_norm : ‖B‖ ≤ 1 := by
        calc ‖B‖ ≤ ‖B_on_M‖ * ‖projM‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * 1 := mul_le_mul hB_on_M_norm (Submodule.orthogonalProjectionOnto_norm_le M_sub)
              (norm_nonneg projM) zero_le_one
          _ = 1 := one_mul 1
      have hB_C : ∀ g : K, B (C g) = D (W.adjoint g) := fun g => by
        have hproj : projM (C g) = C_to_M g :=
          Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (C_to_M g)
        change B_on_M (projM (C g)) = D (W.adjoint g)
        rw [hproj]
        exact LinearMap.extendOfNorm_eq hC_to_M_dense ⟨1, hC_norm_1⟩ g
      have hB_adj_mem : ∀ x : H, B.adjoint x ∈ M_sub := fun x => by
        rw [← Submodule.orthogonal_orthogonal M_sub]
        intro w hw
        rw [ContinuousLinearMap.adjoint_inner_right]
        have hproj0 : projM w = 0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hw
        change ⟪B_on_M (projM w), x⟫ = 0
        rw [hproj0, map_zero, inner_zero_left]
      -- Closed properties preserved on `M_sub` (hence on `B.adjoint x`):
      have hM_orth_U₀ : ∀ v ∈ M_sub, ∀ f : H, ⟪U₀ f, v⟫ = 0 := fun v hv f => by
        let S_orth : Set (GridTarget n H K) := {w | (innerSL ℝ (U₀ f)) w = 0}
        have hcl : IsClosed S_orth := isClosed_eq (innerSL ℝ (U₀ f)).continuous continuous_const
        have hsub : (R_sub : Set (GridTarget n H K)) ⊆ S_orth := by
          rintro _ ⟨g, rfl⟩; exact hU₀_orth_C f g
        exact (closure_minimal hsub hcl) hv
      have hM_supp : ∀ v ∈ M_sub, ∀ r : Fin n, k + 1 ≤ r.val → v r = 0 := fun v hv r hr => by
        let S_supp : Set (GridTarget n H K) := {w | w r = 0}
        have hcl : IsClosed S_supp := isClosed_eq (PiLp.continuous_apply 2 _ r) continuous_const
        have hsub : (R_sub : Set (GridTarget n H K)) ⊆ S_supp := by
          rintro _ ⟨g, rfl⟩
          change (gridSlotVec n (k + 1) (H := H) g) r - (U₀ (Ek (W.adjoint g))) r = 0
          have h1 : (gridSlotVec n (k + 1) (H := H) g) r = 0 := by
            have hnot : ¬ r.val < k + 1 := not_lt.mpr hr
            apply WithLp.ofLp_injective 2
            change (if r.val < k + 1 then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)) = (0, 0)
            simp [hnot]
          have h2 : (U₀ (Ek (W.adjoint g))) r = 0 :=
            hU₀_supp ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl (W.adjoint g) r (Nat.le_of_succ_le hr)
          rw [h1, h2, sub_self]
        exact (closure_minimal hsub hcl) hv
      have hM_extra : ∀ v ∈ M_sub, ∀ r m : Fin n, k ≤ m.val → (WithLp.ofLp (v r)).2 m = 0 := fun v hv r m hm => by
        let coordCLM : GridTarget n H K →L[ℝ] H :=
          LinearMap.mkContinuous
            { toFun := fun w => (WithLp.ofLp (w r)).2 m
              map_add' := fun w₁ w₂ => rfl
              map_smul' := fun c w => rfl }
            1
            (fun w => by
              rw [one_mul]
              have hsq1 : ‖(WithLp.ofLp (w r)).2 m‖ ^ 2 ≤ ‖(WithLp.ofLp (w r)).2‖ ^ 2 := by
                rw [PiLp.norm_sq_eq_of_L2]
                exact Finset.single_le_sum (f := fun i => ‖(WithLp.ofLp (w r)).2 i‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ m)
              have hsq2 : ‖(WithLp.ofLp (w r)).2‖ ^ 2 ≤ ‖w r‖ ^ 2 := by
                rw [WithLp.prod_norm_sq_eq_of_L2]
                change ‖(w r).snd‖ ^ 2 ≤ ‖(w r).fst‖ ^ 2 + ‖(w r).snd‖ ^ 2
                linarith [sq_nonneg ‖(w r).fst‖]
              have hsq3 : ‖w r‖ ^ 2 ≤ ‖w‖ ^ 2 := by
                rw [PiLp.norm_sq_eq_of_L2]
                exact Finset.single_le_sum (f := fun i => ‖w i‖ ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
              exact le_of_sq_le_sq (le_trans (le_trans hsq1 hsq2) hsq3) (norm_nonneg w))
        let S_ext : Set (GridTarget n H K) := {w | coordCLM w = 0}
        have hcl : IsClosed S_ext := isClosed_eq coordCLM.continuous continuous_const
        have hsub : (R_sub : Set (GridTarget n H K)) ⊆ S_ext := by
          rintro _ ⟨g, rfl⟩
          change (WithLp.ofLp ((gridSlotVec n (k + 1) (H := H) g) r - (U₀ (Ek (W.adjoint g))) r)).2 m = 0
          have h1 : (WithLp.ofLp ((gridSlotVec n (k + 1) (H := H) g) r)).2 m = 0 := by
            change ((if r.val < k + 1 then ((Real.sqrt (n : ℝ))⁻¹ • g, (0 : PiLp 2 (fun _ : Fin n => H))) else (0, 0)).2) m = 0
            by_cases hr : r.val < k + 1 <;> simp [hr]
          have h2 : (WithLp.ofLp ((U₀ (Ek (W.adjoint g))) r)).2 m = 0 := hU₀_extra _ r m hm
          rw [WithLp.ofLp_sub, Prod.snd_sub, PiLp.sub_apply, h1, h2, sub_self]
        exact (closure_minimal hsub hcl) hv
      -- Time integral of `B† (D x)` equals `W (D x)`
      have hB_adj_int : ∀ x : H, gridTimeIntegral n (B.adjoint (D x)) = W (D x) := fun x => by
        apply ext_inner_left ℝ; intro g
        rw [← inner_gridSlotVec_eq_timeIntegral n (k + 1) g (B.adjoint (D x))
          (hM_supp _ (hB_adj_mem (D x)))]
        have hsplit : gridSlotVec n (k + 1) (H := H) g = C g + U₀ (Ek (W.adjoint g)) :=
          (sub_add_cancel (gridSlotVec n (k + 1) (H := H) g) (U₀ (Ek (W.adjoint g)))).symm
        rw [hsplit, inner_add_left, hM_orth_U₀ _ (hB_adj_mem (D x)), add_zero,
          ContinuousLinearMap.adjoint_inner_right, hB_C g,
          hD_symm (W.adjoint g) (D x),
          show D (D x) = D x from congrArg (fun T => T x) hD_idem,
          ContinuousLinearMap.adjoint_inner_left]
      -- Complete to an isometry on `D H` using `contraction_self_adjoint_sqrt`
      obtain ⟨S, _, hS_sq⟩ := contraction_self_adjoint_sqrt B hB_norm
      let freshK : H →L[ℝ] GridTarget n H K := gridFreshVec n hn ⟨k, hk_lt⟩
      let U₁ : H →L[ℝ] GridTarget n H K :=
        U₀ + B.adjoint.comp D + freshK.comp (S.comp D)
      have hU₁_app : ∀ x : H, U₁ x = U₀ x + B.adjoint (D x) + freshK (S (D x)) := fun _ => rfl
      refine ⟨U₁, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. `U₁.comp Ek1 = U₁`
        apply ContinuousLinearMap.ext; intro f
        have h1 : U₀ (Ek1 f) = U₀ f := by
          have : U₀.comp Ek1 = U₀ :=
            calc U₀.comp Ek1 = (U₀.comp Ek).comp Ek1 := by rw [hU₀_E]
              _ = U₀.comp (Ek.comp Ek1) := ContinuousLinearMap.comp_assoc _ _ _
              _ = U₀.comp Ek := by rw [show Ek.comp Ek1 = Ek from hEk_Ek1]
              _ = U₀ := hU₀_E
          exact congrArg (fun T => T f) this
        have h2 : D (Ek1 f) = D f := congrArg (fun T => T f) hD_Ek1
        change U₁ (Ek1 f) = U₁ f
        rw [hU₁_app, hU₁_app, h1, h2]
      · -- 2. `‖U₁ f‖² = ‖Ek1 f‖²`
        intro f
        set v₁ := U₀ f
        set v₂ := B.adjoint (D f)
        set v₃ := freshK (S (D f))
        have h12 : ⟪v₁, v₂⟫ = 0 := hM_orth_U₀ v₂ (hB_adj_mem (D f)) f
        have h13 : ⟪v₁, v₃⟫ = 0 := gridFreshVec_inner_zero n hn ⟨k, hk_lt⟩ v₁
          (fun r => hU₀_extra f r ⟨k, hk_lt⟩ le_rfl) (S (D f))
        have h23 : ⟪v₂, v₃⟫ = 0 := gridFreshVec_inner_zero n hn ⟨k, hk_lt⟩ v₂
          (fun r => hM_extra v₂ (hB_adj_mem (D f)) r ⟨k, hk_lt⟩ le_rfl) (S (D f))
        have h12_3 : ⟪v₁ + v₂, v₃⟫ = 0 := by rw [inner_add_left, h13, h23, add_zero]
        rw [hU₁_app f, norm_add_sq_real, h12_3, norm_add_sq_real, h12, hU₀_iso f,
          gridFreshVec_norm_sq n hn ⟨k, hk_lt⟩ (S (D f))]
        linarith [hS_sq (D f), hPyth_E f]
      · -- 3. Support property for all `j ≤ k + 1`
        intro j hj f r hr
        rw [hU₁_app]
        by_cases hjk : j.val ≤ k
        · have hj_le_k : j ≤ ⟨k, Nat.lt_succ_of_le hk⟩ := hjk
          have hDEj : D (E j f) = 0 := by
            have : D * E j = 0 := by
              calc D * E j = D * (Ek * E j) := by rw [hE_comm j ⟨k, Nat.lt_succ_of_le hk⟩ hj_le_k]
                _ = (D * Ek) * E j := (mul_assoc _ _ _).symm
                _ = 0 * E j := by rw [hD_Ek]
                _ = 0 := zero_mul _
            exact congrArg (fun T => T f) this
          have h2 : B.adjoint (D (E j f)) = 0 := by rw [hDEj, map_zero]
          have h3 : freshK (S (D (E j f))) = 0 := by rw [hDEj, map_zero, map_zero]
          rw [PiLp.add_apply, PiLp.add_apply, h2, h3, PiLp.zero_apply, add_zero, add_zero]
          exact hU₀_supp j hjk f r hr
        · have hjeq : j.val = k + 1 := by omega
          have hr1 : k + 1 ≤ r.val := by omega
          have hr0 : r ≠ ⟨0, hn⟩ := by intro heq; rw [heq] at hr1; simp at hr1
          have h1 : (U₀ (E j f)) r = 0 := by
            have hU : U₀ (E j f) = U₀ (Ek (E j f)) := (congrArg (fun T => T (E j f)) hU₀_E).symm
            rw [hU]; exact hU₀_supp ⟨k, Nat.lt_succ_of_le hk⟩ le_rfl (E j f) r (Nat.le_of_succ_le hr1)
          have h2 : (B.adjoint (D (E j f))) r = 0 := hM_supp _ (hB_adj_mem _) r hr1
          have h3 : (freshK (S (D (E j f)))) r = 0 := by
            apply WithLp.ofLp_injective 2
            change (if r = ⟨0, hn⟩ then ((0 : K), _) else (0, 0)) = (0, 0)
            simp [hr0]
          rw [PiLp.add_apply, PiLp.add_apply, h1, h2, h3, add_zero, add_zero]
      · -- 4. Extra `H`-summands `m ≥ k + 1` vanish
        intro f r m hm
        have hm_ge : k ≤ m.val := Nat.le_of_succ_le hm
        have hm_ne : m ≠ ⟨k, hk_lt⟩ := by intro heq; rw [heq] at hm; simp at hm
        have h1 : (WithLp.ofLp ((U₀ f) r)).2 m = 0 := hU₀_extra f r m hm_ge
        have h2 : (WithLp.ofLp ((B.adjoint (D f)) r)).2 m = 0 := hM_extra _ (hB_adj_mem _) r m hm_ge
        have h3 : (WithLp.ofLp ((freshK (S (D f))) r)).2 m = 0 := by
          change ((if r = ⟨0, hn⟩ then ((0 : K), WithLp.toLp 2 fun m' : Fin n =>
            if m' = ⟨k, hk_lt⟩ then S (D f) else 0) else (0, 0)).2) m = 0
          by_cases hr : r = ⟨0, hn⟩
          · simp only [hr, ↓reduceIte]; change (if m = ⟨k, hk_lt⟩ then S (D f) else 0) = 0; simp [hm_ne]
          · simp only [hr, ↓reduceIte]; rfl
        rw [hU₁_app, PiLp.add_apply, PiLp.add_apply, WithLp.ofLp_add, WithLp.ofLp_add,
          Prod.snd_add, Prod.snd_add, PiLp.add_apply, PiLp.add_apply, h1, h2, h3, add_zero, add_zero]
      · -- 5. Time integral matches `W * Ek1`
        intro f
        rw [hU₁_app, map_add, map_add, hU₀_int f, hB_adj_int f, gridTimeIntegral_freshVec, add_zero, ← map_add]
        congr 1; exact add_sub_cancel (Ek f) (Ek1 f)
  obtain ⟨U, _, hU_iso, hU_supp, _, hU_int⟩ := hstep n le_rfl
  refine ⟨U, fun f => ?_, fun j f r hr => hU_supp j (Nat.le_of_lt_succ j.isLt) f r hr, fun f => ?_⟩
  · have hsq := hU_iso f
    have hEn_f : E ⟨n, Nat.lt_succ_self n⟩ f = f := by
      have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, hEn]; rfl
    rw [hEn_f] at hsq
    exact le_antisymm (le_of_sq_le_sq (le_of_eq hsq) (norm_nonneg f))
      (le_of_sq_le_sq (le_of_eq hsq.symm) (norm_nonneg (U f)))
  · have hEn_f : E ⟨n, Nat.lt_succ_self n⟩ f = f := by
      have : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n := rfl
      rw [this, hEn]; rfl
    rw [hU_int f, hEn_f]

end MaynardTaoAnalytic
