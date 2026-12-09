module

public import MaynardTaoAnalytic.OperatorFramework
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-!
# Maximizer Existence, Strict a.e. Positivity, Uniqueness, Monotonicity & Dichotomy (Phase B, Module 2)

This module formalizes Steps 2 and 3 of Paper I Theorem 1.1:
1. Word expansion `A_u^N = C_N + R_N` into complete (`IsCompleteWord`) and incomplete words.
2. Complete-word pointwise a.e. domination `(W_w f)(x) ≤ ∫_{Δ_k} f` via coordinate-subset
   averaging (`avgS`) and `volume_preserving_piEquivPiSubtypeProd`, yielding
   `⟪f, C_N f⟫ ≤ (∑ u_i)^N (∫ f)^2`.
3. Deleted-coordinate operators `T_del u m`, exact norm `‖T_del u m‖ = M(u_{\setminus m})`,
   spectral threshold `B_const u = max_m M(u_{\setminus m})`, incomplete-word union bound
   `‖R_N‖ ≤ (n + 2) B(u)^N`, and Paper I eq. (3.1) `op_power_bound`.
4. Step 2 (`step2_exists_maximizer_of_strict_gap`): `B(u) < M(u)` implies existence of a
   nonzero a.e. nonnegative eigenfunction `A_u g = M(u) g` via weak sequential compactness.
5. Coupled induction (`maximizer_exists_all_dim`) establishing existence for all `k ≥ 1`
   and all strictly positive weights `u ∈ (0, ∞)^k`.
6. Step 3: Iterated positivity bridge `(T_full f)(x) ≥ ∫_{(1 - S(x)) Δ_k} f` giving
   strict a.e. positivity `maximizer_ae_pos`, uniqueness up to scalar `maximizer_unique`,
   permutation invariance `maximizer_perm_invariant`, strict coordinate and dimension
   monotonicity `strict_coord_mono_all` / `Mk_strict_mono`, and the complete attainability
   dichotomy `attainability_dichotomy` (Paper I Theorem 1.1(b)–(c)).
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### Helper: `L²` Norm Monotonicity and Eigenvalue Characterization -/

lemma L2Simplex.norm_le_of_abs_le_ae {k : ℕ} {f g : L2Simplex k}
    (h : ∀ᵐ x ∂(μSimplex k), |(f : (Fin k → ℝ) → ℝ) x| ≤ (g : (Fin k → ℝ) → ℝ) x) :
    ‖f‖ ≤ ‖g‖ := by
  have hsq : ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    refine integral_mono_ae (L2Simplex.integrable_sq_onSimplex f)
      (L2Simplex.integrable_sq_onSimplex g) ?_
    have hae := (ae_restrict_iff' (simplex_measurableSet k)).mp h
    filter_upwards [hae] with x hx
    by_cases hm : x ∈ simplex k
    · simp only [onSimplex, Set.indicator_of_mem hm]
      have hx' := hx hm
      have hsq' := mul_self_le_mul_self (abs_nonneg _) hx'
      simpa only [← sq, sq_abs] using hsq'
    · simp [onSimplex, hm]
  nlinarith [norm_nonneg f, norm_nonneg g]

lemma L2Simplex.norm_sub_eigen_sq {n : ℕ} (u : Fin (n + 1) → ℝ) (f : L2Simplex (n + 1)) :
    ‖A_u u f - M_var u • f‖ ^ 2 ≤ 2 * M_var u * (M_var u * ‖f‖ ^ 2 - ⟪f, A_u u f⟫) := by
  have hnormA : ‖A_u u f‖ ≤ M_var u * ‖f‖ := ContinuousLinearMap.le_opNorm (A_u u) f
  have hsqA : ‖A_u u f‖ ^ 2 ≤ (M_var u * ‖f‖) ^ 2 := by
    nlinarith [norm_nonneg (A_u u f), M_var_nonneg u, norm_nonneg f]
  have hexp : ‖A_u u f - M_var u • f‖ ^ 2 =
      ‖A_u u f‖ ^ 2 - 2 * M_var u * ⟪f, A_u u f⟫ + (M_var u) ^ 2 * ‖f‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (M_var_nonneg u),
      inner_smul_right, real_inner_comm (A_u u f) f]
    ring
  rw [hexp]
  nlinarith

/-- **Rayleigh Maximizer ↔ Eigenfunction:**
For `u ≥ 0`, `g ∈ L²(Δ_{n+1})` attains `⟪g, A_u g⟫ = M_var u * ‖g‖²` iff `A_u u g = M_var u • g`. -/
theorem eigen_of_maximizer {n : ℕ} (u : Fin (n + 1) → ℝ) (g : L2Simplex (n + 1)) :
    ⟪g, A_u u g⟫ = M_var u * ‖g‖ ^ 2 ↔ A_u u g = M_var u • g := by
  constructor
  · intro hmax
    have hle := L2Simplex.norm_sub_eigen_sq u g
    rw [hmax, sub_self, mul_zero] at hle
    have h0 : ‖A_u u g - M_var u • g‖ = 0 := by nlinarith [norm_nonneg (A_u u g - M_var u • g)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro heig
    rw [heig, inner_smul_right, real_inner_self_eq_norm_sq]

/-! ### Words, Complete/Incomplete Operator Decomposition `A_u^N = C_N + R_N` -/

/-- A word of length `N` over coordinate alphabet `Fin (n + 1)`. -/
abbrev Word (n N : ℕ) := Fin N → Fin (n + 1)

/-- The operator product `W_w = A_{w_0} ∘ A_{w_1} ∘ ⋯ ∘ A_{w_{N-1}}` on `L²(Δ_{n+1})`. -/
noncomputable def wordOp {n : ℕ} : {N : ℕ} → Word n N → (L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1))
  | 0, _ => ContinuousLinearMap.id ℝ (L2Simplex (n + 1))
  | _ + 1, w => (A_op (w 0)).comp (wordOp (fun t => w t.succ))

/-- Weight product `∏_{t=0}^{N-1} u_{w_t}` of a word `w`. -/
def wordWeight {n N : ℕ} (u : Fin (n + 1) → ℝ) (w : Word n N) : ℝ :=
  ∏ t : Fin N, u (w t)

/-- A word is *complete* iff every coordinate `i : Fin (n + 1)` appears at least once. -/
def IsCompleteWord {n N : ℕ} (w : Word n N) : Prop :=
  ∀ i : Fin (n + 1), ∃ t : Fin N, w t = i

instance instDecidablePredIsCompleteWord {n N : ℕ} :
    DecidablePred (IsCompleteWord (n := n) (N := N)) := fun _ =>
  Fintype.decidableForallFintype

/-- Complete-word part `C_N = ∑_{w ∈ C_N} (∏ u_{w_t}) W_w` of `A_u^N`. -/
noncomputable def C_op {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n N => IsCompleteWord w), wordWeight u w • wordOp w

/-- Incomplete-word part `R_N = ∑_{w ∈ I_N} (∏ u_{w_t}) W_w` of `A_u^N`. -/
noncomputable def R_op {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n N => ¬ IsCompleteWord w), wordWeight u w • wordOp w

lemma wordWeight_nonneg {n N : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (w : Word n N) :
    0 ≤ wordWeight u w :=
  Finset.prod_nonneg fun t _ => hu (w t)

lemma sum_wordWeight_eq_pow {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    ∑ w : Word n N, wordWeight u w = (∑ i : Fin (n + 1), u i) ^ N := by
  induction N with
  | zero =>
    have huniq : (Finset.univ : Finset (Word n 0)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext t; exact Fin.elim0 t
    rw [huniq, Finset.sum_singleton, wordWeight, Fintype.prod_empty, pow_zero]
  | succ N ih =>
    let e : (Fin (n + 1) × Word n N) ≃ Word n (N + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun t => w t.succ)
        left_inv := fun ⟨i, w⟩ => by ext <;> simp
        right_inv := fun w => by ext t; refine Fin.cases ?_ ?_ t <;> simp }
    rw [← Fintype.sum_equiv e (fun p => wordWeight u (e p)) (fun w => wordWeight u w) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (i : Fin (n + 1)) (w : Word n N),
        wordWeight u (e (i, w)) = u i * wordWeight u w := fun i w => by
      simp only [e, Equiv.coe_fn_mk, wordWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih, pow_succ']

/-- Word expansion of `A_u^N` as a sum over all words of length `N`. -/
theorem A_u_pow_eq_word_sum {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    (A_u u) ^ N = ∑ w : Word n N, wordWeight u w • wordOp w := by
  induction N with
  | zero =>
    have huniq : (Finset.univ : Finset (Word n 0)) = {Fin.elim0} := by
      ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext t; exact Fin.elim0 t
    rw [pow_zero, huniq, Finset.sum_singleton, wordWeight, Fintype.prod_empty, one_smul]
    rfl
  | succ N ih =>
    rw [pow_succ', ih]
    let e : (Fin (n + 1) × Word n N) ≃ Word n (N + 1) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun w => (w 0, fun t => w t.succ)
        left_inv := fun ⟨i, w⟩ => by ext <;> simp
        right_inv := fun w => by ext t; refine Fin.cases ?_ ?_ t <;> simp }
    rw [← Fintype.sum_equiv e (fun p => wordWeight u (e p) • wordOp (e p))
      (fun w => wordWeight u w • wordOp w) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    unfold A_u
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwt : wordWeight u (e (i, w)) = u i * wordWeight u w := by
      simp only [e, Equiv.coe_fn_mk, wordWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hop : wordOp (e (i, w)) = (A_op i).comp (wordOp w) := by
      simp only [e, Equiv.coe_fn_mk, wordOp, Fin.cons_zero, Fin.cons_succ]
    rw [hwt, hop]
    apply ContinuousLinearMap.ext
    intro f
    change (u i • A_op i) ((wordWeight u w • wordOp w) f) =
      ((u i * wordWeight u w) • ((A_op i).comp (wordOp w))) f
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      map_smul, smul_smul, mul_comm]

theorem A_u_pow_eq_C_add_R {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    (A_u u) ^ N = C_op u N + R_op u N := by
  rw [A_u_pow_eq_word_sum, C_op, R_op, Finset.sum_filter_add_sum_filter_not]

lemma A_op_mono_ae {n : ℕ} (i : Fin (n + 1)) {f g : L2Simplex (n + 1)}
    (hfg : f ≤ᵐ[μSimplex (n + 1)] g) :
    (A_op i f : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)] (A_op i g : (Fin (n + 1) → ℝ) → ℝ) := by
  have hsub := A_op_nonneg_of_nonneg i (f := g - f) (by
    filter_upwards [Lp.coeFn_sub g f, hfg] with x h1 h2
    change (0 : ℝ) ≤ (g - f : L2Simplex (n + 1)) x
    rw [h1, Pi.sub_apply]
    linarith)
  rw [map_sub] at hsub
  filter_upwards [hsub, Lp.coeFn_sub (A_op i g) (A_op i f)] with x h1 h2
  have h1' : (0 : ℝ) ≤ (A_op i g - A_op i f : L2Simplex (n + 1)) x := h1
  rw [h2, Pi.sub_apply] at h1'
  linarith

lemma wordOp_nonneg_of_nonneg {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) {f : L2Simplex (n + 1)},
      0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ) →
      0 ≤ᵐ[μSimplex (n + 1)] (wordOp w f : (Fin (n + 1) → ℝ) → ℝ)
  | 0, _, _, hf => hf
  | _ + 1, w, _, hf => by
    simp only [wordOp, ContinuousLinearMap.comp_apply]
    exact A_op_nonneg_of_nonneg (w 0) (wordOp_nonneg_of_nonneg (fun t => w t.succ) hf)

lemma wordOp_mono_ae {n : ℕ} {N : ℕ} (w : Word n N) {f g : L2Simplex (n + 1)}
    (hfg : f ≤ᵐ[μSimplex (n + 1)] g) :
    (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)]
      (wordOp w g : (Fin (n + 1) → ℝ) → ℝ) := by
  have hsub := wordOp_nonneg_of_nonneg w (f := g - f) (by
    filter_upwards [Lp.coeFn_sub g f, hfg] with x h1 h2
    change (0 : ℝ) ≤ (g - f : L2Simplex (n + 1)) x
    rw [h1, Pi.sub_apply]
    linarith)
  rw [map_sub] at hsub
  filter_upwards [hsub, Lp.coeFn_sub (wordOp w g) (wordOp w f)] with x h1 h2
  have h1' : (0 : ℝ) ≤ (wordOp w g - wordOp w f : L2Simplex (n + 1)) x := h1
  rw [h2, Pi.sub_apply] at h1'
  linarith

lemma wordOp_abs_le {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (f : L2Simplex (n + 1)),
      ∀ᵐ x ∂(μSimplex (n + 1)),
        |(wordOp w f : (Fin (n + 1) → ℝ) → ℝ) x| ≤
          (wordOp w (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x
  | 0, _, f => by
    filter_upwards [absL2_ae_eq f] with x hx
    simp only [wordOp, ContinuousLinearMap.id_apply, hx, le_rfl]
  | _ + 1, w, f => by
    simp only [wordOp, ContinuousLinearMap.comp_apply]
    have hih := wordOp_abs_le (fun t => w t.succ) f
    have habs_le : (absL2 (wordOp (fun t => w t.succ) f) : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)]
        (wordOp (fun t => w t.succ) (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) := by
      filter_upwards [absL2_ae_eq (wordOp (fun t => w t.succ) f), hih] with x h1 h2
      rw [h1]; exact h2
    have hA1 := A_op_abs_le (w 0) (wordOp (fun t => w t.succ) f)
    have hA2 := A_op_mono_ae (w 0) habs_le
    filter_upwards [hA1, hA2] with x h1 h2
    exact le_trans h1 h2

lemma sum_L2_ae_eq {k : ℕ} {ι : Type*} (s : Finset ι) (F : ι → L2Simplex k) :
    ((∑ i ∈ s, F i : L2Simplex k) : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k]
      fun x => ∑ i ∈ s, (F i : (Fin k → ℝ) → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (μSimplex k)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

lemma R_op_abs_le {n N : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (f : L2Simplex (n + 1)) :
    ∀ᵐ x ∂(μSimplex (n + 1)),
      |(R_op u N f : (Fin (n + 1) → ℝ) → ℝ) x| ≤
        (R_op u N (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x := by
  let S := Finset.univ.filter (fun w : Word n N => ¬ IsCompleteWord w)
  have h1 : ∀ w ∈ S, ∀ᵐ x ∂(μSimplex (n + 1)),
      |((wordWeight u w • wordOp w) f : (Fin (n + 1) → ℝ) → ℝ) x| ≤
        ((wordWeight u w • wordOp w) (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x := by
    intro w _
    filter_upwards [Lp.coeFn_smul (wordWeight u w) (wordOp w f),
      Lp.coeFn_smul (wordWeight u w) (wordOp w (absL2 f)), wordOp_abs_le w f] with x hs1 hs2 hw
    simp only [FunLike.coe_smul, Pi.smul_apply]
    rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, abs_mul,
      abs_of_nonneg (wordWeight_nonneg hu w)]
    exact mul_le_mul_of_nonneg_left hw (wordWeight_nonneg hu w)
  have hall : ∀ᵐ x ∂(μSimplex (n + 1)), ∀ w ∈ S,
      |((wordWeight u w • wordOp w) f : (Fin (n + 1) → ℝ) → ℝ) x| ≤
        ((wordWeight u w • wordOp w) (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x :=
    (ae_ball_iff (Finset.countable_toSet S)).mpr h1
  filter_upwards [sum_L2_ae_eq S (fun w => (wordWeight u w • wordOp w) f),
    sum_L2_ae_eq S (fun w => (wordWeight u w • wordOp w) (absL2 f)), hall] with x hsf hsa hpt
  have hr1 : (R_op u N f : (Fin (n + 1) → ℝ) → ℝ) x =
      ∑ w ∈ S, ((wordWeight u w • wordOp w) f : (Fin (n + 1) → ℝ) → ℝ) x := by
    simpa only [R_op, FunLike.coe_sum, Finset.sum_apply] using hsf
  have hr2 : (R_op u N (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x =
      ∑ w ∈ S, ((wordWeight u w • wordOp w) (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x := by
    simpa only [R_op, FunLike.coe_sum, Finset.sum_apply] using hsa
  rw [hr1, hr2]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt)

/-! ### Complete-Word Pointwise Domination via Coordinate-Subset Averaging (`avgS`) -/

/-- Replace the coordinates in `S` of `x` by `y : S → ℝ`. -/
def replaceSet {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℝ)
    (y : {j : Fin m // j ∈ S} → ℝ) : Fin m → ℝ :=
  fun j => if h : j ∈ S then y ⟨j, h⟩ else x j

/-- Average of `F` over the coordinate subset `S`. -/
noncomputable def avgS {m : ℕ} (S : Finset (Fin m)) (F : (Fin m → ℝ) → ℝ)
    (x : Fin m → ℝ) : ℝ :=
  ∫ y : {j : Fin m // j ∈ S} → ℝ, F (replaceSet S x y)

lemma volume_preserving_piEquivPiSubtypeProd_finset {m : ℕ} (S : Finset (Fin m)) :
    MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j ∈ S))
      volume volume := by
  convert volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j : Fin m => j ∈ S)

lemma replaceSet_eq_piEquiv_symm {m : ℕ} (S : Finset (Fin m)) (x : Fin m → ℝ)
    (y : {j : Fin m // j ∈ S} → ℝ) :
    replaceSet S x y =
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j ∈ S)).symm
        (y, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j => j ∈ S) x).2) := by
  ext j
  simp [replaceSet, MeasurableEquiv.piEquivPiSubtypeProd]

lemma avgS_nonneg {m : ℕ} (S : Finset (Fin m)) {F : (Fin m → ℝ) → ℝ} (hF : ∀ t, 0 ≤ F t)
    (x : Fin m → ℝ) : 0 ≤ avgS S F x :=
  integral_nonneg fun _ => hF _

lemma avgS_empty {m : ℕ} (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    avgS (∅ : Finset (Fin m)) F x = F x := by
  unfold avgS
  have hconst : (fun y : {j : Fin m // j ∈ (∅ : Finset (Fin m))} → ℝ => replaceSet ∅ x y) =
      fun _ => x := by
    ext y j; simp [replaceSet]
  simp only [hconst, integral_const, smul_eq_mul]
  have hvol : volume (Set.univ : Set ({j : Fin m // j ∈ (∅ : Finset (Fin m))} → ℝ)) = 1 := by
    have hpi : (Set.univ : Set ({j : Fin m // j ∈ (∅ : Finset (Fin m))} → ℝ)) =
        Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
    change Measure.pi (fun _ => (volume : Measure ℝ)) Set.univ = 1
    rw [hpi, Measure.pi_pi]; simp
  simp [Measure.real, hvol]

lemma avgS_univ {m : ℕ} (F : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    avgS (Finset.univ : Finset (Fin m)) F x = ∫ t : Fin m → ℝ, F t := by
  unfold avgS
  let e_idx : {j : Fin m // j ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
    { toFun := fun j => j.1
      invFun := fun j => ⟨j, Finset.mem_univ j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) e_idx
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx
  rw [← hmp.integral_comp' (g := F)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg F ?_)
  ext j
  simp [replaceSet, e, e_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

lemma avgS_integrable_onSimplex {m : ℕ} (S : Finset (Fin m)) {F : (Fin m → ℝ) → ℝ}
    (hF_nn : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume) :
    Integrable (onSimplex m (avgS S F)) volume := by
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (fun j : Fin m => j ∈ S)
  have hmp : MeasurePreserving eS volume volume :=
    volume_preserving_piEquivPiSubtypeProd_finset S
  have hmp_symm : MeasurePreserving eS.symm volume volume := hmp.symm
  have hF_prod : Integrable (fun p : ({j : Fin m // j ∈ S} → ℝ) × ({j : Fin m // j ∉ S} → ℝ) =>
      F (eS.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb eS.symm.measurableEmbedding).mpr hF_int
  have h_z_int : Integrable (fun z : {j : Fin m // j ∉ S} → ℝ =>
      ∫ y : {j : Fin m // j ∈ S} → ℝ, F (eS.symm (y, z))) volume :=
    hF_prod.integral_prod_right
  have h_meas_vol : AEStronglyMeasurable (avgS S F) volume := by
    have h1 : AEStronglyMeasurable (fun p : ({j : Fin m // j ∈ S} → ℝ) × ({j : Fin m // j ∉ S} → ℝ) =>
        ∫ y : {j : Fin m // j ∈ S} → ℝ, F (eS.symm (y, p.2))) volume := by
      rw [Measure.volume_eq_prod]
      exact h_z_int.aestronglyMeasurable.comp_snd
    have hpull := h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
    refine hpull.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_def, avgS, replaceSet_eq_piEquiv_symm]
    rfl
  let cubeS : Set ({j : Fin m // j ∈ S} → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hcubeS_meas : MeasurableSet cubeS := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcubeS_vol : volume cubeS = 1 := by
    change Measure.pi (fun _ => (volume : Measure ℝ)) (Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)) = 1
    rw [Measure.pi_pi]; simp
  have hdom_prod : Integrable (fun p : ({j : Fin m // j ∈ S} → ℝ) × ({j : Fin m // j ∉ S} → ℝ) =>
      cubeS.indicator (fun _ => (1 : ℝ)) p.1 *
        ∫ y : {j : Fin m // j ∈ S} → ℝ, F (eS.symm (y, p.2))) (volume.prod volume) :=
    ((integrableOn_const (by simp [hcubeS_vol])).integrable_indicator hcubeS_meas).mul_prod h_z_int
  have hdom_vol : Integrable (fun x : Fin m → ℝ =>
      cubeS.indicator (fun _ => (1 : ℝ)) (eS x).1 * avgS S F x) volume := by
    have h1 : Integrable (fun p : ({j : Fin m // j ∈ S} → ℝ) × ({j : Fin m // j ∉ S} → ℝ) =>
        cubeS.indicator (fun _ => (1 : ℝ)) p.1 *
          ∫ y : {j : Fin m // j ∈ S} → ℝ, F (eS.symm (y, p.2))) volume := by
      rwa [Measure.volume_eq_prod]
    have h2 := (hmp.integrable_comp_emb eS.measurableEmbedding).mpr h1
    refine h2.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp_def, avgS, replaceSet_eq_piEquiv_symm]
    rfl
  refine hdom_vol.mono' (h_meas_vol.indicator (simplex_measurableSet m)) ?_
  filter_upwards with x
  by_cases hm : x ∈ simplex m
  · have hcube : (eS x).1 ∈ cubeS := fun ⟨j, _⟩ _ =>
      simplex_subset_unitCube m hm j (Set.mem_univ j)
    simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hcube, one_mul,
      Real.norm_of_nonneg (avgS_nonneg S hF_nn x), le_rfl]
  · simp only [onSimplex, Set.indicator_of_notMem hm, norm_zero]
    by_cases hc : (eS x).1 ∈ cubeS
    · simp only [Set.indicator_of_mem hc, one_mul]; exact avgS_nonneg S hF_nn x
    · simp [hc]

/-- Measure-preserving identification `ℝ × (S → ℝ) ≃ᵐ ((insert i S) → ℝ)` when `i ∉ S`. -/
noncomputable def equivInsertPi {m : ℕ} {i : Fin m} {S : Finset (Fin m)} (hi : i ∉ S) :
    (ℝ × ({j : Fin m // j ∈ S} → ℝ)) ≃ᵐ ({j : Fin m // j ∈ insert i S} → ℝ) :=
  letI : Unique {j : {j : Fin m // j ∈ insert i S} // j.1 = i} :=
    { default := ⟨⟨i, Finset.mem_insert_self i S⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hj⟩ => Subtype.ext (Subtype.ext hj) }
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {j : Fin m // j ∈ insert i S} => ℝ) (fun j => j.1 = i)
  let eL : ({j : {j : Fin m // j ∈ insert i S} // j.1 = i} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ => ℝ)
  let e_idx : {j : {j : Fin m // j ∈ insert i S} // j.1 ≠ i} ≃ {j : Fin m // j ∈ S} :=
    { toFun := fun ⟨⟨j, hj⟩, hne⟩ => ⟨j, (Finset.mem_insert.mp hj).resolve_left hne⟩
      invFun := fun ⟨j, hj⟩ => ⟨⟨j, Finset.mem_insert_of_mem hj⟩, fun h => hi (h ▸ hj)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eR : ({j : {j : Fin m // j ∈ insert i S} // j.1 ≠ i} → ℝ) ≃ᵐ ({j : Fin m // j ∈ S} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx
  (e1.trans (eL.prodCongr eR)).symm

lemma volume_preserving_equivInsertPi {m : ℕ} {i : Fin m} {S : Finset (Fin m)} (hi : i ∉ S) :
    MeasurePreserving (equivInsertPi hi) volume volume := by
  let _ : Unique {j : {j : Fin m // j ∈ insert i S} // j.1 = i} :=
    { default := ⟨⟨i, Finset.mem_insert_self i S⟩, rfl⟩
      uniq := fun ⟨⟨_, _⟩, hj⟩ => Subtype.ext (Subtype.ext hj) }
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : {j : Fin m // j ∈ insert i S} => ℝ) (fun j => j.1 = i)
  let eL : ({j : {j : Fin m // j ∈ insert i S} // j.1 = i} → ℝ) ≃ᵐ ℝ :=
    MeasurableEquiv.piUnique (fun _ => ℝ)
  let e_idx : {j : {j : Fin m // j ∈ insert i S} // j.1 ≠ i} ≃ {j : Fin m // j ∈ S} :=
    { toFun := fun ⟨⟨j, hj⟩, hne⟩ => ⟨j, (Finset.mem_insert.mp hj).resolve_left hne⟩
      invFun := fun ⟨j, hj⟩ => ⟨⟨j, Finset.mem_insert_of_mem hj⟩, fun h => hi (h ▸ hj)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  let eR : ({j : {j : Fin m // j ∈ insert i S} // j.1 ≠ i} → ℝ) ≃ᵐ ({j : Fin m // j ∈ S} → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx
  have h1 : MeasurePreserving e1 volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : {j : Fin m // j ∈ insert i S} => ℝ) (fun j => j.1 = i)
  have hL : MeasurePreserving eL volume volume :=
    volume_preserving_piUnique (fun _ => ℝ)
  have hR : MeasurePreserving eR volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx
  have hprod : MeasurePreserving (eL.prodCongr eR) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact hL.prod hR
  exact (hprod.comp h1).symm

lemma equivInsertPi_apply {m : ℕ} {i : Fin m} {S : Finset (Fin m)} (hi : i ∉ S)
    (s : ℝ) (y : {j : Fin m // j ∈ S} → ℝ) (k : {j : Fin m // j ∈ insert i S}) :
    equivInsertPi hi (s, y) k =
      if h : k.1 = i then s else y ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left h⟩ := by
  simp only [equivInsertPi, MeasurableEquiv.piEquivPiSubtypeProd, MeasurableEquiv.piUnique,
    MeasurableEquiv.piCongrLeft, MeasurableEquiv.prodCongr, MeasurableEquiv.trans,
    MeasurableEquiv.symm, MeasurableEquiv.coe_mk, Equiv.symm_trans_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.piEquivPiSubtypeProd_symm_apply]
  split_ifs with h
  · rfl
  · simp

/-- One-step coordinate averaging inequality: `A_raw i (avgS S F) ≤ᵐ avgS (insert i S) F`. -/
lemma A_raw_avgS_le {n : ℕ} (i : Fin (n + 1)) (S : Finset (Fin (n + 1)))
    {F : (Fin (n + 1) → ℝ) → ℝ} (hF_nn : ∀ t, 0 ≤ F t) (hF_int : Integrable F volume) :
    A_raw i (avgS S F) ≤ᵐ[μSimplex (n + 1)] avgS (insert i S) F := by
  by_cases hi : i ∈ S
  · have hins : insert i S = S := Finset.insert_eq_of_mem hi
    rw [hins]
    refine ae_restrict_of_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold A_raw T_op
    have hconst : ∀ s : ℝ,
        avgS S F (i.insertNth s (fun j => x (i.succAbove j))) = avgS S F x := by
      intro s
      unfold avgS
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg F ?_)
      ext j
      by_cases hj : j ∈ S
      · simp [replaceSet, hj]
      · have hne : j ≠ i := fun h => hj (h ▸ hi)
        simp only [replaceSet, hj, ↓reduceDIte]
        revert hne
        refine i.succAboveCases ?_ ?_ j
        · intro h; exact absurd rfl h
        · intro r _; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s _ r
    by_cases hy : (fun j : Fin n => x (i.succAbove j)) ∈ simplex n
    · let L : ℝ := 1 - ∑ j : Fin n, x (i.succAbove j)
      have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
      have hL1 : L ≤ 1 := by
        simp only [L]
        have hsum0 : 0 ≤ ∑ j : Fin n, x (i.succAbove j) := Finset.sum_nonneg fun j _ => hy.1 j
        linarith
      have heq_s : (fun s : ℝ => onSimplex (n + 1) (avgS S F) (i.insertNth s (fun j => x (i.succAbove j)))) =
          (Icc (0 : ℝ) L).indicator (fun _ => avgS S F x) := by
        ext s
        by_cases hs : s ∈ Icc (0 : ℝ) L
        · have hm : i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1) :=
            (mem_simplex_insertNth i s _).mpr ⟨hy, hs.1, hs.2⟩
          simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hs, hconst s]
        · have hnot : i.insertNth s (fun j => x (i.succAbove j)) ∉ simplex (n + 1) := by
            rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩
          simp only [onSimplex, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
      rw [heq_s, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL0]
      nlinarith [avgS_nonneg S hF_nn x]
    · have hzero : (fun s : ℝ => onSimplex (n + 1) (avgS S F) (i.insertNth s (fun j => x (i.succAbove j)))) =
          fun _ => 0 := by
        ext s
        exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') _
      rw [hzero, integral_zero]
      exact avgS_nonneg S hF_nn x
  · -- Case `i ∉ S`: drop `1_{Δ_{n+1}}` and merge `ℝ × (S → ℝ) ≃ᵐ ((insert i S) → ℝ)` via Fubini!
    let eIS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) (fun j => j ∈ insert i S)
    have hmpIS : MeasurePreserving eIS volume volume :=
      volume_preserving_piEquivPiSubtypeProd_finset (insert i S)
    have hF_prod : Integrable (fun p : ({j : Fin (n + 1) // j ∈ insert i S} → ℝ) ×
        ({j : Fin (n + 1) // j ∉ insert i S} → ℝ) => F (eIS.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmpIS.symm.integrable_comp_emb eIS.symm.measurableEmbedding).mpr hF_int
    have hz_ae : ∀ᵐ z : {j : Fin (n + 1) // j ∉ insert i S} → ℝ ∂volume,
        Integrable (fun w : {j : Fin (n + 1) // j ∈ insert i S} → ℝ => F (eIS.symm (w, z))) volume :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hF_prod).prod_right_ae
    have hx_ae : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume,
        Integrable (fun w : {j : Fin (n + 1) // j ∈ insert i S} → ℝ =>
          F (replaceSet (insert i S) x w)) volume := by
      have hprod2 : ∀ᵐ p : ({j : Fin (n + 1) // j ∈ insert i S} → ℝ) ×
          ({j : Fin (n + 1) // j ∉ insert i S} → ℝ) ∂volume,
          Integrable (fun w => F (eIS.symm (w, p.2))) volume := by
        rw [Measure.volume_eq_prod]
        exact Measure.quasiMeasurePreserving_snd.ae hz_ae
      filter_upwards [hmpIS.quasiMeasurePreserving.ae hprod2] with x hx
      refine hx.congr (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [replaceSet_eq_piEquiv_symm]
    have hmp_ins := volume_preserving_equivInsertPi hi
    refine ae_restrict_of_ae ?_
    filter_upwards [hx_ae] with x hx_int
    have hprod_sy : Integrable (fun p : ℝ × ({j : Fin (n + 1) // j ∈ S} → ℝ) =>
        F (replaceSet (insert i S) x (equivInsertPi hi p))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_ins.integrable_comp_emb (equivInsertPi hi).measurableEmbedding).mpr hx_int
    have hreplace_eq : ∀ (s : ℝ) (y : {j : Fin (n + 1) // j ∈ S} → ℝ),
        replaceSet S (i.insertNth s (fun j => x (i.succAbove j))) y =
          replaceSet (insert i S) x (equivInsertPi hi (s, y)) := by
      intro s y
      ext j
      by_cases hj : j ∈ insert i S
      · simp only [replaceSet, hj, ↓reduceDIte, equivInsertPi_apply hi s y ⟨j, hj⟩]
        by_cases hji : j = i
        · subst hji
          simp only [hi, ↓reduceDIte, Fin.insertNth_apply_same]
        · have hjS : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
          simp [hjS, hji]
      · have hjS : j ∉ S := fun h => hj (Finset.mem_insert_of_mem h)
        have hji : j ≠ i := fun h => hj (h ▸ Finset.mem_insert_self i S)
        simp only [replaceSet, hj, hjS, ↓reduceDIte]
        revert hji
        refine i.succAboveCases ?_ ?_ j
        · intro h; exact absurd rfl h
        · intro r _; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s _ r
    have hstep1 : A_raw i (avgS S F) x ≤
        ∫ s : ℝ, avgS S F (i.insertNth s (fun j => x (i.succAbove j))) := by
      unfold A_raw T_op
      have hdom : Integrable (fun s : ℝ => avgS S F (i.insertNth s (fun j => x (i.succAbove j)))) volume := by
        refine hprod_sy.integral_prod_left.congr (Filter.Eventually.of_forall fun s => ?_)
        dsimp only; unfold avgS
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only; rw [hreplace_eq s y]
      have hmeas_ind : AEStronglyMeasurable
          (fun s : ℝ => onSimplex (n + 1) (avgS S F) (i.insertNth s (fun j => x (i.succAbove j)))) volume := by
        have hset : MeasurableSet {s : ℝ | i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)} := by
          have hcont : Continuous (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s (fun j => x (i.succAbove j))) := by
            refine continuous_pi fun j => ?_
            refine i.succAboveCases ?_ ?_ j
            · simp only [Fin.insertNth_apply_same]; exact continuous_id
            · intro r; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
          exact (simplex_measurableSet (n + 1)).preimage hcont.measurable
        have heq : (fun s : ℝ => onSimplex (n + 1) (avgS S F) (i.insertNth s (fun j => x (i.succAbove j)))) =
            {s : ℝ | i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)}.indicator
              (fun s => avgS S F (i.insertNth s (fun j => x (i.succAbove j)))) := by
          ext s
          by_cases hm : i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)
          · simp only [onSimplex, Set.indicator_of_mem hm,
              Set.indicator_of_mem (show s ∈ {s : ℝ | i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)} from hm)]
          · simp only [onSimplex, Set.indicator_of_notMem hm,
              Set.indicator_of_notMem (show s ∉ {s : ℝ | i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)} from hm)]
        rw [heq]
        exact hdom.aestronglyMeasurable.indicator hset
      have hind_int : Integrable (fun s : ℝ => onSimplex (n + 1) (avgS S F)
          (i.insertNth s (fun j => x (i.succAbove j)))) volume := by
        refine hdom.mono' hmeas_ind (Filter.Eventually.of_forall fun s => ?_)
        by_cases hm : i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)
        · simp only [onSimplex, Set.indicator_of_mem hm, Real.norm_of_nonneg (avgS_nonneg S hF_nn _), le_rfl]
        · simp only [onSimplex, Set.indicator_of_notMem hm, norm_zero, avgS_nonneg S hF_nn]
      refine integral_mono hind_int hdom fun s => ?_
      by_cases hm : i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1)
      · simp only [onSimplex, Set.indicator_of_mem hm, le_rfl]
      · simp only [onSimplex, Set.indicator_of_notMem hm, avgS_nonneg S hF_nn]
    refine le_trans hstep1 (le_of_eq ?_)
    have heq2 : (∫ s : ℝ, avgS S F (i.insertNth s (fun j => x (i.succAbove j)))) =
        ∫ s : ℝ, ∫ y : {j : Fin (n + 1) // j ∈ S} → ℝ,
          F (replaceSet (insert i S) x (equivInsertPi hi (s, y))) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      unfold avgS
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hreplace_eq s y]
    rw [heq2, ← integral_prod _ hprod_sy, ← Measure.volume_eq_prod,
      hmp_ins.integral_comp' (g := fun w => F (replaceSet (insert i S) x w))]
    rfl

/-- `A_raw i` preserves a.e. inequality when the dominating function is integrable on `Δ_{n+1}`. -/
lemma A_raw_mono_ae_of_integrable {n : ℕ} (i : Fin (n + 1)) {g h : (Fin (n + 1) → ℝ) → ℝ}
    (hg_int : Integrable (onSimplex (n + 1) g) volume)
    (hh_int : Integrable (onSimplex (n + 1) h) volume)
    (hle : g ≤ᵐ[μSimplex (n + 1)] h) :
    A_raw i g ≤ᵐ[μSimplex (n + 1)] A_raw i h := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hvol : onSimplex (n + 1) g ≤ᵐ[volume] onSimplex (n + 1) h := by
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hle
    filter_upwards [h1] with x hx
    by_cases hm : x ∈ simplex (n + 1)
    · simp only [onSimplex, Set.indicator_of_mem hm]; exact hx hm
    · simp only [onSimplex, Set.indicator_of_notMem hm, le_rfl]
  have hprod_le : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
      onSimplex (n + 1) g (i.insertNth p.2 p.1) ≤ onSimplex (n + 1) h (i.insertNth p.2 p.1) := by
    have h1 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
        onSimplex (n + 1) g (e.symm p) ≤ onSimplex (n + 1) h (e.symm p) := by
      rw [← Measure.volume_eq_prod]; exact hmp_symm.quasiMeasurePreserving.ae hvol
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  have hg_prod : Integrable (fun p : (Fin n → ℝ) × ℝ => onSimplex (n + 1) g (i.insertNth p.2 p.1))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) g (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
    exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hh_prod : Integrable (fun p : (Fin n → ℝ) × ℝ => onSimplex (n + 1) h (i.insertNth p.2 p.1))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) h (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hh_int
    exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hy_ae : ∀ᵐ y : Fin n → ℝ ∂volume, T_op i g y ≤ T_op i h y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_le, hg_prod.prod_right_ae, hh_prod.prod_right_ae] with y hle_y hgi hhi
    exact integral_mono_ae hgi hhi hle_y
  have hfull : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume, A_raw i g x ≤ A_raw i h x := by
    have hprod2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume, T_op i g p.2 ≤ T_op i h p.2 := by
      rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hy_ae
    exact hmp.quasiMeasurePreserving.ae hprod2
  exact ae_restrict_of_ae hfull

lemma wordOp_le_avgS_ae {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (f : L2Simplex (n + 1)),
      0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ) →
      (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)]
        avgS (Finset.image w Finset.univ) (fun t => max 0 (onSimplex (n + 1) f t))
  | 0, w, f, hf => by
    have himg : Finset.image w Finset.univ = ∅ := by simp
    rw [himg]
    filter_upwards [hf, ae_restrict_mem (simplex_measurableSet (n + 1))] with x hfx hxs
    simp only [wordOp, ContinuousLinearMap.id_apply, avgS_empty, onSimplex, Set.indicator_of_mem hxs]
    exact le_max_right 0 (f x)
  | N + 1, w, f, hf => by
    let F : (Fin (n + 1) → ℝ) → ℝ := fun t => max 0 (onSimplex (n + 1) f t)
    have hF_nn : ∀ t, 0 ≤ F t := fun t => le_max_left 0 _
    have hF_int : Integrable F volume := by
      refine (L2Simplex.integrable_onSimplex f).congr ?_
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf
      filter_upwards [h1] with t ht
      by_cases hm : t ∈ simplex (n + 1)
      · have hft : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) t := ht hm
        simp only [F, onSimplex, Set.indicator_of_mem hm, max_eq_right hft]
      · simp only [F, onSimplex, Set.indicator_of_notMem hm, max_self]
    let w' : Word n N := fun t => w t.succ
    have hih : (wordOp w' f : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)]
        avgS (Finset.image w' Finset.univ) F :=
      wordOp_le_avgS_ae w' f hf
    have hmono := A_raw_mono_ae_of_integrable (w 0)
      (L2Simplex.integrable_onSimplex (wordOp w' f))
      (avgS_integrable_onSimplex (Finset.image w' Finset.univ) hF_nn hF_int) hih
    have hstep := A_raw_avgS_le (w 0) (Finset.image w' Finset.univ) hF_nn hF_int
    have himg : insert (w 0) (Finset.image w' Finset.univ) = Finset.image w Finset.univ := by
      ext j
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, w']
      constructor
      · rintro (rfl | ⟨t, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨t.succ, rfl⟩
      · rintro ⟨t, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun s => Or.inr ⟨s, rfl⟩) t
    rw [himg] at hstep
    simp only [wordOp, ContinuousLinearMap.comp_apply]
    filter_upwards [A_op_ae_eq (w 0) (wordOp w' f), hmono, hstep] with x h1 h2 h3
    rw [h1]; exact le_trans h2 h3

/-- **Complete-Word Pointwise a.e. Bound (Paper I Step 2):**
For every complete word `w` and a.e. nonnegative `f ∈ L²(Δ_{n+1})`,
`(W_w f)(x) ≤ ∫_{Δ_{n+1}} f` for a.e. `x ∈ Δ_{n+1}`. -/
theorem complete_wordOp_le_integral_ae {n N : ℕ} {w : Word n N} (hw : IsCompleteWord w)
    {f : L2Simplex (n + 1)} (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 1)]
      fun _ => ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t := by
  have himg : Finset.image w Finset.univ = Finset.univ := by
    ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]; exact hw i
  have h1 := wordOp_le_avgS_ae w f hf
  rw [himg] at h1
  have hint_eq : ∫ t : Fin (n + 1) → ℝ, max 0 (onSimplex (n + 1) f t) =
      ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t := by
    refine integral_congr_ae ?_
    have h2 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf
    filter_upwards [h2] with t ht
    by_cases hm : t ∈ simplex (n + 1)
    · have hft : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) t := ht hm
      simp only [onSimplex, Set.indicator_of_mem hm, max_eq_right hft]
    · simp only [onSimplex, Set.indicator_of_notMem hm, max_self]
  filter_upwards [h1] with x hx
  rwa [avgS_univ, hint_eq] at hx

/-- **Complete-Word Quadratic Form Bound:**
For `u ≥ 0` and `0 ≤ᵐ f`, `⟪f, C_N f⟫ ≤ (∑ u_i)^N (∫_{Δ_{n+1}} f)²`. -/
theorem inner_C_op_le {n N : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {f : L2Simplex (n + 1)} (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    ⟪f, C_op u N f⟫ ≤ (∑ i : Fin (n + 1), u i) ^ N * (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 := by
  let S := Finset.univ.filter (fun w : Word n N => IsCompleteWord w)
  have hterm : ∀ w ∈ S, ⟪f, wordOp w f⟫ ≤ (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 := by
    intro w hw
    have hw' : IsCompleteWord w := (Finset.mem_filter.mp hw).2
    rw [MeasureTheory.L2.inner_def]
    let c : ℝ := ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t
    have hle : ∫ x, ⟪(f : (Fin (n + 1) → ℝ) → ℝ) x, (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) x⟫ ∂(μSimplex (n + 1)) ≤
        ∫ x, c * (f : (Fin (n + 1) → ℝ) → ℝ) x ∂(μSimplex (n + 1)) := by
      refine integral_mono_ae (MeasureTheory.L2.integrable_inner f (wordOp w f))
        (((Lp.memLp f).integrable one_le_two).const_mul c) ?_
      filter_upwards [hf, complete_wordOp_le_integral_ae hw' hf] with x hfx hwx
      change (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) x * f x ≤ c * f x
      exact mul_le_mul_of_nonneg_right hwx hfx
    refine le_trans hle (le_of_eq ?_)
    rw [integral_const_mul, ← integral_indicator (simplex_measurableSet (n + 1))]
    change c * c = c ^ 2
    ring
  simp only [C_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, inner_sum, inner_smul_right]
  calc ∑ w ∈ S, wordWeight u w * ⟪f, wordOp w f⟫
      ≤ ∑ w ∈ S, wordWeight u w * (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left (hterm w hw) (wordWeight_nonneg hu w)
    _ = (∑ w ∈ S, wordWeight u w) * (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ (∑ w : Word n N, wordWeight u w) * (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (Finset.sum_le_univ_sum_of_nonneg fun w => wordWeight_nonneg hu w) (sq_nonneg _)
    _ = (∑ i : Fin (n + 1), u i) ^ N * (∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t) ^ 2 := by
        rw [sum_wordWeight_eq_pow]

/-! ### Deleted-Coordinate Operators `T_del`, Spectral Threshold `B_const`, and Incomplete-Word Bound -/

/-- Delete coordinate `m` from `u : Fin (n + 2) → ℝ`. -/
def delWeight {n : ℕ} (u : Fin (n + 2) → ℝ) (m : Fin (n + 2)) : Fin (n + 1) → ℝ :=
  fun j => u (m.succAbove j)

/-- Zero out coordinate `m` of `u : Fin (n + 1) → ℝ`. -/
def zeroAt {n : ℕ} (u : Fin (n + 1) → ℝ) (m : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  fun j => if j = m then 0 else u j

/-- Permutation sending `Fin.last (n + 1) ↦ m` and `j.castSucc ↦ m.succAbove j`. -/
def delPerm {n : ℕ} (m : Fin (n + 2)) : Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.lastCases m (fun j => m.succAbove j)
  invFun := m.succAboveCases (Fin.last (n + 1)) (fun j => j.castSucc)
  left_inv := fun k => by
    refine Fin.lastCases ?_ ?_ k
    · simp
    · intro j; simp
  right_inv := fun k => by
    refine m.succAboveCases ?_ ?_ k
    · simp
    · intro j; simp

lemma comp_delPerm_eq_snoc {n : ℕ} (u : Fin (n + 2) → ℝ) (m : Fin (n + 2)) :
    u ∘ delPerm m = Fin.snoc (α := fun _ => ℝ) (delWeight u m) (u m) := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [delPerm]
  · intro j; simp [delPerm, delWeight]

lemma zeroAt_comp_delPerm {n : ℕ} (u : Fin (n + 2) → ℝ) (m : Fin (n + 2)) :
    zeroAt u m ∘ delPerm m = Fin.snoc (α := fun _ => ℝ) (delWeight u m) 0 := by
  ext k
  refine Fin.lastCases ?_ ?_ k
  · simp [delPerm, zeroAt]
  · intro j
    simp only [Function.comp_apply, delPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc, zeroAt,
      Fin.succAbove_ne, ↓reduceIte, Fin.snoc_castSucc, delWeight]

/-- The deleted-coordinate operator `T_m = A_u - u_m A_m = ∑_{j ≠ m} u_j A_j`. -/
noncomputable def T_del {n : ℕ} (u : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  A_u (zeroAt u m)

lemma M_var_zeroAt {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (m : Fin (n + 2)) :
    M_var (zeroAt u m) = M_var (delWeight u m) := by
  have hz_nn : ∀ i, 0 ≤ zeroAt u m i := fun i => by
    simp only [zeroAt]; split_ifs <;> [exact le_rfl; exact hu i]
  rw [← M_var_perm hz_nn (delPerm m), zeroAt_comp_delPerm]
  exact M_var_snoc_zero (fun j => hu (m.succAbove j))

lemma T_del_norm {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (m : Fin (n + 2)) :
    ‖T_del u m‖ = M_var (delWeight u m) :=
  M_var_zeroAt hu m

/-- **Weighted Coordinate Slicing along ANY Coordinate `m`:**
For `u ≥ 0` and any `f ≠ 0`, if `0 < M_var (delWeight u m)`, then
`⟪f, T_del u m f⟫ < M_var (delWeight u m) * ‖f‖²` strictly! -/
theorem L2_strict_coord_slicing {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (m : Fin (n + 2)) (f : L2Simplex (n + 2)) :
    (⟪f, T_del u m f⟫ ≤ M_var (delWeight u m) * ‖f‖ ^ 2) ∧
    (0 < M_var (delWeight u m) → f ≠ 0 → ⟪f, T_del u m f⟫ < M_var (delWeight u m) * ‖f‖ ^ 2) := by
  let g : L2Simplex (n + 2) := permL2 (delPerm m).symm f
  have hnorm : ‖g‖ = ‖f‖ := permL2_norm (delPerm m).symm f
  have hsum : ⟪f, T_del u m f⟫ = ∑ j : Fin (n + 1), delWeight u m j * J_func j.castSucc g := by
    rw [T_del, inner_A_u_self]
    have h1 : ∑ i : Fin (n + 2), zeroAt u m i * J_func i f =
        ∑ k : Fin (n + 2), zeroAt u m (delPerm m k) * J_func (delPerm m k) f :=
      (Fintype.sum_equiv (delPerm m) _ _ fun _ => rfl).symm
    rw [h1, Fin.sum_univ_castSucc]
    have hlast : zeroAt u m (delPerm m (Fin.last (n + 1))) = 0 := by simp [delPerm, zeroAt]
    rw [hlast, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hJ : J_func j.castSucc g = J_func (delPerm m j.castSucc) f := by
      simpa only [g, Equiv.symm_symm] using J_func_permL2 j.castSucc (delPerm m).symm f
    rw [hJ]
    simp only [delPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc, zeroAt, Fin.succAbove_ne,
      ↓reduceIte, delWeight]
  have hs := L2_strict_last_coord_slicing (u := delWeight u m) (fun j => hu (m.succAbove j)) g
  rw [hnorm] at hs
  rw [hsum]
  refine ⟨hs.1, fun hpos hf => hs.2 hpos ?_⟩
  intro hg0
  apply hf
  have : ‖f‖ = 0 := by rw [← hnorm, hg0, norm_zero]
  exact norm_eq_zero.mp this

/-- The spectral threshold `B(u) = max_{m} M(u_{\setminus m})` for `u ∈ ℝ^{n+2}`. -/
noncomputable def B_const {n : ℕ} (u : Fin (n + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun m : Fin (n + 2) => M_var (delWeight u m))

lemma M_var_delWeight_le_B_const {n : ℕ} (u : Fin (n + 2) → ℝ) (m : Fin (n + 2)) :
    M_var (delWeight u m) ≤ B_const u :=
  Finset.le_sup' (fun m => M_var (delWeight u m)) (Finset.mem_univ m)

lemma B_const_nonneg {n : ℕ} (u : Fin (n + 2) → ℝ) : 0 ≤ B_const u :=
  le_trans (M_var_nonneg (delWeight u 0)) (M_var_delWeight_le_B_const u 0)

lemma exists_delWeight_eq_B_const {n : ℕ} (u : Fin (n + 2) → ℝ) :
    ∃ m : Fin (n + 2), M_var (delWeight u m) = B_const u := by
  obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun m : Fin (n + 2) => M_var (delWeight u m))
  exact ⟨m, hm.symm⟩

lemma B_const_lt_iff {n : ℕ} (u : Fin (n + 2) → ℝ) (L : ℝ) :
    B_const u < L ↔ ∀ m : Fin (n + 2), M_var (delWeight u m) < L := by
  simp only [B_const, Finset.sup'_lt_iff, Finset.mem_univ, true_implies]

/-- Pointwise a.e. incomplete-word union bound:
for `u ≥ 0` and `0 ≤ᵐ f`, `R_N f ≤ᵐ ∑_m T_m^N f`. -/
theorem R_op_le_sum_T_del_pow {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {f : L2Simplex (n + 2)} (hf : 0 ≤ᵐ[μSimplex (n + 2)] (f : (Fin (n + 2) → ℝ) → ℝ)) :
    (R_op u N f : (Fin (n + 2) → ℝ) → ℝ) ≤ᵐ[μSimplex (n + 2)]
      ((∑ m : Fin (n + 2), ((T_del u m) ^ N) f : L2Simplex (n + 2)) : (Fin (n + 2) → ℝ) → ℝ) := by
  have hsum_T : ∑ m : Fin (n + 2), ((T_del u m) ^ N) f =
      ∑ w : Word (n + 1) N, (∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) • wordOp w f := by
    have h1 : ∀ m : Fin (n + 2), ((T_del u m) ^ N) f =
        ∑ w : Word (n + 1) N, wordWeight (zeroAt u m) w • wordOp w f := fun m => by
      rw [T_del, A_u_pow_eq_word_sum, FunLike.coe_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun w _ => rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_smul]
  have hR_eq : R_op u N f =
      ∑ w : Word (n + 1) N, (if ¬ IsCompleteWord w then wordWeight u w else 0) • wordOp w f := by
    simp only [R_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have hcoeff : ∀ w : Word (n + 1) N,
      (if ¬ IsCompleteWord w then wordWeight u w else 0) ≤
        ∑ m : Fin (n + 2), wordWeight (zeroAt u m) w := by
    intro w
    have hnn_m : ∀ m : Fin (n + 2), 0 ≤ wordWeight (zeroAt u m) w := fun m =>
      wordWeight_nonneg (fun j => by simp only [zeroAt]; split_ifs <;> [exact le_rfl; exact hu j]) w
    by_cases hc : IsCompleteWord w
    · simp only [hc, not_true_eq_false, ↓reduceIte]
      exact Finset.sum_nonneg fun m _ => hnn_m m
    · simp only [hc, not_false_eq_true, ↓reduceIte]
      have hinc : ∃ m₀ : Fin (n + 2), ∀ t : Fin N, w t ≠ m₀ := by
        unfold IsCompleteWord at hc; push Not at hc; exact hc
      obtain ⟨m₀, hm₀⟩ := hinc
      have heq : wordWeight u w = wordWeight (zeroAt u m₀) w := by
        unfold wordWeight
        refine Finset.prod_congr rfl fun t _ => ?_
        simp only [zeroAt, hm₀ t, ↓reduceIte]
      rw [heq]
      exact Finset.single_le_sum (fun m _ => hnn_m m) (Finset.mem_univ m₀)
  rw [hR_eq, hsum_T]
  have hw_ae : ∀ᵐ x ∂(μSimplex (n + 2)), ∀ w : Word (n + 1) N,
      (((if ¬ IsCompleteWord w then wordWeight u w else 0) • wordOp w f : L2Simplex (n + 2)) :
        (Fin (n + 2) → ℝ) → ℝ) x ≤
      (((∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) • wordOp w f : L2Simplex (n + 2)) :
        (Fin (n + 2) → ℝ) → ℝ) x := by
    rw [ae_all_iff]
    intro w
    filter_upwards [Lp.coeFn_smul (if ¬ IsCompleteWord w then wordWeight u w else 0) (wordOp w f),
      Lp.coeFn_smul (∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) (wordOp w f),
      wordOp_nonneg_of_nonneg w hf] with x hs1 hs2 hnn
    rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have hnn' : (0 : ℝ) ≤ (wordOp w f : (Fin (n + 2) → ℝ) → ℝ) x := hnn
    exact mul_le_mul_of_nonneg_right (hcoeff w) hnn'
  filter_upwards [sum_L2_ae_eq Finset.univ (fun w : Word (n + 1) N =>
        (if ¬ IsCompleteWord w then wordWeight u w else 0) • wordOp w f),
    sum_L2_ae_eq Finset.univ (fun w : Word (n + 1) N =>
        (∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) • wordOp w f), hw_ae] with x h1 h2 hpt
  rw [h1, h2]
  exact Finset.sum_le_sum fun w _ => hpt w

/-- **Incomplete-Word Operator Norm Bound (Paper I Steps 2, 4, 5):**
For `u ≥ 0` and every `N : ℕ`, `‖R_op u N‖ ≤ (n + 2) * B(u)^N`. -/
theorem R_op_norm_le {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (N : ℕ) :
    ‖R_op u N‖ ≤ (n + 2 : ℝ) * (B_const u) ^ N := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by positivity) (pow_nonneg (B_const_nonneg u) N)) fun f => ?_
  have hdom : ∀ᵐ x ∂(μSimplex (n + 2)),
      |(R_op u N f : (Fin (n + 2) → ℝ) → ℝ) x| ≤
        ((∑ m : Fin (n + 2), ((T_del u m) ^ N) (absL2 f) : L2Simplex (n + 2)) : (Fin (n + 2) → ℝ) → ℝ) x := by
    filter_upwards [R_op_abs_le hu f, R_op_le_sum_T_del_pow hu (absL2_nonneg f)] with x h1 h2
    exact le_trans h1 h2
  calc ‖R_op u N f‖
      ≤ ‖∑ m : Fin (n + 2), ((T_del u m) ^ N) (absL2 f)‖ := L2Simplex.norm_le_of_abs_le_ae hdom
    _ ≤ ∑ m : Fin (n + 2), ‖((T_del u m) ^ N) (absL2 f)‖ := norm_sum_le _ _
    _ ≤ ∑ m : Fin (n + 2), (B_const u) ^ N * ‖f‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hpow_le : ‖(T_del u m) ^ N‖ ≤ ‖T_del u m‖ ^ N := by
          cases N with
          | zero =>
            rw [pow_zero, pow_zero]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
          | succ N => exact norm_pow_le' (T_del u m) (Nat.succ_pos N)
        calc ‖((T_del u m) ^ N) (absL2 f)‖
            ≤ ‖(T_del u m) ^ N‖ * ‖absL2 f‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖T_del u m‖ ^ N * ‖f‖ := by
              rw [absL2_norm]; exact mul_le_mul_of_nonneg_right hpow_le (norm_nonneg f)
          _ ≤ (B_const u) ^ N * ‖f‖ := by
              rw [T_del_norm hu m]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (M_var_nonneg _) (M_var_delWeight_le_B_const u m) N) (norm_nonneg f)
    _ = (n + 2 : ℝ) * (B_const u) ^ N * ‖f‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Paper I eq. (3.1) Operator Power Bound:**
For `u ≥ 0`, `0 ≤ᵐ f`, and every `N : ℕ`:
`⟪f, A_u^N f⟫ ≤ (∑ u_i)^N (∫_{Δ_{n+2}} f)² + (n + 2) B(u)^N ‖f‖²`. -/
theorem op_power_bound {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {f : L2Simplex (n + 2)} (hf : 0 ≤ᵐ[μSimplex (n + 2)] (f : (Fin (n + 2) → ℝ) → ℝ)) :
    ⟪f, ((A_u u) ^ N) f⟫ ≤
      (∑ i : Fin (n + 2), u i) ^ N * (∫ t : Fin (n + 2) → ℝ, onSimplex (n + 2) f t) ^ 2 +
      (n + 2 : ℝ) * (B_const u) ^ N * ‖f‖ ^ 2 := by
  rw [A_u_pow_eq_C_add_R, FunLike.coe_add, Pi.add_apply, inner_add_right]
  have hC := inner_C_op_le (N := N) hu hf
  have hR : ⟪f, R_op u N f⟫ ≤ (n + 2 : ℝ) * (B_const u) ^ N * ‖f‖ ^ 2 := by
    calc ⟪f, R_op u N f⟫ ≤ |⟪f, R_op u N f⟫| := le_abs_self _
      _ = ‖⟪f, R_op u N f⟫‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f‖ * ‖R_op u N f‖ := norm_inner_le_norm _ _
      _ ≤ ‖f‖ * (‖R_op u N‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖f‖ * (((n + 2 : ℝ) * (B_const u) ^ N) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (R_op_norm_le hu N) (norm_nonneg _)) (norm_nonneg _)
      _ = (n + 2 : ℝ) * (B_const u) ^ N * ‖f‖ ^ 2 := by ring
  linarith

/-! ### Step 2: Strict Dimension Gap Implies Existence of a Nonnegative Maximizer -/

/-- **Paper I Theorem 1.1 Step 2:**
If `u ∈ [0, ∞)^{n+2}` satisfies `B(u) < M(u)`, then there exists a nonzero a.e. nonnegative
eigenfunction `g ∈ L²(Δ_{n+2})` solving `A_u u g = M_var u • g`. -/
theorem step2_exists_maximizer_of_strict_gap {n : ℕ} {u : Fin (n + 2) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hgap : B_const u < M_var u) :
    ∃ g : L2Simplex (n + 2), g ≠ 0 ∧
      0 ≤ᵐ[μSimplex (n + 2)] (g : (Fin (n + 2) → ℝ) → ℝ) ∧
      A_u u g = M_var u • g := by
  set lam : ℝ := M_var u
  have hlam_pos : 0 < lam := lt_of_le_of_lt (B_const_nonneg u) hgap
  -- Build a nonnegative unit-norm maximizing sequence `f_k` with `lam - 1 / (k + 1) < ⟪f_k, A_u f_k⟫`
  have hex_seq : ∀ k : ℕ, ∃ f : L2Simplex (n + 2),
      0 ≤ᵐ[μSimplex (n + 2)] (f : (Fin (n + 2) → ℝ) → ℝ) ∧
      ‖f‖ = 1 ∧ lam - 1 / ((k : ℝ) + 1) < ⟪f, A_u u f⟫ := by
    intro k
    let ε : ℝ := min (1 / ((k : ℝ) + 1)) (lam / 2)
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    have hsup := M_var_eq_iSup_rayleigh hu
    have hlt : lam - ε < ⨆ f : L2Simplex (n + 2), (∑ i, u i * J_func i f) / ‖f‖ ^ 2 := by
      rw [← hsup]; linarith
    obtain ⟨h, hh⟩ := exists_lt_of_lt_ciSup hlt
    have hh_ne : h ≠ 0 := by
      intro h0; subst h0; simp at hh
      have : ε ≤ lam / 2 := min_le_right _ _
      linarith
    have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    let f : L2Simplex (n + 2) := (‖h‖⁻¹ : ℝ) • absL2 h
    have hf_nn : 0 ≤ᵐ[μSimplex (n + 2)] (f : (Fin (n + 2) → ℝ) → ℝ) := by
      filter_upwards [Lp.coeFn_smul (‖h‖⁻¹ : ℝ) (absL2 h), absL2_nonneg h] with x h1 h2
      change (0 : ℝ) ≤ (f : (Fin (n + 2) → ℝ) → ℝ) x
      rw [h1, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr (le_of_lt hh_pos)) h2
    have hf_norm : ‖f‖ = 1 := by
      simp [f, norm_smul, absL2_norm, inv_mul_cancel₀ (ne_of_gt hh_pos)]
    have hf_inner : ⟪f, A_u u f⟫ ≥ (∑ i, u i * J_func i h) / ‖h‖ ^ 2 := by
      have h1 : ⟪f, A_u u f⟫ = ⟪absL2 h, A_u u (absL2 h)⟫ / ‖h‖ ^ 2 := by
        simp only [f, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        field_simp [ne_of_gt hh_pos]
      rw [h1, ← inner_A_u_self]
      exact div_le_div_of_nonneg_right (inner_A_u_le_abs hu h) (sq_nonneg _)
    have hε_le : ε ≤ 1 / ((k : ℝ) + 1) := min_le_left _ _
    exact ⟨f, hf_nn, hf_norm, by linarith⟩
  choose f hf_nn hf_norm hf_ray using hex_seq
  -- Show `‖A_u u (f k) - lam • f k‖ → 0`
  have hres_zero : Tendsto (fun k : ℕ => ‖A_u u (f k) - lam • f k‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * lam / ε ^ 2)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hsq := L2Simplex.norm_sub_eigen_sq u (f k)
    rw [hf_norm k, one_pow, mul_one] at hsq
    have hlt1 : ‖A_u u (f k) - lam • f k‖ ^ 2 < 2 * lam / ((k : ℝ) + 1) := by
      have hdiff : lam - ⟪f k, A_u u (f k)⟫ < 1 / ((k : ℝ) + 1) := by linarith [hf_ray k]
      have hmul := mul_lt_mul_of_pos_left hdiff (show (0 : ℝ) < 2 * lam by linarith)
      rw [mul_one_div] at hmul
      exact lt_of_le_of_lt hsq hmul
    have hden : 2 * lam / ε ^ 2 < (k : ℝ) + 1 :=
      lt_of_lt_of_le hK (by exact_mod_cast Nat.le_succ_of_le hk)
    have hlt2 : 2 * lam / ((k : ℝ) + 1) < ε ^ 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have h1 := (div_lt_iff₀ (sq_pos_of_pos hε)).mp hden
      linarith
    have hlt3 : ‖A_u u (f k) - lam • f k‖ ^ 2 < ε ^ 2 := lt_trans hlt1 hlt2
    nlinarith [norm_nonneg (A_u u (f k) - lam • f k)]
  -- Induction on `N`: `‖((A_u u) ^ N) (f k) - (lam ^ N) • f k‖ → 0`
  have hpow_zero : ∀ N : ℕ,
      Tendsto (fun k : ℕ => ‖((A_u u) ^ N) (f k) - (lam ^ N) • f k‖) atTop (𝓝 0) := by
    intro N
    induction N with
    | zero =>
      simp only [pow_zero, one_smul]
      have h0 : (fun k : ℕ => ‖((1 : L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2)) (f k)) - f k‖) =
          fun _ => 0 := by ext k; simp
      rw [h0]; exact tendsto_const_nhds
    | succ N ih =>
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_)
        (by
          have h := ((tendsto_const_nhds (x := lam)).mul ih).add
            ((tendsto_const_nhds (x := lam ^ N)).mul hres_zero)
          simpa only [mul_zero, add_zero] using h)
      have hsplit : ((A_u u) ^ (N + 1)) (f k) - (lam ^ (N + 1)) • f k =
          A_u u (((A_u u) ^ N) (f k) - (lam ^ N) • f k) + (lam ^ N) • (A_u u (f k) - lam • f k) := by
        rw [pow_succ']
        change A_u u (((A_u u) ^ N) (f k)) - (lam ^ (N + 1)) • f k =
          A_u u (((A_u u) ^ N) (f k) - (lam ^ N) • f k) + (lam ^ N) • (A_u u (f k) - lam • f k)
        rw [map_sub, map_smul, smul_sub, smul_smul, pow_succ', mul_comm (lam ^ N) lam]
        abel
      rw [hsplit]
      calc ‖A_u u (((A_u u) ^ N) (f k) - (lam ^ N) • f k) + (lam ^ N) • (A_u u (f k) - lam • f k)‖
          ≤ ‖A_u u (((A_u u) ^ N) (f k) - (lam ^ N) • f k)‖ + ‖(lam ^ N) • (A_u u (f k) - lam • f k)‖ :=
            norm_add_le _ _
        _ ≤ lam * ‖((A_u u) ^ N) (f k) - (lam ^ N) • f k‖ + lam ^ N * ‖A_u u (f k) - lam • f k‖ := by
            have h1 := ContinuousLinearMap.le_opNorm (A_u u) (((A_u u) ^ N) (f k) - (lam ^ N) • f k)
            rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam_pos) N)]
            exact add_le_add h1 le_rfl
  -- Choose `N ≥ 1` such that `(n + 2) * B(u)^N < lam^N`
  have hex_N : ∃ N : ℕ, (n + 2 : ℝ) * (B_const u) ^ N < lam ^ N := by
    have hq_nn : 0 ≤ B_const u / lam := div_nonneg (B_const_nonneg u) (le_of_lt hlam_pos)
    have hq_lt1 : B_const u / lam < 1 := (div_lt_one hlam_pos).mpr hgap
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
    have hmem := hlim (Iio_mem_nhds (show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity))
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hmem
    obtain ⟨N, hN⟩ := hmem
    refine ⟨N, ?_⟩
    have h1 : (B_const u / lam) ^ N < 1 / (n + 2 : ℝ) := hN N le_rfl
    rw [div_pow, div_lt_div_iff₀ (pow_pos hlam_pos N) (by positivity : (0 : ℝ) < (n + 2 : ℝ))] at h1
    linarith
  obtain ⟨N, hN_gap⟩ := hex_N
  -- Show `⟪f k, ((A_u u)^N) (f k)⟫ → lam^N`, hence `⟪f k, oneL2 (n + 2)⟫ ≥ c₀ > 0` eventually
  have hinner_N : Tendsto (fun k : ℕ => ⟪f k, ((A_u u) ^ N) (f k)⟫) atTop (𝓝 (lam ^ N)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hmem := (Metric.tendsto_atTop.mp (hpow_zero N)) ε hε
    obtain ⟨K, hK⟩ := hmem
    refine ⟨K, fun k hk => ?_⟩
    have hdiff : ⟪f k, ((A_u u) ^ N) (f k)⟫ - lam ^ N =
        ⟪f k, ((A_u u) ^ N) (f k) - (lam ^ N) • f k⟫ := by
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hf_norm k, one_pow, mul_one]
    rw [Real.dist_eq, hdiff]
    have hcs : |⟪f k, ((A_u u) ^ N) (f k) - (lam ^ N) • f k⟫| ≤
        ‖f k‖ * ‖((A_u u) ^ N) (f k) - (lam ^ N) • f k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _
    rw [hf_norm k, one_mul] at hcs
    have hlt := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
    exact lt_of_le_of_lt hcs hlt
  let δ : ℝ := (lam ^ N - (n + 2 : ℝ) * (B_const u) ^ N) / 2
  have hδ_pos : 0 < δ := by simp only [δ]; linarith
  have hU_pos : 0 < (∑ i : Fin (n + 2), u i) ^ N := by
    have hU : 0 < ∑ i : Fin (n + 2), u i := by
      have hM_le : lam ≤ ∑ i : Fin (n + 2), u i := by
        unfold lam M_var A_u
        calc ‖∑ i : Fin (n + 2), u i • A_op i‖
            ≤ ∑ i : Fin (n + 2), ‖u i • A_op i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin (n + 2), u i := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [norm_smul, Real.norm_of_nonneg (hu i)]
              exact mul_le_of_le_one_right (hu i) (A_op_norm_le_one i)
      linarith
    exact pow_pos hU N
  have hev_lb : ∃ K : ℕ, ∀ k ≥ K,
      Real.sqrt (δ / (∑ i : Fin (n + 2), u i) ^ N) ≤ ⟪f k, oneL2 (n + 2)⟫ := by
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hinner_N) δ hδ_pos
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk
    rw [Real.dist_eq, abs_lt] at h1
    have hge : lam ^ N - δ ≤ ⟪f k, ((A_u u) ^ N) (f k)⟫ := by linarith [h1.1]
    have hop := op_power_bound (N := N) hu (hf_nn k)
    rw [hf_norm k, one_pow, mul_one, ← L2Simplex.inner_oneL2 (f k)] at hop
    have hsq_ge : δ / (∑ i : Fin (n + 2), u i) ^ N ≤ ⟪f k, oneL2 (n + 2)⟫ ^ 2 := by
      rw [div_le_iff₀ hU_pos]
      simp only [δ] at hge ⊢
      linarith
    have hfk_int_nn : 0 ≤ ⟪f k, oneL2 (n + 2)⟫ := by
      rw [L2Simplex.inner_oneL2]
      refine integral_nonneg_of_ae ?_
      have h1' := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp (hf_nn k)
      filter_upwards [h1'] with t ht
      change (0 : ℝ) ≤ onSimplex (n + 2) (f k) t
      by_cases hm : t ∈ simplex (n + 2)
      · simp only [onSimplex, Set.indicator_of_mem hm]; exact ht hm
      · simp only [onSimplex, Set.indicator_of_notMem hm, le_rfl]
    calc Real.sqrt (δ / (∑ i : Fin (n + 2), u i) ^ N)
        ≤ Real.sqrt (⟪f k, oneL2 (n + 2)⟫ ^ 2) := Real.sqrt_le_sqrt hsq_ge
      _ = ⟪f k, oneL2 (n + 2)⟫ := Real.sqrt_sq hfk_int_nn
  obtain ⟨K₀, hK₀⟩ := hev_lb
  -- Extract a weakly convergent subsequence `f (φ m) ⇀ g`
  obtain ⟨g, φ, hφ_mono, _, hweak⟩ := hilbert_weak_seq_compact (C := 1) (fun k => le_of_eq (hf_norm k))
  -- 1. `g ≠ 0` since `⟪g, oneL2 (n + 2)⟫ ≥ √(δ / U^N) > 0`
  have hg_ne : g ≠ 0 := by
    have hlim := hweak (oneL2 (n + 2))
    have hge_ev : ∀ᶠ m in atTop, Real.sqrt (δ / (∑ i : Fin (n + 2), u i) ^ N) ≤ ⟪f (φ m), oneL2 (n + 2)⟫ := by
      rw [Filter.eventually_atTop]
      exact ⟨K₀, fun m hm => hK₀ (φ m) (le_trans hm (hφ_mono.id_le m))⟩
    have hpos : 0 < ⟪g, oneL2 (n + 2)⟫ :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hδ_pos hU_pos)) (ge_of_tendsto hlim hge_ev)
    intro h0; subst h0; simp at hpos
  -- 2. `0 ≤ᵐ g`
  have hg_nn : 0 ≤ᵐ[μSimplex (n + 2)] (g : (Fin (n + 2) → ℝ) → ℝ) :=
    ae_nonneg_of_weak_limit_nonneg (fun m => hf_nn (φ m)) hweak
  -- 3. `A_u u g = lam • g` via symmetry of `A_u`
  have hg_eig : A_u u g = lam • g := by
    rw [← sub_eq_zero]
    refine ext_inner_right ℝ fun ψ => ?_
    rw [inner_zero_left]
    have hsym : ⟪A_u u g - lam • g, ψ⟫ = ⟪g, A_u u ψ - lam • ψ⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        starRingEnd_apply, star_trivial]
      have hs : ⟪A_u u g, ψ⟫ = ⟪g, A_u u ψ⟫ := A_u_isSymmetric u g ψ
      rw [hs]
    rw [hsym]
    have hlim1 : Tendsto (fun m => ⟪f (φ m), A_u u ψ - lam • ψ⟫) atTop (𝓝 ⟪g, A_u u ψ - lam • ψ⟫) :=
      hweak (A_u u ψ - lam • ψ)
    have hlim2 : Tendsto (fun m => ⟪f (φ m), A_u u ψ - lam • ψ⟫) atTop (𝓝 0) := by
      have heq_m : (fun m => ⟪f (φ m), A_u u ψ - lam • ψ⟫) =
          fun m => ⟪A_u u (f (φ m)) - lam • f (φ m), ψ⟫ := by
        ext m
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          starRingEnd_apply, star_trivial]
        have hs : ⟪A_u u (f (φ m)), ψ⟫ = ⟪f (φ m), A_u u ψ⟫ := A_u_isSymmetric u (f (φ m)) ψ
        rw [hs]
      rw [heq_m]
      refine squeeze_zero_norm (fun m => norm_inner_le_norm _ _) ?_
      have hsub := (hres_zero.comp hφ_mono.tendsto_atTop).mul (tendsto_const_nhds (x := ‖ψ‖))
      simpa only [Function.comp_def, zero_mul] using hsub
    exact tendsto_nhds_unique hlim1 hlim2
  exact ⟨g, hg_ne, hg_nn, hg_eig⟩

/-! ### Coupled Induction: Maximizer Existence in All Dimensions `k ≥ 1` -/

/-- **All-Dimension Maximizer Existence (Paper I Theorem 1.1(a)):**
For every dimension `n + 1 ≥ 1` and every strictly positive weight vector `u ∈ (0, ∞)^{n+1}`,
there exists a nonzero a.e. nonnegative eigenfunction `g ∈ L²(Δ_{n+1})` solving `A_u u g = M_var u • g`. -/
theorem maximizer_exists_all_dim :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), (∀ i, 0 < u i) →
      ∃ g : L2Simplex (n + 1), g ≠ 0 ∧
        0 ≤ᵐ[μSimplex (n + 1)] (g : (Fin (n + 1) → ℝ) → ℝ) ∧
        A_u u g = M_var u • g
  | 0, u, hu => by
    have h1 := M_var_dim1 (le_of_lt (hu 0))
    refine ⟨oneL2 1, oneL2_ne_zero 1, ?_, ?_⟩
    · filter_upwards [oneL2_ae_eq 1] with x hx
      change (0 : ℝ) ≤ (oneL2 1 : (Fin 1 → ℝ) → ℝ) x
      rw [hx]; exact zero_le_one
    · rw [← eigen_of_maximizer, inner_A_u_self]
      exact h1.2
  | n + 1, u, hu => by
    have hgap : B_const u < M_var u := by
      rw [B_const_lt_iff]
      intro m
      have hdel_pos : ∀ j : Fin (n + 1), 0 < delWeight u m j := fun j => hu (m.succAbove j)
      obtain ⟨g, hg_ne, _, hg_eig⟩ := maximizer_exists_all_dim n (delWeight u m) hdel_pos
      have hM_pos : 0 < M_var (delWeight u m) := by
        have h1 : 0 < delWeight u m 0 * J_func (0 : Fin (n + 1)) (oneL2 (n + 1)) := by
          -- Simpler: compare `M_var (delWeight u m)` against `delWeight u m 0` via zeroing or 1-coord test;
          -- even simpler: `M_var_pos_of_pos`! Let's prove `0 < M_var v` for any `v > 0` right here:
          have hnorm_pos : 0 < ‖oneL2 (n + 1)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (oneL2_ne_zero (n + 1)))
          have hJ_pos : 0 < J_func (0 : Fin (n + 1)) (oneL2 (n + 1)) := by
            have hT_int : ∫ y : Fin n → ℝ, T_op (0 : Fin (n + 1)) (oneL2 (n + 1)) y =
                ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) (oneL2 (n + 1)) t := by
              let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
              have hmp_symm : MeasurePreserving e.symm volume volume :=
                (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm
              have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
                  onSimplex (n + 1) (oneL2 (n + 1)) (e.symm p)) (volume.prod volume) := by
                rw [← Measure.volume_eq_prod]
                exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
                  (L2Simplex.integrable_onSimplex (oneL2 (n + 1)))
              rw [← hmp_symm.integral_comp' (g := onSimplex (n + 1) (oneL2 (n + 1))),
                Measure.volume_eq_prod, integral_prod_symm _ h1]
              rfl
            have hvol_pos : 0 < ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) (oneL2 (n + 1)) t := by
              rw [← L2Simplex.inner_oneL2, real_inner_self_eq_norm_sq]
              exact hnorm_pos
            -- Simply show `J_func 0 (oneL2 (n + 1)) ≠ 0`, since `0 ≤ J_func`
            refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm fun h0 => ?_)
            have hJ_int : Integrable (fun y : Fin n → ℝ => (T_op (0 : Fin (n + 1)) (oneL2 (n + 1)) y) ^ 2) volume := by
              have hA := A_raw_memLp (0 : Fin (n + 1)) (oneL2 (n + 1))
              let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
              have hmp_symm : MeasurePreserving e.symm volume volume :=
                (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm
              have h1p : Integrable (fun p : (Fin n → ℝ) × ℝ =>
                  onSimplex (n + 1) (oneL2 (n + 1)) ((0 : Fin (n + 1)).insertNth p.2 p.1))
                  (volume.prod volume) := by
                have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
                    onSimplex (n + 1) (oneL2 (n + 1)) (e.symm p)) (volume.prod volume) := by
                  rw [← Measure.volume_eq_prod]
                  exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
                    (L2Simplex.integrable_onSimplex (oneL2 (n + 1)))
                exact (Measure.measurePreserving_swap.integrable_comp_emb
                  MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
              have h2p : Integrable (fun p : (Fin n → ℝ) × ℝ =>
                  (onSimplex (n + 1) (oneL2 (n + 1)) ((0 : Fin (n + 1)).insertNth p.2 p.1)) ^ 2)
                  (volume.prod volume) := by
                have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
                    (onSimplex (n + 1) (oneL2 (n + 1)) (e.symm p)) ^ 2) (volume.prod volume) := by
                  rw [← Measure.volume_eq_prod]
                  exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
                    (L2Simplex.integrable_sq_onSimplex (oneL2 (n + 1)))
                exact (Measure.measurePreserving_swap.integrable_comp_emb
                  MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
              refine h2p.integral_prod_left.mono' (h1p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
              filter_upwards [h1p.prod_right_ae, h2p.prod_right_ae] with y hy1 hy2
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              by_cases hy : y ∈ simplex n
              · let L : ℝ := 1 - ∑ j : Fin n, y j
                have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
                have hL1 : L ≤ 1 := by
                  simp only [L]; have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j; linarith
                have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 1) (oneL2 (n + 1)) ((0 : Fin (n + 1)).insertNth s y) = 0 :=
                  fun s hs => Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) _
                have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 1) (oneL2 (n + 1)) ((0 : Fin (n + 1)).insertNth s y)) ^ 2 :=
                  integral_nonneg fun s => sq_nonneg _
                exact le_trans (bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2) (by nlinarith)
              · have hT0 : T_op (0 : Fin (n + 1)) (oneL2 (n + 1)) y = 0 := by
                  unfold T_op onSimplex
                  have : (fun s : ℝ => (simplex (n + 1)).indicator (oneL2 (n + 1)) ((0 : Fin (n + 1)).insertNth s y)) = fun _ => 0 := by
                    ext s; exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') _
                  rw [this, integral_zero]
                rw [hT0, sq, mul_zero]; exact integral_nonneg fun s => sq_nonneg _
            have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hJ_int).mp h0
            have hae0 : T_op (0 : Fin (n + 1)) (oneL2 (n + 1)) =ᵐ[volume] fun _ => (0 : ℝ) := by
              filter_upwards [hae] with y hy
              exact sq_eq_zero_iff.mp hy
            rw [integral_congr_ae hae0, integral_zero] at hT_int
            linarith
          exact mul_pos (hdel_pos 0) hJ_pos
        have hle := sum_J_le_M_var_I (delWeight u m) (oneL2 (n + 1))
        have hterm : delWeight u m 0 * J_func (0 : Fin (n + 1)) (oneL2 (n + 1)) ≤
            ∑ i : Fin (n + 1), delWeight u m i * J_func i (oneL2 (n + 1)) :=
          Finset.single_le_sum (f := fun i => delWeight u m i * J_func i (oneL2 (n + 1)))
            (fun i _ => mul_nonneg (le_of_lt (hdel_pos i)) (integral_nonneg fun _ => sq_nonneg _))
            (Finset.mem_univ 0)
        rw [L2Simplex.I_func_eq_norm_sq] at hle
        have hpos_norm : 0 < ‖oneL2 (n + 1)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (oneL2_ne_zero (n + 1)))
        nlinarith
      have hmax : ∑ j : Fin (n + 1), delWeight u m j * J_func j g = M_var (delWeight u m) * ‖g‖ ^ 2 := by
        rw [← inner_A_u_self, (eigen_of_maximizer (delWeight u m) g).mpr hg_eig]
      have hstep1 := step1_maximizer_implies_strict_dim_mono (fun j => le_of_lt (hdel_pos j))
        hM_pos (hu m) hg_ne hmax
      rw [← comp_delPerm_eq_snoc u m, M_var_perm (fun i => le_of_lt (hu i)) (delPerm m)] at hstep1
      exact hstep1
    exact step2_exists_maximizer_of_strict_gap (fun i => le_of_lt (hu i)) hgap

/-! ### Step 3: Strict a.e. Positivity (`T_full` Bridge), Uniqueness, Monotonicity & Dichotomy -/

/-- Helper: `J_func i f > 0` whenever `0 ≤ᵐ f` and `f ≠ 0` (by `∫ T_i f = ∫ f > 0`). -/
lemma J_func_pos_of_nonneg_ne_zero {n : ℕ} (i : Fin (n + 1)) {f : L2Simplex (n + 1)}
    (hf_nn : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) (hf_ne : f ≠ 0) :
    0 < J_func i f := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have h1p : Integrable (fun p : (Fin n → ℝ) × ℝ => onSimplex (n + 1) f (i.insertNth p.2 p.1))
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex f)
    exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have h2p : Integrable (fun p : (Fin n → ℝ) × ℝ => (onSimplex (n + 1) f (i.insertNth p.2 p.1)) ^ 2)
      (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => (onSimplex (n + 1) f (e.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_sq_onSimplex f)
    exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hJ_int : Integrable (fun y : Fin n → ℝ => (T_op i f y) ^ 2) volume := by
    refine h2p.integral_prod_left.mono' (h1p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
    filter_upwards [h1p.prod_right_ae, h2p.prod_right_ae] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ simplex n
    · let L : ℝ := 1 - ∑ j : Fin n, y j
      have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
      have hL1 : L ≤ 1 := by
        simp only [L]; have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j; linarith
      have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 1) f (i.insertNth s y) = 0 :=
        fun s hs => Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) _
      have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 1) f (i.insertNth s y)) ^ 2 :=
        integral_nonneg fun s => sq_nonneg _
      exact le_trans (bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2) (by nlinarith)
    · have hT0 : T_op i f y = 0 := by
        unfold T_op onSimplex
        have : (fun s : ℝ => (simplex (n + 1)).indicator f (i.insertNth s y)) = fun _ => 0 := by
          ext s; exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') _
        rw [this, integral_zero]
      rw [hT0, sq, mul_zero]; exact integral_nonneg fun s => sq_nonneg _
  have hT_int : ∫ y : Fin n → ℝ, T_op i f y = ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex f)
    rw [← hmp_symm.integral_comp' (g := onSimplex (n + 1) f), Measure.volume_eq_prod,
      integral_prod_symm _ h1]
    rfl
  have hf_int_pos : 0 < ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t := by
    have hf_vol_nn : ∀ᵐ t : Fin (n + 1) → ℝ ∂volume, (0 : ℝ) ≤ onSimplex (n + 1) f t := by
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf_nn
      filter_upwards [h1] with t ht
      by_cases hm : t ∈ simplex (n + 1)
      · simp only [onSimplex, Set.indicator_of_mem hm]; exact ht hm
      · simp only [onSimplex, Set.indicator_of_notMem hm, le_rfl]
    refine lt_of_le_of_ne (integral_nonneg_of_ae hf_vol_nn) (Ne.symm fun h0 => ?_)
    have hae := (integral_eq_zero_iff_of_nonneg_ae hf_vol_nn (L2Simplex.integrable_onSimplex f)).mp h0
    apply hf_ne
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (simplex_measurableSet (n + 1)),
      Lp.coeFn_zero ℝ 2 (μSimplex (n + 1))] with x hx hxs h0x
    rw [h0x]
    have hx' : onSimplex (n + 1) f x = 0 := hx
    rwa [onSimplex, Set.indicator_of_mem hxs] at hx'
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm fun h0 => ?_)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _) hJ_int).mp h0
  have hae0 : T_op i f =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hae] with y hy; exact sq_eq_zero_iff.mp hy
  rw [integral_congr_ae hae0, integral_zero] at hT_int
  linarith

/-- The full coordinate-sweep operator `T_full = A_0 ∘ A_1 ∘ ⋯ ∘ A_n` on `L²(Δ_{n+1})`. -/
noncomputable def T_full {n : ℕ} : L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  wordOp (fun i : Fin (n + 1) => i)

/-- Suffix word `k, k+1, ..., n` of length `m` (`m ≤ n + 1`, starting at `n + 1 - m`). -/
def suffixWord {n : ℕ} (m : ℕ) (hm : m ≤ n + 1) : Word n m :=
  fun t : Fin m => ⟨n + 1 - m + t.1, by omega⟩

/-- The set of coordinates `{i : Fin (n + 1) | n + 1 - m ≤ i.1}` of size `m`. -/
def tailFinset {n : ℕ} (m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) => n + 1 - m ≤ i.1

/-- Scaled simplex lower bound for a suffix word `A_{n+1-m} ⋯ A_n`:
For `0 ≤ᵐ f` and `F := max 0 (onSimplex f)`,
`(wordOp (suffixWord m hm) f)(x) ≥ ∫_{z ≥ 0, ∑ z ≤ 1 - S(x)} F(replaceSet (tailFinset m) x z) dz`
for a.e. `x ∈ Δ_{n+1}`! -/
lemma suffixWord_ge_scaled_ae {n : ℕ} (f : L2Simplex (n + 1))
    (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    ∀ (m : ℕ) (hm : m ≤ n + 1),
      ∀ᵐ x ∂(μSimplex (n + 1)),
        (∫ z : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
          (if (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1 - ∑ i : Fin (n + 1), x i
            then max 0 (onSimplex (n + 1) f (replaceSet (tailFinset m) x z)) else 0)) ≤
          (wordOp (suffixWord m hm) f : (Fin (n + 1) → ℝ) → ℝ) x := by
  let F : (Fin (n + 1) → ℝ) → ℝ := fun t => max 0 (onSimplex (n + 1) f t)
  have hF_nn : ∀ t, 0 ≤ F t := fun t => le_max_left 0 _
  have hF_int : Integrable F volume := by
    refine (L2Simplex.integrable_onSimplex f).congr ?_
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf
    filter_upwards [h1] with t ht
    by_cases hm : t ∈ simplex (n + 1)
    · have hft : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) t := ht hm
      simp only [F, onSimplex, Set.indicator_of_mem hm, max_eq_right hft]
    · simp only [F, onSimplex, Set.indicator_of_notMem hm, max_self]
  intro m
  induction m with
  | zero =>
    intro hm
    have hempty : tailFinset (n := n) 0 = ∅ := by
      ext j; simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.notMem_empty, iff_false, not_le]; exact j.2
    filter_upwards [hf, ae_restrict_mem (simplex_measurableSet (n + 1))] with x hfx hxs
    simp only [wordOp, ContinuousLinearMap.id_apply]
    have hcond : ∀ z : {j : Fin (n + 1) // j ∈ tailFinset 0} → ℝ,
        (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1 - ∑ i : Fin (n + 1), x i := fun z => by
      have hIsEmpty : IsEmpty {j : Fin (n + 1) // j ∈ tailFinset 0} := by
        rw [hempty]; exact ⟨fun ⟨_, h⟩ => Finset.notMem_empty _ h⟩
      refine ⟨fun j => (IsEmpty.false j).elim, ?_⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      linarith [hxs.2]
    have hconst : (fun z : {j : Fin (n + 1) // j ∈ tailFinset 0} → ℝ =>
        if (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1 - ∑ i : Fin (n + 1), x i
        then F (replaceSet (tailFinset 0) x z) else 0) = fun _ => f x := by
      ext z
      split_ifs with h
      · have hrep : replaceSet (tailFinset 0) x z = x := by
          ext j
          have hnot : j ∉ tailFinset 0 := by rw [hempty]; exact Finset.notMem_empty j
          simp [replaceSet, hnot]
        rw [hrep]
        have hfx' : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) x := hfx
        simp only [F, onSimplex, Set.indicator_of_mem hxs, max_eq_right hfx']
      · exact absurd (hcond z) h
    have hvol : volume (Set.univ : Set ({j : Fin (n + 1) // j ∈ tailFinset 0} → ℝ)) = 1 := by
      have hIsEmpty : IsEmpty {j : Fin (n + 1) // j ∈ tailFinset 0} := by
        rw [hempty]; exact ⟨fun ⟨_, h⟩ => Finset.notMem_empty _ h⟩
      have hpi : (Set.univ : Set ({j : Fin (n + 1) // j ∈ tailFinset 0} → ℝ)) =
          Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
      change Measure.pi (fun _ => (volume : Measure ℝ)) Set.univ = 1
      rw [hpi, Measure.pi_pi]; simp
    rw [hconst, integral_const, smul_eq_mul, Measure.real, hvol, ENNReal.toReal_one, one_mul]
  | succ m ih =>
    intro hm
    have hm_le : m ≤ n + 1 := Nat.le_of_succ_le hm
    let i₀ : Fin (n + 1) := ⟨n - m, by omega⟩
    have hi₀_not : i₀ ∉ tailFinset (n := n) m := by
      simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and, i₀, not_le]; omega
    have htail_eq : tailFinset (n := n) (m + 1) = insert i₀ (tailFinset (n := n) m) := by
      ext j
      simp only [tailFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, i₀]
      omega
    have hsuff_0 : suffixWord (n := n) (m + 1) hm 0 = i₀ := by
      ext; simp only [suffixWord, Fin.val_zero, add_zero, i₀]; omega
    have hsuff_succ : (fun t : Fin m => suffixWord (n := n) (m + 1) hm t.succ) = suffixWord m hm_le := by
      ext t; simp only [suffixWord, Fin.val_succ]; omega
    -- Pull `ih hm_le` through `i₀.insertNth`
    let g_tail : L2Simplex (n + 1) := wordOp (suffixWord m hm_le) f
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀
    have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i₀
    have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
    have hih_vol : ∀ᵐ x' : Fin (n + 1) → ℝ ∂volume,
        x' ∈ simplex (n + 1) →
          (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
            (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i
              then F (replaceSet (tailFinset m) x' z') else 0)) ≤
            (g_tail : (Fin (n + 1) → ℝ) → ℝ) x' :=
      (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp (ih hm_le)
    have hprod_ih : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
        i₀.insertNth p.2 p.1 ∈ simplex (n + 1) →
          (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
            (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), (i₀.insertNth p.2 p.1) i
              then F (replaceSet (tailFinset m) (i₀.insertNth p.2 p.1) z') else 0)) ≤
            (g_tail : (Fin (n + 1) → ℝ) → ℝ) (i₀.insertNth p.2 p.1) := by
      have h1 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
          e.symm p ∈ simplex (n + 1) →
            (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
              (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), (e.symm p) i
                then F (replaceSet (tailFinset m) (e.symm p) z') else 0)) ≤
              (g_tail : (Fin (n + 1) → ℝ) → ℝ) (e.symm p) := by
        rw [← Measure.volume_eq_prod]; exact hmp_symm.quasiMeasurePreserving.ae hih_vol
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
    have hgt_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        onSimplex (n + 1) g_tail (i₀.insertNth p.2 p.1)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) g_tail (e.symm p)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex g_tail)
      exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have hgt_nn_vol : ∀ᵐ x' : Fin (n + 1) → ℝ ∂volume,
        0 ≤ onSimplex (n + 1) g_tail x' := by
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp
        (wordOp_nonneg_of_nonneg (suffixWord m hm_le) hf)
      filter_upwards [h1] with x' hx'
      by_cases hmem : x' ∈ simplex (n + 1)
      · simp only [onSimplex, Set.indicator_of_mem hmem]; exact hx' hmem
      · simp only [onSimplex, Set.indicator_of_notMem hmem, le_rfl]
    have hprod_nn : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
        0 ≤ onSimplex (n + 1) g_tail (i₀.insertNth p.2 p.1) := by
      have h1 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
          0 ≤ onSimplex (n + 1) g_tail (e.symm p) := by
        rw [← Measure.volume_eq_prod]; exact hmp_symm.quasiMeasurePreserving.ae hgt_nn_vol
      exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
    have hy_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
        Integrable (fun s : ℝ => onSimplex (n + 1) g_tail (i₀.insertNth s y)) volume ∧
        (∀ᵐ s : ℝ ∂volume, 0 ≤ onSimplex (n + 1) g_tail (i₀.insertNth s y)) ∧
        (∀ᵐ s : ℝ ∂volume, i₀.insertNth s y ∈ simplex (n + 1) →
          (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
            (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), (i₀.insertNth s y) i
              then F (replaceSet (tailFinset m) (i₀.insertNth s y) z') else 0)) ≤
            (g_tail : (Fin (n + 1) → ℝ) → ℝ) (i₀.insertNth s y)) :=
      hgt_prod.prod_right_ae.and ((Measure.ae_ae_of_ae_prod hprod_nn).and (Measure.ae_ae_of_ae_prod hprod_ih))
    have hx_gt : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume,
        Integrable (fun s : ℝ => onSimplex (n + 1) g_tail (i₀.insertNth s (fun j => x (i₀.succAbove j)))) volume ∧
        (∀ᵐ s : ℝ ∂volume, 0 ≤ onSimplex (n + 1) g_tail (i₀.insertNth s (fun j => x (i₀.succAbove j)))) ∧
        (∀ᵐ s : ℝ ∂volume, i₀.insertNth s (fun j => x (i₀.succAbove j)) ∈ simplex (n + 1) →
          (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
            (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), (i₀.insertNth s (fun j => x (i₀.succAbove j))) i
              then F (replaceSet (tailFinset m) (i₀.insertNth s (fun j => x (i₀.succAbove j))) z') else 0)) ≤
            (g_tail : (Fin (n + 1) → ℝ) → ℝ) (i₀.insertNth s (fun j => x (i₀.succAbove j)))) := by
      have hprod2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume,
          Integrable (fun s : ℝ => onSimplex (n + 1) g_tail (i₀.insertNth s p.2)) volume ∧
          (∀ᵐ s : ℝ ∂volume, 0 ≤ onSimplex (n + 1) g_tail (i₀.insertNth s p.2)) ∧
          (∀ᵐ s : ℝ ∂volume, i₀.insertNth s p.2 ∈ simplex (n + 1) →
            (∫ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
              (if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), (i₀.insertNth s p.2) i
                then F (replaceSet (tailFinset m) (i₀.insertNth s p.2) z') else 0)) ≤
              (g_tail : (Fin (n + 1) → ℝ) → ℝ) (i₀.insertNth s p.2)) := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hy_ae
      exact hmp.quasiMeasurePreserving.ae hprod2
    -- Also for a.e. `x`, `F (replaceSet (insert i₀ (tailFinset m)) x w)` is integrable in `w`
    let S' := insert i₀ (tailFinset (n := n) m)
    let eS' := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + 1) => ℝ) (fun j => j ∈ S')
    have hmpS' : MeasurePreserving eS' volume volume :=
      volume_preserving_piEquivPiSubtypeProd_finset S'
    have hF_S' : Integrable (fun p : ({j : Fin (n + 1) // j ∈ S'} → ℝ) × ({j : Fin (n + 1) // j ∉ S'} → ℝ) =>
        F (eS'.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmpS'.symm.integrable_comp_emb eS'.symm.measurableEmbedding).mpr hF_int
    have hx_F : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume,
        Integrable (fun w : {j : Fin (n + 1) // j ∈ S'} → ℝ => F (replaceSet S' x w)) volume := by
      have hz := (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding |>.mpr hF_S').prod_right_ae
      have hp : ∀ᵐ p : ({j : Fin (n + 1) // j ∈ S'} → ℝ) × ({j : Fin (n + 1) // j ∉ S'} → ℝ) ∂volume,
          Integrable (fun w => F (eS'.symm (w, p.2))) volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd.ae hz
      filter_upwards [hmpS'.quasiMeasurePreserving.ae hp] with x hx
      refine hx.congr (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [replaceSet_eq_piEquiv_symm]
    have hmp_ins := volume_preserving_equivInsertPi hi₀_not
    have hA_ae : (wordOp (suffixWord (m + 1) hm) f : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)]
        A_raw i₀ g_tail := by
      simp only [wordOp, ContinuousLinearMap.comp_apply, hsuff_0, hsuff_succ]
      exact A_op_ae_eq i₀ g_tail
    filter_upwards [hA_ae, ae_restrict_mem (simplex_measurableSet (n + 1)),
      ae_restrict_of_ae hx_gt, ae_restrict_of_ae hx_F] with x hAx hxs ⟨hgt_int, hgt_nn, hgt_le⟩ hxF_int
    rw [hAx]
    have hcongr_tail : ∀ {A B : Finset (Fin (n + 1))}, A = B →
        (∫ z : ↥A → ℝ,
          if (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1 - ∑ i : Fin (n + 1), x i
          then F (replaceSet A x z) else 0) =
        ∫ w : ↥B → ℝ,
          if (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i
          then F (replaceSet B x w) else 0 := by
      rintro A _ rfl; rfl
    refine le_trans (le_of_eq (hcongr_tail htail_eq)) ?_
    let Bset : Set ({j : Fin (n + 1) // j ∈ S'} → ℝ) :=
      {w | (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i}
    have hBset_meas : MeasurableSet Bset := by
      have h1 : MeasurableSet {w : {j : Fin (n + 1) // j ∈ S'} → ℝ | ∀ j, 0 ≤ w j} := by
        have heq : {w : {j : Fin (n + 1) // j ∈ S'} → ℝ | ∀ j, 0 ≤ w j} =
            ⋂ j : {j : Fin (n + 1) // j ∈ S'}, {w | (0 : ℝ) ≤ w j} := by ext w; simp
        rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (continuous_apply j).measurable
      have h2 : MeasurableSet {w : {j : Fin (n + 1) // j ∈ S'} → ℝ | ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i} :=
        measurableSet_le (Finset.measurable_sum _ fun j _ => (continuous_apply j).measurable) measurable_const
      exact h1.inter h2
    have hB_int : Integrable (fun w : {j : Fin (n + 1) // j ∈ S'} → ℝ =>
        if (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i then F (replaceSet S' x w) else 0) volume := by
      have heq : (fun w : {j : Fin (n + 1) // j ∈ S'} → ℝ =>
          if (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i then F (replaceSet S' x w) else 0) =
          Bset.indicator (fun w => F (replaceSet S' x w)) := by
        ext w; by_cases hw : w ∈ Bset
        · rw [Set.indicator_of_mem hw]
          split_ifs with h
          · rfl
          · exact absurd hw h
        · rw [Set.indicator_of_notMem hw]
          split_ifs with h
          · exact absurd h hw
          · rfl
      rw [heq]; exact hxF_int.indicator hBset_meas
    have hprod_F_full : Integrable (fun p : ℝ × ({j : Fin (n + 1) // j ∈ tailFinset m} → ℝ) =>
        F (replaceSet S' x (equivInsertPi hi₀_not p))) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_ins.integrable_comp_emb (equivInsertPi hi₀_not).measurableEmbedding).mpr hxF_int
    have hprod_B : Integrable (fun p : ℝ × ({j : Fin (n + 1) // j ∈ tailFinset m} → ℝ) =>
        if (∀ j, 0 ≤ equivInsertPi hi₀_not p j) ∧ ∑ j, equivInsertPi hi₀_not p j ≤ 1 - ∑ i : Fin (n + 1), x i
        then F (replaceSet S' x (equivInsertPi hi₀_not p)) else 0) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_ins.integrable_comp_emb (equivInsertPi hi₀_not).measurableEmbedding).mpr hB_int
    rw [← hmp_ins.integral_comp' (g := fun w : {j : Fin (n + 1) // j ∈ S'} → ℝ =>
        if (∀ j, 0 ≤ w j) ∧ ∑ j, w j ≤ 1 - ∑ i : Fin (n + 1), x i then F (replaceSet S' x w) else 0),
      Measure.volume_eq_prod, integral_prod _ hprod_B]
    unfold A_raw T_op
    refine integral_mono_ae hprod_B.integral_prod_left hgt_int ?_
    filter_upwards [hgt_nn, hgt_le, hprod_F_full.prod_right_ae, hprod_B.prod_right_ae] with s hs_nn hs_ih hs_F_int hs_B_int
    by_cases hs : 0 ≤ s ∧ s ≤ 1 - ∑ i : Fin (n + 1), x i
    · let x' : Fin (n + 1) → ℝ := i₀.insertNth s (fun j => x (i₀.succAbove j))
      have hx'_sum : ∑ i : Fin (n + 1), x' i = ∑ i : Fin (n + 1), x i - x i₀ + s := by
        rw [Fin.sum_univ_succAbove _ i₀, Fin.sum_univ_succAbove (fun i => x i) i₀]
        simp only [x', Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
        ring
      have hx'_mem : x' ∈ simplex (n + 1) := by
        refine ⟨fun j => ?_, ?_⟩
        · refine i₀.succAboveCases ?_ ?_ j
          · simp only [x', Fin.insertNth_apply_same]; exact hs.1
          · intro r; simp only [x', Fin.insertNth_apply_succAbove]; exact hxs.1 _
        · linarith [hxs.1 i₀, hs.2, hx'_sum]
      change _ ≤ onSimplex (n + 1) g_tail x'
      simp only [onSimplex, Set.indicator_of_mem hx'_mem]
      refine le_trans ?_ (hs_ih hx'_mem)
      have hsum_ins : ∀ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
          ∑ j : {j : Fin (n + 1) // j ∈ S'}, equivInsertPi hi₀_not (s, z') j = s + ∑ j, z' j := by
        intro z'
        let j₀ : {j : Fin (n + 1) // j ∈ S'} := ⟨i₀, Finset.mem_insert_self i₀ _⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
        have h0 : equivInsertPi hi₀_not (s, z') j₀ = s := by
          rw [equivInsertPi_apply hi₀_not s z' j₀]; simp [j₀]
        rw [h0]
        congr 1
        refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_insert.mp k.2).resolve_left
          (fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h))⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
          (fun b _ => ⟨⟨b.1, Finset.mem_insert_of_mem b.2⟩,
            Finset.mem_erase.mpr ⟨fun h => hi₀_not (by have hb : b.1 = i₀ := congrArg Subtype.val h; exact hb ▸ b.2),
              Finset.mem_univ _⟩, rfl⟩)
          (fun k hk => by
            have hne : k.1 ≠ i₀ := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
            rw [equivInsertPi_apply hi₀_not s z' k]
            simp only [hne, ↓reduceDIte])
      have hreplace_eq : ∀ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
          replaceSet S' x (equivInsertPi hi₀_not (s, z')) = replaceSet (tailFinset m) x' z' := by
        intro z'
        ext j
        by_cases hj : j ∈ S'
        · simp only [replaceSet, hj, ↓reduceDIte, equivInsertPi_apply hi₀_not s z' ⟨j, hj⟩]
          by_cases hji : j = i₀
          · subst hji; simp [hi₀_not, x']
          · have hjT : j ∈ tailFinset m := (Finset.mem_insert.mp hj).resolve_left hji
            simp [hjT, hji]
        · have hjT : j ∉ tailFinset m := fun h => hj (Finset.mem_insert_of_mem h)
          have hji : j ≠ i₀ := fun h => hj (h ▸ Finset.mem_insert_self i₀ _)
          simp only [replaceSet, hj, hjT, ↓reduceDIte]
          revert hji
          refine i₀.succAboveCases ?_ ?_ j
          · intro h; exact absurd rfl h
          · intro r _; simp [x']
      have hcond_imp : ∀ z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ,
          ((∀ j, 0 ≤ equivInsertPi hi₀_not (s, z') j) ∧ ∑ j, equivInsertPi hi₀_not (s, z') j ≤ 1 - ∑ i : Fin (n + 1), x i) →
          ((∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i) := by
        intro z' ⟨hnn, hsum⟩
        rw [hsum_ins] at hsum
        refine ⟨fun ⟨j, hj⟩ => ?_, by linarith [hxs.1 i₀, hx'_sum]⟩
        have hne : j ≠ i₀ := fun h => hi₀_not (h ▸ hj)
        have h1 := hnn ⟨j, Finset.mem_insert_of_mem hj⟩
        rw [equivInsertPi_apply hi₀_not s z' ⟨j, Finset.mem_insert_of_mem hj⟩] at h1
        simpa only [hne, ↓reduceDIte] using h1
      have hrhs_int : Integrable (fun z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ =>
          if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i
          then F (replaceSet (tailFinset m) x' z') else 0) volume := by
        let B' : Set ({j : Fin (n + 1) // j ∈ tailFinset m} → ℝ) :=
          {z' | (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i}
        have hB'_meas : MeasurableSet B' := by
          have h1 : MeasurableSet {z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ | ∀ j, 0 ≤ z' j} := by
            have heq : {z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ | ∀ j, 0 ≤ z' j} =
                ⋂ j : {j : Fin (n + 1) // j ∈ tailFinset m}, {z' | (0 : ℝ) ≤ z' j} := by ext; simp
            rw [heq]; exact MeasurableSet.iInter fun j => measurableSet_le measurable_const (continuous_apply j).measurable
          have h2 : MeasurableSet {z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ | ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i} :=
            measurableSet_le (Finset.measurable_sum _ fun j _ => (continuous_apply j).measurable) measurable_const
          exact h1.inter h2
        have hF_z' : Integrable (fun z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ =>
            F (replaceSet (tailFinset m) x' z')) volume :=
          hs_F_int.congr (Filter.Eventually.of_forall fun z' => by dsimp only; rw [hreplace_eq z'])
        have heq : (fun z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ =>
            if (∀ j, 0 ≤ z' j) ∧ ∑ j, z' j ≤ 1 - ∑ i : Fin (n + 1), x' i
            then F (replaceSet (tailFinset m) x' z') else 0) =
            B'.indicator (fun z' => F (replaceSet (tailFinset m) x' z')) := by
          ext z'; by_cases hz' : z' ∈ B'
          · rw [Set.indicator_of_mem hz']
            split_ifs with h
            · rfl
            · exact absurd hz' h
          · rw [Set.indicator_of_notMem hz']
            split_ifs with h
            · exact absurd h hz'
            · rfl
        rw [heq]; exact hF_z'.indicator hB'_meas
      refine integral_mono hs_B_int hrhs_int fun z' => ?_
      by_cases hc : (∀ j, 0 ≤ equivInsertPi hi₀_not (s, z') j) ∧
          ∑ j, equivInsertPi hi₀_not (s, z') j ≤ 1 - ∑ i : Fin (n + 1), x i
      · have hc' := hcond_imp z' hc
        split_ifs
        rw [hreplace_eq z']
      · split_ifs
        · exact hF_nn _
        · exact le_rfl
    · have hzero : (fun z' : {j : Fin (n + 1) // j ∈ tailFinset m} → ℝ =>
          if (∀ j, 0 ≤ equivInsertPi hi₀_not (s, z') j) ∧ ∑ j, equivInsertPi hi₀_not (s, z') j ≤ 1 - ∑ i : Fin (n + 1), x i
          then F (replaceSet S' x (equivInsertPi hi₀_not (s, z'))) else 0) = fun _ => 0 := by
        ext z'
        split_ifs with h
        · exfalso
          rcases h with ⟨hnn, hsum⟩
          have hs0 : 0 ≤ s := by
            have h1 := hnn ⟨i₀, Finset.mem_insert_self i₀ _⟩
            rw [equivInsertPi_apply hi₀_not s z' ⟨i₀, Finset.mem_insert_self i₀ _⟩] at h1
            simpa only [↓reduceDIte] using h1
          have hs1 : s ≤ 1 - ∑ i : Fin (n + 1), x i := by
            have hle : equivInsertPi hi₀_not (s, z') ⟨i₀, Finset.mem_insert_self i₀ _⟩ ≤
                ∑ j, equivInsertPi hi₀_not (s, z') j :=
              Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ _)
            rw [equivInsertPi_apply hi₀_not s z' ⟨i₀, Finset.mem_insert_self i₀ _⟩] at hle
            simp only [↓reduceDIte] at hle
            linarith
          exact hs ⟨hs0, hs1⟩
        · rfl
      rw [hzero, integral_zero]
      exact hs_nn

/-- **Single-Sweep Origin Bridge Lower Bound:**
For `0 ≤ᵐ f`, `(T_full f)(x) ≥ ∫_{y ∈ (1 - ∑ x_i) Δ_{n+1}} max 0 (onSimplex f y) dy`
for a.e. `x ∈ Δ_{n+1}`. -/
lemma T_full_ge_scaledSimplex_ae {n : ℕ} (f : L2Simplex (n + 1))
    (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    ∀ᵐ x ∂(μSimplex (n + 1)),
      (∫ y in scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i),
        max 0 (onSimplex (n + 1) f y)) ≤ (T_full f : (Fin (n + 1) → ℝ) → ℝ) x := by
  have hsuff := suffixWord_ge_scaled_ae f hf (n + 1) le_rfl
  have hword : suffixWord (n := n) (n + 1) le_rfl = fun i : Fin (n + 1) => i := by
    ext i; simp [suffixWord]
  have htail : tailFinset (n := n) (n + 1) = Finset.univ := by
    ext i; simp [tailFinset]
  let e_idx : {j : Fin (n + 1) // j ∈ tailFinset (n := n) (n + 1)} ≃ Fin (n + 1) :=
    { toFun := fun j => j.1
      invFun := fun j => ⟨j, by rw [htail]; exact Finset.mem_univ j⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) e_idx
  have hmp : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx
  have hmeas_sc : ∀ r : ℝ, MeasurableSet (scaledSimplex (n + 1) r) := fun r => by
    have h1 : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} := by
      have heq : {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin (n + 1), {y | (0 : ℝ) ≤ y i} := by ext; simp
      rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (continuous_apply i).measurable
    have h2 : MeasurableSet {y : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), y i ≤ r} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable) measurable_const
    exact h1.inter h2
  filter_upwards [hsuff] with x hx
  rw [hword] at hx
  refine le_trans (le_of_eq ?_) hx
  rw [← integral_indicator (hmeas_sc (1 - ∑ i : Fin (n + 1), x i)),
    ← hmp.integral_comp' (g := (scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i)).indicator
      (fun y => max 0 (onSimplex (n + 1) f y)))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hez : e z = replaceSet (tailFinset (n + 1)) x z := by
    ext j
    have hj : j ∈ tailFinset (n := n) (n + 1) := by rw [htail]; exact Finset.mem_univ j
    simp [e, e_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, replaceSet, hj]
  have hsum_ez : ∑ i : Fin (n + 1), e z i = ∑ j : {j : Fin (n + 1) // j ∈ tailFinset (n + 1)}, z j := by
    refine (Fintype.sum_equiv e_idx _ _ fun j => ?_).symm
    simp [e, e_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hnn_iff : (∀ i : Fin (n + 1), 0 ≤ e z i) ↔ ∀ j : {j : Fin (n + 1) // j ∈ tailFinset (n + 1)}, 0 ≤ z j := by
    constructor
    · intro h j
      have h1 := h j.1
      simpa [e, e_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using h1
    · intro h i
      have h1 := h (e_idx.symm i)
      simpa [e, e_idx, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using h1
  dsimp only
  rw [hez]
  by_cases hc : (∀ j, 0 ≤ z j) ∧ ∑ j, z j ≤ 1 - ∑ i : Fin (n + 1), x i
  · have hmem : replaceSet (tailFinset (n + 1)) x z ∈ scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i) := by
      rw [← hez]; refine ⟨hnn_iff.mpr hc.1, ?_⟩; rw [hsum_ez]; convert hc.2
    rw [Set.indicator_of_mem hmem]
    split_ifs
    rfl
  · have hnot : replaceSet (tailFinset (n + 1)) x z ∉ scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i) := by
      rw [← hez]; rintro ⟨h1, h2⟩; refine hc ⟨hnn_iff.mp h1, ?_⟩; rw [hsum_ez] at h2; convert h2
    rw [Set.indicator_of_notMem hnot]
    split_ifs
    rfl

/-- The outer face `{x : Fin (n + 1) → ℝ | ∑ i, x i = 1}` has Lebesgue measure `0`. -/
lemma outer_face_volume_zero (n : ℕ) :
    volume {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), x i = 1} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))
  let S : Set (Fin (n + 1) → ℝ) := {x | ∑ i : Fin (n + 1), x i = 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable) measurable_const
  let T : Set (ℝ × (Fin n → ℝ)) := {p | p.1 + ∑ j : Fin n, p.2 j = 1}
  have hT_meas : MeasurableSet T :=
    measurableSet_eq_fun (measurable_fst.add (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply j).comp measurable_snd)) measurable_const
  have hpre : S = e ⁻¹' T := by
    ext x
    simp only [S, T, Set.mem_preimage, Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove]
    change ∑ i : Fin (n + 1), x i = 1 ↔ x 0 + ∑ j : Fin n, x ((0 : Fin (n + 1)).succAbove j) = 1
    rw [Fin.sum_univ_succAbove x (0 : Fin (n + 1))]
  rw [show {x : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), x i = 1} = S from rfl, hpre,
    hmp.measure_preimage hT_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hT_meas]
  have hzero : ∀ y : Fin n → ℝ, volume ((fun s : ℝ => (s, y)) ⁻¹' T) = 0 := fun y => by
    have hsing : (fun s : ℝ => (s, y)) ⁻¹' T = {1 - ∑ j : Fin n, y j} := by
      ext s; simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor <;> intro h <;> linarith
    rw [hsing, Real.volume_singleton]
  simp [hzero]

lemma volume_scaledSimplex_pos {n : ℕ} {r : ℝ} (hr : 0 < r) :
    0 < volume (scaledSimplex (n + 1) r) := by
  have heq : scaledSimplex (n + 1) r = r • simplex (n + 1) := by
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ (ne_of_gt hr)]
    have h1 := mem_scaledSimplex_smul hr (r⁻¹ • x)
    rwa [smul_inv_smul₀ (ne_of_gt hr)] at h1
  rw [heq, Measure.addHaar_smul]
  have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
  rw [hfin, abs_of_pos (pow_pos hr _)]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hr _)).ne' (ne_of_gt (volume_simplex_pos (n + 1)))

/-- **Iterated Positivity Bridge (`T_full^2 f > 0` a.e.):**
For any a.e. nonnegative nonzero `f ∈ L²(Δ_{n+1})`, `(T_full (T_full f)) x > 0` for a.e. `x ∈ Δ_{n+1}`. -/
theorem T_full_sq_pos_ae {n : ℕ} {f : L2Simplex (n + 1)}
    (hf_nn : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) (hf_ne : f ≠ 0) :
    ∀ᵐ x ∂(μSimplex (n + 1)), 0 < (T_full (T_full f) : (Fin (n + 1) → ℝ) → ℝ) x := by
  let F : (Fin (n + 1) → ℝ) → ℝ := fun t => max 0 (onSimplex (n + 1) f t)
  have hF_nn : ∀ t, 0 ≤ F t := fun t => le_max_left 0 _
  have hF_int : Integrable F volume := by
    refine (L2Simplex.integrable_onSimplex f).congr ?_
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf_nn
    filter_upwards [h1] with t ht
    by_cases hm : t ∈ simplex (n + 1)
    · have hft : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) t := ht hm
      simp only [F, onSimplex, Set.indicator_of_mem hm, max_eq_right hft]
    · simp only [F, onSimplex, Set.indicator_of_notMem hm, max_self]
  have hmeas_sc : ∀ r : ℝ, MeasurableSet (scaledSimplex (n + 1) r) := fun r => by
    have h1 : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} := by
      have heq : {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin (n + 1), {y | (0 : ℝ) ≤ y i} := by ext; simp
      rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (continuous_apply i).measurable
    have h2 : MeasurableSet {y : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), y i ≤ r} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable) measurable_const
    exact h1.inter h2
  -- Find `ε₀ ∈ (0, 1)` such that `∫_{y ∈ (1 - ε₀) Δ_{n+1}} F y > 0`
  have hex_eps : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < ∫ y in scaledSimplex (n + 1) (1 - ε₀), F y := by
    by_contra hnone
    push Not at hnone
    have hzero_k : ∀ k : ℕ, ∀ᵐ y ∂(volume.restrict (scaledSimplex (n + 1) (1 - 1 / ((k : ℝ) + 2)))), F y = 0 := by
      intro k
      have heps0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have heps1 : 1 / ((k : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith
      have hle0 := hnone (1 / ((k : ℝ) + 2)) heps0 heps1
      have hge0 : 0 ≤ ∫ y in scaledSimplex (n + 1) (1 - 1 / ((k : ℝ) + 2)), F y :=
        setIntegral_nonneg (hmeas_sc _) fun y _ => hF_nn y
      have heq0 : ∫ y in scaledSimplex (n + 1) (1 - 1 / ((k : ℝ) + 2)), F y = 0 := le_antisymm hle0 hge0
      exact (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun y => hF_nn y) hF_int.integrableOn).mp heq0
    have hall_k : ∀ᵐ y : Fin (n + 1) → ℝ ∂volume, ∀ k : ℕ,
        y ∈ scaledSimplex (n + 1) (1 - 1 / ((k : ℝ) + 2)) → F y = 0 := by
      rw [ae_all_iff]
      intro k
      exact (ae_restrict_iff' (hmeas_sc _)).mp (hzero_k k)
    have houter : ∀ᵐ y : Fin (n + 1) → ℝ ∂volume, ∑ i : Fin (n + 1), y i ≠ 1 := by
      rw [ae_iff]
      simpa only [not_not] using outer_face_volume_zero n
    apply hf_ne
    apply Lp.ext
    filter_upwards [ae_restrict_of_ae hall_k, ae_restrict_of_ae houter,
      ae_restrict_mem (simplex_measurableSet (n + 1)), hf_nn,
      Lp.coeFn_zero ℝ 2 (μSimplex (n + 1))] with y hyk hne1 hys hfy h0y
    rw [h0y]
    have hlt1 : ∑ i : Fin (n + 1), y i < 1 := lt_of_le_of_ne hys.2 hne1
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - ∑ i : Fin (n + 1), y i))
    have hmem : y ∈ scaledSimplex (n + 1) (1 - 1 / ((k : ℝ) + 2)) := by
      refine ⟨hys.1, ?_⟩
      have hden : 0 < 1 - ∑ i : Fin (n + 1), y i := sub_pos.mpr hlt1
      have hlt : 1 / ((k : ℝ) + 2) < 1 - ∑ i : Fin (n + 1), y i := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
        have h1 : 1 / (1 - ∑ i : Fin (n + 1), y i) < (k : ℝ) + 2 := by linarith
        have h2 := (div_lt_iff₀ hden).mp h1
        linarith
      linarith
    have hFy0 := hyk k hmem
    have hfy' : (0 : ℝ) ≤ (f : (Fin (n + 1) → ℝ) → ℝ) y := hfy
    change (f : (Fin (n + 1) → ℝ) → ℝ) y = 0
    simpa only [F, onSimplex, Set.indicator_of_mem hys, max_eq_right hfy'] using hFy0
  obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hc₀_pos⟩ := hex_eps
  set c₀ : ℝ := ∫ y in scaledSimplex (n + 1) (1 - ε₀), F y
  -- For a.e. `z ∈ ε₀ Δ_{n+1}`, `(T_full f) z ≥ c₀`
  have hTf_ge_c₀ : ∀ᵐ z ∂(volume.restrict (scaledSimplex (n + 1) ε₀)),
      c₀ ≤ max 0 (onSimplex (n + 1) (T_full f) z) := by
    have hsub : scaledSimplex (n + 1) ε₀ ⊆ simplex (n + 1) := fun z hz =>
      ⟨hz.1, le_trans hz.2 (le_of_lt hε₀_lt1)⟩
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub (T_full_ge_scaledSimplex_ae f hf_nn)
    filter_upwards [h1, ae_restrict_mem (hmeas_sc ε₀)] with z hzT hzε
    have hsc_sub : scaledSimplex (n + 1) (1 - ε₀) ⊆ scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), z i) :=
      fun y hy => ⟨hy.1, le_trans hy.2 (by linarith [hzε.2])⟩
    have hmono : c₀ ≤ ∫ y in scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), z i), F y :=
      setIntegral_mono_set hF_int.integrableOn (Filter.Eventually.of_forall hF_nn)
        (Filter.Eventually.of_forall hsc_sub)
    have hzm : z ∈ simplex (n + 1) := hsub hzε
    calc c₀ ≤ (T_full f : (Fin (n + 1) → ℝ) → ℝ) z := le_trans hmono hzT
      _ = onSimplex (n + 1) (T_full f) z := by simp [onSimplex, hzm]
      _ ≤ max 0 (onSimplex (n + 1) (T_full f) z) := le_max_right _ _
  have hTf_nn : 0 ≤ᵐ[μSimplex (n + 1)] (T_full f : (Fin (n + 1) → ℝ) → ℝ) :=
    wordOp_nonneg_of_nonneg (fun i => i) hf_nn
  have hTf_int : Integrable (fun z => max 0 (onSimplex (n + 1) (T_full f) z)) volume := by
    refine (L2Simplex.integrable_onSimplex (T_full f)).congr ?_
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hTf_nn
    filter_upwards [h1] with z hz
    by_cases hm : z ∈ simplex (n + 1)
    · have hzm : (0 : ℝ) ≤ (T_full f : (Fin (n + 1) → ℝ) → ℝ) z := hz hm
      simp only [onSimplex, Set.indicator_of_mem hm, max_eq_right hzm]
    · simp only [onSimplex, Set.indicator_of_notMem hm, max_self]
  have houter : ∀ᵐ x ∂(μSimplex (n + 1)), ∑ i : Fin (n + 1), x i ≠ 1 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simpa only [not_not] using outer_face_volume_zero n
  filter_upwards [T_full_ge_scaledSimplex_ae (T_full f) hTf_nn,
    ae_restrict_mem (simplex_measurableSet (n + 1)), houter] with x hxT hxs hne1
  have hlt1 : ∑ i : Fin (n + 1), x i < 1 := lt_of_le_of_ne hxs.2 hne1
  let r : ℝ := min (1 - ∑ i : Fin (n + 1), x i) ε₀
  have hr_pos : 0 < r := lt_min (sub_pos.mpr hlt1) hε₀_pos
  have hr_sub1 : scaledSimplex (n + 1) r ⊆ scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i) :=
    fun z hz => ⟨hz.1, le_trans hz.2 (min_le_left _ _)⟩
  have hr_sub2 : scaledSimplex (n + 1) r ⊆ scaledSimplex (n + 1) ε₀ :=
    fun z hz => ⟨hz.1, le_trans hz.2 (min_le_right _ _)⟩
  have hr_sub_simp : scaledSimplex (n + 1) r ⊆ simplex (n + 1) :=
    fun z hz => ⟨hz.1, le_trans hz.2 (le_trans (min_le_right _ _) (le_of_lt hε₀_lt1))⟩
  have hvol_lt : volume (scaledSimplex (n + 1) r) < ∞ :=
    lt_of_le_of_lt (measure_mono hr_sub_simp) (volume_simplex_lt_top (n + 1))
  have hconst_le : ∫ _z in scaledSimplex (n + 1) r, c₀ ≤
      ∫ z in scaledSimplex (n + 1) r, max 0 (onSimplex (n + 1) (T_full f) z) :=
    integral_mono_ae (integrableOn_const (ne_of_lt hvol_lt)) hTf_int.integrableOn
      (ae_restrict_of_ae_restrict_of_subset hr_sub2 hTf_ge_c₀)
  have hmono_r : ∫ z in scaledSimplex (n + 1) r, max 0 (onSimplex (n + 1) (T_full f) z) ≤
      ∫ z in scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x i), max 0 (onSimplex (n + 1) (T_full f) z) :=
    setIntegral_mono_set hTf_int.integrableOn (Filter.Eventually.of_forall fun _ => le_max_left 0 _)
      (Filter.Eventually.of_forall hr_sub1)
  have hpos_int : 0 < ∫ _z in scaledSimplex (n + 1) r, c₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    exact mul_pos (ENNReal.toReal_pos (ne_of_gt (volume_scaledSimplex_pos hr_pos)) (ne_of_lt hvol_lt)) hc₀_pos
  exact lt_of_lt_of_le hpos_int (le_trans hconst_le (le_trans hmono_r hxT))

lemma wordOp_append {n N₁ N₂ : ℕ} (w₁ : Word n N₁) (w₂ : Word n N₂) :
    wordOp (Fin.append w₁ w₂) = (wordOp w₁).comp (wordOp w₂) := by
  induction N₁ with
  | zero =>
    have heq : Fin.append w₁ w₂ = w₂ ∘ finCongr (Nat.zero_add N₂) := by
      ext t; simp [Fin.append, Fin.addCases]
    have hcomp : ∀ (k : ℕ) (hk : k = N₂) (w : Word n k),
        w = w₂ ∘ finCongr hk → wordOp w = wordOp w₂ := by
      intro k hk w hw; subst hk; subst hw; rfl
    rw [hcomp (0 + N₂) (Nat.zero_add N₂) (Fin.append w₁ w₂) heq]
    rfl
  | succ N₁ ih =>
    have h0 : Fin.append w₁ w₂ 0 = w₁ 0 := by
      change Fin.append w₁ w₂ (Fin.castAdd N₂ 0) = w₁ 0
      rw [Fin.append_left]
    have hsucc : (fun t : Fin (N₁ + N₂) => Fin.append w₁ w₂ (Fin.cast (Nat.succ_add N₁ N₂).symm t.succ)) =
        Fin.append (fun t : Fin N₁ => w₁ t.succ) w₂ := by
      ext t
      refine Fin.addCases (fun a => ?_) (fun b => ?_) t
      · have : Fin.cast (Nat.succ_add N₁ N₂).symm (Fin.castAdd N₂ a).succ = Fin.castAdd N₂ a.succ := by
          ext; simp
        rw [this, Fin.append_left, Fin.append_left]
      · have : Fin.cast (Nat.succ_add N₁ N₂).symm (Fin.natAdd N₁ b).succ = Fin.natAdd (N₁ + 1) b := by
          ext; simp; omega
        rw [this, Fin.append_right, Fin.append_right]
    have hcast_op : ∀ {M₁ M₂ : ℕ} (h : M₁ = M₂) (w : Word n M₁),
        wordOp w = wordOp (w ∘ finCongr h.symm) := by
      intro M₁ M₂ h w; subst h; rfl
    rw [hcast_op (Nat.succ_add N₁ N₂) (Fin.append w₁ w₂)]
    simp only [wordOp, Function.comp_apply]
    have h0' : Fin.append w₁ w₂ ((finCongr (Nat.succ_add N₁ N₂).symm) 0) = w₁ 0 := by
      simpa using h0
    rw [h0']
    have htail : (fun t : Fin (N₁ + N₂) => Fin.append w₁ w₂ ((finCongr (Nat.succ_add N₁ N₂).symm) t.succ)) =
        Fin.append (fun t : Fin N₁ => w₁ t.succ) w₂ := hsucc
    rw [htail, ih (fun t => w₁ t.succ)]
    ext f; rfl

lemma wordWeight_append {n N₁ N₂ : ℕ} (u : Fin (n + 1) → ℝ) (w₁ : Word n N₁) (w₂ : Word n N₂) :
    wordWeight u (Fin.append w₁ w₂) = wordWeight u w₁ * wordWeight u w₂ := by
  unfold wordWeight
  rw [Fin.prod_univ_add]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => by rw [Fin.append_left]
  · refine Finset.prod_congr rfl fun j _ => by rw [Fin.append_right]

/-- `A_u^{2(n+1)} f ≥ᵐ (∏ u_i)² • T_full (T_full f)` for `u ≥ 0` and `0 ≤ᵐ f`. -/
lemma A_u_pow_ge_T_full_sq_ae {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {f : L2Simplex (n + 1)} (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    ((((∏ i : Fin (n + 1), u i) ^ 2) • T_full (T_full f) : L2Simplex (n + 1)) : (Fin (n + 1) → ℝ) → ℝ)
      ≤ᵐ[μSimplex (n + 1)]
      ((((A_u u) ^ ((n + 1) + (n + 1))) f : L2Simplex (n + 1)) : (Fin (n + 1) → ℝ) → ℝ) := by
  let w₂ : Word n ((n + 1) + (n + 1)) := Fin.append (fun i : Fin (n + 1) => i) (fun i : Fin (n + 1) => i)
  have hw₂_op : wordOp w₂ f = T_full (T_full f) := by
    rw [wordOp_append]; rfl
  have hw₂_wt : wordWeight u w₂ = (∏ i : Fin (n + 1), u i) ^ 2 := by
    rw [wordWeight_append]; simp only [wordWeight, sq]
  rw [A_u_pow_eq_word_sum, FunLike.coe_sum, Finset.sum_apply]
  have hall_nn : ∀ᵐ x ∂(μSimplex (n + 1)), ∀ w : Word n ((n + 1) + (n + 1)),
      0 ≤ ((wordWeight u w • wordOp w) f : (Fin (n + 1) → ℝ) → ℝ) x := by
    rw [ae_all_iff]
    intro w
    filter_upwards [Lp.coeFn_smul (wordWeight u w) (wordOp w f), wordOp_nonneg_of_nonneg w hf] with x hs hnn
    change (0 : ℝ) ≤ (wordWeight u w • wordOp w f : L2Simplex (n + 1)) x
    rw [hs, Pi.smul_apply, smul_eq_mul]
    have hnn' : (0 : ℝ) ≤ (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) x := hnn
    exact mul_nonneg (wordWeight_nonneg hu w) hnn'
  filter_upwards [sum_L2_ae_eq Finset.univ (fun w : Word n ((n + 1) + (n + 1)) =>
      (wordWeight u w • wordOp w) f), hall_nn] with x hsum hnn
  rw [hsum]
  have hsingle := Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ w₂)
  simpa only [FunLike.coe_smul, Pi.smul_apply, hw₂_op, hw₂_wt] using hsingle

/-- **Strict a.e. Positivity of Nonnegative Maximizers (Paper I Step 3):**
For `u ∈ (0, ∞)^{n+1}`, every nonzero a.e. nonnegative eigenfunction `g` solving
`A_u u g = M_var u • g` satisfies `g > 0` a.e. on `Δ_{n+1}`. -/
theorem maximizer_ae_pos {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {g : L2Simplex (n + 1)} (hg_ne : g ≠ 0)
    (hg_nn : 0 ≤ᵐ[μSimplex (n + 1)] (g : (Fin (n + 1) → ℝ) → ℝ))
    (hg_eig : A_u u g = M_var u • g) :
    ∀ᵐ x ∂(μSimplex (n + 1)), 0 < (g : (Fin (n + 1) → ℝ) → ℝ) x := by
  have hlam_pos : 0 < M_var u := by
    have h1 := sum_J_le_M_var_I u g
    have hterm : u 0 * J_func (0 : Fin (n + 1)) g ≤ ∑ i, u i * J_func i g :=
      Finset.single_le_sum (f := fun i => u i * J_func i g)
        (fun i _ => mul_nonneg (le_of_lt (hu i)) (integral_nonneg fun _ => sq_nonneg _))
        (Finset.mem_univ 0)
    have hpos_J : 0 < u 0 * J_func (0 : Fin (n + 1)) g :=
      mul_pos (hu 0) (J_func_pos_of_nonneg_ne_zero 0 hg_nn hg_ne)
    rw [L2Simplex.I_func_eq_norm_sq] at h1
    have hg_sq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    nlinarith
  have hpow_eig : ∀ N : ℕ, ((A_u u) ^ N) g = ((M_var u) ^ N) • g := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ']
      change A_u u (((A_u u) ^ N) g) = ((M_var u) ^ (N + 1)) • g
      rw [ih, map_smul, hg_eig, smul_smul, pow_succ', mul_comm ((M_var u) ^ N) (M_var u)]
  have hge := A_u_pow_ge_T_full_sq_ae (fun i => le_of_lt (hu i)) hg_nn
  rw [hpow_eig] at hge
  have hprod_pos : 0 < (∏ i : Fin (n + 1), u i) ^ 2 :=
    sq_pos_of_pos (Finset.prod_pos fun i _ => hu i)
  have hlam_pow_pos : 0 < (M_var u) ^ ((n + 1) + (n + 1)) := pow_pos hlam_pos _
  filter_upwards [hge, T_full_sq_pos_ae hg_nn hg_ne,
    Lp.coeFn_smul ((∏ i : Fin (n + 1), u i) ^ 2) (T_full (T_full g)),
    Lp.coeFn_smul ((M_var u) ^ ((n + 1) + (n + 1))) g] with x h1 h2 hs1 hs2
  have h1' : ((∏ i : Fin (n + 1), u i) ^ 2) * (T_full (T_full g) : (Fin (n + 1) → ℝ) → ℝ) x ≤
      ((M_var u) ^ ((n + 1) + (n + 1))) * (g : (Fin (n + 1) → ℝ) → ℝ) x := by
    simpa only [hs1, hs2, Pi.smul_apply, smul_eq_mul] using h1
  have hpos_lhs : 0 < ((∏ i : Fin (n + 1), u i) ^ 2) * (T_full (T_full g) : (Fin (n + 1) → ℝ) → ℝ) x :=
    mul_pos hprod_pos h2
  nlinarith

/-- Every nonzero maximizer of `A_u` (`u > 0`) has strict constant sign a.e. -/
theorem maximizer_const_sign_ae {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {h : L2Simplex (n + 1)} (hh_ne : h ≠ 0) (hh_eig : A_u u h = M_var u • h) :
    (∀ᵐ x ∂(μSimplex (n + 1)), 0 < (h : (Fin (n + 1) → ℝ) → ℝ) x) ∨
    (∀ᵐ x ∂(μSimplex (n + 1)), (h : (Fin (n + 1) → ℝ) → ℝ) x < 0) := by
  have habs_eig : A_u u (absL2 h) = M_var u • absL2 h := by
    rw [← eigen_of_maximizer]
    have h1 : M_var u * ‖absL2 h‖ ^ 2 ≤ ⟪absL2 h, A_u u (absL2 h)⟫ := by
      rw [absL2_norm, ← (eigen_of_maximizer u h).mpr hh_eig]
      exact inner_A_u_le_abs (fun i => le_of_lt (hu i)) h
    exact le_antisymm (inner_A_u_le_M_var u (absL2 h)) h1
  let hpos : L2Simplex (n + 1) := (1 / 2 : ℝ) • (absL2 h + h)
  let hneg : L2Simplex (n + 1) := (1 / 2 : ℝ) • (absL2 h - h)
  have hpos_nn : 0 ≤ᵐ[μSimplex (n + 1)] (hpos : (Fin (n + 1) → ℝ) → ℝ) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (absL2 h + h), Lp.coeFn_add (absL2 h) h,
      absL2_ae_eq h] with x h1 h2 h3
    change (0 : ℝ) ≤ (hpos : (Fin (n + 1) → ℝ) → ℝ) x
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3]
    linarith [neg_le_abs (h x)]
  have hneg_nn : 0 ≤ᵐ[μSimplex (n + 1)] (hneg : (Fin (n + 1) → ℝ) → ℝ) := by
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (absL2 h - h), Lp.coeFn_sub (absL2 h) h,
      absL2_ae_eq h] with x h1 h2 h3
    change (0 : ℝ) ≤ (hneg : (Fin (n + 1) → ℝ) → ℝ) x
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3]
    linarith [le_abs_self (h x)]
  have hpos_eig : A_u u hpos = M_var u • hpos := by
    simp only [hpos, map_smul, map_add, habs_eig, hh_eig, smul_add]
    rw [smul_comm (1 / 2 : ℝ) (M_var u) (absL2 h), smul_comm (1 / 2 : ℝ) (M_var u) h]
  have hneg_eig : A_u u hneg = M_var u • hneg := by
    simp only [hneg, map_smul, map_sub, habs_eig, hh_eig, smul_sub]
    rw [smul_comm (1 / 2 : ℝ) (M_var u) (absL2 h), smul_comm (1 / 2 : ℝ) (M_var u) h]
  have hh_split : h = hpos - hneg := by
    simp only [hpos, hneg]
    rw [← smul_sub]
    have h2 : (absL2 h + h) - (absL2 h - h) = (2 : ℝ) • h := by rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num
  by_cases hp0 : hpos = 0
  · right
    have hn_ne : hneg ≠ 0 := by
      intro hn0; apply hh_ne
      rw [hh_split, hp0, hn0, sub_zero]
    have hhn := maximizer_ae_pos hu hn_ne hneg_nn hneg_eig
    have heq : h = -hneg := by
      rw [hh_split, hp0, zero_sub]
    filter_upwards [hhn, Lp.coeFn_neg hneg] with x h1 h2
    rw [heq, h2, Pi.neg_apply]; linarith
  · by_cases hn0 : hneg = 0
    · left
      have hhp := maximizer_ae_pos hu hp0 hpos_nn hpos_eig
      have heq : h = hpos := by
        rw [hh_split, hn0, sub_zero]
      rwa [heq]
    · exfalso
      have hhp := maximizer_ae_pos hu hp0 hpos_nn hpos_eig
      have hhn := maximizer_ae_pos hu hn0 hneg_nn hneg_eig
      have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
        filter_upwards [hhp, hhn,
          Lp.coeFn_smul (1 / 2 : ℝ) (absL2 h + h), Lp.coeFn_add (absL2 h) h,
          Lp.coeFn_smul (1 / 2 : ℝ) (absL2 h - h), Lp.coeFn_sub (absL2 h) h,
          absL2_ae_eq h] with x h1 h2 hs1 ha1 hs2 hs_sub habs
        rw [hs1, Pi.smul_apply, smul_eq_mul, ha1, Pi.add_apply, habs] at h1
        rw [hs2, Pi.smul_apply, smul_eq_mul, hs_sub, Pi.sub_apply, habs] at h2
        rcases le_or_gt 0 (h x) with hge | hlt
        · rw [abs_of_nonneg hge] at h2; linarith
        · rw [abs_of_neg hlt] at h1; linarith
      have hnull : μSimplex (n + 1) Set.univ = 0 := by
        rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
      simp only [μSimplex, Measure.restrict_apply_univ] at hnull
      exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull

/-- **Uniqueness of Maximizer up to Scalar (Paper I Theorem 1.1(a)):**
For `u ∈ (0, ∞)^{n+1}`, the top eigenspace `ker(A_u - M_var u • I)` is 1-dimensional. -/
theorem maximizer_unique {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {g₁ g₂ : L2Simplex (n + 1)} (hg₂_ne : g₂ ≠ 0)
    (hg₁_eig : A_u u g₁ = M_var u • g₁) (hg₂_eig : A_u u g₂ = M_var u • g₂) :
    ∃ c : ℝ, g₁ = c • g₂ := by
  have hg₂_int_ne : ⟪g₂, oneL2 (n + 1)⟫ ≠ 0 := by
    rcases maximizer_const_sign_ae hu hg₂_ne hg₂_eig with hpos | hneg
    · have hgt : 0 < ⟪g₂, oneL2 (n + 1)⟫ := by
        rw [L2Simplex.inner_oneL2]; unfold onSimplex
        rw [integral_indicator (simplex_measurableSet (n + 1))]
        refine lt_of_le_of_ne (integral_nonneg_of_ae (hpos.mono fun _ h => le_of_lt h)) (Ne.symm fun h0 => ?_)
        have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h => le_of_lt h)
          ((Lp.memLp g₂).integrable one_le_two)).mp h0
        have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
          filter_upwards [hpos, hae0] with x hx1 hx0
          have hx0' : (g₂ : (Fin (n + 1) → ℝ) → ℝ) x = 0 := hx0
          linarith
        have hnull : μSimplex (n + 1) Set.univ = 0 := by
          rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
        simp only [μSimplex, Measure.restrict_apply_univ] at hnull
        exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull
      exact ne_of_gt hgt
    · have hlt : ⟪g₂, oneL2 (n + 1)⟫ < 0 := by
        rw [L2Simplex.inner_oneL2]; unfold onSimplex
        rw [integral_indicator (simplex_measurableSet (n + 1))]
        have hneg_nn : 0 ≤ᵐ[μSimplex (n + 1)] fun x => -(g₂ : (Fin (n + 1) → ℝ) → ℝ) x :=
          hneg.mono fun _ h => show (0 : ℝ) ≤ -_ by linarith
        have hneg_pos : 0 < ∫ x, -(g₂ : (Fin (n + 1) → ℝ) → ℝ) x ∂(μSimplex (n + 1)) := by
          refine lt_of_le_of_ne (integral_nonneg_of_ae hneg_nn) (Ne.symm fun h0 => ?_)
          have hae0 := (integral_eq_zero_iff_of_nonneg_ae hneg_nn
            ((Lp.memLp g₂).integrable one_le_two).neg).mp h0
          have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
            filter_upwards [hneg, hae0] with x hx1 hx0
            have hx0' : -(g₂ : (Fin (n + 1) → ℝ) → ℝ) x = 0 := hx0
            linarith
          have hnull : μSimplex (n + 1) Set.univ = 0 := by
            rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
          simp only [μSimplex, Measure.restrict_apply_univ] at hnull
          exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull
        rw [integral_neg] at hneg_pos; linarith
      exact ne_of_lt hlt
  let c : ℝ := ⟪g₁, oneL2 (n + 1)⟫ / ⟪g₂, oneL2 (n + 1)⟫
  refine ⟨c, ?_⟩
  let h : L2Simplex (n + 1) := g₁ - c • g₂
  have hh_eig : A_u u h = M_var u • h := by
    simp only [h, map_sub, map_smul, hg₁_eig, hg₂_eig, smul_sub]
    rw [smul_comm c (M_var u) g₂]
  have hh_int : ⟪h, oneL2 (n + 1)⟫ = 0 := by
    simp only [h, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial, c]
    field_simp [hg₂_int_ne]
    ring
  by_contra hne
  have hh_ne : h ≠ 0 := sub_ne_zero.mpr hne
  rcases maximizer_const_sign_ae hu hh_ne hh_eig with hpos | hneg
  · rw [L2Simplex.inner_oneL2] at hh_int
    unfold onSimplex at hh_int
    rw [integral_indicator (simplex_measurableSet (n + 1))] at hh_int
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (hpos.mono fun _ h => le_of_lt h)
      ((Lp.memLp h).integrable one_le_two)).mp hh_int
    have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
      filter_upwards [hpos, hae0] with x hx1 hx0
      have hx0' : (h : (Fin (n + 1) → ℝ) → ℝ) x = 0 := hx0
      linarith
    have hnull : μSimplex (n + 1) Set.univ = 0 := by
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
    simp only [μSimplex, Measure.restrict_apply_univ] at hnull
    exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull
  · rw [L2Simplex.inner_oneL2] at hh_int
    unfold onSimplex at hh_int
    rw [integral_indicator (simplex_measurableSet (n + 1))] at hh_int
    have h0' : ∫ x, -(h : (Fin (n + 1) → ℝ) → ℝ) x ∂(μSimplex (n + 1)) = 0 := by rw [integral_neg, hh_int, neg_zero]
    have hneg_nn : 0 ≤ᵐ[μSimplex (n + 1)] fun x => -(h : (Fin (n + 1) → ℝ) → ℝ) x :=
      hneg.mono fun _ hx => show (0 : ℝ) ≤ -_ by linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae hneg_nn
      ((Lp.memLp h).integrable one_le_two).neg).mp h0'
    have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
      filter_upwards [hneg, hae0] with x hx1 hx0
      have hx0' : -(h : (Fin (n + 1) → ℝ) → ℝ) x = 0 := hx0
      linarith
    have hnull : μSimplex (n + 1) Set.univ = 0 := by
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
    simp only [μSimplex, Measure.restrict_apply_univ] at hnull
    exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull

/-- **Automatic Permutation Invariance of Maximizers (Paper I Theorem 1.1(a)):**
If `u ∘ σ = u` and `g` is a nonnegative maximizer of `A_u u`, then `permL2 σ g = g`. -/
theorem maximizer_perm_invariant {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {σ : Equiv.Perm (Fin (n + 1))} (hσ : u ∘ σ = u)
    {g : L2Simplex (n + 1)} (hg_ne : g ≠ 0)
    (hg_nn : 0 ≤ᵐ[μSimplex (n + 1)] (g : (Fin (n + 1) → ℝ) → ℝ))
    (hg_eig : A_u u g = M_var u • g) :
    permL2 σ g = g := by
  have hperm_eig : A_u u (permL2 σ g) = M_var u • permL2 σ g := by
    rw [← eigen_of_maximizer, inner_A_u_self, permL2_norm]
    have hsum : ∑ i : Fin (n + 1), u i * J_func i (permL2 σ g) =
        ∑ q : Fin (n + 1), u q * J_func q g := by
      have h1 : ∀ i : Fin (n + 1), u i * J_func i (permL2 σ g) =
          u (σ.symm i) * J_func (σ.symm i) g := fun i => by
        rw [J_func_permL2 i σ g]
        have hu_eq : u i = u (σ.symm i) := by
          have := congrFun hσ (σ.symm i); simpa using this
        rw [hu_eq]
      simp_rw [h1]
      exact Fintype.sum_equiv σ.symm _ _ fun _ => rfl
    rw [hsum, ← inner_A_u_self, (eigen_of_maximizer u g).mpr hg_eig]
  obtain ⟨c, hc⟩ := maximizer_unique hu hg_ne hperm_eig hg_eig
  have hnorm : ‖permL2 σ g‖ = |c| * ‖g‖ := by rw [hc, norm_smul, Real.norm_eq_abs]
  rw [permL2_norm] at hnorm
  have habs_c : |c| = 1 := by
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
    nlinarith
  have hc_pos : 0 < c := by
    have hperm_nn : 0 ≤ᵐ[μSimplex (n + 1)] (permL2 σ g : (Fin (n + 1) → ℝ) → ℝ) := by
      let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n + 1) => ℝ) σ.symm
      have hmp_vol : MeasurePreserving e volume volume :=
        volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
      have he_eq : ∀ v : Fin (n + 1) → ℝ, e v = v ∘ σ := fun v => by
        ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      have hpre : e ⁻¹' simplex (n + 1) = simplex (n + 1) := by
        ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
      have hmp : MeasurePreserving e (μSimplex (n + 1)) (μSimplex (n + 1)) := by
        have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet (n + 1))
        rwa [hpre] at h
      have hpull := hmp.quasiMeasurePreserving.ae hg_nn
      filter_upwards [permL2_ae_eq σ g, hpull] with x h1 h2
      change (0 : ℝ) ≤ (permL2 σ g : (Fin (n + 1) → ℝ) → ℝ) x
      rw [h1]
      have h2' : (0 : ℝ) ≤ (g : (Fin (n + 1) → ℝ) → ℝ) (e x) := h2
      rwa [he_eq] at h2'
    by_contra hle0
    push Not at hle0
    have hc_neg : c = -1 := by
      rcases abs_eq (zero_le_one' ℝ) |>.mp habs_c with rfl | rfl
      · linarith
      · rfl
    have hcontra : ∀ᵐ x ∂(μSimplex (n + 1)), False := by
      filter_upwards [hperm_nn, maximizer_ae_pos hu hg_ne hg_nn hg_eig,
        Lp.coeFn_smul c g] with x h1 h2 hs
      have h1' : (0 : ℝ) ≤ (permL2 σ g : (Fin (n + 1) → ℝ) → ℝ) x := h1
      rw [hc, hs, Pi.smul_apply, smul_eq_mul, hc_neg] at h1'
      linarith
    have hnull : μSimplex (n + 1) Set.univ = 0 := by
      rwa [ae_iff, not_false_eq_true, Set.ofPred_true] at hcontra
    simp only [μSimplex, Measure.restrict_apply_univ] at hnull
    exact (ne_of_gt (volume_simplex_pos (n + 1))) hnull
  have hc1 : c = 1 := by rw [abs_of_pos hc_pos] at habs_c; exact habs_c
  rw [hc, hc1, one_smul]

/-! ### Strict Dimension & Weight Monotonicity and Attainability Dichotomy (Paper I Thm. 1.1(b)–(c)) -/

/-- **Unconditional Strict Dimension Monotonicity:**
For every `u ∈ (0, ∞)^{n+1}` and `b > 0`, `M_var u < M_var (Fin.snoc u b)`. -/
theorem strict_dim_mono_all {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {b : ℝ} (hb : 0 < b) :
    M_var u < M_var (Fin.snoc u b) := by
  obtain ⟨g, hg_ne, hg_nn, hg_eig⟩ := maximizer_exists_all_dim n u hu
  have hM_pos : 0 < M_var u := by
    have h1 := sum_J_le_M_var_I u g
    have hterm : u 0 * J_func (0 : Fin (n + 1)) g ≤ ∑ i, u i * J_func i g :=
      Finset.single_le_sum (f := fun i => u i * J_func i g)
        (fun i _ => mul_nonneg (le_of_lt (hu i)) (integral_nonneg fun _ => sq_nonneg _))
        (Finset.mem_univ 0)
    have hpos_J : 0 < u 0 * J_func (0 : Fin (n + 1)) g :=
      mul_pos (hu 0) (J_func_pos_of_nonneg_ne_zero 0 hg_nn hg_ne)
    rw [L2Simplex.I_func_eq_norm_sq] at h1
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hg_ne)]
  have hmax : ∑ i, u i * J_func i g = M_var u * ‖g‖ ^ 2 := by
    rw [← inner_A_u_self, (eigen_of_maximizer u g).mpr hg_eig]
  exact step1_maximizer_implies_strict_dim_mono (fun i => le_of_lt (hu i)) hM_pos hb hg_ne hmax

/-- **Strict Coordinate Monotonicity (Paper I Theorem 1.1(b)):**
For all `u, v ∈ [0, ∞)^{n+1}` with `u ≤ v` and `u i₀ < v i₀`, `M_var u < M_var v` strictly. -/
theorem strict_coord_mono_all :
    ∀ {n : ℕ} {u v : Fin (n + 1) → ℝ},
      (∀ i, 0 ≤ u i) → (∀ i, u i ≤ v i) → (∃ i₀, u i₀ < v i₀) → M_var u < M_var v
  | 0, u, v, hu, huv, ⟨i₀, hi₀⟩ => by
    have hi : i₀ = 0 := by ext; omega
    subst hi
    rw [(M_var_dim1 (hu 0)).1, (M_var_dim1 (le_trans (hu 0) (huv 0))).1]
    exact hi₀
  | n + 1, u, v, hu, huv, ⟨i₀, hi₀⟩ => by
    have hv : ∀ i, 0 ≤ v i := fun i => le_trans (hu i) (huv i)
    by_cases hall_pos : ∀ i : Fin (n + 2), 0 < u i
    · obtain ⟨g, hg_ne, hg_nn, hg_eig⟩ := maximizer_exists_all_dim (n + 1) u hall_pos
      have hJ_pos : 0 < J_func i₀ g := J_func_pos_of_nonneg_ne_zero i₀ hg_nn hg_ne
      have hsum_lt : ∑ i : Fin (n + 2), u i * J_func i g < ∑ i : Fin (n + 2), v i * J_func i g := by
        refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (huv i) (integral_nonneg fun _ => sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_right hi₀ hJ_pos⟩
      have h1 : M_var u * ‖g‖ ^ 2 = ∑ i, u i * J_func i g := by
        rw [← inner_A_u_self, (eigen_of_maximizer u g).mpr hg_eig]
      have h2 : ∑ i, v i * J_func i g ≤ M_var v * ‖g‖ ^ 2 := by
        simpa only [L2Simplex.I_func_eq_norm_sq] using sum_J_le_M_var_I v g
      have hlt : M_var u * ‖g‖ ^ 2 < M_var v * ‖g‖ ^ 2 := by linarith
      exact lt_of_mul_lt_mul_right hlt (sq_nonneg ‖g‖)
    · push Not at hall_pos
      obtain ⟨m, hm_le⟩ := hall_pos
      have hm0 : u m = 0 := le_antisymm hm_le (hu m)
      have hu_eq : zeroAt u m = u := by
        ext j; simp only [zeroAt]; split_ifs with h
        · rw [h, hm0]
        · rfl
      by_cases hvm : v m = 0
      · have hv_eq : zeroAt v m = v := by
          ext j; simp only [zeroAt]; split_ifs with h
          · rw [h, hvm]
          · rfl
        have hne : i₀ ≠ m := fun h => by rw [h, hm0, hvm] at hi₀; exact lt_irrefl 0 hi₀
        have hex_j : ∃ j₀ : Fin (n + 1), m.succAbove j₀ = i₀ := by
          revert hne
          refine m.succAboveCases ?_ ?_ i₀
          · intro h; exact absurd rfl h
          · intro j _; exact ⟨j, rfl⟩
        obtain ⟨j₀, hj₀⟩ := hex_j
        rw [← hu_eq, M_var_zeroAt hu m, ← hv_eq, M_var_zeroAt hv m]
        exact strict_coord_mono_all (fun j => hu (m.succAbove j)) (fun j => huv (m.succAbove j))
          ⟨j₀, by simpa only [delWeight, hj₀] using hi₀⟩
      · have hvm_pos : 0 < v m := lt_of_le_of_ne (hv m) (Ne.symm hvm)
        let w : Fin (n + 2) → ℝ := fun j => if j = m then v m else u j
        have hw_le_v : ∀ i, w i ≤ v i := fun i => by
          simp only [w]; split_ifs with h
          · rw [h]
          · exact huv i
        have hw_nn : ∀ i, 0 ≤ w i := fun i => by
          simp only [w]; split_ifs
          · exact hv m
          · exact hu i
        have hMw_le : M_var w ≤ M_var v := M_var_mono hw_nn hw_le_v
        by_cases hother : ∃ m' : Fin (n + 2), m' ≠ m ∧ u m' = 0
        · obtain ⟨m', hm'_ne, hm'0⟩ := hother
          let w' : Fin (n + 2) → ℝ := zeroAt w m'
          have hu_eq' : zeroAt u m' = u := by
            ext j; simp only [zeroAt]; split_ifs with h
            · rw [h, hm'0]
            · rfl
          have hw'_le : ∀ i, w' i ≤ w i := fun i => by
            simp only [w', zeroAt]; split_ifs
            · exact hw_nn i
            · exact le_rfl
          have hw'_nn : ∀ i, 0 ≤ w' i := fun i => by
            simp only [w', zeroAt]; split_ifs
            · exact le_rfl
            · exact hw_nn i
          have hex_j : ∃ j₀ : Fin (n + 1), m'.succAbove j₀ = m := by
            have hne' : m ≠ m' := hm'_ne.symm
            revert hne'
            refine m'.succAboveCases ?_ ?_ m
            · intro h; exact absurd rfl h
            · intro j _; exact ⟨j, rfl⟩
          obtain ⟨j₀, hj₀⟩ := hex_j
          have hdel_le : ∀ j : Fin (n + 1), delWeight u m' j ≤ delWeight w' m' j := fun j => by
            simp only [delWeight, w', zeroAt, Fin.succAbove_ne, ↓reduceIte, w]
            split_ifs with h
            · rw [h]; exact huv m
            · exact le_rfl
          have hdel_lt : delWeight u m' j₀ < delWeight w' m' j₀ := by
            simp only [delWeight, hj₀, w', zeroAt, hm'_ne.symm, ↓reduceIte, w, hm0]
            exact hvm_pos
          have hlt1 : M_var u < M_var w' := by
            rw [← hu_eq', M_var_zeroAt hu m']
            have hw'_eq : zeroAt w' m' = w' := by
              ext j; simp only [w', zeroAt]; split_ifs <;> rfl
            rw [← hw'_eq, M_var_zeroAt hw'_nn m']
            exact strict_coord_mono_all (fun j => hu (m'.succAbove j)) hdel_le ⟨j₀, hdel_lt⟩
          exact lt_of_lt_of_le hlt1 (le_trans (M_var_mono hw'_nn hw'_le) hMw_le)
        · push Not at hother
          have hdel_pos : ∀ j : Fin (n + 1), 0 < delWeight u m j := fun j =>
            lt_of_le_of_ne (hu (m.succAbove j)) (Ne.symm (hother (m.succAbove j) (m.succAbove_ne j)))
          have hw_snoc : w ∘ delPerm m = Fin.snoc (α := fun _ => ℝ) (delWeight u m) (v m) := by
            ext k
            refine Fin.lastCases ?_ ?_ k
            · simp [delPerm, w]
            · intro j
              simp only [Function.comp_apply, delPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc,
                w, Fin.succAbove_ne, ↓reduceIte, Fin.snoc_castSucc, delWeight]
          have hlt1 : M_var u < M_var w := by
            rw [← hu_eq, M_var_zeroAt hu m, ← M_var_perm hw_nn (delPerm m), hw_snoc]
            exact strict_dim_mono_all hdel_pos hvm_pos
          exact lt_of_lt_of_le hlt1 hMw_le

/-- **Strict Monotonicity of the Classical Maynard–Tao Constants (`1 = M_1 < M_2 < M_3 < ⋯`):** -/
theorem Mk_strict_mono (k : ℕ) :
    M_var (fun _ : Fin (k + 1) => (1 : ℝ)) < M_var (fun _ : Fin (k + 2) => (1 : ℝ)) := by
  have hsnoc : Fin.snoc (α := fun _ => ℝ) (fun _ : Fin (k + 1) => (1 : ℝ)) (1 : ℝ) =
      fun _ : Fin (k + 2) => (1 : ℝ) := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  rw [← hsnoc]
  exact strict_dim_mono_all (fun _ => zero_lt_one) zero_lt_one

/-- **Complete Attainability Dichotomy (Paper I Theorem 1.1(c)):**
For any nonzero weight vector `u ∈ [0, ∞)^{n+1}`, the variational supremum `M_var u` is attained
by a nonzero `f ∈ L²(Δ_{n+1})` if and only if every coordinate `u i` is strictly positive. -/
theorem attainability_dichotomy {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu_ne : ∃ i₀, 0 < u i₀) :
    (∃ f : L2Simplex (n + 1), f ≠ 0 ∧ ∑ i, u i * J_func i f = M_var u * ‖f‖ ^ 2) ↔
      ∀ i : Fin (n + 1), 0 < u i := by
  constructor
  · rintro ⟨f, hf_ne, hf_max⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨m, hm_le⟩ := hnot
    have hm0 : u m = 0 := le_antisymm hm_le (hu m)
    obtain ⟨i₀, hi₀⟩ := hu_ne
    cases n with
    | zero =>
      have hi : i₀ = m := by ext; omega
      rw [hi, hm0] at hi₀
      exact lt_irrefl 0 hi₀
    | succ n =>
      have hu_eq : zeroAt u m = u := by
        ext j; simp only [zeroAt]; split_ifs with h
        · rw [h, hm0]
        · rfl
      have hM_pos : 0 < M_var (delWeight u m) := by
        have hM_u_pos : 0 < M_var u := by
          have h1 := sum_J_le_M_var_I u (oneL2 (n + 2))
          have hterm : u i₀ * J_func i₀ (oneL2 (n + 2)) ≤ ∑ i, u i * J_func i (oneL2 (n + 2)) :=
            Finset.single_le_sum (f := fun i => u i * J_func i (oneL2 (n + 2)))
              (fun i _ => mul_nonneg (hu i) (integral_nonneg fun _ => sq_nonneg _))
              (Finset.mem_univ i₀)
          have hnn1 : 0 ≤ᵐ[μSimplex (n + 2)] (oneL2 (n + 2) : (Fin (n + 2) → ℝ) → ℝ) := by
            filter_upwards [oneL2_ae_eq (n + 2)] with x hx
            change (0 : ℝ) ≤ (oneL2 (n + 2) : (Fin (n + 2) → ℝ) → ℝ) x
            rw [hx]; exact zero_le_one
          have hJ_pos := J_func_pos_of_nonneg_ne_zero i₀ hnn1 (oneL2_ne_zero (n + 2))
          rw [L2Simplex.I_func_eq_norm_sq] at h1
          nlinarith [mul_pos hi₀ hJ_pos, sq_pos_of_pos (norm_pos_iff.mpr (oneL2_ne_zero (n + 2)))]
        rwa [← M_var_zeroAt hu m, hu_eq]
      have hstrict := (L2_strict_coord_slicing hu m f).2 hM_pos hf_ne
      rw [T_del, hu_eq, inner_A_u_self, ← M_var_zeroAt hu m, hu_eq] at hstrict
      linarith
  · intro hall
    obtain ⟨g, hg_ne, _, hg_eig⟩ := maximizer_exists_all_dim n u hall
    exact ⟨g, hg_ne, by rw [← inner_A_u_self, (eigen_of_maximizer u g).mpr hg_eig]⟩

end MaynardTaoAnalytic

