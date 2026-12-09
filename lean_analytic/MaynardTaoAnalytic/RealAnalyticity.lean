module

public import MaynardTaoAnalytic.SmoothnessDecrease
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
# Real Analyticity, Uniform Factorial Cauchy Bounds, and Global Holomorphic Extension

Formalizes Paper I Theorem 1.1(a) Step 6 in Lean 4 + Mathlib4:
1. Uniform `m`-independent resolvent bound and factorial Cauchy derivative bounds (Paper I eq. (1.2)):
   `|D_V F_u(x)| ≤ ‖F_u‖_∞ * L^m * m!` for every order `m : ℕ` and every direction tuple `V`
   (in particular every partial derivative `∂_{j_0} ⋯ ∂_{j_{m-1}} F_u`).
2. 1D Taylor formula with integral remainder along any segment in the closed simplex `Δ_k`
   (including boundary faces), giving explicit exponential convergence of the Taylor series on
   `Δ_k ∩ B_{ℓ¹}^ℂ(x, 1/L)`.
3. Local complex power series on the exact `ℓ¹`-ball `B_{ℓ¹}^ℂ(x, 1/L)` (via `PiLp 1`),
   coordinatewise identity-theorem gluing on overlapping convex `ℓ¹`-balls, and global holomorphic
   extension `G` on `Ω_u = ⋃_{x ∈ Δ_k} B_{ℓ¹}^ℂ(x, 1/L) ⊆ ℂ^k` agreeing with `F_u` everywhere on
   the closed simplex `Δ_k`.
4. Real analyticity `F_u ∈ C^ω(Δ_k)` (both on `interior (simplex k)` and via a real-analytic
   extension on an open neighborhood of the entire closed simplex `Δ_k`).
-/

namespace MaynardTaoAnalytic

open MeasureTheory Set Filter Topology BigOperators
open scoped Classical NNReal ENNReal

/-! ## Section 1: Uniform Factorial Cauchy Derivative Bounds (Paper I eq. (1.2)) -/

lemma s_dir_abs_le {k : ℕ} (i : Fin k) (d : DirIdx k) : |s_dir i d| ≤ 1 := by
  unfold s_dir
  split_ifs <;> norm_num

lemma compB_norm_le {n : ℕ} (i : Fin (n + 1)) (f : CSimplex (n + 1)) : ‖compB i f‖ ≤ ‖f‖ := by
  rw [BoundedContinuousFunction.norm_le (norm_nonneg f)]
  intro x
  rw [compB_apply]
  exact BoundedContinuousFunction.norm_coe_le_norm f (bMap i x)

/-- Uniform `q_dir` norm estimate: `‖q_dir u m prev‖ ≤ (m + 1) * (∑ i, u i) * ‖prev‖`. -/
lemma q_dir_norm_le {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (m : ℕ) (prev : DirSpace (n + 2) m) :
    ‖q_dir u m prev‖ ≤ ((m + 1 : ℕ) : ℝ) * (∑ i : Fin (n + 2), u i) * ‖prev‖ := by
  have hU_nn : 0 ≤ ∑ i : Fin (n + 2), u i := Finset.sum_nonneg fun i _ => hu i
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hU_nn) (norm_nonneg prev))]
  intro V
  rw [q_dir_eq_sum, norm_neg]
  calc ‖∑ i : Fin (n + 2), u i •
          ∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V))‖
      ≤ ∑ i : Fin (n + 2), ‖u i •
          ∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ i : Fin (n + 2), u i * (((m + 1 : ℕ) : ℝ) * ‖prev‖) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul, Real.norm_of_nonneg (hu i)]
        refine mul_le_mul_of_nonneg_left ?_ (hu i)
        calc ‖∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V))‖
            ≤ ∑ q : Fin (m + 1), ‖s_dir i (V q) • compB i (maskZero prev (W_dir i q V))‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _q : Fin (m + 1), ‖prev‖ := by
              refine Finset.sum_le_sum fun q _ => ?_
              rw [norm_smul, Real.norm_eq_abs]
              calc |s_dir i (V q)| * ‖compB i (maskZero prev (W_dir i q V))‖
                  ≤ 1 * ‖prev‖ :=
                    mul_le_mul (s_dir_abs_le i (V q))
                      (le_trans (compB_norm_le i _) (maskZero_norm_le prev _))
                      (norm_nonneg _) zero_le_one
                _ = ‖prev‖ := one_mul _
          _ = ((m + 1 : ℕ) : ℝ) * ‖prev‖ := by
              simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((m + 1 : ℕ) : ℝ) * (∑ i : Fin (n + 2), u i) * ‖prev‖ := by
        rw [← Finset.sum_mul]; ring

/-- Order-independent resolvent constant `K(u, N)` bounding `‖(λ I - T_dir u (m + 1))⁻¹‖`
uniformly for all `m : ℕ`. -/
noncomputable def resolventConst {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) : ℝ :=
  (∑ s ∈ Finset.range N, (M_var u) ^ (N - 1 - s) * (∑ i : Fin (n + 2), u i) ^ s) /
    ((M_var u) ^ N - ‖R_C u N‖)

/-- Uniform Cauchy growth constant `L(u, N) := K(u, N) * (∑ i, u i) > 0` for Paper I eq. (1.2). -/
noncomputable def cauchyConst {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) : ℝ :=
  resolventConst u N * (∑ i : Fin (n + 2), u i)

lemma resolventConst_pos {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) :
    0 < resolventConst u N := by
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  have hU_pos : 0 < ∑ i : Fin (n + 2), u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  unfold resolventConst
  refine div_pos ?_ (sub_pos.mpr hR_lt)
  have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hterm0 : 0 < (M_var u) ^ (N - 1 - 0) * (∑ i : Fin (n + 2), u i) ^ 0 :=
    mul_pos (pow_pos hlam_pos _) (pow_pos hU_pos 0)
  exact lt_of_lt_of_le hterm0 (Finset.single_le_sum
    (f := fun s => (M_var u) ^ (N - 1 - s) * (∑ i : Fin (n + 2), u i) ^ s)
    (fun s _ => mul_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (pow_nonneg (le_of_lt hU_pos) _))
    h0_mem)

lemma cauchyConst_pos {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) :
    0 < cauchyConst u N :=
  mul_pos (resolventConst_pos hu hN1 hR_lt)
    (Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty)

/-- **Uniform Factorial Cauchy Bound on `iterDir` (Paper I §4 Step 6(iv), eq. (1.2)):**
For every order `m : ℕ`, `‖iterDir u N gC m‖ ≤ ‖gC‖ * (cauchyConst u N)^m * m!`. -/
theorem iterDir_norm_factorial_bound {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2)) :
    ∀ m : ℕ, ‖iterDir u N gC m‖ ≤ ‖gC‖ * (cauchyConst u N) ^ m * (m.factorial : ℝ) := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  have hU_nn : 0 ≤ ∑ i : Fin (n + 2), u i := Finset.sum_nonneg fun i _ => hu_nn i
  have hK_nn : 0 ≤ resolventConst u N := le_of_lt (resolventConst_pos hu hN1 hR_lt)
  intro m
  induction m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg gC)]
    intro _; exact le_rfl
  | succ m ih =>
    have hres_le : ‖neumannResolvent (T_dir u (m + 1)) (M_var u) N‖ ≤ resolventConst u N :=
      neumannResolvent_opNorm_le hlam_pos hU_nn (T_dir_opNorm_le hu_nn)
        (T_dir_pow_opNorm_le_R_C hu_nn hN1) hR_lt
    calc ‖iterDir u N gC (m + 1)‖
        = ‖neumannResolvent (T_dir u (m + 1)) (M_var u) N (q_dir u m (iterDir u N gC m))‖ := rfl
      _ ≤ ‖neumannResolvent (T_dir u (m + 1)) (M_var u) N‖ * ‖q_dir u m (iterDir u N gC m)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ resolventConst u N * (((m + 1 : ℕ) : ℝ) * (∑ i : Fin (n + 2), u i) * ‖iterDir u N gC m‖) :=
          mul_le_mul hres_le (q_dir_norm_le hu_nn m _) (norm_nonneg _) hK_nn
      _ = cauchyConst u N * ((m + 1 : ℕ) : ℝ) * ‖iterDir u N gC m‖ := by
          unfold cauchyConst; ring
      _ ≤ cauchyConst u N * ((m + 1 : ℕ) : ℝ) * (‖gC‖ * (cauchyConst u N) ^ m * (m.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (mul_nonneg (le_of_lt (cauchyConst_pos hu hN1 hR_lt)) (Nat.cast_nonneg _))
      _ = ‖gC‖ * (cauchyConst u N) ^ (m + 1) * (((m + 1).factorial : ℕ) : ℝ) := by
          rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring

lemma iterDir_apply_abs_le {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (m : ℕ) (V : Fin m → DirIdx (n + 2)) (x : simplex (n + 2)) :
    |iterDir u N gC m V x| ≤ ‖gC‖ * (cauchyConst u N) ^ m * (m.factorial : ℝ) := by
  calc |iterDir u N gC m V x|
      ≤ ‖iterDir u N gC m V‖ := by
        simpa only [Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm (iterDir u N gC m V) x
    _ ≤ ‖iterDir u N gC m‖ := norm_le_pi_norm (iterDir u N gC m) V
    _ ≤ ‖gC‖ * (cauchyConst u N) ^ m * (m.factorial : ℝ) :=
        iterDir_norm_factorial_bound hu hN1 hR_lt gC m

/-! ## Section 2: 1D Taylor Formula with Integral Remainder on Closed `Δ_k` -/

/-- `m`-th directional derivative of `gC` along the simplex line segment `segPt x.1 y.1 t`. -/
noncomputable def segDeriv {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) (gC : CSimplex (n + 2))
    (x y : simplex (n + 2)) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j : Fin m → Fin (n + 2),
    (∏ r : Fin m, (y.1 (j r) - x.1 (j r))) *
      extSimplex (iterDir u N gC m (fun r => eDir (j r))) (segPt x.1 y.1 t)

lemma segDeriv_zero {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) (gC : CSimplex (n + 2))
    (x y : simplex (n + 2)) (t : ℝ) :
    segDeriv u N gC x y 0 t = extSimplex gC (segPt x.1 y.1 t) := by
  unfold segDeriv
  have huniq : (Finset.univ : Finset (Fin 0 → Fin (n + 2))) = {Fin.elim0} := by
    ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext r; exact Fin.elim0 r
  rw [huniq, Finset.sum_singleton]
  simp [iterDir]

private lemma continuous_segPt {k : ℕ} (x y : Fin k → ℝ) :
    Continuous (fun t : ℝ => segPt x y t) := by
  unfold segPt
  exact ((continuous_const.sub continuous_id').smul continuous_const).add
    (continuous_id'.smul continuous_const)

private lemma intervalIntegral_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  have hsum_int : ∀ (t : Finset ι), (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
    intro t
    induction t using Finset.cons_induction with
    | empty => intro _; simp
    | cons j s' hj ihs =>
      intro hfs
      simp only [Finset.sum_cons]
      exact (hfs j (Finset.mem_cons_self j s')).add
        (ihs fun k hk => hfs k (Finset.mem_cons_of_mem hk))
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    simp only [Finset.sum_cons]
    have h1 : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_cons_self i s)
    have h2 : IntervalIntegrable (fun x => ∑ j ∈ s, f j x) volume a b :=
      hsum_int s fun j hj => hf j (Finset.mem_cons_of_mem hj)
    rw [intervalIntegral.integral_add h1 h2, ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]

lemma segDeriv_continuousOn {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) (gC : CSimplex (n + 2))
    (x y : simplex (n + 2)) (m : ℕ) :
    ContinuousOn (segDeriv u N gC x y m) (Icc 0 1) := by
  unfold segDeriv
  refine continuousOn_finset_sum' Finset.univ fun j _ => ?_
  refine continuousOn_const.mul ?_
  exact (continuousOn_extSimplex _).comp (continuous_segPt x.1 y.1).continuousOn fun t ht =>
    segPt_mem_simplex x.2 y.2 ht.1 ht.2

/-- Exact FTC along any sub-interval `[a, b] ⊆ [0, 1]` of a segment in closed `Δ_k`
(including boundary faces), directly from `HasSimplexGrad`. -/
lemma hasSimplexGrad_segPt_ftc {k : ℕ} {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) (x y : simplex k) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    extSimplex f (segPt x.1 y.1 b) - extSimplex f (segPt x.1 y.1 a) =
      ∫ t in a..b, ∑ i : Fin k, (y.1 i - x.1 i) * extSimplex (df i) (segPt x.1 y.1 t) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hma : segPt x.1 y.1 a ∈ simplex k := segPt_mem_simplex x.2 y.2 ha0 (le_trans hab hb1)
  have hmb : segPt x.1 y.1 b ∈ simplex k := segPt_mem_simplex x.2 y.2 (le_trans ha0 hab) hb1
  let za : simplex k := ⟨segPt x.1 y.1 a, hma⟩
  let zb : simplex k := ⟨segPt x.1 y.1 b, hmb⟩
  rw [extSimplex_of_mem f hmb, extSimplex_of_mem f hma]
  have hftc := hf za zb
  have hseg_comp : ∀ s : ℝ, segPt za.1 zb.1 s = segPt x.1 y.1 ((b - a) * s + a) := by
    intro s; ext i; simp only [segPt, za, zb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff_i : ∀ i : Fin k, zb.1 i - za.1 i = (b - a) * (y.1 i - x.1 i) := by
    intro i; simp only [segPt, za, zb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrew : (fun s : ℝ => ∑ i : Fin k, (zb.1 i - za.1 i) * extSimplex (df i) (segPt za.1 zb.1 s)) =
      fun s : ℝ => (b - a) * (∑ i : Fin k, (y.1 i - x.1 i) * extSimplex (df i) (segPt x.1 y.1 ((b - a) * s + a))) := by
    funext s
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdiff_i i, hseg_comp s]; ring
  rw [hrew, intervalIntegral.integral_const_mul] at hftc
  have hsub := intervalIntegral.integral_comp_mul_add
    (f := fun t : ℝ => ∑ i : Fin k, (y.1 i - x.1 i) * extSimplex (df i) (segPt x.1 y.1 t))
    (a := 0) (b := 1) (c := b - a) (d := a) (ne_of_gt (sub_pos.mpr hlt))
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
  have hcancel : (b - a) * ∫ s in (0 : ℝ)..1,
      ∑ i : Fin k, (y.1 i - x.1 i) * extSimplex (df i) (segPt x.1 y.1 ((b - a) * s + a)) =
      ∫ t in a..b, ∑ i : Fin k, (y.1 i - x.1 i) * extSimplex (df i) (segPt x.1 y.1 t) := by
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt (sub_pos.mpr hlt)), one_mul]
  rw [hftc, hcancel]

/-- Exact FTC relating `segDeriv m` and `segDeriv (m + 1)` on `[0, s] ⊆ [0, 1]`. -/
lemma segDeriv_ftc {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x y : simplex (n + 2)) (m : ℕ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    segDeriv u N gC x y m s - segDeriv u N gC x y m 0 =
      ∫ t in (0 : ℝ)..s, segDeriv u N gC x y (m + 1) t := by
  have hgrad := iterDir_hasSimplexGrad hu hN1 hR_lt hg_pos hg_eig hg_lip m
  have hlhs : segDeriv u N gC x y m s - segDeriv u N gC x y m 0 =
      ∑ j : Fin m → Fin (n + 2), (∏ r : Fin m, (y.1 (j r) - x.1 (j r))) *
        (extSimplex (iterDir u N gC m (fun r => eDir (j r))) (segPt x.1 y.1 s) -
          extSimplex (iterDir u N gC m (fun r => eDir (j r))) (segPt x.1 y.1 0)) := by
    unfold segDeriv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hlhs]
  have hterm : ∀ j : Fin m → Fin (n + 2),
      (∏ r : Fin m, (y.1 (j r) - x.1 (j r))) *
        (extSimplex (iterDir u N gC m (fun r => eDir (j r))) (segPt x.1 y.1 s) -
          extSimplex (iterDir u N gC m (fun r => eDir (j r))) (segPt x.1 y.1 0)) =
      ∫ t in (0 : ℝ)..s,
        ∑ i : Fin (n + 2),
          ((∏ r : Fin m, (y.1 (j r) - x.1 (j r))) * (y.1 i - x.1 i)) *
            extSimplex (iterDir u N gC (m + 1) (Fin.snoc (fun r => eDir (j r)) (eDir i)))
              (segPt x.1 y.1 t) := by
    intro j
    rw [hasSimplexGrad_segPt_ftc (hgrad (fun r => eDir (j r))) x y le_rfl hs0 hs1,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [hterm]
  have hint_j : ∀ j : Fin m → Fin (n + 2),
      IntervalIntegrable (fun t => ∑ i : Fin (n + 2),
        ((∏ r : Fin m, (y.1 (j r) - x.1 (j r))) * (y.1 i - x.1 i)) *
          extSimplex (iterDir u N gC (m + 1) (Fin.snoc (fun r => eDir (j r)) (eDir i)))
            (segPt x.1 y.1 t)) volume 0 s := by
    intro j
    have hcont : ContinuousOn (fun t => ∑ i : Fin (n + 2),
        ((∏ r : Fin m, (y.1 (j r) - x.1 (j r))) * (y.1 i - x.1 i)) *
          extSimplex (iterDir u N gC (m + 1) (Fin.snoc (fun r => eDir (j r)) (eDir i)))
            (segPt x.1 y.1 t)) (Icc 0 s) := by
      refine continuousOn_finset_sum' Finset.univ fun i _ => continuousOn_const.mul ?_
      exact (continuousOn_extSimplex _).comp (continuous_segPt x.1 y.1).continuousOn fun t ht =>
        segPt_mem_simplex x.2 y.2 ht.1 (le_trans ht.2 hs1)
    exact hcont.intervalIntegrable_of_Icc hs0
  rw [← intervalIntegral_finset_sum' Finset.univ (fun j _ => hint_j j)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  -- Reindex `(Fin m → Fin (n + 2)) × Fin (n + 2) ≃ (Fin (m + 1) → Fin (n + 2))` via `Fin.snoc`!
  let eSnoc : (Fin m → Fin (n + 2)) × Fin (n + 2) ≃ (Fin (m + 1) → Fin (n + 2)) :=
    { toFun := fun p => Fin.snoc p.1 p.2
      invFun := fun f => (Fin.init f, f (Fin.last m))
      left_inv := fun ⟨j, i⟩ => Prod.ext (funext fun r => by simp [Fin.init]) (by simp)
      right_inv := fun f => by
        funext r; refine Fin.lastCases ?_ ?_ r <;> simp [Fin.init] }
  rw [← Finset.sum_product']
  unfold segDeriv
  rw [← Equiv.sum_comp eSnoc]
  refine Finset.sum_congr rfl fun ⟨j, i⟩ _ => ?_
  have hprod : ∏ r : Fin (m + 1), (y.1 (eSnoc (j, i) r) - x.1 (eSnoc (j, i) r)) =
      (∏ r : Fin m, (y.1 (j r) - x.1 (j r))) * (y.1 i - x.1 i) := by
    rw [Fin.prod_univ_castSucc]
    simp [eSnoc]
  have hdir : (fun r : Fin (m + 1) => eDir (eSnoc (j, i) r)) =
      Fin.snoc (fun r : Fin m => eDir (j r)) (eDir i) := by
    funext r; refine Fin.lastCases ?_ ?_ r <;> simp [eSnoc]
  rw [hprod, hdir]

/-- Interior derivative `HasDerivAt (segDeriv m) (segDeriv (m + 1) t) t` for all `t ∈ (0, 1)`,
even when `x` and `y` lie on a boundary face of `Δ_k`. -/
lemma segDeriv_hasDerivAt {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x y : simplex (n + 2)) (m : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (segDeriv u N gC x y m) (segDeriv u N gC x y (m + 1) t) t := by
  -- Clamp `segDeriv (m + 1)` to `[0, 1]` so it is globally continuous on `ℝ`
  let ψ : ℝ → ℝ := fun τ => segDeriv u N gC x y (m + 1) (max 0 (min 1 τ))
  have hclamp_cont : Continuous (fun τ : ℝ => max (0 : ℝ) (min 1 τ)) :=
    continuous_const.max (continuous_const.min continuous_id')
  have hψ_cont : Continuous ψ :=
    (segDeriv_continuousOn u N gC x y (m + 1)).comp_continuous hclamp_cont fun τ =>
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_eq : ∀ τ ∈ Icc (0 : ℝ) 1, ψ τ = segDeriv u N gC x y (m + 1) τ := by
    intro τ hτ
    simp only [ψ, min_eq_right hτ.2, max_eq_right hτ.1]
  let φ : ℝ → ℝ := fun s => segDeriv u N gC x y m 0 + ∫ τ in (0 : ℝ)..s, ψ τ
  have hderiv_φ : HasDerivAt φ (segDeriv u N gC x y (m + 1) t) t := by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable 0 t)
      hψ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hψ_cont.continuousAt
    rw [hψ_eq t ⟨le_of_lt ht.1, le_of_lt ht.2⟩] at h1
    exact h1.const_add (segDeriv u N gC x y m 0)
  have hev : segDeriv u N gC x y m =ᶠ[𝓝 t] φ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have hftc := segDeriv_ftc hu hN1 hR_lt hg_pos hg_eig hg_lip x y m hs.1 hs.2
    have hint_eq : ∫ τ in (0 : ℝ)..s, ψ τ = ∫ τ in (0 : ℝ)..s, segDeriv u N gC x y (m + 1) τ :=
      intervalIntegral.integral_congr fun τ hτ => by
        rw [uIcc_of_le hs.1] at hτ
        exact hψ_eq τ ⟨hτ.1, le_trans hτ.2 hs.2⟩
    simp only [φ, hint_eq]; linarith
  exact hderiv_φ.congr_of_eventuallyEq hev

/-- Exact 1D Taylor expansion with integral remainder along any segment in closed `Δ_k`. -/
lemma segDeriv_taylor_remainder {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x y : simplex (n + 2)) :
    ∀ M : ℕ,
      gC y - ∑ m ∈ Finset.range (M + 1), segDeriv u N gC x y m 0 / (m.factorial : ℝ) =
        ∫ t in (0 : ℝ)..1,
          ((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t := by
  intro M
  induction M with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, one_mul]
    have hftc := segDeriv_ftc hu hN1 hR_lt hg_pos hg_eig hg_lip x y 0 zero_le_one le_rfl
    rw [segDeriv_zero, segDeriv_zero, segPt_one, segPt_zero,
      extSimplex_of_mem gC y.2, extSimplex_of_mem gC x.2] at hftc
    rw [segDeriv_zero, segPt_zero, extSimplex_of_mem gC x.2]
    exact hftc
  | succ M ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    -- Integration by parts on `∫_0^1 segDeriv (M+1) t * ((1 - t)^M / M!) dt`
    let U : ℝ → ℝ := segDeriv u N gC x y (M + 1)
    let U' : ℝ → ℝ := segDeriv u N gC x y (M + 2)
    let V : ℝ → ℝ := fun t => -((1 - t) ^ (M + 1)) / (((M + 1).factorial : ℕ) : ℝ)
    let V' : ℝ → ℝ := fun t => (1 - t) ^ M / (M.factorial : ℝ)
    have hU_cont : ContinuousOn U (uIcc (0 : ℝ) 1) := by
      rw [uIcc_of_le zero_le_one]; exact segDeriv_continuousOn u N gC x y (M + 1)
    have hV_cont : ContinuousOn V (uIcc (0 : ℝ) 1) := by
      unfold V
      exact (((continuous_const.sub continuous_id').pow (M + 1)).neg.div_const _).continuousOn
    have hU_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt U (U' t) t := by
      intro t ht
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
      exact segDeriv_hasDerivAt hu hN1 hR_lt hg_pos hg_eig hg_lip x y (M + 1) ht
    have hV_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt V (V' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (M + 1)) (((M + 1 : ℕ) : ℝ) * (1 - t) ^ M * (-1)) t :=
        h1.pow (M + 1)
      have h3 := (h2.neg).div_const (((M + 1).factorial : ℕ) : ℝ)
      refine h3.congr_deriv ?_
      have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
      have hsucc_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
      unfold V'
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hfac_ne, hsucc_ne]
    have hU'_int : IntervalIntegrable U' volume 0 1 :=
      (segDeriv_continuousOn u N gC x y (M + 2)).intervalIntegrable_of_Icc zero_le_one
    have hV'_int : IntervalIntegrable V' volume 0 1 :=
      (((continuous_const.sub continuous_id').pow M).div_const _).intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hU_cont hV_cont hU_deriv hV_deriv hU'_int hV'_int
    have hswap1 : ∫ t in (0 : ℝ)..1, ((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t =
        ∫ t in (0 : ℝ)..1, U t * V' t :=
      intervalIntegral.integral_congr fun t _ => mul_comm _ _
    have hV1 : V 1 = 0 := by simp [V]
    have hV0 : V 0 = -1 / (((M + 1).factorial : ℕ) : ℝ) := by simp [V]
    have hswap2 : -∫ t in (0 : ℝ)..1, U' t * V t =
        ∫ t in (0 : ℝ)..1, ((1 - t) ^ (M + 1) / (((M + 1).factorial : ℕ) : ℝ)) * segDeriv u N gC x y (M + 2) t := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [U', V]; ring
    rw [hswap1, hibp, hV1, hV0]
    calc (U 1 * 0 - U 0 * (-1 / (((M + 1).factorial : ℕ) : ℝ)) - ∫ t in (0 : ℝ)..1, U' t * V t) -
          U 0 / (((M + 1).factorial : ℕ) : ℝ)
        = -∫ t in (0 : ℝ)..1, U' t * V t := by ring
      _ = ∫ t in (0 : ℝ)..1,
            ((1 - t) ^ (M + 1) / (((M + 1).factorial : ℕ) : ℝ)) * segDeriv u N gC x y (M + 2) t := hswap2

/-- Explicit geometric bound on the Taylor remainder: for `x, y ∈ Δ_k`,
`|gC y - ∑_{m ≤ M} segDeriv m 0 / m!| ≤ ‖gC‖ * (L * l1Dist x.1 y.1)^(M + 1)`. -/
lemma segDeriv_taylor_remainder_bound {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x y : simplex (n + 2)) (M : ℕ) :
    |gC y - ∑ m ∈ Finset.range (M + 1), segDeriv u N gC x y m 0 / (m.factorial : ℝ)| ≤
      ‖gC‖ * (cauchyConst u N * l1Dist x.1 y.1) ^ (M + 1) := by
  set L : ℝ := cauchyConst u N
  have hL_pos : 0 < L := cauchyConst_pos hu hN1 hR_lt
  rw [segDeriv_taylor_remainder hu hN1 hR_lt hg_pos hg_eig hg_lip x y M]
  -- Pointwise bound on `|segDeriv (M + 1) t|` for `t ∈ [0, 1]`
  have hseg_bd : ∀ t ∈ Icc (0 : ℝ) 1,
      |segDeriv u N gC x y (M + 1) t| ≤
        ‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ) * (l1Dist x.1 y.1) ^ (M + 1) := by
    intro t ht
    have hmem := segPt_mem_simplex x.2 y.2 ht.1 ht.2
    unfold segDeriv
    calc |∑ j : Fin (M + 1) → Fin (n + 2),
            (∏ r : Fin (M + 1), (y.1 (j r) - x.1 (j r))) *
              extSimplex (iterDir u N gC (M + 1) (fun r => eDir (j r))) (segPt x.1 y.1 t)|
        ≤ ∑ j : Fin (M + 1) → Fin (n + 2),
            |(∏ r : Fin (M + 1), (y.1 (j r) - x.1 (j r))) *
              extSimplex (iterDir u N gC (M + 1) (fun r => eDir (j r))) (segPt x.1 y.1 t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (M + 1) → Fin (n + 2),
            (∏ r : Fin (M + 1), |x.1 (j r) - y.1 (j r)|) *
              (‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, Finset.abs_prod, extSimplex_of_mem _ hmem]
          have hprod_eq : ∏ r : Fin (M + 1), |y.1 (j r) - x.1 (j r)| =
              ∏ r : Fin (M + 1), |x.1 (j r) - y.1 (j r)| :=
            Finset.prod_congr rfl fun r _ => abs_sub_comm _ _
          rw [hprod_eq]
          exact mul_le_mul_of_nonneg_left
            (iterDir_apply_abs_le hu hN1 hR_lt gC (M + 1) _ ⟨segPt x.1 y.1 t, hmem⟩)
            (Finset.prod_nonneg fun r _ => abs_nonneg _)
      _ = (∑ j : Fin (M + 1) → Fin (n + 2), ∏ r : Fin (M + 1), |x.1 (j r) - y.1 (j r)|) *
            (‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ)) := by
          rw [← Finset.sum_mul]
      _ = (l1Dist x.1 y.1) ^ (M + 1) * (‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ)) := by
          rw [← Fintype.sum_pow (fun i : Fin (n + 2) => |x.1 i - y.1 i|) (M + 1)]; rfl
      _ = ‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ) * (l1Dist x.1 y.1) ^ (M + 1) := by ring
  set C : ℝ := ‖gC‖ * L ^ (M + 1) * (((M + 1).factorial : ℕ) : ℝ) * (l1Dist x.1 y.1) ^ (M + 1)
  have hint_abs : IntervalIntegrable (fun t : ℝ =>
      |((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t|) volume 0 1 := by
    have h1 : ContinuousOn (fun t : ℝ =>
        ((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t) (Icc 0 1) :=
      ((((continuous_const.sub continuous_id').pow M).div_const _).continuousOn).mul
        (segDeriv_continuousOn u N gC x y (M + 1))
    exact h1.abs.intervalIntegrable_of_Icc zero_le_one
  have hint_rhs : IntervalIntegrable (fun t : ℝ =>
      ((1 - t) ^ M / (M.factorial : ℝ)) * C) volume 0 1 :=
    ((((continuous_const.sub continuous_id').pow M).div_const _).mul continuous_const).intervalIntegrable 0 1
  calc |∫ t in (0 : ℝ)..1, ((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t|
      ≤ ∫ t in (0 : ℝ)..1, |((1 - t) ^ M / (M.factorial : ℝ)) * segDeriv u N gC x y (M + 1) t| :=
        intervalIntegral.abs_integral_le_integral_abs zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, ((1 - t) ^ M / (M.factorial : ℝ)) * C := by
        refine intervalIntegral.integral_mono_on zero_le_one hint_abs hint_rhs fun t ht => ?_
        have hnn : 0 ≤ (1 - t) ^ M / (M.factorial : ℝ) :=
          div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) M) (Nat.cast_nonneg _)
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left (hseg_bd t ht) hnn
    _ = (C / (M.factorial : ℝ)) * ∫ t in (0 : ℝ)..1, (1 - t) ^ M := by
        have hrew : (fun t : ℝ => ((1 - t) ^ M / (M.factorial : ℝ)) * C) =
            fun t : ℝ => (C / (M.factorial : ℝ)) * (1 - t) ^ M := by funext t; ring
        rw [hrew, intervalIntegral.integral_const_mul]
    _ = ‖gC‖ * (L * l1Dist x.1 y.1) ^ (M + 1) := by
        have hint_pow : ∫ t in (0 : ℝ)..1, (1 - t) ^ M = 1 / ((M + 1 : ℕ) : ℝ) := by
          have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
              HasDerivAt (fun s : ℝ => -((1 - s) ^ (M + 1)) / ((M + 1 : ℕ) : ℝ)) ((1 - t) ^ M) t := by
            intro t _
            have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
            have h2 := ((h1.pow (M + 1)).neg).div_const ((M + 1 : ℕ) : ℝ)
            refine h2.congr_deriv ?_
            have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
            simp only [Nat.add_sub_cancel]
            field_simp [hne]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (((continuous_const.sub continuous_id').pow M).intervalIntegrable 0 1)
          simp only [sub_self, zero_pow (Nat.succ_ne_zero M), neg_zero, zero_div, sub_zero,
            one_pow, zero_sub, neg_div, neg_neg] at hftc
          exact hftc
        rw [hint_pow]
        have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
        have hsucc_ne : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
        simp only [C, mul_pow, Nat.factorial_succ, Nat.cast_mul]
        field_simp [hfac_ne, hsucc_ne]

/-! ## Section 3: Complex `ℓ¹`-Tube `Ω_u`, Local Holomorphic Power Series, and Coincidence on `Δ_k` -/

/-- Canonical embedding `ℝ^k ↪ ℂ^k`. -/
def realToComplex {k : ℕ} (x : Fin k → ℝ) : Fin k → ℂ :=
  fun i => (x i : ℂ)

/-- Continuous `ℝ`-linear embedding `ℝ^k →L[ℝ] ℂ^k`. -/
noncomputable def realToComplexCLM (k : ℕ) : (Fin k → ℝ) →L[ℝ] (Fin k → ℂ) :=
  ContinuousLinearMap.pi fun i => Complex.ofRealCLM.comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i)

lemma realToComplexCLM_apply {k : ℕ} (x : Fin k → ℝ) :
    realToComplexCLM k x = realToComplex x := rfl

/-- Complex open `ℓ¹`-ball `B_{ℓ¹}^ℂ(x, R) = {z ∈ ℂ^k | ∑_j ‖z_j - x_j‖ < R}`. -/
def l1BallC {k : ℕ} (x : Fin k → ℝ) (R : ℝ) : Set (Fin k → ℂ) :=
  {z : Fin k → ℂ | ∑ j : Fin k, ‖z j - (x j : ℂ)‖ < R}

/-- Complex open `ℓ¹`-tube `Ω(R) = ⋃_{x ∈ Δ_k} B_{ℓ¹}^ℂ(x, R) ⊆ ℂ^k` around closed `Δ_k`. -/
def omegaU {k : ℕ} (R : ℝ) : Set (Fin k → ℂ) :=
  ⋃ x ∈ simplex k, l1BallC x R

lemma l1NormC_eq {k : ℕ} (v : PiLp 1 (fun _ : Fin k => ℂ)) :
    ‖v‖ = ∑ i : Fin k, ‖v i‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp

/-- Continuous `ℂ`-linear equivalence `(Fin k → ℂ) ≃L[ℂ] PiLp 1 (fun _ : Fin k => ℂ)`. -/
noncomputable def l1EquivC (k : ℕ) : (Fin k → ℂ) ≃L[ℂ] PiLp 1 (fun _ : Fin k => ℂ) :=
  (PiLp.continuousLinearEquiv 1 ℂ (fun _ : Fin k => ℂ)).symm

lemma l1BallC_eq_preimage_eball {k : ℕ} (x : Fin k → ℝ) {R : ℝ} (hR : 0 < R) :
    l1BallC x R =
      (fun z : Fin k → ℂ => l1EquivC k (z - realToComplex x)) ⁻¹'
        Metric.eball (0 : PiLp 1 (fun _ : Fin k => ℂ)) (ENNReal.ofReal R) := by
  ext z
  simp only [l1BallC, mem_ofPred_eq, mem_preimage, Metric.mem_eball, edist_zero_right,
    eNorm_eq_nnNorm]
  rw [ENNReal.ofReal_eq_coe_nnreal (le_of_lt hR), ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
    coe_nnNorm, l1NormC_eq]
  rfl

lemma isOpen_l1BallC {k : ℕ} (x : Fin k → ℝ) {R : ℝ} (hR : 0 < R) : IsOpen (l1BallC x R) := by
  rw [l1BallC_eq_preimage_eball x hR]
  exact Metric.isOpen_eball.preimage ((l1EquivC k).continuous.comp (continuous_id'.sub continuous_const))

lemma isOpen_omegaU {k : ℕ} {R : ℝ} (hR : 0 < R) : IsOpen (omegaU (k := k) R) :=
  isOpen_biUnion fun x _ => isOpen_l1BallC x hR

lemma convex_l1BallC {k : ℕ} (x : Fin k → ℝ) (R : ℝ) : Convex ℝ (l1BallC x R) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [l1BallC, mem_ofPred_eq] at hz₁ hz₂ ⊢
  have hsub : ∀ j : Fin k, (a • z₁ + b • z₂) j - (x j : ℂ) =
      (a : ℂ) * (z₁ j - (x j : ℂ)) + (b : ℂ) * (z₂ j - (x j : ℂ)) := by
    intro j
    have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
    linear_combination (x j : ℂ) * habC
  calc ∑ j : Fin k, ‖(a • z₁ + b • z₂) j - (x j : ℂ)‖
      ≤ ∑ j : Fin k, (a * ‖z₁ j - (x j : ℂ)‖ + b * ‖z₂ j - (x j : ℂ)‖) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [hsub j]
        calc ‖(a : ℂ) * (z₁ j - (x j : ℂ)) + (b : ℂ) * (z₂ j - (x j : ℂ))‖
            ≤ ‖(a : ℂ) * (z₁ j - (x j : ℂ))‖ + ‖(b : ℂ) * (z₂ j - (x j : ℂ))‖ := norm_add_le _ _
          _ = a * ‖z₁ j - (x j : ℂ)‖ + b * ‖z₂ j - (x j : ℂ)‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ = a * (∑ j : Fin k, ‖z₁ j - (x j : ℂ)‖) + b * (∑ j : Fin k, ‖z₂ j - (x j : ℂ)‖) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < a * R + b * R := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · have hb1 : b = 1 := by linarith
          subst hb1; linarith
        · rcases eq_or_lt_of_le hb with rfl | hb_pos
          · have ha1 : a = 1 := by linarith
            subst ha1; linarith
          · exact add_lt_add (mul_lt_mul_of_pos_left hz₁ ha_pos) (mul_lt_mul_of_pos_left hz₂ hb_pos)
    _ = R := by rw [← add_mul, hab, one_mul]

/-- The `m`-th multilinear term of the Taylor series at `x ∈ Δ_{n+2}` on `PiLp 1 (Fin (n+2) → ℂ)`. -/
noncomputable def taylorTermRaw {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) (m : ℕ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => PiLp 1 (fun _ : Fin (n + 2) => ℂ)) ℂ where
  toFun v := ((m.factorial : ℂ)⁻¹) * ∑ j : Fin m → Fin (n + 2),
    (iterDir u N gC m (fun r => eDir (j r)) x : ℂ) * ∏ r : Fin m, v r (j r)
  map_update_add' v r a b := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [Function.update_self, PiLp.add_apply]
    have hrest : ∀ (w : PiLp 1 (fun _ : Fin (n + 2) => ℂ)),
        ∏ s ∈ Finset.univ.erase r, Function.update v r w s (j s) =
          ∏ s ∈ Finset.univ.erase r, v s (j s) := fun w =>
      Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [hrest (a + b), hrest a, hrest b, add_mul]
  map_update_smul' v r c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [← mul_assoc, mul_comm c ((m.factorial : ℂ)⁻¹), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ r)]
    simp only [Function.update_self, PiLp.smul_apply, smul_eq_mul]
    have hrest : ∀ (w : PiLp 1 (fun _ : Fin (n + 2) => ℂ)),
        ∏ s ∈ Finset.univ.erase r, Function.update v r w s (j s) =
          ∏ s ∈ Finset.univ.erase r, v s (j s) := fun w =>
      Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
    rw [hrest (c • a), hrest a, mul_assoc]

lemma taylorTermRaw_norm_le {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) (m : ℕ)
    (v : Fin m → PiLp 1 (fun _ : Fin (n + 2) => ℂ)) :
    ‖taylorTermRaw u N gC x m v‖ ≤
      (‖gC‖ * (cauchyConst u N) ^ m) * ∏ r : Fin m, ‖v r‖ := by
  set L : ℝ := cauchyConst u N
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  change ‖((m.factorial : ℂ)⁻¹) * ∑ j : Fin m → Fin (n + 2),
      (iterDir u N gC m (fun r => eDir (j r)) x : ℂ) * ∏ r : Fin m, v r (j r)‖ ≤ _
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_le : ‖∑ j : Fin m → Fin (n + 2),
        (iterDir u N gC m (fun r => eDir (j r)) x : ℂ) * ∏ r : Fin m, v r (j r)‖ ≤
      (‖gC‖ * L ^ m * (m.factorial : ℝ)) * ∏ r : Fin m, ‖v r‖ := by
    calc ‖∑ j : Fin m → Fin (n + 2),
            (iterDir u N gC m (fun r => eDir (j r)) x : ℂ) * ∏ r : Fin m, v r (j r)‖
        ≤ ∑ j : Fin m → Fin (n + 2),
            ‖(iterDir u N gC m (fun r => eDir (j r)) x : ℂ) * ∏ r : Fin m, v r (j r)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin m → Fin (n + 2),
            (‖gC‖ * L ^ m * (m.factorial : ℝ)) * ∏ r : Fin m, ‖v r (j r)‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
          exact mul_le_mul_of_nonneg_right
            (iterDir_apply_abs_le hu hN1 hR_lt gC m _ x)
            (Finset.prod_nonneg fun r _ => norm_nonneg _)
      _ = (‖gC‖ * L ^ m * (m.factorial : ℝ)) *
            ∑ j : Fin m → Fin (n + 2), ∏ r : Fin m, ‖v r (j r)‖ := by
          rw [← Finset.mul_sum]
      _ = (‖gC‖ * L ^ m * (m.factorial : ℝ)) * ∏ r : Fin m, ‖v r‖ := by
          congr 1
          rw [← Fintype.prod_sum (fun r i => ‖v r i‖)]
          refine Finset.prod_congr rfl fun r _ => (l1NormC_eq (v r)).symm
  calc (m.factorial : ℝ)⁻¹ * ‖∑ j : Fin m → Fin (n + 2), _‖
      ≤ (m.factorial : ℝ)⁻¹ * ((‖gC‖ * L ^ m * (m.factorial : ℝ)) * ∏ r : Fin m, ‖v r‖) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hfac_pos))
    _ = (‖gC‖ * L ^ m) * ∏ r : Fin m, ‖v r‖ := by
        field_simp [ne_of_gt hfac_pos]

/-- Formal complex power series of `gC` centered at `x ∈ Δ_{n+2}` on `PiLp 1 (Fin (n+2) → ℂ)`. -/
noncomputable def taylorSeriesC {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) :
    FormalMultilinearSeries ℂ (PiLp 1 (fun _ : Fin (n + 2) => ℂ)) ℂ :=
  fun m => (taylorTermRaw u N gC x m).mkContinuous
    (‖gC‖ * (cauchyConst u N) ^ m)
    (taylorTermRaw_norm_le hu hN1 hR_lt gC x m)

lemma taylorSeriesC_radius_ge {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) :
    ENNReal.ofReal (cauchyConst u N)⁻¹ ≤ (taylorSeriesC hu hN1 hR_lt gC x).radius := by
  set L : ℝ := cauchyConst u N
  have hL_pos : 0 < L := cauchyConst_pos hu hN1 hR_lt
  let Rnn : ℝ≥0 := ⟨L⁻¹, inv_nonneg.mpr (le_of_lt hL_pos)⟩
  have hRnn_eq : ENNReal.ofReal L⁻¹ = (Rnn : ℝ≥0∞) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (inv_nonneg.mpr (le_of_lt hL_pos))]; rfl
  rw [hRnn_eq]
  refine FormalMultilinearSeries.le_radius_of_bound _ ‖gC‖ fun m => ?_
  have hnorm_m : ‖taylorSeriesC hu hN1 hR_lt gC x m‖ ≤ ‖gC‖ * L ^ m :=
    ContinuousMultilinearMap.opNorm_le_bound
      (mul_nonneg (norm_nonneg gC) (pow_nonneg (le_of_lt hL_pos) m))
      (taylorTermRaw_norm_le hu hN1 hR_lt gC x m)
  calc ‖taylorSeriesC hu hN1 hR_lt gC x m‖ * (Rnn : ℝ) ^ m
      ≤ (‖gC‖ * L ^ m) * (L⁻¹) ^ m :=
        mul_le_mul_of_nonneg_right hnorm_m (pow_nonneg (inv_nonneg.mpr (le_of_lt hL_pos)) m)
    _ = ‖gC‖ * (L * L⁻¹) ^ m := by rw [mul_assoc, ← mul_pow]
    _ = ‖gC‖ := by rw [mul_inv_cancel₀ (ne_of_gt hL_pos), one_pow, mul_one]

/-- Local holomorphic extension centered at `x ∈ Δ_{n+2}` defined on `B_{ℓ¹}^ℂ(x, 1/L)`. -/
noncomputable def localHolomorphicExt {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) (z : Fin (n + 2) → ℂ) : ℂ :=
  (taylorSeriesC hu hN1 hR_lt gC x).sum (l1EquivC (n + 2) (z - realToComplex x.1))

/-- `localHolomorphicExt x` is complex-analytic (`AnalyticOnNhd ℂ`) on the FULL `ℓ¹`-ball `B_{ℓ¹}^ℂ(x, 1/L)`. -/
lemma localHolomorphicExt_analyticOnNhd {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (x : simplex (n + 2)) :
    AnalyticOnNhd ℂ (localHolomorphicExt hu hN1 hR_lt gC x) (l1BallC x.1 (cauchyConst u N)⁻¹) := by
  have hL_pos : 0 < cauchyConst u N := cauchyConst_pos hu hN1 hR_lt
  have hR_pos : 0 < (cauchyConst u N)⁻¹ := inv_pos.mpr hL_pos
  have hrad : ENNReal.ofReal (cauchyConst u N)⁻¹ ≤ (taylorSeriesC hu hN1 hR_lt gC x).radius :=
    taylorSeriesC_radius_ge hu hN1 hR_lt gC x
  intro z hz
  rw [l1BallC_eq_preimage_eball x.1 hR_pos] at hz
  have hsum_an : AnalyticAt ℂ (taylorSeriesC hu hN1 hR_lt gC x).sum
      (l1EquivC (n + 2) (z - realToComplex x.1)) :=
    (taylorSeriesC hu hN1 hR_lt gC x).analyticOnNhd _ (Metric.eball_subset_eball hrad hz)
  have hlin_an : AnalyticAt ℂ (fun w : Fin (n + 2) → ℂ => l1EquivC (n + 2) (w - realToComplex x.1)) z :=
    ((l1EquivC (n + 2)).toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.sub analyticAt_const)
  change AnalyticAt ℂ ((taylorSeriesC hu hN1 hR_lt gC x).sum ∘
    (fun w : Fin (n + 2) → ℂ => l1EquivC (n + 2) (w - realToComplex x.1))) z
  exact hsum_an.comp_of_eq hlin_an rfl

/-- Coincidence on `Δ_{n+2} ∩ B_{ℓ¹}^ℂ(x, 1/L)`: `localHolomorphicExt x (realToComplex y) = gC y`. -/
lemma localHolomorphicExt_eq_on_simplex {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x y : simplex (n + 2)) (hy : realToComplex y.1 ∈ l1BallC x.1 (cauchyConst u N)⁻¹) :
    localHolomorphicExt hu hN1 hR_lt gC x (realToComplex y.1) = (gC y : ℂ) := by
  set L : ℝ := cauchyConst u N
  have hL_pos : 0 < L := cauchyConst_pos hu hN1 hR_lt
  have hdist_lt : l1Dist x.1 y.1 < L⁻¹ := by
    simp only [l1BallC, mem_ofPred_eq, realToComplex] at hy
    have heq : ∑ j : Fin (n + 2), ‖(y.1 j : ℂ) - (x.1 j : ℂ)‖ = l1Dist x.1 y.1 := by
      unfold l1Dist
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    rwa [heq] at hy
  -- Each term `p_m (y - x)` equals `((segDeriv m 0 / m! : ℝ) : ℂ)`
  have hterm : ∀ m : ℕ,
      taylorSeriesC hu hN1 hR_lt gC x m (fun _ => l1EquivC (n + 2) (realToComplex y.1 - realToComplex x.1)) =
        ((segDeriv u N gC x y m 0 / (m.factorial : ℝ) : ℝ) : ℂ) := by
    intro m
    have hval : taylorSeriesC hu hN1 hR_lt gC x m (fun _ => l1EquivC (n + 2) (realToComplex y.1 - realToComplex x.1)) =
        ((m.factorial : ℂ)⁻¹) * ∑ j : Fin m → Fin (n + 2),
          (iterDir u N gC m (fun r => eDir (j r)) x : ℂ) *
            ∏ r : Fin m, ((y.1 (j r) : ℂ) - (x.1 (j r) : ℂ)) := by
      simp only [taylorSeriesC, MultilinearMap.coe_mkContinuous, taylorTermRaw]
      rfl
    rw [hval]
    unfold segDeriv
    rw [Complex.ofReal_div, Complex.ofReal_natCast, div_eq_inv_mul, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [segPt_zero, extSimplex_of_mem _ x.2, Complex.ofReal_mul, Complex.ofReal_prod, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun r _ => (Complex.ofReal_sub _ _).symm
  -- Partial sums converge to `(gC y : ℂ)` by `segDeriv_taylor_remainder_bound`!
  have hratio_lt : L * l1Dist x.1 y.1 < 1 := by
    have h1 := mul_lt_mul_of_pos_left hdist_lt hL_pos
    rwa [mul_inv_cancel₀ (ne_of_gt hL_pos)] at h1
  have hratio_nn : 0 ≤ L * l1Dist x.1 y.1 := mul_nonneg (le_of_lt hL_pos) (l1Dist_nonneg x.1 y.1)
  have htend_real : Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.range M, segDeriv u N gC x y m 0 / (m.factorial : ℝ))
      atTop (𝓝 (gC y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom0 : Tendsto (fun M : ℕ => ‖gC‖ * (L * l1Dist x.1 y.1) ^ M) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt).const_mul ‖gC‖
    rw [Metric.tendsto_atTop] at hgeom0
    obtain ⟨M₀, hM₀⟩ := hgeom0 ε hε
    refine ⟨M₀ + 1, fun M hM => ?_⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hrem := segDeriv_taylor_remainder_bound hu hN1 hR_lt hg_pos hg_eig hg_lip x y M'
    have hlt := hM₀ (M' + 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (norm_nonneg gC) (pow_nonneg hratio_nn _))] at hlt
    exact lt_of_le_of_lt hrem hlt
  have htend_C : Tendsto
      (fun M : ℕ => ∑ m ∈ Finset.range M,
        taylorSeriesC hu hN1 hR_lt gC x m (fun _ => l1EquivC (n + 2) (realToComplex y.1 - realToComplex x.1)))
      atTop (𝓝 (gC y : ℂ)) := by
    have heq_ps : (fun M : ℕ => ∑ m ∈ Finset.range M,
        taylorSeriesC hu hN1 hR_lt gC x m (fun _ => l1EquivC (n + 2) (realToComplex y.1 - realToComplex x.1))) =
        fun M => ((∑ m ∈ Finset.range M, segDeriv u N gC x y m 0 / (m.factorial : ℝ) : ℝ) : ℂ) := by
      funext M; simp_rw [hterm, Complex.ofReal_sum]
    rw [heq_ps]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp htend_real
  -- Since the series is summable on `B_{ℓ¹}^ℂ(x, 1/L)`, its `tsum` equals the limit of partial sums!
  have hmem_eb : l1EquivC (n + 2) (realToComplex y.1 - realToComplex x.1) ∈
      Metric.eball (0 : PiLp 1 (fun _ : Fin (n + 2) => ℂ)) (taylorSeriesC hu hN1 hR_lt gC x).radius := by
    have hR_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
    rw [l1BallC_eq_preimage_eball x.1 hR_pos] at hy
    exact Metric.eball_subset_eball (taylorSeriesC_radius_ge hu hN1 hR_lt gC x) hy
  have hhasSum := (taylorSeriesC hu hN1 hR_lt gC x).hasSum hmem_eb
  exact tendsto_nhds_unique hhasSum.tendsto_sum_nat htend_C

/-! ## Section 4: Multivariable Identity Theorem & Gluing Across `Ω_u` -/

/-- Complex polydisc `P(p, ρ) = {z ∈ ℂ^k | ∀ j, ‖z j - (p j : ℂ)‖ < ρ}` centered at real `p`. -/
def polydiscC {k : ℕ} (p : Fin k → ℝ) (ρ : ℝ) : Set (Fin k → ℂ) :=
  {z : Fin k → ℂ | ∀ j : Fin k, ‖z j - (p j : ℂ)‖ < ρ}

/-- Coordinatewise 1D complex identity theorem: if `H : ℂ^k → ℂ` is complex-analytic on the
polydisc `P(p, ρ)` (`ρ > 0`) and vanishes on the real cube `∀ j, |y j - p j| < ρ`, then `H = 0`
on the entire complex polydisc `P(p, ρ)`. -/
lemma analytic_eq_zero_on_polydisc_of_real_cube {k : ℕ} {H : (Fin k → ℂ) → ℂ}
    {p : Fin k → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : AnalyticOnNhd ℂ H (polydiscC p ρ))
    (hreal : ∀ y : Fin k → ℝ, (∀ j : Fin k, |y j - p j| < ρ) → H (realToComplex y) = 0) :
    ∀ z ∈ polydiscC p ρ, H z = 0 := by
  have hind : ∀ r : ℕ, r ≤ k → ∀ z ∈ polydiscC p ρ,
      (∀ j : Fin k, r ≤ j.1 → (z j).im = 0) → H z = 0 := by
    intro r
    induction r with
    | zero =>
      intro _ z hz him
      have hz_real : z = realToComplex (fun j => (z j).re) := by
        ext j
        have hj0 := him j (Nat.zero_le j.1)
        exact Complex.ext rfl (by simp [realToComplex, hj0])
      rw [hz_real]
      refine hreal (fun j => (z j).re) fun j => ?_
      have hj := hz j
      rw [hz_real] at hj
      simpa only [realToComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hj
    | succ r ih =>
      intro hrk z hz him
      let idx : Fin k := ⟨r, by omega⟩
      -- 1D slice `φ(w) := H (Function.update z idx w)` on the open disc `D := Metric.ball (p idx : ℂ) ρ`
      let D : Set ℂ := Metric.ball (p idx : ℂ) ρ
      let singleMap : ℂ →L[ℂ] (Fin k → ℂ) :=
        ContinuousLinearMap.pi fun j =>
          if hj : j = idx then ContinuousLinearMap.id ℂ ℂ else 0
      let sliceMap : ℂ → (Fin k → ℂ) := fun w => Function.update z idx 0 + singleMap w
      have hslice_eq : ∀ w : ℂ, sliceMap w = Function.update z idx w := by
        intro w; ext j
        by_cases hj : j = idx
        · subst hj; simp [sliceMap, singleMap]
        · simp [sliceMap, singleMap, hj]
      have hslice_mem : ∀ w ∈ D, sliceMap w ∈ polydiscC p ρ := by
        intro w hw j
        rw [hslice_eq w]
        by_cases hj : j = idx
        · subst hj
          rw [Function.update_self]
          simpa only [D, Metric.mem_ball, dist_eq_norm] using hw
        · rw [Function.update_of_ne hj]; exact hz j
      let φ : ℂ → ℂ := fun w => H (sliceMap w)
      have hφ_an : AnalyticOnNhd ℂ φ D := fun w hw =>
        (hH (sliceMap w) (hslice_mem w hw)).comp (analyticAt_const.add (singleMap.analyticAt w))
      have hD_preconn : IsPreconnected D := (convex_ball (p idx : ℂ) ρ).isPreconnected
      have hcenter_mem : (p idx : ℂ) ∈ D := Metric.mem_ball_self hρ
      -- `φ` vanishes at every real `t ∈ (p idx - ρ, p idx + ρ)`, hence frequently in `𝓝[≠] (p idx : ℂ)`!
      have hφ_real : ∀ t : ℝ, |t - p idx| < ρ → φ (t : ℂ) = 0 := by
        intro t ht
        have htD : (t : ℂ) ∈ D := by
          simp only [D, Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          exact ht
        refine ih (by omega) (sliceMap (t : ℂ)) (hslice_mem (t : ℂ) htD) fun j hj => ?_
        rw [hslice_eq]
        by_cases hji : j = idx
        · subst hji; simp
        · rw [Function.update_of_ne hji]
          have hj_gt : r + 1 ≤ j.1 := by
            have : j.1 ≠ r := fun h => hji (Fin.ext h)
            omega
          exact him j hj_gt
      have hfreq : ∃ᶠ w in 𝓝[≠] (p idx : ℂ), φ w = 0 := by
        rw [Filter.frequently_iff]
        intro s hs
        rw [Metric.mem_nhdsWithin_iff] at hs
        obtain ⟨ε, hε, hsub⟩ := hs
        set δ : ℝ := min (ε / 2) (ρ / 2)
        have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hρ)
        refine ⟨((p idx + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs, add_sub_cancel_left, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        · simp only [mem_compl_iff, mem_singleton_iff]
          intro heq
          have hre := congrArg Complex.re heq
          simp only [Complex.ofReal_re] at hre
          linarith
        · refine hφ_real (p idx + δ) ?_
          rw [add_sub_cancel_left, abs_of_pos hδ_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ)
      have hφ0 := hφ_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hD_preconn hcenter_mem hfreq
      have hz_idx : z idx ∈ D := by
        simpa only [D, Metric.mem_ball, dist_eq_norm] using hz idx
      have hval := hφ0 hz_idx
      simp only [φ, hslice_eq, Function.update_eq_self, Pi.zero_apply] at hval
      exact hval
  intro z hz
  exact hind k le_rfl z hz fun j hj => absurd hj (not_le.mpr j.2)

/-- **Gluing Theorem:** On any overlap `B_{ℓ¹}^ℂ(x, 1/L) ∩ B_{ℓ¹}^ℂ(x', 1/L)`, the local
holomorphic extensions centered at `x` and `x'` agree identically. -/
lemma localHolomorphicExt_gluing {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x x' : simplex (n + 2)) {z : Fin (n + 2) → ℂ}
    (hz1 : z ∈ l1BallC x.1 (cauchyConst u N)⁻¹)
    (hz2 : z ∈ l1BallC x'.1 (cauchyConst u N)⁻¹) :
    localHolomorphicExt hu hN1 hR_lt gC x z = localHolomorphicExt hu hN1 hR_lt gC x' z := by
  set R : ℝ := (cauchyConst u N)⁻¹
  have hR_pos : 0 < R := inv_pos.mpr (cauchyConst_pos hu hN1 hR_lt)
  let U : Set (Fin (n + 2) → ℂ) := l1BallC x.1 R ∩ l1BallC x'.1 R
  have hU_open : IsOpen U := (isOpen_l1BallC x.1 hR_pos).inter (isOpen_l1BallC x'.1 hR_pos)
  have hU_preconn : IsPreconnected U :=
    ((convex_l1BallC x.1 R).inter (convex_l1BallC x'.1 R)).isPreconnected
  -- Midpoint `m = (x + x') / 2 ∈ simplex (n + 2)` satisfies `realToComplex m ∈ U`!
  let m : Fin (n + 2) → ℝ := fun j => (x.1 j + x'.1 j) / 2
  have hm_mem : m ∈ simplex (n + 2) := by
    refine ⟨fun j => div_nonneg (add_nonneg (x.2.1 j) (x'.2.1 j)) zero_le_two, ?_⟩
    simp only [m, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith [x.2.2, x'.2.2]
  have hm_U : realToComplex m ∈ U := by
    simp only [l1BallC, mem_ofPred_eq] at hz1 hz2
    have hhalf : ∑ j : Fin (n + 2), |(x'.1 j - x.1 j) / 2| < R := by
      have htri : ∀ j : Fin (n + 2), |(x'.1 j - x.1 j) / 2| ≤
          (‖z j - (x.1 j : ℂ)‖ + ‖z j - (x'.1 j : ℂ)‖) / 2 := by
        intro j
        have h1 : ‖((x'.1 j - x.1 j : ℝ) : ℂ)‖ ≤ ‖z j - (x.1 j : ℂ)‖ + ‖z j - (x'.1 j : ℂ)‖ := by
          have heq : ((x'.1 j - x.1 j : ℝ) : ℂ) = (z j - (x.1 j : ℂ)) - (z j - (x'.1 j : ℂ)) := by
            push_cast; ring
          rw [heq]; exact norm_sub_le _ _
        rw [Complex.norm_real, Real.norm_eq_abs] at h1
        have h2 : |(2 : ℝ)| = 2 := abs_of_pos two_pos
        rw [abs_div, h2]
        linarith
      calc ∑ j : Fin (n + 2), |(x'.1 j - x.1 j) / 2|
          ≤ ∑ j : Fin (n + 2), (‖z j - (x.1 j : ℂ)‖ + ‖z j - (x'.1 j : ℂ)‖) / 2 :=
            Finset.sum_le_sum fun j _ => htri j
        _ = ((∑ j : Fin (n + 2), ‖z j - (x.1 j : ℂ)‖) + (∑ j : Fin (n + 2), ‖z j - (x'.1 j : ℂ)‖)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ < (R + R) / 2 := by linarith
        _ = R := by ring
    refine ⟨?_, ?_⟩
    · simp only [l1BallC, mem_ofPred_eq, realToComplex, m]
      have heq : ∀ j : Fin (n + 2), ‖(((x.1 j + x'.1 j) / 2 : ℝ) : ℂ) - (x.1 j : ℂ)‖ =
          |(x'.1 j - x.1 j) / 2| := by
        intro j
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        congr 1; ring
      simp_rw [heq]; exact hhalf
    · simp only [l1BallC, mem_ofPred_eq, realToComplex, m]
      have heq : ∀ j : Fin (n + 2), ‖(((x.1 j + x'.1 j) / 2 : ℝ) : ℂ) - (x'.1 j : ℂ)‖ =
          |(x'.1 j - x.1 j) / 2| := by
        intro j
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        have : (x.1 j + x'.1 j) / 2 - x'.1 j = -((x'.1 j - x.1 j) / 2) := by ring
        rw [this, abs_neg]
      simp_rw [heq]; exact hhalf
  -- Perturb `m` slightly toward `simplexCenter (n + 2)` to get `p ∈ interior (simplex (n + 2))` with `realToComplex p ∈ U`!
  have hcont_ray : Continuous (fun t : ℝ => realToComplex (segPt m (simplexCenter (n + 2)) t)) :=
    (realToComplexCLM (n + 2)).continuous.comp (continuous_segPt m (simplexCenter (n + 2)))
  have hmem_nhds : (fun t : ℝ => realToComplex (segPt m (simplexCenter (n + 2)) t)) ⁻¹' U ∈ 𝓝 (0 : ℝ) := by
    have h0 : realToComplex (segPt m (simplexCenter (n + 2)) 0) ∈ U := by rwa [segPt_zero]
    exact (hU_open.preimage hcont_ray).mem_nhds h0
  obtain ⟨δt, hδt_pos, hδt_sub⟩ := Metric.mem_nhds_iff.mp hmem_nhds
  set t₀ : ℝ := min (δt / 2) (1 / 2)
  have ht₀_pos : 0 < t₀ := lt_min (half_pos hδt_pos) (by norm_num)
  have ht₀_lt1 : t₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set p : Fin (n + 2) → ℝ := segPt m (simplexCenter (n + 2)) t₀
  have hp_U : realToComplex p ∈ U := by
    refine hδt_sub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδt_pos)
  have hp_int : p ∈ interior (simplex (n + 2)) := by
    rw [mem_interior_simplex_iff (by omega : 1 ≤ n + 2)]
    have hc_int := (mem_interior_simplex_iff (by omega : 1 ≤ n + 2) (simplexCenter (n + 2))).mp
      (simplexCenter_mem_interior (k := n + 2) (by omega))
    refine ⟨fun j => ?_, ?_⟩
    · simp only [p, segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hterm1 : 0 ≤ (1 - t₀) * m j := mul_nonneg (by linarith) (hm_mem.1 j)
      have hterm2 : 0 < t₀ * simplexCenter (n + 2) j := mul_pos ht₀_pos (hc_int.1 j)
      linarith
    · have hsum_p : ∑ j : Fin (n + 2), p j =
          (1 - t₀) * (∑ j : Fin (n + 2), m j) + t₀ * (∑ j : Fin (n + 2), simplexCenter (n + 2) j) := by
        have hrew : ∀ j : Fin (n + 2), p j = (1 - t₀) * m j + t₀ * simplexCenter (n + 2) j := fun j => by
          simp only [p, segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsum_p]
      have hle1 : (1 - t₀) * (∑ j : Fin (n + 2), m j) ≤ 1 - t₀ :=
        mul_le_of_le_one_right (by linarith) hm_mem.2
      nlinarith [hc_int.2]
  -- Find `ρ > 0` so complex polydisc `polydiscC p ρ ⊆ U` AND real cube `{y | ∀ j, |y j - p j| < ρ} ⊆ simplex (n + 2)`!
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hp_U)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hp_int)
  set ρ : ℝ := min r₁ r₂
  have hρ_pos : 0 < ρ := lt_min hr₁_pos hr₂_pos
  have hpoly_sub_U : polydiscC p ρ ⊆ U := by
    intro w hw
    refine hr₁_sub ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr₁_pos]
    intro j
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (hw j) (min_le_left _ _)
  have hcube_sub_simplex : ∀ y : Fin (n + 2) → ℝ, (∀ j, |y j - p j| < ρ) → y ∈ simplex (n + 2) := by
    intro y hy
    refine interior_subset (hr₂_sub ?_)
    rw [Metric.mem_ball, dist_pi_lt_iff hr₂_pos]
    intro j
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (hy j) (min_le_right _ _)
  -- Apply `analytic_eq_zero_on_polydisc_of_real_cube` to `H := localExt x - localExt x'`!
  let F1 := localHolomorphicExt hu hN1 hR_lt gC x
  let F2 := localHolomorphicExt hu hN1 hR_lt gC x'
  have hF1_an : AnalyticOnNhd ℂ F1 U :=
    (localHolomorphicExt_analyticOnNhd hu hN1 hR_lt gC x).mono inter_subset_left
  have hF2_an : AnalyticOnNhd ℂ F2 U :=
    (localHolomorphicExt_analyticOnNhd hu hN1 hR_lt gC x').mono inter_subset_right
  have hH_zero : ∀ w ∈ polydiscC p ρ, (F1 - F2) w = 0 :=
    analytic_eq_zero_on_polydisc_of_real_cube hρ_pos ((hF1_an.sub hF2_an).mono hpoly_sub_U) fun y hy => by
      have hym : y ∈ simplex (n + 2) := hcube_sub_simplex y hy
      have hyU : realToComplex y ∈ U := hpoly_sub_U fun j => by
        simpa only [realToComplex, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hy j
      simp only [Pi.sub_apply, F1, F2]
      rw [localHolomorphicExt_eq_on_simplex hu hN1 hR_lt hg_pos hg_eig hg_lip x ⟨y, hym⟩ hyU.1,
        localHolomorphicExt_eq_on_simplex hu hN1 hR_lt hg_pos hg_eig hg_lip x' ⟨y, hym⟩ hyU.2,
        sub_self]
  -- `F1 =ᶠ[𝓝 (realToComplex p)] F2`, so `eqOn_of_preconnected_of_eventuallyEq` gives `F1 = F2` on all of `U`!
  have hpoly_nhds : polydiscC p ρ ∈ 𝓝 (realToComplex p) := by
    rw [Metric.mem_nhds_iff]
    refine ⟨ρ, hρ_pos, fun w hw j => ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hρ_pos] at hw
    simpa only [dist_eq_norm, realToComplex] using hw j
  have hev : F1 =ᶠ[𝓝 (realToComplex p)] F2 := by
    filter_upwards [hpoly_nhds] with w hw
    exact sub_eq_zero.mp (hH_zero w hw)
  exact hF1_an.eqOn_of_preconnected_of_eventuallyEq hF2_an hU_preconn hp_U hev ⟨hz1, hz2⟩

/-! ## Section 5: Global Holomorphic Extension & Paper I Theorem 1.1(a) Step 6 -/

/-- Global holomorphic extension of `gC` on `Ω_u = ⋃_{x ∈ Δ_{n+2}} B_{ℓ¹}^ℂ(x, 1/L)` (`k = n + 2 ≥ 2`). -/
noncomputable def globalHolomorphicExt {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (z : Fin (n + 2) → ℂ) : ℂ :=
  if h : ∃ x : simplex (n + 2), z ∈ l1BallC x.1 (cauchyConst u N)⁻¹ then
    localHolomorphicExt hu hN1 hR_lt gC (Classical.choose h) z
  else 0

lemma globalHolomorphicExt_eq_local {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1)
    (x : simplex (n + 2)) {z : Fin (n + 2) → ℂ}
    (hz : z ∈ l1BallC x.1 (cauchyConst u N)⁻¹) :
    globalHolomorphicExt hu hN1 hR_lt gC z = localHolomorphicExt hu hN1 hR_lt gC x z := by
  have hex : ∃ x' : simplex (n + 2), z ∈ l1BallC x'.1 (cauchyConst u N)⁻¹ := ⟨x, hz⟩
  simp only [globalHolomorphicExt, hex, ↓reduceDIte]
  exact localHolomorphicExt_gluing hu hN1 hR_lt hg_pos hg_eig hg_lip
    (Classical.choose hex) x (Classical.choose_spec hex) hz

/-- **Paper I Theorem 1.1(a), Step 6 (Uniform Factorial Cauchy Bounds, Paper I eq. (1.2)):**
For every dimension `k = n + 2 ≥ 2` and strictly positive `u ∈ (0, ∞)^{n+2}`, there exist `N ≥ 1`
and `L > 0` such that every iterated directional derivative `iterDir u N gC m` (including every
partial derivative of order `m`) satisfies `|iterDir u N gC m V x| ≤ ‖gC‖ * L^m * m!` uniformly
across all `m : ℕ`, all `V : Fin m → DirIdx (n + 2)`, and all `x ∈ Δ_{n+2}`. -/
theorem maximizer_cauchy_factorial_bound {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) :
    ∃ (N : ℕ) (L : ℝ),
      1 ≤ N ∧ 0 < L ∧
      (∀ (m : ℕ) (V : Fin m → DirIdx (n + 2)),
        HasSimplexGrad (iterDir u N gC m V)
          (fun j => iterDir u N gC (m + 1) (Fin.snoc V (eDir j)))) ∧
      (∀ (m : ℕ) (V : Fin m → DirIdx (n + 2)) (x : simplex (n + 2)),
        |iterDir u N gC m V x| ≤ ‖gC‖ * L ^ m * (m.factorial : ℝ)) := by
  obtain ⟨N, hN1, hR_lt, _⟩ := exists_contraction_power hu
  exact ⟨N, cauchyConst u N, hN1, cauchyConst_pos hu hN1 hR_lt,
    iterDir_hasSimplexGrad hu hN1 hR_lt hg_pos hg_eig hg_lip,
    iterDir_apply_abs_le hu hN1 hR_lt gC⟩

/-- **Paper I Theorem 1.1(a), Step 6 (Global Holomorphic Extension on `Ω_u` and Real Analyticity on `Δ_k`):**
For every dimension `k = n + 1 ≥ 1`, strictly positive weight vector `u ∈ (0, ∞)^{n+1}`, and
continuous positive Lipschitz maximizer `gC`, there exist `R > 0` and a global complex function
`G : (Fin (n + 1) → ℂ) → ℂ` on the open `ℓ¹`-tube `Ω_u := omegaU R = ⋃_{x ∈ Δ_k} B_{ℓ¹}^ℂ(x, R)` such that:
1. `IsOpen (omegaU R)` and `∀ x ∈ simplex (n + 1), realToComplex x ∈ omegaU R`;
2. `AnalyticOnNhd ℂ G (omegaU R)` and `DifferentiableOn ℂ G (omegaU R)` (global holomorphic extension);
3. `∀ x : simplex (n + 1), G (realToComplex x.1) = (gC x : ℂ)` (exact agreement on all of closed `Δ_k`);
4. `AnalyticOnNhd ℝ (fun y => (G (realToComplex y)).re) (realToComplex ⁻¹' omegaU R)` (real-analytic
   extension on an open neighborhood of the entire closed simplex `Δ_k`);
5. `AnalyticOnNhd ℝ (extSimplex gC) (interior (simplex (n + 1)))` (real analytic on `Δ_k^\circ`). -/
theorem maximizer_real_analytic_and_holomorphic_extension {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 < u i)
    {gC : CSimplex (n + 1)} (hg_pos : ∀ x : simplex (n + 1), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 1), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) :
    ∃ (R : ℝ) (G : (Fin (n + 1) → ℂ) → ℂ),
      0 < R ∧
      IsOpen (omegaU (k := n + 1) R) ∧
      (∀ x ∈ simplex (n + 1), realToComplex x ∈ omegaU R) ∧
      AnalyticOnNhd ℂ G (omegaU R) ∧
      DifferentiableOn ℂ G (omegaU R) ∧
      (∀ x : simplex (n + 1), G (realToComplex x.1) = (gC x : ℂ)) ∧
      AnalyticOnNhd ℝ (fun y : Fin (n + 1) → ℝ => (G (realToComplex y)).re)
        (realToComplex ⁻¹' omegaU R) ∧
      AnalyticOnNhd ℝ (extSimplex gC) (interior (simplex (n + 1))) := by
  cases n with
  | zero =>
    -- Dimension 1: `gC` is constant on `[0, 1]`, so constant `G` extends holomorphically everywhere!
    have hconst : ∀ y : simplex 1, gC y = gC ⟨0, by simp [simplex]⟩ := by
      have h1 : M_var u = u 0 := (M_var_dim1 (le_of_lt (hu 0))).1
      have hpt : ∀ y : simplex 1, A_C_op 0 gC y = ∫ t in (0 : ℝ)..1, extSimplex gC (Function.update y.1 0 t) := by
        intro y
        rw [A_C_op_eq_intervalIntegral]
        have hfib : fiberUpper (0 : Fin 1) y.1 = 1 := by simp [fiberUpper]
        rw [hfib]
      have heq_y : ∀ y : simplex 1, gC y = ∫ t in (0 : ℝ)..1, extSimplex gC (fun _ => t) := by
        intro y
        have h2 := congrArg (fun f : CSimplex 1 => f y) hg_eig
        simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, h1] at h2
        rw [Fin.sum_univ_one (f := fun x : Fin 1 => u x * A_C_op x gC y)] at h2
        have h3 := mul_left_cancel₀ (ne_of_gt (hu 0)) h2.symm
        rw [h3, hpt y]
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1; ext ℓ; fin_cases ℓ; simp
      intro y; rw [heq_y y, heq_y ⟨0, by simp [simplex]⟩]
    refine ⟨1, fun _ => (gC ⟨0, by simp [simplex]⟩ : ℂ), zero_lt_one, isOpen_omegaU zero_lt_one,
      fun x hx => mem_biUnion hx (by simp [l1BallC, realToComplex]),
      analyticOnNhd_const, analyticOnNhd_const.differentiableOn,
      fun x => by simp [hconst x],
      analyticOnNhd_const, ?_⟩
    intro x hx
    refine (analyticAt_const (v := gC ⟨0, by simp [simplex]⟩)).congr ?_
    filter_upwards [isOpen_interior.mem_nhds hx] with y hy
    rw [extSimplex_of_mem gC (interior_subset hy), hconst ⟨y, interior_subset hy⟩]
  | succ n =>
    obtain ⟨N, hN1, hR_lt, _⟩ := exists_contraction_power hu
    set R : ℝ := (cauchyConst u N)⁻¹
    have hR_pos : 0 < R := inv_pos.mpr (cauchyConst_pos hu hN1 hR_lt)
    let G : (Fin (n + 2) → ℂ) → ℂ := globalHolomorphicExt hu hN1 hR_lt gC
    have hmem_tube : ∀ x ∈ simplex (n + 2), realToComplex x ∈ omegaU R := fun x hx =>
      mem_biUnion hx (by simp [l1BallC, realToComplex, hR_pos])
    have hG_an : AnalyticOnNhd ℂ G (omegaU R) := by
      intro z hz
      obtain ⟨x, hx_mem, hz_ball⟩ := mem_iUnion₂.mp hz
      have hloc_an := localHolomorphicExt_analyticOnNhd hu hN1 hR_lt gC ⟨x, hx_mem⟩ z hz_ball
      refine hloc_an.congr ?_
      filter_upwards [(isOpen_l1BallC x hR_pos).mem_nhds hz_ball] with w hw
      exact (globalHolomorphicExt_eq_local hu hN1 hR_lt hg_pos hg_eig hg_lip ⟨x, hx_mem⟩ hw).symm
    have hG_eq : ∀ x : simplex (n + 2), G (realToComplex x.1) = (gC x : ℂ) := by
      intro x
      have hx_ball : realToComplex x.1 ∈ l1BallC x.1 R := by
        simp [l1BallC, realToComplex, hR_pos]
      dsimp only [G]
      rw [globalHolomorphicExt_eq_local hu hN1 hR_lt hg_pos hg_eig hg_lip x hx_ball]
      exact localHolomorphicExt_eq_on_simplex hu hN1 hR_lt hg_pos hg_eig hg_lip x x hx_ball
    have hreal_ext : AnalyticOnNhd ℝ (fun y : Fin (n + 2) → ℝ => (G (realToComplex y)).re)
        (realToComplex ⁻¹' omegaU R) := by
      intro y hy
      have h1 : AnalyticAt ℝ G (realToComplex y) := (hG_an (realToComplex y) hy).restrictScalars
      have h2 : AnalyticAt ℝ (fun w => G (realToComplexCLM (n + 2) w)) y :=
        h1.comp ((realToComplexCLM (n + 2)).analyticAt y)
      exact (Complex.reCLM.analyticAt _).comp h2
    have hreal_int : AnalyticOnNhd ℝ (extSimplex gC) (interior (simplex (n + 2))) := by
      intro x hx
      have h1 : AnalyticAt ℝ (fun y : Fin (n + 2) → ℝ => (G (realToComplex y)).re) x :=
        hreal_ext x (hmem_tube x (interior_subset hx))
      refine h1.congr ?_
      filter_upwards [isOpen_interior.mem_nhds hx] with y hy
      rw [hG_eq ⟨y, interior_subset hy⟩, Complex.ofReal_re, extSimplex_of_mem gC (interior_subset hy)]
    exact ⟨R, G, hR_pos, isOpen_omegaU hR_pos, hmem_tube, hG_an, hG_an.differentiableOn,
      hG_eq, hreal_ext, hreal_int⟩

end MaynardTaoAnalytic
