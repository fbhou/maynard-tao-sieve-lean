module

public import MaynardTaoAnalytic.MaximizerExistence
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum

@[expose] public section

/-!
# Compactness, Continuous Representative, Pointwise Strict Positivity, Global Lipschitz & Equality Classifications (Phase B, Module 3)

This module formalizes Step 4 of Paper I Theorem 1.1, compactness of the complete-word operator `C_N`,
and the strict equality classifications of Paper I Theorem 1.3(b)–(c):
1. Banach space `CSimplex k := (simplex k) →ᵇ ℝ`, canonical bounded injective embedding
   `toL2 : CSimplex k →L[ℝ] L2Simplex k`, and `ℓ¹` metric `l1Dist`.
2. Iterated word trajectories `wordPt`, `wordMask`, `wordRaw`, and the exact `ℓ¹` mask-difference
   estimate `∫ |1_{mask x} - 1_{mask x'}| ≤ N * l1Dist x x'`.
3. Complete-word `1/2`-Hölder continuity `wordToC : L²(Δ_k) →L C(Δ_k)` and Arzelà–Ascoli
   compactness `isCompactOperator_C_op : IsCompactOperator (C_op u N)`.
4. Continuous operators `A_C_op`, `A_u_C`, `T_del_C`, `wordOp_C`, `R_C`, contractive sup-norm
   bounds `‖R_C u N‖ ≤ (∑ c_m) B(u)^N`, Neumann series convergence in `C(Δ_k)` and `L²(Δ_k)`,
   pointwise strict positivity `gC x > 0` everywhere on closed `Δ_k`, and global `ℓ¹`-Lipschitz
   regularity `maximizer_continuous_pos_lipschitz`.
5. Vertex evaluation at simplex vertices `e_j`, proving Paper I Theorem 1.3(b)
   (`strict_subadditivity_iff_proportional`: `M(u + v) = M(u) + M(v) ↔ ∃ c > 0, u = c • v`)
   and Theorem 1.3(c) (`strict_abel_layer_cake_iff`).
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction Pointwise

/-! ### Banach Space `CSimplex k`, Embedding `toL2`, and `ℓ¹` Distance -/

/-- The Banach space `C(Δ_k, ℝ)` represented as bounded continuous functions on the compact `simplex k`. -/
abbrev CSimplex (k : ℕ) := (simplex k) →ᵇ ℝ

instance compactSpace_simplex (k : ℕ) : CompactSpace (simplex k) :=
  isCompact_iff_compactSpace.mp (simplex_isCompact k)

/-- Extension by `0` outside `simplex k` of a continuous function `h ∈ C(Δ_k)`. -/
noncomputable def extSimplex {k : ℕ} (h : CSimplex k) (x : Fin k → ℝ) : ℝ :=
  if hx : x ∈ simplex k then h ⟨x, hx⟩ else 0

lemma extSimplex_of_mem {k : ℕ} (h : CSimplex k) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    extSimplex h x = h ⟨x, hx⟩ := by
  simp [extSimplex, hx]

lemma extSimplex_of_notMem {k : ℕ} (h : CSimplex k) {x : Fin k → ℝ} (hx : x ∉ simplex k) :
    extSimplex h x = 0 := by
  simp [extSimplex, hx]

lemma onSimplex_extSimplex {k : ℕ} (h : CSimplex k) :
    onSimplex k (extSimplex h) = extSimplex h := by
  ext x
  by_cases hx : x ∈ simplex k
  · simp [onSimplex, extSimplex, hx]
  · simp [onSimplex, extSimplex, hx]

lemma extSimplex_abs_le {k : ℕ} (h : CSimplex k) (x : Fin k → ℝ) :
    |extSimplex h x| ≤ ‖h‖ := by
  by_cases hx : x ∈ simplex k
  · rw [extSimplex_of_mem h hx]
    exact le_trans (le_of_eq (Real.norm_eq_abs _).symm) (BoundedContinuousFunction.norm_coe_le_norm h _)
  · rw [extSimplex_of_notMem h hx, abs_zero]
    exact norm_nonneg h

lemma extSimplex_aestronglyMeasurable {k : ℕ} (h : CSimplex k) :
    AEStronglyMeasurable (extSimplex h) (μSimplex k) := by
  have hcont : ContinuousOn (extSimplex h) (simplex k) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : (simplex k).domRestrict (extSimplex h) = h := by
      ext ⟨x, hx⟩; exact extSimplex_of_mem h hx
    rw [heq]; exact h.continuous
  exact hcont.aestronglyMeasurable (simplex_measurableSet k)

lemma extSimplex_memLp {k : ℕ} (h : CSimplex k) :
    MemLp (extSimplex h) 2 (μSimplex k) := by
  rw [MeasureTheory.memLp_two_iff_integrable_sq (extSimplex_aestronglyMeasurable h)]
  refine (integrableOn_const (by simp [ne_of_lt (volume_simplex_lt_top k)]) (C := ‖h‖ ^ 2)).mono'
    ((extSimplex_aestronglyMeasurable h).pow 2) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := extSimplex_abs_le h x
  have hsq := mul_self_le_mul_self (abs_nonneg _) h1
  simpa only [← sq, sq_abs] using hsq

lemma extSimplex_integrable_vol {k : ℕ} (h : CSimplex k) :
    Integrable (extSimplex h) volume := by
  have h1 : Integrable (extSimplex h) (μSimplex k) := (extSimplex_memLp h).integrable one_le_two
  have hind : (simplex k).indicator (extSimplex h) = extSimplex h := onSimplex_extSimplex h
  rw [← hind]
  exact (integrable_indicator_iff (simplex_measurableSet k)).mpr h1

/-- Canonical bounded linear embedding `toL2 : C(Δ_k) →L[ℝ] L²(Δ_k)` with `‖toL2‖ ≤ 1`. -/
noncomputable def toL2 {k : ℕ} : CSimplex k →L[ℝ] L2Simplex k :=
  LinearMap.mkContinuous
    { toFun := fun h => (extSimplex_memLp h).toLp (extSimplex h)
      map_add' := fun h₁ h₂ => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (extSimplex_memLp (h₁ + h₂)),
          Lp.coeFn_add ((extSimplex_memLp h₁).toLp (extSimplex h₁))
            ((extSimplex_memLp h₂).toLp (extSimplex h₂)),
          MemLp.coeFn_toLp (extSimplex_memLp h₁), MemLp.coeFn_toLp (extSimplex_memLp h₂),
          ae_restrict_mem (simplex_measurableSet k)] with x h12 hadd h1 h2 hxs
        rw [h12, hadd, Pi.add_apply, h1, h2]
        simp [extSimplex, hxs]
      map_smul' := fun c h => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (extSimplex_memLp (c • h)),
          Lp.coeFn_smul c ((extSimplex_memLp h).toLp (extSimplex h)),
          MemLp.coeFn_toLp (extSimplex_memLp h),
          ae_restrict_mem (simplex_measurableSet k)] with x hch hsm hh hxs
        rw [hch, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, hh]
        simp [extSimplex, hxs] }
    1
    (fun h => by
      rw [one_mul]
      let g : L2Simplex k := (extSimplex_memLp h).toLp (extSimplex h)
      change ‖g‖ ≤ ‖h‖
      have hsq : ‖g‖ ^ 2 ≤ ‖h‖ ^ 2 := by
        rw [← L2Simplex.I_func_eq_norm_sq]
        unfold I_func
        have hcongr : ∫ t : Fin k → ℝ, (onSimplex k g t) ^ 2 =
            ∫ t in simplex k, (extSimplex h t) ^ 2 := by
          rw [← integral_indicator (simplex_measurableSet k)]
          refine integral_congr_ae ?_
          have h1 := (ae_restrict_iff' (simplex_measurableSet k)).mp (MemLp.coeFn_toLp (extSimplex_memLp h))
          filter_upwards [h1] with t ht
          by_cases hm : t ∈ simplex k
          · simp only [onSimplex, Set.indicator_of_mem hm, g, ht hm]
          · simp only [onSimplex, Set.indicator_of_notMem hm, sq, mul_zero]
        rw [hcongr]
        have hvol_le : volume.real (simplex k) ≤ 1 := by
          simp only [Measure.real]
          have h1 : volume (simplex k) ≤ 1 := by
            calc volume (simplex k) ≤ volume (unitCube k) := measure_mono (simplex_subset_unitCube k)
              _ = 1 := volume_unitCube k
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
        have hle : ∫ t in simplex k, (extSimplex h t) ^ 2 ≤ ∫ _t in simplex k, ‖h‖ ^ 2 := by
          refine setIntegral_mono_on
            ((MeasureTheory.memLp_two_iff_integrable_sq (extSimplex_aestronglyMeasurable h)).mp (extSimplex_memLp h))
            (integrableOn_const (by simp [ne_of_lt (volume_simplex_lt_top k)]))
            (simplex_measurableSet k) fun t _ => ?_
          have h1 := extSimplex_abs_le h t
          have h2 := mul_self_le_mul_self (abs_nonneg _) h1
          simpa only [← sq, sq_abs] using h2
        rw [setIntegral_const, smul_eq_mul] at hle
        nlinarith [sq_nonneg ‖h‖]
      nlinarith [norm_nonneg g, norm_nonneg h])

lemma toL2_ae_eq {k : ℕ} (h : CSimplex k) :
    (toL2 h : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] extSimplex h :=
  MemLp.coeFn_toLp (extSimplex_memLp h)

lemma toL2_norm_le {k : ℕ} (h : CSimplex k) : ‖toL2 h‖ ≤ ‖h‖ := by
  have := ContinuousLinearMap.le_opNorm (toL2 (k := k)) h
  have hop : ‖(toL2 : CSimplex k →L[ℝ] L2Simplex k)‖ ≤ 1 :=
    LinearMap.mkContinuous_norm_le _ zero_le_one _
  nlinarith [norm_nonneg h]

/-- The embedding `toL2 : C(Δ_k) → L²(Δ_k)` is injective (continuous functions agreeing a.e. on `Δ_k`
agree everywhere on closed `Δ_k`). -/
theorem toL2_injective {k : ℕ} : Function.Injective (toL2 (k := k)) := by
  intro h₁ h₂ heq
  suffices h0 : ∀ h : CSimplex k, toL2 h = 0 → h = 0 by
    have := h0 (h₁ - h₂) (by rw [map_sub, heq, sub_self])
    exact sub_eq_zero.mp this
  intro h hL0
  by_contra hne
  have hex : ∃ x : simplex k, h x ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by ext x; exact hall x)
  obtain ⟨x, hx_ne⟩ := hex
  have hax_pos : 0 < |h x| := abs_pos.mpr hx_ne
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h.continuous.continuousAt (|h x| / 2) (half_pos hax_pos)
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_ltδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- Define contracted simplex `S := ((1 - ε) • x.1) +ᵥ (ε • simplex k) ⊆ simplex k ∩ B(x, δ)`
  let S : Set (Fin k → ℝ) := ((1 - ε) • x.1) +ᵥ (ε • simplex k)
  have hS_sub : S ⊆ simplex k := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ((1 - ε) • x.1 + ε • v) ∈ simplex k
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (x.2.1 i)) (mul_nonneg (le_of_lt hε_pos) (hv.1 i)), ?_⟩
    have hsum : ∑ i : Fin k, ((1 - ε) * x.1 i + ε * v i) =
        (1 - ε) * ∑ i, x.1 i + ε * ∑ i, v i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ i : Fin k, ((1 - ε) * x.1 i + ε * v i) ≤ 1
    rw [hsum]
    nlinarith [x.2.2, hv.2]
  have hS_pos : 0 < volume S := by
    simp only [S, measure_vadd, Measure.addHaar_smul]
    have hfin : Module.finrank ℝ (Fin k → ℝ) = k := by simp
    rw [hfin, abs_of_pos (pow_pos hε_pos k)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hε_pos k)).ne' (ne_of_gt (volume_simplex_pos k))
  have hS_nz : ∀ y ∈ S, |h x| / 2 < |extSimplex h y| := by
    rintro y ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hy_mem : ((1 - ε) • x.1 + ε • v) ∈ simplex k := hS_sub ⟨ε • v, ⟨v, hv, rfl⟩, rfl⟩
    change |h x| / 2 < |extSimplex h ((1 - ε) • x.1 + ε • v)|
    rw [extSimplex_of_mem h hy_mem]
    have hdist : dist (⟨(1 - ε) • x.1 + ε • v, hy_mem⟩ : simplex k) x < δ := by
      change dist ((1 - ε) • x.1 + ε • v) x.1 < δ
      rw [dist_eq_norm]
      have hsub : (1 - ε) • x.1 + ε • v - x.1 = ε • (v - x.1) := by
        ext i; simp; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have hnorm_le1 : ‖v - x.1‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hv_c := simplex_subset_unitCube k hv i (Set.mem_univ i)
        have hx_c := simplex_subset_unitCube k x.2 i (Set.mem_univ i)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hv_c.1, hv_c.2, hx_c.1, hx_c.2]
      nlinarith
    have hclose := hδ hdist
    rw [Real.dist_eq] at hclose
    have habs : |h x| - |h ⟨(1 - ε) • x.1 + ε • v, hy_mem⟩| ≤ |h ⟨(1 - ε) • x.1 + ε • v, hy_mem⟩ - h x| := by
      have := abs_sub_abs_le_abs_sub (h x) (h ⟨(1 - ε) • x.1 + ε • v, hy_mem⟩)
      rw [abs_sub_comm] at this
      exact this
    linarith
  have hae0 : extSimplex h =ᵐ[μSimplex k] fun _ => (0 : ℝ) := by
    filter_upwards [toL2_ae_eq h, Lp.coeFn_zero ℝ 2 (μSimplex k)] with y hy1 hy2
    rw [← hy1, hL0, hy2]; rfl
  have hcontra : ∀ᵐ y ∂(volume.restrict S), False := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hS_sub hae0
    have hS_meas : MeasurableSet S := by
      have hS_eq : S = (fun v => (1 - ε) • x.1 + ε • v) '' simplex k := by
        ext y; simp only [S, Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image, vadd_eq_add]
        constructor
        · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨ε • v, ⟨v, hv, rfl⟩, rfl⟩
      rw [hS_eq]
      exact ((simplex_isCompact k).image (continuous_const.add (continuous_const_smul ε))).isClosed.measurableSet
    filter_upwards [h1, ae_restrict_mem hS_meas] with y hy0 hyS
    have hpos := hS_nz y hyS
    rw [hy0, abs_zero] at hpos
    linarith
  have hnull : volume S = 0 := by
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hcontra
  exact (ne_of_gt hS_pos) hnull

lemma CSimplex.nonneg_of_toL2_nonneg {k : ℕ} {h : CSimplex k}
    (hnn : 0 ≤ᵐ[μSimplex k] (toL2 h : (Fin k → ℝ) → ℝ)) :
    ∀ x : simplex k, 0 ≤ h x := by
  intro x
  by_contra hneg
  push Not at hneg
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp h.continuous.continuousAt (|h x| / 2)
    (half_pos (abs_pos.mpr (ne_of_lt hneg)))
  let ε : ℝ := min (1 / 2) (δ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ_pos)
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_ltδ : ε < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let S : Set (Fin k → ℝ) := ((1 - ε) • x.1) +ᵥ (ε • simplex k)
  have hS_sub : S ⊆ simplex k := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change ((1 - ε) • x.1 + ε • v) ∈ simplex k
    refine ⟨fun i => add_nonneg (mul_nonneg (by linarith) (x.2.1 i)) (mul_nonneg (le_of_lt hε_pos) (hv.1 i)), ?_⟩
    have hsum : ∑ i : Fin k, ((1 - ε) * x.1 i + ε * v i) =
        (1 - ε) * ∑ i, x.1 i + ε * ∑ i, v i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change ∑ i : Fin k, ((1 - ε) * x.1 i + ε * v i) ≤ 1
    rw [hsum]; nlinarith [x.2.2, hv.2]
  have hS_pos : 0 < volume S := by
    simp only [S, measure_vadd, Measure.addHaar_smul]
    have hfin : Module.finrank ℝ (Fin k → ℝ) = k := by simp
    rw [hfin, abs_of_pos (pow_pos hε_pos k)]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hε_pos k)).ne' (ne_of_gt (volume_simplex_pos k))
  have hS_meas : MeasurableSet S := by
    have hS_eq : S = (fun v => (1 - ε) • x.1 + ε • v) '' simplex k := by
      ext y; simp only [S, Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image, vadd_eq_add]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, rfl⟩; exact ⟨ε • v, ⟨v, hv, rfl⟩, rfl⟩
    rw [hS_eq]
    exact ((simplex_isCompact k).image (continuous_const.add (continuous_const_smul ε))).isClosed.measurableSet
  have hS_neg : ∀ y ∈ S, extSimplex h y < 0 := by
    rintro y ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hy_mem : ((1 - ε) • x.1 + ε • v) ∈ simplex k := hS_sub ⟨ε • v, ⟨v, hv, rfl⟩, rfl⟩
    change extSimplex h ((1 - ε) • x.1 + ε • v) < 0
    rw [extSimplex_of_mem h hy_mem]
    have hdist : dist (⟨(1 - ε) • x.1 + ε • v, hy_mem⟩ : simplex k) x < δ := by
      change dist ((1 - ε) • x.1 + ε • v) x.1 < δ
      rw [dist_eq_norm]
      have hsub : (1 - ε) • x.1 + ε • v - x.1 = ε • (v - x.1) := by ext i; simp; ring
      rw [hsub, norm_smul, Real.norm_of_nonneg (le_of_lt hε_pos)]
      have hnorm_le1 : ‖v - x.1‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        have hv_c := simplex_subset_unitCube k hv i (Set.mem_univ i)
        have hx_c := simplex_subset_unitCube k x.2 i (Set.mem_univ i)
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [hv_c.1, hv_c.2, hx_c.1, hx_c.2]
      nlinarith
    have hclose := hδ hdist
    rw [Real.dist_eq, abs_lt, abs_of_neg hneg] at hclose
    linarith [hclose.2]
  have hcontra : ∀ᵐ y ∂(volume.restrict S), False := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hS_sub (hnn.and (toL2_ae_eq h))
    filter_upwards [h1, ae_restrict_mem hS_meas] with y ⟨hy_nn, hy_eq⟩ hyS
    have hge0 : (0 : ℝ) ≤ extSimplex h y := by
      have : (0 : ℝ) ≤ (toL2 h : (Fin k → ℝ) → ℝ) y := hy_nn
      rwa [hy_eq] at this
    linarith [hS_neg y hyS]
  have hnull : volume S = 0 := by
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hcontra
  exact (ne_of_gt hS_pos) hnull

/-- The `ℓ¹` distance on `ℝ^m`. -/
def l1Dist {m : ℕ} (x x' : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, |x i - x' i|

lemma l1Dist_nonneg {m : ℕ} (x x' : Fin m → ℝ) : 0 ≤ l1Dist x x' :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma l1Dist_le_mul_dist {m : ℕ} (x x' : Fin m → ℝ) :
    l1Dist x x' ≤ (m : ℝ) * dist x x' := by
  calc l1Dist x x' = ∑ i : Fin m, |x i - x' i| := rfl
    _ ≤ ∑ _i : Fin m, dist x x' :=
        Finset.sum_le_sum fun i _ => by
          rw [← Real.dist_eq]; exact dist_le_pi_dist x x' i
    _ = (m : ℝ) * dist x x' := by simp

lemma l1Dist_update_le {m : ℕ} (x x' : Fin m → ℝ) (i : Fin m) (s : ℝ) :
    l1Dist (Function.update x i s) (Function.update x' i s) ≤ l1Dist x x' := by
  unfold l1Dist
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- General Bochner `L²` Cauchy–Schwarz inequality on any measure space. -/
lemma bochner_L2_cauchy_schwarz {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ}
    (hu2 : Integrable (fun a => (u a) ^ 2) μ)
    (hv2 : Integrable (fun a => (v a) ^ 2) μ)
    (huv : Integrable (fun a => u a * v a) μ) :
    |∫ a, u a * v a ∂μ| ≤ Real.sqrt (∫ a, (u a) ^ 2 ∂μ) * Real.sqrt (∫ a, (v a) ^ 2 ∂μ) := by
  have hA : 0 ≤ ∫ a, (u a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ ∫ a, (v a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ a, (u a) ^ 2 ∂μ) - 2 * t * (∫ a, u a * v a ∂μ) + (∫ a, (v a) ^ 2 ∂μ) := by
    intro t
    have hnn : 0 ≤ ∫ a, (t * u a - v a) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun a => (t * u a - v a) ^ 2) =
        fun a => (t ^ 2 * (u a) ^ 2 - 2 * t * (u a * v a)) + (v a) ^ 2 := by ext a; ring
    have hsub : Integrable (fun a => t ^ 2 * (u a) ^ 2 - 2 * t * (u a * v a)) μ :=
      (hu2.const_mul (t ^ 2)).sub (huv.const_mul (2 * t))
    rw [hexp, integral_add hsub hv2, integral_sub (hu2.const_mul _) (huv.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hsq : (∫ a, u a * v a ∂μ) ^ 2 ≤ (∫ a, (u a) ^ 2 ∂μ) * (∫ a, (v a) ^ 2 ∂μ) := by
    by_cases hA0 : ∫ a, (u a) ^ 2 ∂μ = 0
    · by_contra hgt
      push Not at hgt
      have hne : ∫ a, u a * v a ∂μ ≠ 0 := fun h0 => by rw [h0, zero_pow two_ne_zero, hA0, zero_mul] at hgt; exact lt_irrefl 0 hgt
      have hq := hquad (((∫ a, (v a) ^ 2 ∂μ) + 1) / (2 * ∫ a, u a * v a ∂μ))
      rw [hA0, mul_zero, zero_sub] at hq
      have hcancel : 2 * (((∫ a, (v a) ^ 2 ∂μ) + 1) / (2 * ∫ a, u a * v a ∂μ)) * ∫ a, u a * v a ∂μ =
          (∫ a, (v a) ^ 2 ∂μ) + 1 := by field_simp [hne]
      linarith
    · have hA_pos : 0 < ∫ a, (u a) ^ 2 ∂μ := lt_of_le_of_ne hA (Ne.symm hA0)
      have hq := hquad ((∫ a, u a * v a ∂μ) / (∫ a, (u a) ^ 2 ∂μ))
      have hsimp : ((∫ a, u a * v a ∂μ) / (∫ a, (u a) ^ 2 ∂μ)) ^ 2 * (∫ a, (u a) ^ 2 ∂μ) -
          2 * ((∫ a, u a * v a ∂μ) / (∫ a, (u a) ^ 2 ∂μ)) * (∫ a, u a * v a ∂μ) =
          -(∫ a, u a * v a ∂μ) ^ 2 / (∫ a, (u a) ^ 2 ∂μ) := by field_simp [ne_of_gt hA_pos]; ring
      rw [hsimp, neg_div] at hq
      have h1 : (∫ a, u a * v a ∂μ) ^ 2 / (∫ a, (u a) ^ 2 ∂μ) ≤ ∫ a, (v a) ^ 2 ∂μ := by linarith
      rw [mul_comm]
      exact (div_le_iff₀ hA_pos).mp h1
  calc |∫ a, u a * v a ∂μ|
      = Real.sqrt ((∫ a, u a * v a ∂μ) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∫ a, (u a) ^ 2 ∂μ) * (∫ a, (v a) ^ 2 ∂μ)) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∫ a, (u a) ^ 2 ∂μ) * Real.sqrt (∫ a, (v a) ^ 2 ∂μ) := Real.sqrt_mul hA _

/-! ### Word Trajectories `wordPt`, `wordMask`, `wordRaw`, and `ℓ¹` Mask-Difference Bound -/

/-- Final point `x^{(N)}(x, s)` obtained by sequentially replacing coordinates along word `w`. -/
def wordPt {n : ℕ} : {N : ℕ} → Word n N → (Fin (n + 1) → ℝ) → (Fin N → ℝ) → (Fin (n + 1) → ℝ)
  | 0, _, x, _ => x
  | _ + 1, w, x, s => wordPt (fun t => w t.succ) (Function.update x (w 0) (s 0)) (fun t => s t.succ)

/-- Path admissibility predicate `Φ_w(x, s) = ∏_{t=1}^N 1_{Δ_{n+1}}(x^{(t)}(x, s))`. -/
def wordMask {n : ℕ} : {N : ℕ} → Word n N → (Fin (n + 1) → ℝ) → (Fin N → ℝ) → Prop
  | 0, _, _, _ => True
  | _ + 1, w, x, s =>
      Function.update x (w 0) (s 0) ∈ simplex (n + 1) ∧
      wordMask (fun t => w t.succ) (Function.update x (w 0) (s 0)) (fun t => s t.succ)

/-- Raw word integral `(W_w f)(x) = ∫_{[0,1]^N} f(x^{(N)}(x, s)) Φ_w(x, s) ds`. -/
noncomputable def wordRaw {n N : ℕ} (w : Word n N) (f : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  ∫ s : Fin N → ℝ, if wordMask w x s then f (wordPt w x s) else 0

lemma wordMask_imp_unitCube {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (x : Fin (n + 1) → ℝ) (s : Fin N → ℝ),
      wordMask w x s → s ∈ unitCube N
  | 0, _, _, _, _ => fun t _ => Fin.elim0 t
  | _ + 1, w, x, s, ⟨hmem, hrest⟩ => by
    intro t _
    refine Fin.cases ?_ ?_ t
    · have hc := simplex_subset_unitCube (n + 1) hmem (w 0) (Set.mem_univ _)
      simpa [Function.update] using hc
    · intro t'
      exact wordMask_imp_unitCube (fun r => w r.succ) (Function.update x (w 0) (s 0))
        (fun r => s r.succ) hrest t' (Set.mem_univ t')

lemma continuous_update_coord {m : ℕ} (i : Fin m) :
    Continuous (fun p : (Fin m → ℝ) × ℝ => Function.update p.1 i p.2) := by
  refine continuous_pi fun j => ?_
  by_cases hj : j = i
  · subst hj
    convert continuous_snd using 1
    ext p; simp
  · convert (continuous_apply j).comp continuous_fst using 1
    ext p; simp [hj]

lemma wordPt_continuous {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N),
      Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin N → ℝ) => wordPt w p.1 p.2)
  | 0, _ => continuous_fst
  | m + 1, w => by
    have hstep : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        (Function.update p.1 (w 0) (p.2 0), fun t : Fin m => p.2 t.succ)) := by
      refine Continuous.prodMk ?_ (continuous_pi fun t : Fin m => (continuous_apply t.succ).comp continuous_snd)
      exact (continuous_update_coord (w 0)).comp
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
    exact (wordPt_continuous (fun t => w t.succ)).comp hstep

lemma wordMask_isClosed_prod {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N),
      IsClosed {p : (Fin (n + 1) → ℝ) × (Fin N → ℝ) | wordMask w p.1 p.2}
  | 0, _ => by simp [wordMask]
  | m + 1, w => by
    have hupd : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        Function.update p.1 (w 0) (p.2 0)) :=
      (continuous_update_coord (w 0)).comp
        (continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd))
    have h1 : IsClosed {p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        Function.update p.1 (w 0) (p.2 0) ∈ simplex (n + 1)} :=
      (simplex_isClosed (n + 1)).preimage hupd
    have hstep : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
        (Function.update p.1 (w 0) (p.2 0), fun t : Fin m => p.2 t.succ)) :=
      hupd.prodMk (continuous_pi fun t : Fin m => (continuous_apply t.succ).comp continuous_snd)
    have h2 : IsClosed {p : (Fin (n + 1) → ℝ) × (Fin (m + 1) → ℝ) |
        wordMask (fun t => w t.succ) (Function.update p.1 (w 0) (p.2 0)) (fun t => p.2 t.succ)} :=
      (wordMask_isClosed_prod (fun t => w t.succ)).preimage hstep
    exact h1.inter h2

lemma wordMask_measurableSet {n N : ℕ} (w : Word n N) (x : Fin (n + 1) → ℝ) :
    MeasurableSet {s : Fin N → ℝ | wordMask w x s} :=
  ((wordMask_isClosed_prod w).preimage (continuous_const.prodMk continuous_id)).measurableSet

/-- Indicator of `[0, a]` vs `[0, b]` in `L¹(ℝ)` has integral `|a - b|`. -/
lemma integral_abs_sub_Icc_zero {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ s : ℝ, |(if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) -
      (if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)| = |a - b| := by
  have hle_case : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      ∫ s : ℝ, |(if s ∈ Icc (0 : ℝ) u then (1 : ℝ) else 0) -
        (if s ∈ Icc (0 : ℝ) v then (1 : ℝ) else 0)| = v - u := by
    intro u v hu huv
    have heq : (fun s : ℝ => |(if s ∈ Icc (0 : ℝ) u then (1 : ℝ) else 0) -
        (if s ∈ Icc (0 : ℝ) v then (1 : ℝ) else 0)|) = (Ioc u v).indicator (fun _ => (1 : ℝ)) := by
      ext s
      by_cases hsu : s ∈ Icc (0 : ℝ) u
      · have hsv : s ∈ Icc (0 : ℝ) v := ⟨hsu.1, le_trans hsu.2 huv⟩
        have hnot : s ∉ Ioc u v := fun h => not_lt_of_ge hsu.2 h.1
        simp [hsu, hsv, hnot]
      · by_cases hsv : s ∈ Icc (0 : ℝ) v
        · have hgt : u < s := lt_of_not_ge fun hle => hsu ⟨hsv.1, hle⟩
          have hmem : s ∈ Ioc u v := ⟨hgt, hsv.2⟩
          simp [hsu, hsv, hmem]
        · have hnot : s ∉ Ioc u v := fun h => hsv ⟨le_trans hu (le_of_lt h.1), h.2⟩
          simp [hsu, hsv, hnot]
    rw [heq, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  rcases le_total a b with hab | hba
  · rw [hle_case ha hab, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
  · have hsym : (fun s : ℝ => |(if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) -
        (if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)|) =
      fun s => |(if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0) -
        (if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0)| := by ext s; exact abs_sub_comm _ _
    rw [hsym, hle_case hb hba, abs_of_nonneg (sub_nonneg.mpr hba)]

/-- **Core `ℓ¹` Mask-Difference Measure Bound (Paper I Step 4(iv) & Compactness):**
For any word `w` of length `N` and any `x, x' ∈ Δ_{n+1}`:
`∫ |Φ_w(x, s) - Φ_w(x', s)| ds ≤ N * ‖x - x'‖₁`. -/
theorem wordMask_l1_diff_le {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) {x x' : Fin (n + 1) → ℝ},
      x ∈ simplex (n + 1) → x' ∈ simplex (n + 1) →
      ∫ s : Fin N → ℝ, |(if wordMask w x s then (1 : ℝ) else 0) -
        (if wordMask w x' s then (1 : ℝ) else 0)| ≤ (N : ℝ) * l1Dist x x'
  | 0, _, x, x', _, _ => by
    simp [wordMask]
  | N + 1, w, x, x', hx, hx' => by
    classical
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (0 : Fin (N + 1))
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (N + 1))).symm
    let i := w 0
    let w' : Word n N := fun t => w t.succ
    let Φ : (Fin (n + 1) → ℝ) → (Fin (N + 1) → ℝ) → ℝ := fun y s => if wordMask w y s then 1 else 0
    have hΦ_int : ∀ y, Integrable (Φ y) volume := fun y => by
      have heq : Φ y = {s : Fin (N + 1) → ℝ | wordMask w y s}.indicator (fun _ => (1 : ℝ)) := by
        ext s; by_cases hm : wordMask w y s <;> simp [Φ, hm]
      rw [heq]
      have hfin : volume {s : Fin (N + 1) → ℝ | wordMask w y s} < ∞ :=
        lt_of_le_of_lt (measure_mono fun s hs => wordMask_imp_unitCube w y s hs)
          (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      exact (integrableOn_const (ne_of_lt hfin)).integrable_indicator (wordMask_measurableSet w y)
    have hdiff_int : Integrable (fun s : Fin (N + 1) → ℝ => |Φ x s - Φ x' s|) volume :=
      ((hΦ_int x).sub (hΦ_int x')).norm
    have hdiff_prod : Integrable (fun p : ℝ × (Fin N → ℝ) => |Φ x (e.symm p) - Φ x' (e.symm p)|)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hdiff_int
    rw [← hmp_symm.integral_comp' (g := fun s => |Φ x s - Φ x' s|), Measure.volume_eq_prod,
      integral_prod _ hdiff_prod]
    let u : ℝ → Fin (n + 1) → ℝ := fun s₀ => Function.update x i s₀
    let u' : ℝ → Fin (n + 1) → ℝ := fun s₀ => Function.update x' i s₀
    let I0 : ℝ → ℝ := fun s₀ => if u s₀ ∈ simplex (n + 1) then 1 else 0
    let I0' : ℝ → ℝ := fun s₀ => if u' s₀ ∈ simplex (n + 1) then 1 else 0
    -- Show `u s₀ ∈ Δ_{n+1} ↔ s₀ ∈ [0, a]` with `a = 1 - ∑_{j ≠ i} x_j`
    let a : ℝ := 1 - ∑ j : Fin n, x (i.succAbove j)
    let b : ℝ := 1 - ∑ j : Fin n, x' (i.succAbove j)
    have ha0 : 0 ≤ a := by
      simp only [a]
      have hsum : ∑ j : Fin n, x (i.succAbove j) ≤ ∑ k : Fin (n + 1), x k := by
        rw [Fin.sum_univ_succAbove x i]; linarith [hx.1 i]
      linarith [hx.2]
    have hb0 : 0 ≤ b := by
      simp only [b]
      have hsum : ∑ j : Fin n, x' (i.succAbove j) ≤ ∑ k : Fin (n + 1), x' k := by
        rw [Fin.sum_univ_succAbove x' i]; linarith [hx'.1 i]
      linarith [hx'.2]
    have hu_iff : ∀ s₀ : ℝ, u s₀ ∈ simplex (n + 1) ↔ s₀ ∈ Icc (0 : ℝ) a := by
      intro s₀
      have heq_ins : u s₀ = i.insertNth s₀ (fun j => x (i.succAbove j)) := by
        ext k; refine i.succAboveCases ?_ ?_ k
        · simp [u]
        · intro r; simp [u, Fin.succAbove_ne]
      rw [heq_ins, mem_simplex_insertNth]
      have hy : (fun j : Fin n => x (i.succAbove j)) ∈ simplex n := by
        refine ⟨fun j => hx.1 _, ?_⟩
        have := Fin.sum_univ_succAbove x i; linarith [hx.1 i, hx.2]
      simp [hy, a]
    have hu'_iff : ∀ s₀ : ℝ, u' s₀ ∈ simplex (n + 1) ↔ s₀ ∈ Icc (0 : ℝ) b := by
      intro s₀
      have heq_ins : u' s₀ = i.insertNth s₀ (fun j => x' (i.succAbove j)) := by
        ext k; refine i.succAboveCases ?_ ?_ k
        · simp [u']
        · intro r; simp [u', Fin.succAbove_ne]
      rw [heq_ins, mem_simplex_insertNth]
      have hy : (fun j : Fin n => x' (i.succAbove j)) ∈ simplex n := by
        refine ⟨fun j => hx'.1 _, ?_⟩
        have := Fin.sum_univ_succAbove x' i; linarith [hx'.1 i, hx'.2]
      simp [hy, b]
    have hab_le : |a - b| ≤ l1Dist x x' := by
      have hdiff : a - b = ∑ j : Fin n, (x' (i.succAbove j) - x (i.succAbove j)) := by
        simp only [a, b, Finset.sum_sub_distrib]; ring
      rw [hdiff]
      calc |∑ j : Fin n, (x' (i.succAbove j) - x (i.succAbove j))|
          ≤ ∑ j : Fin n, |x' (i.succAbove j) - x (i.succAbove j)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : Fin n, |x (i.succAbove j) - x' (i.succAbove j)| :=
            Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
        _ ≤ ∑ k : Fin (n + 1), |x k - x' k| := by
            rw [Fin.sum_univ_succAbove (fun k => |x k - x' k|) i]; linarith [abs_nonneg (x i - x' i)]
    let dom : ℝ → ℝ := fun s₀ =>
      |I0 s₀ - I0' s₀| + (Icc (0 : ℝ) 1).indicator (fun _ => (N : ℝ) * l1Dist x x') s₀
    have hI0_eq : I0 = (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) := by
      ext s₀; by_cases h : s₀ ∈ Icc (0 : ℝ) a
      · rw [Set.indicator_of_mem h]; simp only [I0, hu_iff, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem h]; simp only [I0, hu_iff, h, ↓reduceIte]
    have hI0'_eq : I0' = (Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) := by
      ext s₀; by_cases h : s₀ ∈ Icc (0 : ℝ) b
      · rw [Set.indicator_of_mem h]; simp only [I0', hu'_iff, h, ↓reduceIte]
      · rw [Set.indicator_of_notMem h]; simp only [I0', hu'_iff, h, ↓reduceIte]
    have hdom_int : Integrable dom volume := by
      have h1 : Integrable (fun s₀ => |I0 s₀ - I0' s₀|) volume :=
        (((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) a) (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc).sub
          ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) b) (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc)).norm |> fun h => by
          simpa only [← hI0_eq, ← hI0'_eq, Pi.sub_apply, Real.norm_eq_abs] using h
      have h2 : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => (N : ℝ) * l1Dist x x')) volume :=
        (integrableOn_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := (N : ℝ) * l1Dist x x') (by simp)).integrable_indicator measurableSet_Icc
      exact h1.add h2
    have hinner_le : ∀ s₀ : ℝ,
        (∫ s' : Fin N → ℝ, |Φ x (e.symm (s₀, s')) - Φ x' (e.symm (s₀, s'))|) ≤ dom s₀ := by
      intro s₀
      have he0 : ∀ s' : Fin N → ℝ, (e.symm (s₀, s')) 0 = s₀ := fun s' =>
        Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s'
      have hes : ∀ s' : Fin N → ℝ, (fun t : Fin N => (e.symm (s₀, s')) t.succ) = s' := fun s' => by
        ext t; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s' t
      have hpt : ∀ s' : Fin N → ℝ,
          |Φ x (e.symm (s₀, s')) - Φ x' (e.symm (s₀, s'))| =
            |I0 s₀ * (if wordMask w' (u s₀) s' then (1 : ℝ) else 0) -
             I0' s₀ * (if wordMask w' (u' s₀) s' then (1 : ℝ) else 0)| := fun s' => by
        simp only [Φ, wordMask, he0, hes, u, u', i, w', I0, I0']
        by_cases h1 : Function.update x (w 0) s₀ ∈ simplex (n + 1) <;>
        by_cases h2 : wordMask (fun t => w t.succ) (Function.update x (w 0) s₀) s' <;>
        by_cases h3 : Function.update x' (w 0) s₀ ∈ simplex (n + 1) <;>
        by_cases h4 : wordMask (fun t => w t.succ) (Function.update x' (w 0) s₀) s' <;>
        simp [h1, h2, h3, h4]
      simp_rw [hpt]
      by_cases hboth : u s₀ ∈ simplex (n + 1) ∧ u' s₀ ∈ simplex (n + 1)
      · have hs0_cube : s₀ ∈ Icc (0 : ℝ) 1 := by
          have := simplex_subset_unitCube (n + 1) hboth.1 i (Set.mem_univ i)
          simpa [u] using this
        have hI_both : I0 s₀ = 1 ∧ I0' s₀ = 1 := by simp [I0, I0', hboth.1, hboth.2]
        simp only [hI_both.1, hI_both.2, one_mul, dom, sub_self, abs_zero, zero_add,
          Set.indicator_of_mem hs0_cube]
        calc ∫ s' : Fin N → ℝ, |(if wordMask w' (u s₀) s' then (1 : ℝ) else 0) -
                (if wordMask w' (u' s₀) s' then (1 : ℝ) else 0)|
            ≤ (N : ℝ) * l1Dist (u s₀) (u' s₀) := wordMask_l1_diff_le w' hboth.1 hboth.2
          _ ≤ (N : ℝ) * l1Dist x x' :=
              mul_le_mul_of_nonneg_left (l1Dist_update_le x x' i s₀) (Nat.cast_nonneg N)
      · have hzero_or : ∀ s' : Fin N → ℝ,
            |I0 s₀ * (if wordMask w' (u s₀) s' then (1 : ℝ) else 0) -
             I0' s₀ * (if wordMask w' (u' s₀) s' then (1 : ℝ) else 0)| ≤
            |I0 s₀ - I0' s₀| * (unitCube N).indicator (fun _ => (1 : ℝ)) s' := by
          intro s'
          by_cases h1 : u s₀ ∈ simplex (n + 1)
          · have h2 : u' s₀ ∉ simplex (n + 1) := fun h => hboth ⟨h1, h⟩
            simp only [I0, I0', h1, h2, ↓reduceIte, one_mul, zero_mul, sub_zero, abs_one]
            by_cases hm : wordMask w' (u s₀) s'
            · simp [hm, wordMask_imp_unitCube w' (u s₀) s' hm]
            · simp only [hm, ↓reduceIte, abs_zero]
              by_cases hc : s' ∈ unitCube N <;> simp [hc]
          · by_cases h2 : u' s₀ ∈ simplex (n + 1)
            · simp only [I0, I0', h1, h2, ↓reduceIte, zero_mul, one_mul, zero_sub, abs_neg, abs_one]
              by_cases hm : wordMask w' (u' s₀) s'
              · simp [hm, wordMask_imp_unitCube w' (u' s₀) s' hm]
              · simp only [hm, ↓reduceIte, abs_zero]
                by_cases hc : s' ∈ unitCube N <;> simp [hc]
            · simp [I0, I0', h1, h2]
        have hcube_int : Integrable (fun s' : Fin N → ℝ =>
            |I0 s₀ - I0' s₀| * (unitCube N).indicator (fun _ => (1 : ℝ)) s') volume := by
          have hmeas : MeasurableSet (unitCube N) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
          exact ((integrableOn_const (by rw [volume_unitCube]; simp)).integrable_indicator hmeas).const_mul _
        have hmeas_lhs : Integrable (fun s' : Fin N → ℝ =>
            |I0 s₀ * (if wordMask w' (u s₀) s' then (1 : ℝ) else 0) -
             I0' s₀ * (if wordMask w' (u' s₀) s' then (1 : ℝ) else 0)|) volume := by
          have h1 : Integrable (fun s' : Fin N → ℝ => if wordMask w' (u s₀) s' then (1 : ℝ) else 0) volume := by
            have heq : (fun s' => if wordMask w' (u s₀) s' then (1 : ℝ) else 0) =
                {s' | wordMask w' (u s₀) s'}.indicator (fun _ => (1 : ℝ)) := by
              ext s'; by_cases hm : wordMask w' (u s₀) s' <;> simp [hm]
            rw [heq]
            have hfin : volume {s' : Fin N → ℝ | wordMask w' (u s₀) s'} < ∞ :=
              lt_of_le_of_lt (measure_mono fun s' hs' => wordMask_imp_unitCube w' (u s₀) s' hs')
                (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
            exact (integrableOn_const (ne_of_lt hfin)).integrable_indicator (wordMask_measurableSet w' (u s₀))
          have h2 : Integrable (fun s' : Fin N → ℝ => if wordMask w' (u' s₀) s' then (1 : ℝ) else 0) volume := by
            have heq : (fun s' => if wordMask w' (u' s₀) s' then (1 : ℝ) else 0) =
                {s' | wordMask w' (u' s₀) s'}.indicator (fun _ => (1 : ℝ)) := by
              ext s'; by_cases hm : wordMask w' (u' s₀) s' <;> simp [hm]
            rw [heq]
            have hfin : volume {s' : Fin N → ℝ | wordMask w' (u' s₀) s'} < ∞ :=
              lt_of_le_of_lt (measure_mono fun s' hs' => wordMask_imp_unitCube w' (u' s₀) s' hs')
                (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
            exact (integrableOn_const (ne_of_lt hfin)).integrable_indicator (wordMask_measurableSet w' (u' s₀))
          exact ((h1.const_mul (I0 s₀)).sub (h2.const_mul (I0' s₀))).norm
        have hle1 := integral_mono hmeas_lhs hcube_int hzero_or
        rw [integral_const_mul,
          integral_indicator (show MeasurableSet (unitCube N) from MeasurableSet.univ_pi fun _ => measurableSet_Icc),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_unitCube,
          ENNReal.toReal_one, mul_one] at hle1
        have hnn2 : 0 ≤ (Icc (0 : ℝ) 1).indicator (fun _ => (N : ℝ) * l1Dist x x') s₀ := by
          by_cases hc : s₀ ∈ Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hc]; exact mul_nonneg (Nat.cast_nonneg N) (l1Dist_nonneg x x')
          · rw [Set.indicator_of_notMem hc]
        simp only [dom]; linarith
    have hdom_eval : ∫ s₀ : ℝ, dom s₀ = |a - b| + (N : ℝ) * l1Dist x x' := by
      have h1 : Integrable (fun s₀ => |I0 s₀ - I0' s₀|) volume :=
        (((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) a) (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc).sub
          ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) b) (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc)).norm |> fun h => by
          simpa only [← hI0_eq, ← hI0'_eq, Pi.sub_apply, Real.norm_eq_abs] using h
      have h2 : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => (N : ℝ) * l1Dist x x')) volume :=
        (integrableOn_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := (N : ℝ) * l1Dist x x') (by simp)).integrable_indicator measurableSet_Icc
      change ∫ s₀ : ℝ, (|I0 s₀ - I0' s₀| + (Icc (0 : ℝ) 1).indicator (fun _ => (N : ℝ) * l1Dist x x') s₀) = _
      rw [integral_add h1 h2, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
      congr 1
      have heq_I : (fun s₀ : ℝ => |I0 s₀ - I0' s₀|) =
          fun s₀ => |(if s₀ ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) -
            (if s₀ ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)| := by
        ext s₀; simp only [I0, I0', hu_iff, hu'_iff]
      rw [heq_I, integral_abs_sub_Icc_zero ha0 hb0]
    calc ∫ s₀ : ℝ, ∫ s' : Fin N → ℝ, |Φ x (e.symm (s₀, s')) - Φ x' (e.symm (s₀, s'))|
        ≤ ∫ s₀ : ℝ, dom s₀ := integral_mono hdiff_prod.integral_prod_left hdom_int hinner_le
      _ = |a - b| + (N : ℝ) * l1Dist x x' := hdom_eval
      _ ≤ l1Dist x x' + (N : ℝ) * l1Dist x x' := add_le_add hab_le le_rfl
      _ = ((N + 1 : ℕ) : ℝ) * l1Dist x x' := by push_cast; ring

/-! ### Complete-Word `L² → C(Δ_k)` Continuity and Arzelà–Ascoli Compactness -/

lemma wordPt_eq_of_not_mem {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (x : Fin (n + 1) → ℝ) (s : Fin N → ℝ) (j : Fin (n + 1)),
      (∀ t : Fin N, w t ≠ j) → wordPt w x s j = x j
  | 0, _, _, _, _, _ => rfl
  | _ + 1, w, x, s, j, hnot => by
    simp only [wordPt]
    rw [wordPt_eq_of_not_mem (fun t => w t.succ) _ _ j (fun t => hnot t.succ)]
    simp [Function.update, (hnot 0).symm]

/-- Last index `ℓ_j ∈ Fin N` where coordinate `j` appears in a complete word `w`. -/
def lastIdx {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) (j : Fin (n + 1)) : Fin N :=
  (Finset.univ.filter fun t : Fin N => w t = j).max'
    (by obtain ⟨t, ht⟩ := hw j; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)

lemma lastIdx_spec {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) (j : Fin (n + 1)) :
    w (lastIdx w hw j) = j := by
  unfold lastIdx
  exact (Finset.mem_filter.mp (Finset.max'_mem (Finset.univ.filter fun t : Fin N => w t = j) _)).2

lemma lastIdx_injective {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) :
    Function.Injective (lastIdx w hw) := by
  intro j₁ j₂ h
  have := congrArg w h
  rwa [lastIdx_spec w hw j₁, lastIdx_spec w hw j₂] at this

lemma wordPt_eq_lastIdx {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (x : Fin (n + 1) → ℝ) (s : Fin N → ℝ) (j : Fin (n + 1))
      (hj : ∃ t : Fin N, w t = j),
      wordPt w x s j = s ((Finset.univ.filter fun t : Fin N => w t = j).max'
        (by obtain ⟨t, ht⟩ := hj; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩))
  | 0, _, _, _, _, ⟨t, _⟩ => Fin.elim0 t
  | N + 1, w, x, s, j, hj => by
    simp only [wordPt]
    by_cases htail : ∃ t : Fin N, w t.succ = j
    · rw [wordPt_eq_lastIdx (fun t => w t.succ) _ _ j htail]
      congr 1
      let A := Finset.univ.filter fun t : Fin (N + 1) => w t = j
      let B := Finset.univ.filter fun t : Fin N => w t.succ = j
      have hA_ne : A.Nonempty := by obtain ⟨t, ht⟩ := hj; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      have hB_ne : B.Nonempty := by obtain ⟨t, ht⟩ := htail; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
      refine le_antisymm ?_ ?_
      · exact Finset.le_max' A (B.max' hB_ne).succ
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.max'_mem B hB_ne)).2⟩)
      · refine Finset.max'_le A hA_ne _ fun t ht => ?_
        have hwt : w t = j := (Finset.mem_filter.mp ht).2
        revert hwt
        refine Fin.cases (fun _ => Fin.zero_le _) (fun r hwr => ?_) t
        have hr : r ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hwr⟩
        exact Fin.succ_le_succ_iff.mpr (Finset.le_max' B r hr)
    · push Not at htail
      rw [wordPt_eq_of_not_mem (fun t => w t.succ) _ _ j htail]
      obtain ⟨t₀, ht₀⟩ := hj
      have hw0 : w 0 = j := by
        revert ht₀
        refine Fin.cases (fun h => h) (fun r hr => absurd hr (htail r)) t₀
      have hmax0 : (Finset.univ.filter fun t : Fin (N + 1) => w t = j).max'
          (by exact ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ t₀, ht₀⟩⟩) = 0 := by
        refine le_antisymm (Finset.max'_le _ _ 0 fun t ht => ?_) (Fin.zero_le _)
        have hwt : w t = j := (Finset.mem_filter.mp ht).2
        revert hwt
        refine Fin.cases (fun _ => le_rfl) (fun r hwr => absurd hwr (htail r)) t
      rw [hmax0, hw0]
      simp [Function.update]

lemma wordPt_complete_eq_lastIdx {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w)
    (x : Fin (n + 1) → ℝ) (s : Fin N → ℝ) (j : Fin (n + 1)) :
    wordPt w x s j = s (lastIdx w hw j) :=
  wordPt_eq_lastIdx w x s j (hw j)

/-- Pullback `L²`-isometry for complete words:
`∫_{s ∈ [0,1]^N} (onSimplex f (wordPt w 0 s))² ds = ‖f‖²`. -/
lemma complete_word_L2_pullback {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w)
    (f : L2Simplex (n + 1)) :
    Integrable (fun s : Fin N → ℝ => (unitCube N).indicator
        (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s) volume ∧
    ∫ s : Fin N → ℝ, (unitCube N).indicator
        (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s = ‖f‖ ^ 2 := by
  let S : Finset (Fin N) := Finset.univ.image (lastIdx w hw)
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun t : Fin N => t ∈ S)
  have hmpS : MeasurePreserving eS volume volume := volume_preserving_piEquivPiSubtypeProd_finset S
  let e_idx : Fin (n + 1) ≃ {t : Fin N // t ∈ S} :=
    Equiv.ofBijective (fun j => ⟨lastIdx w hw j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun a b h => lastIdx_injective w hw (congrArg Subtype.val h),
       fun ⟨t, ht⟩ => by
         obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
         exact ⟨j, rfl⟩⟩
  let eL : ({t : Fin N // t ∈ S} → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx.symm
  have hmpL : MeasurePreserving eL volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx.symm
  let cubeS : Set ({t : Fin N // t ∈ S} → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  let cubeSc : Set ({t : Fin N // t ∉ S} → ℝ) := Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)
  have hcubeSc_meas : MeasurableSet cubeSc := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hcubeSc_vol : volume cubeSc = 1 := by
    change Measure.pi (fun _ => (volume : Measure ℝ)) (Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)) = 1
    rw [Measure.pi_pi]; simp
  have hword_eL : ∀ s : Fin N → ℝ, wordPt w 0 s = eL (eS s).1 := by
    intro s; ext j
    rw [wordPt_complete_eq_lastIdx w hw 0 s j]
    change s (lastIdx w hw j) = Equiv.piCongrLeft (fun _ => ℝ) e_idx.symm (eS s).1 j
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e_idx.symm (eS s).1 (e_idx j)
    rw [e_idx.symm_apply_apply] at h1
    rw [h1]
    rfl
  have hprod_eq : ∀ p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ),
      (unitCube N).indicator (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) (eS.symm p) =
      (onSimplex (n + 1) f (eL p.1)) ^ 2 * cubeSc.indicator (fun _ => (1 : ℝ)) p.2 := by
    intro ⟨y, z⟩
    have hpt : wordPt w 0 (eS.symm (y, z)) = eL y := by
      rw [hword_eL]; simp
    have hmem_iff : eS.symm (y, z) ∈ unitCube N ↔ y ∈ cubeS ∧ z ∈ cubeSc := by
      constructor
      · intro h
        refine ⟨fun ⟨t, ht⟩ _ => ?_, fun ⟨t, ht⟩ _ => ?_⟩
        · have h1 := h t (Set.mem_univ t)
          simpa [eS, MeasurableEquiv.piEquivPiSubtypeProd, ht] using h1
        · have h1 := h t (Set.mem_univ t)
          simpa [eS, MeasurableEquiv.piEquivPiSubtypeProd, ht] using h1
      · rintro ⟨hy, hz⟩ t _
        by_cases ht : t ∈ S
        · simpa [eS, MeasurableEquiv.piEquivPiSubtypeProd, ht] using hy ⟨t, ht⟩ (Set.mem_univ _)
        · simpa [eS, MeasurableEquiv.piEquivPiSubtypeProd, ht] using hz ⟨t, ht⟩ (Set.mem_univ _)
    by_cases hz : z ∈ cubeSc
    · by_cases hy : y ∈ cubeS
      · have hmem : eS.symm (y, z) ∈ unitCube N := hmem_iff.mpr ⟨hy, hz⟩
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hz, mul_one, hpt]
      · have hnot : eS.symm (y, z) ∉ unitCube N := fun h => hy (hmem_iff.mp h).1
        have hnot_simp : eL y ∉ simplex (n + 1) := by
          intro hsm
          apply hy
          intro ⟨t, ht⟩ _
          have hsub := simplex_subset_unitCube (n + 1) hsm (e_idx.symm ⟨t, ht⟩) (Set.mem_univ _)
          simpa [eL, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft] using hsub
        simp only [Set.indicator_of_notMem hnot, Set.indicator_of_mem hz, mul_one, onSimplex,
          Set.indicator_of_notMem hnot_simp, sq, mul_zero]
    · have hnot : eS.symm (y, z) ∉ unitCube N := fun h => hz (hmem_iff.mp h).2
      simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, mul_zero]
  have hfL_int : Integrable (fun y : {t : Fin N // t ∈ S} → ℝ => (onSimplex (n + 1) f (eL y)) ^ 2) volume :=
    (hmpL.integrable_comp_emb eL.measurableEmbedding).mpr (L2Simplex.integrable_sq_onSimplex f)
  have hprod_int : Integrable (fun p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ) =>
      (onSimplex (n + 1) f (eL p.1)) ^ 2 * cubeSc.indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) :=
    hfL_int.mul_prod ((integrableOn_const (by rw [hcubeSc_vol]; simp)).integrable_indicator hcubeSc_meas)
  have hint_full : Integrable (fun s : Fin N → ℝ => (unitCube N).indicator
      (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s) volume := by
    rw [← hmpS.symm.integrable_comp_emb eS.symm.measurableEmbedding, Measure.volume_eq_prod]
    exact hprod_int.congr (Filter.Eventually.of_forall fun p => (hprod_eq p).symm)
  refine ⟨hint_full, ?_⟩
  rw [← hmpS.symm.integral_comp' (g := fun s => (unitCube N).indicator
      (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s), Measure.volume_eq_prod]
  have hcongr : ∫ p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ),
      (unitCube N).indicator (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) (eS.symm p) ∂(volume.prod volume) =
      ∫ p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ),
      (onSimplex (n + 1) f (eL p.1)) ^ 2 * cubeSc.indicator (fun _ => (1 : ℝ)) p.2 ∂(volume.prod volume) :=
    integral_congr_ae (Filter.Eventually.of_forall hprod_eq)
  rw [hcongr, integral_prod_mul (f := fun y : {t : Fin N // t ∈ S} → ℝ => (onSimplex (n + 1) f (eL y)) ^ 2)
      (g := fun z : {t : Fin N // t ∉ S} → ℝ => cubeSc.indicator (fun _ => (1 : ℝ)) z),
    integral_indicator hcubeSc_meas, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, hcubeSc_vol, ENNReal.toReal_one, mul_one,
    hmpL.integral_comp' (g := fun v => (onSimplex (n + 1) f v) ^ 2)]
  exact L2Simplex.I_func_eq_norm_sq f

lemma complete_word_L1_pullback {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w)
    (f : L2Simplex (n + 1)) :
    Integrable (fun s : Fin N → ℝ => (unitCube N).indicator
      (fun s => onSimplex (n + 1) f (wordPt w 0 s)) s) volume := by
  have hsq := (complete_word_L2_pullback w hw f).1
  let cubeN : Set (Fin N → ℝ) := unitCube N
  have hcube_meas : MeasurableSet cubeN := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have h1_int : Integrable (cubeN.indicator (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (by rw [volume_unitCube]; simp)).integrable_indicator hcube_meas
  -- Measurability of `s ↦ onSimplex f (wordPt w 0 s)` via `eS` + `eL`
  let S : Finset (Fin N) := Finset.univ.image (lastIdx w hw)
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun t : Fin N => t ∈ S)
  have hmpS : MeasurePreserving eS volume volume := volume_preserving_piEquivPiSubtypeProd_finset S
  let e_idx : Fin (n + 1) ≃ {t : Fin N // t ∈ S} :=
    Equiv.ofBijective (fun j => ⟨lastIdx w hw j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun a b h => lastIdx_injective w hw (congrArg Subtype.val h),
       fun ⟨t, ht⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact ⟨j, rfl⟩⟩
  let eL : ({t : Fin N // t ∈ S} → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx.symm
  have hmpL : MeasurePreserving eL volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx.symm
  have hmeas_g : AEStronglyMeasurable (fun s : Fin N → ℝ => onSimplex (n + 1) f (wordPt w 0 s)) volume := by
    have h1 : AEStronglyMeasurable (fun y : {t : Fin N // t ∈ S} → ℝ => onSimplex (n + 1) f (eL y)) volume :=
      (L2Simplex.integrable_onSimplex f).aestronglyMeasurable.comp_quasiMeasurePreserving hmpL.quasiMeasurePreserving
    have h2 : AEStronglyMeasurable (fun p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ) =>
        onSimplex (n + 1) f (eL p.1)) volume := by
      rw [Measure.volume_eq_prod]; exact h1.comp_fst
    refine (h2.comp_quasiMeasurePreserving hmpS.quasiMeasurePreserving).congr (Filter.Eventually.of_forall fun s => ?_)
    dsimp only [Function.comp_def]
    refine congrArg (onSimplex (n + 1) f) ?_
    ext j
    rw [wordPt_complete_eq_lastIdx w hw 0 s j]
    change Equiv.piCongrLeft (fun _ => ℝ) e_idx.symm (eS s).1 j = s (lastIdx w hw j)
    have h1 := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e_idx.symm (eS s).1 (e_idx j)
    rw [e_idx.symm_apply_apply] at h1
    rw [h1]
    rfl
  refine (hsq.add h1_int).mono' (hmeas_g.indicator hcube_meas) ?_
  filter_upwards with s
  by_cases hs : s ∈ cubeN
  · have hs' : s ∈ unitCube N := hs
    simp only [Pi.add_apply, Set.indicator_of_mem hs, Set.indicator_of_mem hs', Real.norm_eq_abs]
    nlinarith [sq_nonneg (|onSimplex (n + 1) f (wordPt w 0 s)| - 1), sq_abs (onSimplex (n + 1) f (wordPt w 0 s))]
  · have hs' : s ∉ unitCube N := hs
    simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs']

/-- **Complete-Word Uniform `L∞` and `1/2`-Hölder Bounds:**
For any complete word `w` of length `N`, `f ∈ L²(Δ_{n+1})`, and `x, x' ∈ Δ_{n+1}`:
1. `|wordRaw w (onSimplex f) x| ≤ ‖f‖`
2. `|wordRaw w (onSimplex f) x - wordRaw w (onSimplex f) x'| ≤ ‖f‖ * √(N * l1Dist x x')`. -/
theorem complete_wordRaw_bounds {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w)
    (f : L2Simplex (n + 1)) {x x' : Fin (n + 1) → ℝ}
    (hx : x ∈ simplex (n + 1)) (hx' : x' ∈ simplex (n + 1)) :
    |wordRaw w (onSimplex (n + 1) f) x| ≤ ‖f‖ ∧
    |wordRaw w (onSimplex (n + 1) f) x - wordRaw w (onSimplex (n + 1) f) x'| ≤
      ‖f‖ * Real.sqrt ((N : ℝ) * l1Dist x x') := by
  let u : (Fin N → ℝ) → ℝ := fun s => (unitCube N).indicator (fun s => onSimplex (n + 1) f (wordPt w 0 s)) s
  have hu1 : Integrable u volume := complete_word_L1_pullback w hw f
  have hu2 : Integrable (fun s => (u s) ^ 2) volume := by
    have heq : (fun s => (u s) ^ 2) = fun s => (unitCube N).indicator
        (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s := by
      ext s; by_cases hs : s ∈ unitCube N <;> simp [u, hs]
    rw [heq]; exact (complete_word_L2_pullback w hw f).1
  have hu2_val : ∫ s : Fin N → ℝ, (u s) ^ 2 = ‖f‖ ^ 2 := by
    have heq : (fun s => (u s) ^ 2) = fun s => (unitCube N).indicator
        (fun s => (onSimplex (n + 1) f (wordPt w 0 s)) ^ 2) s := by
      ext s; by_cases hs : s ∈ unitCube N <;> simp [u, hs]
    rw [heq]; exact (complete_word_L2_pullback w hw f).2
  have hpt_indep : ∀ y s, wordPt w y s = wordPt w 0 s := fun y s => by
    ext j; rw [wordPt_complete_eq_lastIdx w hw y s j, wordPt_complete_eq_lastIdx w hw 0 s j]
  have hraw_eq : ∀ y, wordRaw w (onSimplex (n + 1) f) y =
      ∫ s : Fin N → ℝ, u s * (if wordMask w y s then (1 : ℝ) else 0) := fun y => by
    unfold wordRaw
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    by_cases hm : wordMask w y s
    · simp [u, hm, wordMask_imp_unitCube w y s hm, hpt_indep y s]
    · simp [hm]
  have hprod_int : ∀ y, Integrable (fun s : Fin N → ℝ =>
      u s * (if wordMask w y s then (1 : ℝ) else 0)) volume := fun y => by
    have heq : (fun s => u s * (if wordMask w y s then (1 : ℝ) else 0)) =
        {s | wordMask w y s}.indicator u := by
      ext s; by_cases hm : wordMask w y s <;> simp [hm]
    rw [heq]; exact hu1.indicator (wordMask_measurableSet w y)
  constructor
  · rw [hraw_eq x]
    let v : (Fin N → ℝ) → ℝ := fun s => if wordMask w x s then 1 else 0
    have hv2 : Integrable (fun s => (v s) ^ 2) volume := by
      have heq : (fun s => (v s) ^ 2) = {s | wordMask w x s}.indicator (fun _ => (1 : ℝ)) := by
        ext s; by_cases hm : wordMask w x s <;> simp [v, hm]
      rw [heq]
      have hfin : volume {s : Fin N → ℝ | wordMask w x s} < ∞ :=
        lt_of_le_of_lt (measure_mono fun s hs => wordMask_imp_unitCube w x s hs)
          (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      exact (integrableOn_const (ne_of_lt hfin)).integrable_indicator (wordMask_measurableSet w x)
    have hv2_le : ∫ s : Fin N → ℝ, (v s) ^ 2 ≤ 1 := by
      have heq : (fun s => (v s) ^ 2) = {s | wordMask w x s}.indicator (fun _ => (1 : ℝ)) := by
        ext s; by_cases hm : wordMask w x s <;> simp [v, hm]
      rw [heq, integral_indicator (wordMask_measurableSet w x), setIntegral_const, smul_eq_mul,
        mul_one, Measure.real]
      have h1 : volume {s : Fin N → ℝ | wordMask w x s} ≤ 1 := by
        calc volume {s : Fin N → ℝ | wordMask w x s}
            ≤ volume (unitCube N) := measure_mono fun s hs => wordMask_imp_unitCube w x s hs
          _ = 1 := volume_unitCube N
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
    have hcs := bochner_L2_cauchy_schwarz hu2 hv2 (hprod_int x)
    rw [hu2_val, Real.sqrt_sq (norm_nonneg f)] at hcs
    calc |∫ s : Fin N → ℝ, u s * v s|
        ≤ ‖f‖ * Real.sqrt (∫ s : Fin N → ℝ, (v s) ^ 2) := hcs
      _ ≤ ‖f‖ * Real.sqrt 1 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv2_le) (norm_nonneg f)
      _ = ‖f‖ := by simp
  · rw [hraw_eq x, hraw_eq x', ← integral_sub (hprod_int x) (hprod_int x')]
    let v : (Fin N → ℝ) → ℝ := fun s =>
      (if wordMask w x s then (1 : ℝ) else 0) - (if wordMask w x' s then (1 : ℝ) else 0)
    have hsub_eq : (fun s : Fin N → ℝ =>
        u s * (if wordMask w x s then (1 : ℝ) else 0) - u s * (if wordMask w x' s then (1 : ℝ) else 0)) =
        fun s => u s * v s := by ext s; simp only [v]; ring
    rw [hsub_eq]
    have hv_sq_eq : (fun s : Fin N → ℝ => (v s) ^ 2) = fun s => |v s| := by
      ext s; by_cases h1 : wordMask w x s <;> by_cases h2 : wordMask w x' s <;> simp [v, h1, h2]
    have hv2 : Integrable (fun s : Fin N → ℝ => (v s) ^ 2) volume := by
      rw [hv_sq_eq]
      have hΦ : ∀ y, Integrable (fun s : Fin N → ℝ => if wordMask w y s then (1 : ℝ) else 0) volume := fun y => by
        have heq : (fun s => if wordMask w y s then (1 : ℝ) else 0) =
            {s | wordMask w y s}.indicator (fun _ => (1 : ℝ)) := by
          ext s; by_cases hm : wordMask w y s <;> simp [hm]
        rw [heq]
        have hfin : volume {s : Fin N → ℝ | wordMask w y s} < ∞ :=
          lt_of_le_of_lt (measure_mono fun s hs => wordMask_imp_unitCube w y s hs)
            (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
        exact (integrableOn_const (ne_of_lt hfin)).integrable_indicator (wordMask_measurableSet w y)
      exact ((hΦ x).sub (hΦ x')).norm
    have huv : Integrable (fun s : Fin N → ℝ => u s * v s) volume := by
      rw [← hsub_eq]; exact (hprod_int x).sub (hprod_int x')
    have hcs := bochner_L2_cauchy_schwarz hu2 hv2 huv
    rw [hu2_val, Real.sqrt_sq (norm_nonneg f), hv_sq_eq] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (wordMask_l1_diff_le w hx hx')) (norm_nonneg f))

/-- **Word-Integral Representation of `wordOp w`:**
For any word `w : Word n N` and `f ∈ L²(Δ_{n+1})`,
`(wordOp w f) =ᵐ[μSimplex (n + 1)] wordRaw w (onSimplex (n + 1) f)`. -/
theorem wordRaw_ae_eq_wordOp {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (f : L2Simplex (n + 1)),
      (wordOp w f : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)] wordRaw w (onSimplex (n + 1) f)
  | 0, w, f => by
    filter_upwards [ae_restrict_mem (simplex_measurableSet (n + 1))] with x hxs
    simp only [wordOp, ContinuousLinearMap.id_apply, wordRaw, wordMask, wordPt, ↓reduceIte,
      onSimplex, Set.indicator_of_mem hxs]
    have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [hpi, Measure.pi_pi]; simp
    rw [integral_const, smul_eq_mul, Measure.real, hvol0, ENNReal.toReal_one, one_mul]
  | N + 1, w, f => by
    let i := w 0
    let w' : Word n N := fun t => w t.succ
    have hih : (wordOp w' f : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)]
        wordRaw w' (onSimplex (n + 1) f) := wordRaw_ae_eq_wordOp w' f
    have hA_congr : A_raw i (wordOp w' f) =ᵐ[μSimplex (n + 1)]
        A_raw i (wordRaw w' (onSimplex (n + 1) f)) := A_raw_ae_congr i hih
    -- Show `A_raw i (wordRaw w' (onSimplex f)) x = wordRaw w (onSimplex f) x` for a.e. `x`
    -- via Fubini on `e : (Fin (N + 1) → ℝ) ≃ᵐ ℝ × (Fin N → ℝ)`!
    let eN := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (0 : Fin (N + 1))
    have hmpN : MeasurePreserving eN.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (N + 1))).symm
    -- Show for a.e. `x ∈ Δ_{n+1}`, the integrand `(s₀, s') ↦ if wordMask w x (eN.symm (s₀, s')) then ...` is integrable
    -- by dominating with `|onSimplex f|` and integrating over `x ∈ unitCube (n + 1)`!
    have hint_ae : ∀ᵐ x : Fin (n + 1) → ℝ ∂(μSimplex (n + 1)),
        Integrable (fun p : ℝ × (Fin N → ℝ) =>
          if wordMask w x (eN.symm p) then onSimplex (n + 1) f (wordPt w x (eN.symm p)) else 0)
          (volume.prod volume) := by
      -- Prove the joint `(x, s) ↦ if x ∈ Δ ∧ wordMask w x s then |onSimplex f (wordPt w x s)| else 0` is integrable!
      have hjoint : ∀ {M : ℕ} (v : Word n M) (g : (Fin (n + 1) → ℝ) → ℝ),
          Integrable (onSimplex (n + 1) g) volume →
          Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin M → ℝ) =>
            if q.1 ∈ simplex (n + 1) ∧ wordMask v q.1 q.2
            then onSimplex (n + 1) g (wordPt v q.1 q.2) else 0) (volume.prod volume) := by
        intro M
        induction M with
        | zero =>
          intro v g hg
          have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
            have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
            change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
            rw [hpi, Measure.pi_pi]; simp
          have h1 : Integrable (fun q : (Fin (n + 1) → ℝ) × (Fin 0 → ℝ) =>
              onSimplex (n + 1) g q.1 * (1 : ℝ)) (volume.prod volume) :=
            hg.mul_prod (integrableOn_univ.mp (integrableOn_const (s := Set.univ) (C := (1 : ℝ)) (by rw [hvol0]; simp)))
          refine h1.congr (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
          by_cases hx : x ∈ simplex (n + 1) <;> simp [wordMask, wordPt, onSimplex, hx]
        | succ M ih =>
          intro v g hg
          let j := v 0
          let v' : Word n M := fun t => v t.succ
          have hih_int := ih v' g hg
          -- Map `(x, (s₀, s')) ↦ (x j, (update x j s₀, s'))` via measure-preserving equivalences!
          let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
          let eM := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) => ℝ) (0 : Fin (M + 1))
          have hmp_j : MeasurePreserving ej volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) j
          have hmp_M : MeasurePreserving eM volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) 0
          let e1 : ((ℝ × (Fin n → ℝ)) × (ℝ × (Fin M → ℝ))) ≃ᵐ
              (ℝ × ((Fin n → ℝ) × (ℝ × (Fin M → ℝ)))) := MeasurableEquiv.prodAssoc
          let e2 : (ℝ × ((Fin n → ℝ) × (ℝ × (Fin M → ℝ)))) ≃ᵐ
              (ℝ × (((Fin n → ℝ) × ℝ) × (Fin M → ℝ))) :=
            (MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodAssoc.symm
          let e3 : (ℝ × (((Fin n → ℝ) × ℝ) × (Fin M → ℝ))) ≃ᵐ
              (ℝ × ((ℝ × (Fin n → ℝ)) × (Fin M → ℝ))) :=
            (MeasurableEquiv.refl ℝ).prodCongr
              (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl (Fin M → ℝ)))
          let e4 : (ℝ × ((ℝ × (Fin n → ℝ)) × (Fin M → ℝ))) ≃ᵐ
              (ℝ × ((Fin (n + 1) → ℝ) × (Fin M → ℝ))) :=
            (MeasurableEquiv.refl ℝ).prodCongr
              (ej.symm.prodCongr (MeasurableEquiv.refl (Fin M → ℝ)))
          let Φ_eq : ((Fin (n + 1) → ℝ) × (Fin (M + 1) → ℝ)) ≃ᵐ
              (ℝ × ((Fin (n + 1) → ℝ) × (Fin M → ℝ))) :=
            (ej.prodCongr eM).trans (e1.trans (e2.trans (e3.trans e4)))
          have hmp_j' : MeasurePreserving ej volume (volume.prod volume) := by
            rwa [← Measure.volume_eq_prod]
          have hmp_M' : MeasurePreserving eM volume (volume.prod volume) := by
            rwa [← Measure.volume_eq_prod]
          have hmp_jsymm' : MeasurePreserving ej.symm (volume.prod volume) volume := by
            rw [← Measure.volume_eq_prod]; exact hmp_j.symm
          have hmp_Φ : MeasurePreserving Φ_eq (volume.prod volume) (volume.prod (volume.prod volume)) := by
            have h0 := hmp_j'.prod hmp_M'
            have h1 : MeasurePreserving e1 ((volume.prod volume).prod (volume.prod volume))
                (volume.prod (volume.prod (volume.prod volume))) :=
              MeasureTheory.measurePreserving_prodAssoc volume volume (volume.prod volume)
            have h2 : MeasurePreserving e2 (volume.prod (volume.prod (volume.prod volume)))
                (volume.prod ((volume.prod volume).prod volume)) :=
              (MeasurePreserving.id volume).prod
                (MeasureTheory.measurePreserving_prodAssoc volume volume volume).symm
            have h3 : MeasurePreserving e3 (volume.prod ((volume.prod volume).prod volume))
                (volume.prod ((volume.prod volume).prod volume)) :=
              (MeasurePreserving.id volume).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id volume))
            have h4 : MeasurePreserving e4 (volume.prod ((volume.prod volume).prod volume))
                (volume.prod (volume.prod volume)) :=
              (MeasurePreserving.id volume).prod (hmp_jsymm'.prod (MeasurePreserving.id volume))
            exact h4.comp (h3.comp (h2.comp (h1.comp h0)))
          have hΦ_eval : ∀ (x : Fin (n + 1) → ℝ) (s : Fin (M + 1) → ℝ),
              Φ_eq (x, s) = (x j, (Function.update x j (s 0), fun t => s t.succ)) := by
            intro x s
            have hupd : ej.symm (s 0, fun r => x (j.succAbove r)) = Function.update x j (s 0) := by
              ext k
              refine j.succAboveCases ?_ ?_ k
              · change j.insertNth (α := fun _ => ℝ) (s 0) (fun r => x (j.succAbove r)) j = Function.update x j (s 0) j
                simp
              · intro r
                change j.insertNth (α := fun _ => ℝ) (s 0) (fun r => x (j.succAbove r)) (j.succAbove r) =
                  Function.update x j (s 0) (j.succAbove r)
                simp [Fin.succAbove_ne]
            change (x j, (ej.symm (s 0, fun r => x (j.succAbove r)), fun t => s ((0 : Fin (M + 1)).succAbove t))) = _
            rw [hupd]
            rfl
          have hdom : Integrable (fun r : ℝ × ((Fin (n + 1) → ℝ) × (Fin M → ℝ)) =>
              (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) r.1 *
              ‖if r.2.1 ∈ simplex (n + 1) ∧ wordMask v' r.2.1 r.2.2
                then onSimplex (n + 1) g (wordPt v' r.2.1 r.2.2) else 0‖)
              (volume.prod (volume.prod volume)) :=
            ((integrableOn_const (s := Icc (0 : ℝ) 1) (C := (1 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc).mul_prod hih_int.norm
          have hdom_pull := (hmp_Φ.integrable_comp_emb Φ_eq.measurableEmbedding).mpr hdom
          have hmeas_g : AEStronglyMeasurable (fun q : (Fin (n + 1) → ℝ) × (Fin (M + 1) → ℝ) =>
              if q.1 ∈ simplex (n + 1) ∧ wordMask v q.1 q.2
              then onSimplex (n + 1) g (wordPt v q.1 q.2) else 0) (volume.prod volume) := by
            have hmeas_rhs : AEStronglyMeasurable (fun r : ℝ × ((Fin (n + 1) → ℝ) × (Fin M → ℝ)) =>
                if r.2.1 ∈ simplex (n + 1) ∧ wordMask v' r.2.1 r.2.2
                then onSimplex (n + 1) g (wordPt v' r.2.1 r.2.2) else 0)
                (volume.prod (volume.prod volume)) :=
              hih_int.aestronglyMeasurable.comp_snd
            have hpull := hmeas_rhs.comp_quasiMeasurePreserving hmp_Φ.quasiMeasurePreserving
            have hset : MeasurableSet {q : (Fin (n + 1) → ℝ) × (Fin (M + 1) → ℝ) | q.1 ∈ simplex (n + 1)} :=
              (simplex_measurableSet (n + 1)).preimage measurable_fst
            refine (hpull.indicator hset).congr (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
            by_cases hx : x ∈ simplex (n + 1)
            · rw [Set.indicator_of_mem (show (x, s) ∈ _ from hx)]
              dsimp only [Function.comp_def]
              rw [hΦ_eval x s]
              simp [wordMask, wordPt, v', j, hx]
            · rw [Set.indicator_of_notMem (show (x, s) ∉ _ from hx)]
              simp [hx]
          refine hdom_pull.mono' hmeas_g (Filter.Eventually.of_forall fun ⟨x, s⟩ => ?_)
          dsimp only [Function.comp_def]
          rw [hΦ_eval x s]
          by_cases hx : x ∈ simplex (n + 1)
          · have hxj : x j ∈ Icc (0 : ℝ) 1 := simplex_subset_unitCube (n + 1) hx j (Set.mem_univ j)
            simp only [Set.indicator_of_mem hxj, one_mul, hx, true_and, wordMask, wordPt, j, v', le_rfl]
          · simp only [hx, false_and, ↓reduceIte, norm_zero]
            exact mul_nonneg (by by_cases h : x j ∈ Icc (0 : ℝ) 1 <;> simp [h]) (norm_nonneg _)
      have hJ := hjoint w f (L2Simplex.integrable_onSimplex f)
      have hae_x := hJ.prod_right_ae
      filter_upwards [ae_restrict_of_ae hae_x, ae_restrict_mem (simplex_measurableSet (n + 1))] with x hx_int hxs
      have hx_eq : (fun s : Fin (N + 1) → ℝ =>
          if wordMask w x s then onSimplex (n + 1) f (wordPt w x s) else 0) =
          fun s => if x ∈ simplex (n + 1) ∧ wordMask w x s
            then onSimplex (n + 1) f (wordPt w x s) else 0 := by
        ext s; simp [hxs]
      rw [← Measure.volume_eq_prod]
      have hx_int' : Integrable (fun s : Fin (N + 1) → ℝ =>
          if wordMask w x s then onSimplex (n + 1) f (wordPt w x s) else 0) volume := by
        rw [hx_eq]; exact hx_int
      exact (hmpN.integrable_comp_emb eN.symm.measurableEmbedding).mpr hx_int'
    have hfub : A_raw i (wordRaw w' (onSimplex (n + 1) f)) =ᵐ[μSimplex (n + 1)]
        wordRaw w (onSimplex (n + 1) f) := by
      filter_upwards [hint_ae] with x hx_int
      unfold wordRaw
      rw [← hmpN.integral_comp' (g := fun s => if wordMask w x s then onSimplex (n + 1) f (wordPt w x s) else 0),
        Measure.volume_eq_prod, integral_prod _ hx_int]
      unfold A_raw T_op
      refine integral_congr_ae (Filter.Eventually.of_forall fun s₀ => ?_)
      have hupd : i.insertNth (α := fun _ => ℝ) s₀ (fun j => x (i.succAbove j)) = Function.update x i s₀ := by
        ext k; refine i.succAboveCases ?_ ?_ k
        · simp
        · intro r; simp [Fin.succAbove_ne]
      have he0 : ∀ s' : Fin N → ℝ, (eN.symm (s₀, s')) 0 = s₀ := fun s' =>
        Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s'
      have hes : ∀ s' : Fin N → ℝ, (fun t : Fin N => (eN.symm (s₀, s')) t.succ) = s' := fun s' => by
        ext t; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s' t
      dsimp only
      rw [hupd]
      by_cases hm : Function.update x i s₀ ∈ simplex (n + 1)
      · rw [onSimplex, Set.indicator_of_mem hm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
        simp only [wordMask, wordPt, he0, hes, hm, true_and, i, w']
      · rw [onSimplex, Set.indicator_of_notMem hm]
        have h0 : (fun s' : Fin N → ℝ =>
            if wordMask w x (eN.symm (s₀, s')) then onSimplex (n + 1) f (wordPt w x (eN.symm (s₀, s'))) else 0) =
            fun _ => 0 := by
          ext s'; simp [wordMask, he0, hm, i]
        rw [h0, integral_zero]
    simp only [wordOp, ContinuousLinearMap.comp_apply]
    filter_upwards [A_op_ae_eq i (wordOp w' f), hA_congr, hfub] with x h1 h2 h3
    rw [h1, h2, h3]

/-- Continuous complete-word operator `wordToC : L²(Δ_{n+1}) →L[ℝ] C(Δ_{n+1})`. -/
noncomputable def wordToC {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) :
    L2Simplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  let toFun : L2Simplex (n + 1) → CSimplex (n + 1) := fun f =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => wordRaw w (onSimplex (n + 1) f) x.1, by
        rw [Metric.continuous_iff]
        intro x ε hε
        by_cases hf0 : ‖f‖ = 0
        · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
          rw [Real.dist_eq]
          have hb := (complete_wordRaw_bounds w hw f y.2 x.2).2
          rw [hf0, zero_mul] at hb
          linarith
        · have hf_pos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf0)
          let δ : ℝ := (ε / (2 * ‖f‖)) ^ 2 / ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1)
          have hδ_pos : 0 < δ := by positivity
          refine ⟨δ, hδ_pos, fun y hy => ?_⟩
          rw [Real.dist_eq]
          have hb := (complete_wordRaw_bounds w hw f y.2 x.2).2
          have hl1 : (N : ℝ) * l1Dist y.1 x.1 ≤ ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) * dist y.1 x.1 := by
            have h1 := l1Dist_le_mul_dist y.1 x.1
            have h2 : (N : ℝ) * l1Dist y.1 x.1 ≤ (N : ℝ) * (((n + 1 : ℕ) : ℝ) * dist y.1 x.1) :=
              mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
            nlinarith [dist_nonneg (x := y.1) (y := x.1)]
          have hlt_sq : (N : ℝ) * l1Dist y.1 x.1 < (ε / (2 * ‖f‖)) ^ 2 := by
            have hden : (0 : ℝ) < (N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
            have hdist : dist y.1 x.1 < δ := hy
            have hmul := mul_lt_mul_of_pos_left hdist hden
            have hcancel : ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) * δ = (ε / (2 * ‖f‖)) ^ 2 := by
              simp only [δ]; field_simp [ne_of_gt hden]
            linarith
          have hsqrt : Real.sqrt ((N : ℝ) * l1Dist y.1 x.1) ≤ ε / (2 * ‖f‖) := by
            calc Real.sqrt ((N : ℝ) * l1Dist y.1 x.1)
                ≤ Real.sqrt ((ε / (2 * ‖f‖)) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hlt_sq)
              _ = ε / (2 * ‖f‖) := Real.sqrt_sq (by positivity)
          have hfin : ‖f‖ * Real.sqrt ((N : ℝ) * l1Dist y.1 x.1) ≤ ε / 2 := by
            calc ‖f‖ * Real.sqrt ((N : ℝ) * l1Dist y.1 x.1)
                ≤ ‖f‖ * (ε / (2 * ‖f‖)) := mul_le_mul_of_nonneg_left hsqrt (norm_nonneg f)
              _ = ε / 2 := by field_simp [ne_of_gt hf_pos]
          linarith⟩
      (2 * ‖f‖)
      (fun x y => by
        rw [Real.dist_eq]
        have h1 := (complete_wordRaw_bounds w hw f x.2 x.2).1
        have h2 := (complete_wordRaw_bounds w hw f y.2 y.2).1
        calc |wordRaw w (onSimplex (n + 1) f) x.1 - wordRaw w (onSimplex (n + 1) f) y.1|
            ≤ |wordRaw w (onSimplex (n + 1) f) x.1| + |wordRaw w (onSimplex (n + 1) f) y.1| := abs_sub _ _
          _ ≤ ‖f‖ + ‖f‖ := add_le_add h1 h2
          _ = 2 * ‖f‖ := by ring)
  have htoL2 : ∀ f : L2Simplex (n + 1), toL2 (toFun f) = wordOp w f := fun f => by
    apply Lp.ext
    filter_upwards [toL2_ae_eq (toFun f), wordRaw_ae_eq_wordOp w f,
      ae_restrict_mem (simplex_measurableSet (n + 1))] with x h1 h2 hxs
    rw [h1, h2, extSimplex_of_mem _ hxs]
    rfl
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun f g => toL2_injective (by rw [map_add, htoL2, htoL2, htoL2, map_add])
      map_smul' := fun c f => toL2_injective (by rw [map_smul, htoL2, htoL2, map_smul]; rfl) }
    1
    (fun f => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      rw [Real.norm_eq_abs]
      exact (complete_wordRaw_bounds w hw f x.2 x.2).1)

lemma toL2_wordToC {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) (f : L2Simplex (n + 1)) :
    toL2 (wordToC w hw f) = wordOp w f := by
  apply Lp.ext
  filter_upwards [toL2_ae_eq (wordToC w hw f), wordRaw_ae_eq_wordOp w f,
    ae_restrict_mem (simplex_measurableSet (n + 1))] with x h1 h2 hxs
  rw [h1, h2, extSimplex_of_mem _ hxs]
  rfl

/-- **Compactness of Every Complete-Word Operator via Arzelà–Ascoli:**
`wordToC w hw : L²(Δ_{n+1}) → C(Δ_{n+1})` is compact, hence `wordOp w : L²(Δ_{n+1}) → L²(Δ_{n+1})` is compact! -/
theorem isCompactOperator_wordOp_complete {n N : ℕ} (w : Word n N) (hw : IsCompleteWord w) :
    IsCompactOperator (wordOp w) := by
  have hcomp_C : IsCompactOperator (wordToC w hw) := by
    rw [isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image]
    refine ⟨Metric.closedBall (0 : L2Simplex (n + 1)) 1, Metric.closedBall_mem_nhds 0 zero_lt_one, ?_⟩
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-1 : ℝ) 1) isCompact_Icc _ ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      have hb := (complete_wordRaw_bounds w hw f x.2 x.2).1
      exact abs_le.mp (le_trans hb hf1)
    · rw [equicontinuous_iff_continuous]
      -- Direct `Metric.equicontinuousAt_iff_pair` proof from uniform `1/2`-Hölder modulus!
      rw [← equicontinuous_iff_continuous]
      intro x
      rw [Metric.equicontinuousAt_iff_pair]
      intro ε hε
      let δ : ℝ := (ε / 2) ^ 2 / ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1)
      have hδ_pos : 0 < δ := by positivity
      refine ⟨Metric.ball x (δ / 2), Metric.ball_mem_nhds x (half_pos hδ_pos), fun y hy z hz ⟨_, f, hf, rfl⟩ => ?_⟩
      have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
      have hdyz : dist y.1 z.1 < δ := by
        have h1 : dist y x < δ / 2 := hy
        have h2 : dist z x < δ / 2 := hz
        calc dist y.1 z.1 = dist y z := rfl
          _ ≤ dist y x + dist x z := dist_triangle y x z
          _ = dist y x + dist z x := by rw [dist_comm x z]
          _ < δ / 2 + δ / 2 := add_lt_add h1 h2
          _ = δ := add_halves δ
      have hb := (complete_wordRaw_bounds w hw f y.2 z.2).2
      have hden : (0 : ℝ) < (N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      have hl1 : (N : ℝ) * l1Dist y.1 z.1 ≤ ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) * dist y.1 z.1 := by
        have h1 := l1Dist_le_mul_dist y.1 z.1
        have h2 : (N : ℝ) * l1Dist y.1 z.1 ≤ (N : ℝ) * (((n + 1 : ℕ) : ℝ) * dist y.1 z.1) :=
          mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
        nlinarith [dist_nonneg (x := y.1) (y := z.1)]
      have hlt_sq : (N : ℝ) * l1Dist y.1 z.1 < (ε / 2) ^ 2 := by
        have hmul := mul_lt_mul_of_pos_left hdyz hden
        have hcancel : ((N : ℝ) * ((n + 1 : ℕ) : ℝ) + 1) * δ = (ε / 2) ^ 2 := by
          simp only [δ]; field_simp [ne_of_gt hden]
        linarith
      have hsqrt : Real.sqrt ((N : ℝ) * l1Dist y.1 z.1) ≤ ε / 2 := by
        calc Real.sqrt ((N : ℝ) * l1Dist y.1 z.1)
            ≤ Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_le_sqrt (le_of_lt hlt_sq)
          _ = ε / 2 := Real.sqrt_sq (by positivity)
      change dist (wordRaw w (onSimplex (n + 1) f) y.1) (wordRaw w (onSimplex (n + 1) f) z.1) < ε
      rw [Real.dist_eq]
      have hle : |wordRaw w (onSimplex (n + 1) f) y.1 - wordRaw w (onSimplex (n + 1) f) z.1| ≤ 1 * (ε / 2) :=
        le_trans hb (mul_le_mul hf1 hsqrt (Real.sqrt_nonneg _) zero_le_one)
      linarith
  have hcomp : (toL2 : CSimplex (n + 1) →L[ℝ] L2Simplex (n + 1)) ∘ (wordToC w hw) = wordOp w := by
    funext f; exact toL2_wordToC w hw f
  rw [← hcomp]
  exact hcomp_C.clm_comp toL2

/-- Continuous complete-word operator `C_to_C : L²(Δ_{n+1}) →L[ℝ] C(Δ_{n+1})` lifting `C_op u N`. -/
noncomputable def C_to_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    L2Simplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  ∑ w : {w : Word n N // IsCompleteWord w}, wordWeight u w.1 • wordToC w.1 w.2

lemma toL2_C_to_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) (f : L2Simplex (n + 1)) :
    toL2 (C_to_C u N f) = C_op u N f := by
  simp only [C_to_C, C_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, toL2_wordToC]
  refine (Finset.sum_subtype (Finset.univ.filter fun w : Word n N => IsCompleteWord w)
    (fun w => by simp) (fun w => wordWeight u w • wordOp w f)).symm

/-- **Compactness of the Complete-Word Operator `C_N` on `L²(Δ_{n+1})` (Paper I Step 5(a)):** -/
theorem isCompactOperator_C_op {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    IsCompactOperator (C_op u N) := by
  have hstep : ∀ s : Finset {w : Word n N // IsCompleteWord w},
      IsCompactOperator (fun f : L2Simplex (n + 1) => ∑ w ∈ s, wordWeight u w.1 • wordOp w.1 f) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact isCompactOperator_zero
    | @insert a s ha ih =>
      have hfun : (fun f : L2Simplex (n + 1) => ∑ w ∈ insert a s, wordWeight u w.1 • wordOp w.1 f) =
          (wordWeight u a.1 • (wordOp a.1 : L2Simplex (n + 1) → L2Simplex (n + 1))) +
          (fun f => ∑ w ∈ s, wordWeight u w.1 • wordOp w.1 f) := by
        funext f; exact Finset.sum_insert ha
      rw [hfun]
      exact ((isCompactOperator_wordOp_complete a.1 a.2).smul (wordWeight u a.1)).add ih
  have heq : (C_op u N : L2Simplex (n + 1) → L2Simplex (n + 1)) =
      fun f => ∑ w : {w : Word n N // IsCompleteWord w}, wordWeight u w.1 • wordOp w.1 f := by
    funext f
    simp only [C_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    exact Finset.sum_subtype (Finset.univ.filter fun w : Word n N => IsCompleteWord w)
      (p := fun w : Word n N => IsCompleteWord w) (fun w => by simp) (fun w => wordWeight u w • wordOp w f)
  rw [heq]
  exact hstep Finset.univ

/-! ### Continuous Operators on `C(Δ_{n+1})`: `A_C_op`, `A_u_C`, `T_del_C`, `wordOp_C`, `R_C` -/

/-- Continuous coordinate operator `A_i : C(Δ_{n+1}) →L[ℝ] C(Δ_{n+1})`. -/
noncomputable def A_C_op {n : ℕ} (i : Fin (n + 1)) :
    CSimplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  let toFun : CSimplex (n + 1) → CSimplex (n + 1) := fun h =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun x => A_raw i (extSimplex h) x.1, by
        -- Prove continuity on compact `Δ_{n+1}` from uniform continuity of `h`!
        have huc := CompactSpace.uniformContinuous_of_continuous h.continuous
        rw [Metric.uniformContinuous_iff] at huc
        rw [Metric.continuous_iff]
        intro x ε hε
        obtain ⟨η, hη_pos, hη⟩ := huc (ε / 2) (half_pos hε)
        let δ : ℝ := min η (ε / (2 * (‖h‖ + 1) * ((n + 1 : ℕ) : ℝ) + 1))
        have hδ_pos : 0 < δ := lt_min hη_pos (by positivity)
        refine ⟨δ, hδ_pos, fun y hy => ?_⟩
        let a : ℝ := 1 - ∑ j : Fin n, y.1 (i.succAbove j)
        let b : ℝ := 1 - ∑ j : Fin n, x.1 (i.succAbove j)
        have ha0 : 0 ≤ a := by
          simp only [a]; have := Fin.sum_univ_succAbove y.1 i; linarith [y.2.1 i, y.2.2]
        have hb0 : 0 ≤ b := by
          simp only [b]; have := Fin.sum_univ_succAbove x.1 i; linarith [x.2.1 i, x.2.2]
        have ha1 : a ≤ 1 := by
          simp only [a]; linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => y.2.1 (i.succAbove j)]
        have hb1 : b ≤ 1 := by
          simp only [b]; linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => x.2.1 (i.succAbove j)]
        have hab_le : |a - b| ≤ l1Dist y.1 x.1 := by
          have hdiff : a - b = ∑ j : Fin n, (x.1 (i.succAbove j) - y.1 (i.succAbove j)) := by
            simp only [a, b, Finset.sum_sub_distrib]; ring
          rw [hdiff]
          calc |∑ j : Fin n, (x.1 (i.succAbove j) - y.1 (i.succAbove j))|
              ≤ ∑ j : Fin n, |x.1 (i.succAbove j) - y.1 (i.succAbove j)| := Finset.abs_sum_le_sum_abs _ _
            _ = ∑ j : Fin n, |y.1 (i.succAbove j) - x.1 (i.succAbove j)| :=
                Finset.sum_congr rfl fun j _ => abs_sub_comm _ _
            _ ≤ l1Dist y.1 x.1 := by
                unfold l1Dist; rw [Fin.sum_univ_succAbove (fun k => |y.1 k - x.1 k|) i]
                linarith [abs_nonneg (y.1 i - x.1 i)]
        let u : ℝ → Fin (n + 1) → ℝ := fun s => i.insertNth s (fun j => y.1 (i.succAbove j))
        let v : ℝ → Fin (n + 1) → ℝ := fun s => i.insertNth s (fun j => x.1 (i.succAbove j))
        have hu_iff : ∀ s, u s ∈ simplex (n + 1) ↔ s ∈ Icc (0 : ℝ) a := fun s => by
          rw [mem_simplex_insertNth]
          have hsy : (fun j : Fin n => y.1 (i.succAbove j)) ∈ simplex n :=
            ⟨fun j => y.2.1 _, by have := Fin.sum_univ_succAbove y.1 i; linarith [y.2.1 i, y.2.2]⟩
          simp [hsy, a]
        have hv_iff : ∀ s, v s ∈ simplex (n + 1) ↔ s ∈ Icc (0 : ℝ) b := fun s => by
          rw [mem_simplex_insertNth]
          have hsx : (fun j : Fin n => x.1 (i.succAbove j)) ∈ simplex n :=
            ⟨fun j => x.2.1 _, by have := Fin.sum_univ_succAbove x.1 i; linarith [x.2.1 i, x.2.2]⟩
          simp [hsx, b]
        have hint_u : Integrable (fun s : ℝ => onSimplex (n + 1) (extSimplex h) (u s)) volume := by
          rw [onSimplex_extSimplex]
          have heq : (fun s : ℝ => extSimplex h (u s)) =
              (Icc (0 : ℝ) a).indicator (fun s => extSimplex h (u s)) := by
            ext s; by_cases hs : s ∈ Icc (0 : ℝ) a
            · simp [hs]
            · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hu_iff s).mp hm))]
          rw [heq]
          refine ((integrableOn_const (s := Icc (0 : ℝ) a) (C := ‖h‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
          · have hcont : ContinuousOn (fun s : ℝ => extSimplex h (u s)) (Icc (0 : ℝ) a) := by
              have hmap : Continuous (fun s : ℝ => u s) := by
                refine continuous_pi fun k => ?_
                refine i.succAboveCases ?_ ?_ k
                · simp only [u, Fin.insertNth_apply_same]; exact continuous_id
                · intro r; simp only [u, Fin.insertNth_apply_succAbove]; exact continuous_const
              have hcomp : Continuous (fun s : Icc (0 : ℝ) a => h ⟨u s.1, (hu_iff s.1).mpr s.2⟩) :=
                h.continuous.comp ((hmap.comp continuous_subtype_val).subtype_mk _)
              rw [continuousOn_iff_continuous_domRestrict]
              refine hcomp.congr fun s => ?_
              exact (extSimplex_of_mem h ((hu_iff s.1).mpr s.2)).symm
            exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
              (hcont.aestronglyMeasurable measurableSet_Icc)
          · filter_upwards with s
            by_cases hs : s ∈ Icc (0 : ℝ) a
            · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs]; exact extSimplex_abs_le h _
            · simp [hs]
        have hint_v : Integrable (fun s : ℝ => onSimplex (n + 1) (extSimplex h) (v s)) volume := by
          rw [onSimplex_extSimplex]
          have heq : (fun s : ℝ => extSimplex h (v s)) =
              (Icc (0 : ℝ) b).indicator (fun s => extSimplex h (v s)) := by
            ext s; by_cases hs : s ∈ Icc (0 : ℝ) b
            · simp [hs]
            · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hv_iff s).mp hm))]
          rw [heq]
          refine ((integrableOn_const (s := Icc (0 : ℝ) b) (C := ‖h‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
          · have hcont : ContinuousOn (fun s : ℝ => extSimplex h (v s)) (Icc (0 : ℝ) b) := by
              have hmap : Continuous (fun s : ℝ => v s) := by
                refine continuous_pi fun k => ?_
                refine i.succAboveCases ?_ ?_ k
                · simp only [v, Fin.insertNth_apply_same]; exact continuous_id
                · intro r; simp only [v, Fin.insertNth_apply_succAbove]; exact continuous_const
              have hcomp : Continuous (fun s : Icc (0 : ℝ) b => h ⟨v s.1, (hv_iff s.1).mpr s.2⟩) :=
                h.continuous.comp ((hmap.comp continuous_subtype_val).subtype_mk _)
              rw [continuousOn_iff_continuous_domRestrict]
              refine hcomp.congr fun s => ?_
              exact (extSimplex_of_mem h ((hv_iff s.1).mpr s.2)).symm
            exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
              (hcont.aestronglyMeasurable measurableSet_Icc)
          · filter_upwards with s
            by_cases hs : s ∈ Icc (0 : ℝ) b
            · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs]; exact extSimplex_abs_le h _
            · simp [hs]
        rw [Real.dist_eq]
        unfold A_raw T_op
        change |(∫ s : ℝ, onSimplex (n + 1) (extSimplex h) (u s)) -
          ∫ s : ℝ, onSimplex (n + 1) (extSimplex h) (v s)| < ε
        rw [← integral_sub hint_u hint_v]
        let dom : ℝ → ℝ := fun s =>
          ‖h‖ * |(if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) - (if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)| +
          (Icc (0 : ℝ) 1).indicator (fun _ => ε / 2) s
        have hdom_int : Integrable dom volume := by
          have hI1 : Integrable (fun s : ℝ => if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) volume := by
            have heq : (fun s : ℝ => if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) =
                (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) := by ext s; by_cases hs : s ∈ Icc 0 a <;> simp [hs]
            rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
          have hI2 : Integrable (fun s : ℝ => if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0) volume := by
            have heq : (fun s : ℝ => if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0) =
                (Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) := by ext s; by_cases hs : s ∈ Icc 0 b <;> simp [hs]
            rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
          exact ((hI1.sub hI2).norm.const_mul ‖h‖).add
            ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
        have hpt : ∀ s : ℝ, |onSimplex (n + 1) (extSimplex h) (u s) -
            onSimplex (n + 1) (extSimplex h) (v s)| ≤ dom s := by
          intro s
          rw [onSimplex_extSimplex]
          by_cases hsu : s ∈ Icc (0 : ℝ) a
          · by_cases hsv : s ∈ Icc (0 : ℝ) b
            · have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hsu.1, le_trans hsu.2 ha1⟩
              rw [extSimplex_of_mem h ((hu_iff s).mpr hsu), extSimplex_of_mem h ((hv_iff s).mpr hsv)]
              have hduv : dist (⟨u s, (hu_iff s).mpr hsu⟩ : simplex (n + 1)) ⟨v s, (hv_iff s).mpr hsv⟩ < η := by
                change dist (u s) (v s) < η
                have hle_y : dist (u s) (v s) ≤ dist y.1 x.1 := by
                  rw [dist_pi_le_iff dist_nonneg]
                  intro k; refine i.succAboveCases ?_ ?_ k
                  · simp [u, v]
                  · intro r; simp only [u, v, Fin.insertNth_apply_succAbove]; exact dist_le_pi_dist y.1 x.1 _
                exact lt_of_le_of_lt hle_y (lt_of_lt_of_le hy (min_le_left _ _))
              have hclose := hη hduv
              rw [Real.dist_eq] at hclose
              simp only [dom, hsu, hsv, ↓reduceIte, sub_self, abs_zero, mul_zero, zero_add,
                Set.indicator_of_mem hs1]
              exact le_of_lt hclose
            · rw [extSimplex_of_mem h ((hu_iff s).mpr hsu),
                extSimplex_of_notMem h (fun hm => hsv ((hv_iff s).mp hm)), sub_zero]
              simp only [dom, hsu, hsv, ↓reduceIte, sub_zero, abs_one, mul_one]
              have hnn : 0 ≤ (Icc (0 : ℝ) 1).indicator (fun _ => ε / 2) s := by
                by_cases h1 : s ∈ Icc (0 : ℝ) 1
                · rw [Set.indicator_of_mem h1]; positivity
                · rw [Set.indicator_of_notMem h1]
              have h1 := extSimplex_abs_le h (u s)
              rw [extSimplex_of_mem h ((hu_iff s).mpr hsu)] at h1
              linarith
          · by_cases hsv : s ∈ Icc (0 : ℝ) b
            · rw [extSimplex_of_notMem h (fun hm => hsu ((hu_iff s).mp hm)),
                extSimplex_of_mem h ((hv_iff s).mpr hsv), zero_sub, abs_neg]
              simp only [dom, hsu, hsv, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one]
              have hnn : 0 ≤ (Icc (0 : ℝ) 1).indicator (fun _ => ε / 2) s := by
                by_cases h1 : s ∈ Icc (0 : ℝ) 1
                · rw [Set.indicator_of_mem h1]; positivity
                · rw [Set.indicator_of_notMem h1]
              have h1 := extSimplex_abs_le h (v s)
              rw [extSimplex_of_mem h ((hv_iff s).mpr hsv)] at h1
              linarith
            · rw [extSimplex_of_notMem h (fun hm => hsu ((hu_iff s).mp hm)),
                extSimplex_of_notMem h (fun hm => hsv ((hv_iff s).mp hm)), sub_self, abs_zero]
              simp only [dom, hsu, hsv, ↓reduceIte, sub_self, abs_zero, mul_zero, zero_add]
              by_cases h1 : s ∈ Icc (0 : ℝ) 1
              · rw [Set.indicator_of_mem h1]; positivity
              · rw [Set.indicator_of_notMem h1]
        have hint_le : |∫ s : ℝ, (onSimplex (n + 1) (extSimplex h) (u s) -
            onSimplex (n + 1) (extSimplex h) (v s))| ≤ ∫ s : ℝ, dom s := by
          calc |∫ s : ℝ, (onSimplex (n + 1) (extSimplex h) (u s) - onSimplex (n + 1) (extSimplex h) (v s))|
              ≤ ∫ s : ℝ, |onSimplex (n + 1) (extSimplex h) (u s) - onSimplex (n + 1) (extSimplex h) (v s)| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ s : ℝ, dom s := integral_mono (hint_u.sub hint_v).norm hdom_int hpt
        have hdom_eq : ∫ s : ℝ, dom s = ‖h‖ * |a - b| + ε / 2 := by
          have hI1 : Integrable (fun s : ℝ => if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) volume := by
            have heq : (fun s : ℝ => if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) =
                (Icc (0 : ℝ) a).indicator (fun _ => (1 : ℝ)) := by ext s; by_cases hs : s ∈ Icc 0 a <;> simp [hs]
            rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
          have hI2 : Integrable (fun s : ℝ => if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0) volume := by
            have heq : (fun s : ℝ => if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0) =
                (Icc (0 : ℝ) b).indicator (fun _ => (1 : ℝ)) := by ext s; by_cases hs : s ∈ Icc 0 b <;> simp [hs]
            rw [heq]; exact (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
          have h1_int : Integrable (fun s : ℝ => ‖h‖ * |(if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) -
              (if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)|) volume :=
            (hI1.sub hI2).norm.const_mul ‖h‖
          have h2_int : Integrable ((Icc (0 : ℝ) 1).indicator (fun _ => ε / 2)) volume :=
            (integrableOn_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := ε / 2) (by simp)).integrable_indicator measurableSet_Icc
          change ∫ s : ℝ, (‖h‖ * |(if s ∈ Icc (0 : ℝ) a then (1 : ℝ) else 0) -
              (if s ∈ Icc (0 : ℝ) b then (1 : ℝ) else 0)| + (Icc (0 : ℝ) 1).indicator (fun _ => ε / 2) s) = _
          rw [integral_add h1_int h2_int,
            integral_const_mul, integral_abs_sub_Icc_zero ha0 hb0,
            integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one, one_mul]
        have h1 : ‖h‖ * |a - b| < ε / 2 := by
          have hden : (0 : ℝ) < 2 * (‖h‖ + 1) * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
          have hdist : dist y.1 x.1 < ε / (2 * (‖h‖ + 1) * ((n + 1 : ℕ) : ℝ) + 1) :=
            lt_of_lt_of_le hy (min_le_right _ _)
          have hl1 : |a - b| ≤ ((n + 1 : ℕ) : ℝ) * dist y.1 x.1 := le_trans hab_le (l1Dist_le_mul_dist y.1 x.1)
          have hmul := (lt_div_iff₀ hden).mp hdist
          nlinarith [norm_nonneg h, dist_nonneg (x := y.1) (y := x.1), Nat.cast_nonneg (α := ℝ) (n + 1)]
        linarith⟩
      (2 * ‖h‖)
      (fun x y => by
        have hbd : ∀ z : simplex (n + 1), |A_raw i (extSimplex h) z.1| ≤ ‖h‖ := fun z => by
          unfold A_raw T_op
          let a : ℝ := 1 - ∑ j : Fin n, z.1 (i.succAbove j)
          have ha0 : 0 ≤ a := by simp only [a]; have := Fin.sum_univ_succAbove z.1 i; linarith [z.2.1 i, z.2.2]
          have ha1 : a ≤ 1 := by
            simp only [a]; linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => z.2.1 (i.succAbove j)]
          have hz_iff : ∀ s, i.insertNth s (fun j => z.1 (i.succAbove j)) ∈ simplex (n + 1) ↔ s ∈ Icc (0 : ℝ) a := by
            intro s; rw [mem_simplex_insertNth]
            have hsz : (fun j : Fin n => z.1 (i.succAbove j)) ∈ simplex n :=
              ⟨fun j => z.2.1 _, by have := Fin.sum_univ_succAbove z.1 i; linarith [z.2.1 i, z.2.2]⟩
            simp [hsz, a]
          calc |∫ s : ℝ, onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => z.1 (i.succAbove j)))|
              ≤ ∫ s : ℝ, |onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => z.1 (i.succAbove j)))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ s : ℝ, (Icc (0 : ℝ) a).indicator (fun _ => ‖h‖) s := by
                have hint_abs : Integrable (fun s : ℝ =>
                    |onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => z.1 (i.succAbove j)))|) volume := by
                  rw [onSimplex_extSimplex]
                  refine ((integrableOn_const (s := Icc (0 : ℝ) a) (C := ‖h‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
                  · have hmap : Continuous (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s (fun j => z.1 (i.succAbove j))) := by
                      refine continuous_pi fun k => ?_; refine i.succAboveCases ?_ ?_ k
                      · simp only [Fin.insertNth_apply_same]; exact continuous_id
                      · intro r; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
                    have hcont : ContinuousOn (fun s : ℝ => |extSimplex h (i.insertNth s (fun j => z.1 (i.succAbove j)))|) (Icc 0 a) := by
                      rw [continuousOn_iff_continuous_domRestrict]
                      have hcomp : Continuous (fun s : Icc (0 : ℝ) a => |h ⟨i.insertNth s.1 _, (hz_iff s.1).mpr s.2⟩|) :=
                        (continuous_abs.comp h.continuous).comp ((hmap.comp continuous_subtype_val).subtype_mk _)
                      exact hcomp.congr fun s => by
                        change |h _| = |extSimplex h _|; rw [extSimplex_of_mem h ((hz_iff s.1).mpr s.2)]
                    have heq : (fun s : ℝ => |extSimplex h (i.insertNth s (fun j => z.1 (i.succAbove j)))|) =
                        (Icc (0 : ℝ) a).indicator (fun s => |extSimplex h (i.insertNth s (fun j => z.1 (i.succAbove j)))|) := by
                      ext s; by_cases hs : s ∈ Icc (0 : ℝ) a
                      · simp [hs]
                      · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hz_iff s).mp hm)), abs_zero]
                    rw [heq]
                    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
                      (hcont.aestronglyMeasurable measurableSet_Icc)
                  · filter_upwards with s
                    by_cases hs : s ∈ Icc (0 : ℝ) a
                    · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_abs]; exact extSimplex_abs_le h _
                    · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hz_iff s).mp hm))]; simp
                refine integral_mono hint_abs ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) fun s => ?_
                by_cases hs : s ∈ Icc (0 : ℝ) a
                · rw [Set.indicator_of_mem hs, onSimplex_extSimplex]; exact extSimplex_abs_le h _
                · rw [Set.indicator_of_notMem hs, onSimplex_extSimplex,
                    extSimplex_of_notMem h (fun hm => hs ((hz_iff s).mp hm)), abs_zero]
            _ = a * ‖h‖ := by
                rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
                  Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]
            _ ≤ ‖h‖ := by nlinarith [norm_nonneg h]
        rw [Real.dist_eq]
        calc |A_raw i (extSimplex h) x.1 - A_raw i (extSimplex h) y.1|
            ≤ |A_raw i (extSimplex h) x.1| + |A_raw i (extSimplex h) y.1| := abs_sub _ _
          _ ≤ ‖h‖ + ‖h‖ := add_le_add (hbd x) (hbd y)
          _ = 2 * ‖h‖ := by ring)
  have htoL2 : ∀ h : CSimplex (n + 1), toL2 (toFun h) = A_op i (toL2 h) := fun h => by
    apply Lp.ext
    filter_upwards [toL2_ae_eq (toFun h), A_op_ae_eq i (toL2 h),
      A_raw_ae_congr i (toL2_ae_eq h), ae_restrict_mem (simplex_measurableSet (n + 1))] with x h1 h2 h3 hxs
    rw [h1, h2, h3, extSimplex_of_mem _ hxs]; rfl
  LinearMap.mkContinuous
    { toFun := toFun
      map_add' := fun h₁ h₂ => toL2_injective (by rw [map_add, htoL2, htoL2, htoL2, map_add, map_add])
      map_smul' := fun c h => toL2_injective (by rw [map_smul, htoL2, htoL2, map_smul, map_smul]; rfl) }
    1
    (fun h => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg h)]
      intro x
      rw [Real.norm_eq_abs]
      change |A_raw i (extSimplex h) x.1| ≤ ‖h‖
      unfold A_raw T_op
      let a : ℝ := 1 - ∑ j : Fin n, x.1 (i.succAbove j)
      have ha0 : 0 ≤ a := by simp only [a]; have := Fin.sum_univ_succAbove x.1 i; linarith [x.2.1 i, x.2.2]
      have ha1 : a ≤ 1 := by
        simp only [a]; linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ => x.2.1 (i.succAbove j)]
      have hx_iff : ∀ s, i.insertNth s (fun j => x.1 (i.succAbove j)) ∈ simplex (n + 1) ↔ s ∈ Icc (0 : ℝ) a := by
        intro s; rw [mem_simplex_insertNth]
        have hsx : (fun j : Fin n => x.1 (i.succAbove j)) ∈ simplex n :=
          ⟨fun j => x.2.1 _, by have := Fin.sum_univ_succAbove x.1 i; linarith [x.2.1 i, x.2.2]⟩
        simp [hsx, a]
      calc |∫ s : ℝ, onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => x.1 (i.succAbove j)))|
          ≤ ∫ s : ℝ, |onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => x.1 (i.succAbove j)))| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ s : ℝ, (Icc (0 : ℝ) a).indicator (fun _ => ‖h‖) s := by
            have hint_abs : Integrable (fun s : ℝ =>
                |onSimplex (n + 1) (extSimplex h) (i.insertNth s (fun j => x.1 (i.succAbove j)))|) volume := by
              rw [onSimplex_extSimplex]
              refine ((integrableOn_const (s := Icc (0 : ℝ) a) (C := ‖h‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
              · have hmap : Continuous (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s (fun j => x.1 (i.succAbove j))) := by
                  refine continuous_pi fun k => ?_; refine i.succAboveCases ?_ ?_ k
                  · simp only [Fin.insertNth_apply_same]; exact continuous_id
                  · intro r; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
                have hcont : ContinuousOn (fun s : ℝ => |extSimplex h (i.insertNth s (fun j => x.1 (i.succAbove j)))|) (Icc 0 a) := by
                  rw [continuousOn_iff_continuous_domRestrict]
                  have hcomp : Continuous (fun s : Icc (0 : ℝ) a => |h ⟨i.insertNth s.1 _, (hx_iff s.1).mpr s.2⟩|) :=
                    (continuous_abs.comp h.continuous).comp ((hmap.comp continuous_subtype_val).subtype_mk _)
                  exact hcomp.congr fun s => by
                    change |h _| = |extSimplex h _|; rw [extSimplex_of_mem h ((hx_iff s.1).mpr s.2)]
                have heq : (fun s : ℝ => |extSimplex h (i.insertNth s (fun j => x.1 (i.succAbove j)))|) =
                    (Icc (0 : ℝ) a).indicator (fun s => |extSimplex h (i.insertNth s (fun j => x.1 (i.succAbove j)))|) := by
                  ext s; by_cases hs : s ∈ Icc (0 : ℝ) a
                  · simp [hs]
                  · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hx_iff s).mp hm)), abs_zero]
                rw [heq]
                exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
                  (hcont.aestronglyMeasurable measurableSet_Icc)
              · filter_upwards with s
                by_cases hs : s ∈ Icc (0 : ℝ) a
                · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_abs]; exact extSimplex_abs_le h _
                · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem h (fun hm => hs ((hx_iff s).mp hm))]; simp
            refine integral_mono hint_abs ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) fun s => ?_
            by_cases hs : s ∈ Icc (0 : ℝ) a
            · rw [Set.indicator_of_mem hs, onSimplex_extSimplex]; exact extSimplex_abs_le h _
            · rw [Set.indicator_of_notMem hs, onSimplex_extSimplex,
                extSimplex_of_notMem h (fun hm => hs ((hx_iff s).mp hm)), abs_zero]
        _ = a * ‖h‖ := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
              Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal ha0]
        _ ≤ ‖h‖ := by nlinarith [norm_nonneg h])

lemma A_C_op_apply {n : ℕ} (i : Fin (n + 1)) (h : CSimplex (n + 1)) (x : simplex (n + 1)) :
    A_C_op i h x = A_raw i (extSimplex h) x.1 := rfl

lemma toL2_A_C_op {n : ℕ} (i : Fin (n + 1)) (h : CSimplex (n + 1)) :
    toL2 (A_C_op i h) = A_op i (toL2 h) := by
  apply Lp.ext
  filter_upwards [toL2_ae_eq (A_C_op i h), A_op_ae_eq i (toL2 h),
    A_raw_ae_congr i (toL2_ae_eq h), ae_restrict_mem (simplex_measurableSet (n + 1))] with x h1 h2 h3 hxs
  rw [h1, h2, h3, extSimplex_of_mem _ hxs]; rfl

lemma A_C_op_nonneg {n : ℕ} (i : Fin (n + 1)) {h : CSimplex (n + 1)}
    (hh : ∀ x : simplex (n + 1), 0 ≤ h x) (x : simplex (n + 1)) :
    0 ≤ A_C_op i h x := by
  rw [A_C_op_apply]; unfold A_raw T_op
  refine integral_nonneg fun s => ?_
  rw [onSimplex_extSimplex]
  by_cases hm : i.insertNth s (fun j => x.1 (i.succAbove j)) ∈ simplex (n + 1)
  · rw [extSimplex_of_mem h hm]; exact hh _
  · rw [extSimplex_of_notMem h hm]; exact le_rfl

lemma A_C_op_mono {n : ℕ} (i : Fin (n + 1)) {h₁ h₂ : CSimplex (n + 1)}
    (hle : ∀ x : simplex (n + 1), h₁ x ≤ h₂ x) (x : simplex (n + 1)) :
    A_C_op i h₁ x ≤ A_C_op i h₂ x := by
  have h := A_C_op_nonneg i (h := h₂ - h₁) (fun y => sub_nonneg.mpr (hle y)) x
  rw [map_sub] at h
  change 0 ≤ A_C_op i h₂ x - A_C_op i h₁ x at h
  linarith

noncomputable def A_u_C {n : ℕ} (u : Fin (n + 1) → ℝ) :
    CSimplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  ∑ i : Fin (n + 1), u i • A_C_op i

noncomputable def T_del_C {n : ℕ} (u : Fin (n + 1) → ℝ) (m : Fin (n + 1)) :
    CSimplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  A_u_C (zeroAt u m)

noncomputable def wordOp_C {n : ℕ} : {N : ℕ} → Word n N → (CSimplex (n + 1) →L[ℝ] CSimplex (n + 1))
  | 0, _ => ContinuousLinearMap.id ℝ (CSimplex (n + 1))
  | _ + 1, w => (A_C_op (w 0)).comp (wordOp_C (fun t => w t.succ))

noncomputable def C_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    CSimplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n N => IsCompleteWord w), wordWeight u w • wordOp_C w

noncomputable def R_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    CSimplex (n + 1) →L[ℝ] CSimplex (n + 1) :=
  ∑ w ∈ Finset.univ.filter (fun w : Word n N => ¬ IsCompleteWord w), wordWeight u w • wordOp_C w

lemma toL2_A_u_C {n : ℕ} (u : Fin (n + 1) → ℝ) (h : CSimplex (n + 1)) :
    toL2 (A_u_C u h) = A_u u (toL2 h) := by
  simp only [A_u_C, A_u, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, toL2_A_C_op]

lemma toL2_wordOp_C {n : ℕ} : ∀ {N : ℕ} (w : Word n N) (h : CSimplex (n + 1)),
    toL2 (wordOp_C w h) = wordOp w (toL2 h)
  | 0, _, _ => rfl
  | _ + 1, w, h => by
    simp only [wordOp_C, wordOp, ContinuousLinearMap.comp_apply, toL2_A_C_op,
      toL2_wordOp_C (fun t => w t.succ)]

lemma toL2_R_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) (h : CSimplex (n + 1)) :
    toL2 (R_C u N h) = R_op u N (toL2 h) := by
  simp only [R_C, R_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, toL2_wordOp_C]

lemma toL2_C_C {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) (h : CSimplex (n + 1)) :
    toL2 (C_C u N h) = C_op u N (toL2 h) := by
  simp only [C_C, C_op, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, toL2_wordOp_C]

lemma toL2_A_u_C_pow {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) (h : CSimplex (n + 1)) :
    toL2 (((A_u_C u) ^ N) h) = ((A_u u) ^ N) (toL2 h) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ', pow_succ']
    change toL2 (A_u_C u (((A_u_C u) ^ N) h)) = A_u u (((A_u u) ^ N) (toL2 h))
    rw [toL2_A_u_C, ih]

lemma A_u_C_pow_eq_word_sum {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    (A_u_C u) ^ N = ∑ w : Word n N, wordWeight u w • wordOp_C w := by
  apply ContinuousLinearMap.ext; intro h
  apply toL2_injective
  rw [toL2_A_u_C_pow, A_u_pow_eq_word_sum]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    map_sum, map_smul, toL2_wordOp_C]

lemma A_u_C_pow_eq_C_add_R {n : ℕ} (u : Fin (n + 1) → ℝ) (N : ℕ) :
    (A_u_C u) ^ N = C_C u N + R_C u N := by
  rw [A_u_C_pow_eq_word_sum, C_C, R_C, Finset.sum_filter_add_sum_filter_not]

lemma wordOp_C_eq_wordRaw {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (h : CSimplex (n + 1)) (x : simplex (n + 1)),
      wordOp_C w h x = wordRaw w (extSimplex h) x.1
  | 0, w, h, x => by
    simp only [wordOp_C, ContinuousLinearMap.id_apply, wordRaw, wordMask, wordPt, ↓reduceIte,
      extSimplex_of_mem h x.2]
    have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [hpi, Measure.pi_pi]; simp
    rw [integral_const, smul_eq_mul, Measure.real, hvol0, ENNReal.toReal_one, one_mul]
  | N + 1, w, h, x => by
    let eN := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℝ) (0 : Fin (N + 1))
    have hmpN : MeasurePreserving eN.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (N + 1))).symm
    let i := w 0
    let w' : Word n N := fun t => w t.succ
    -- Integrability of `s ↦ if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0`
    have hint_s : Integrable (fun s : Fin (N + 1) → ℝ =>
        if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0) volume := by
      have hfin : volume {s : Fin (N + 1) → ℝ | wordMask w x.1 s} < ∞ :=
        lt_of_le_of_lt (measure_mono fun s hs => wordMask_imp_unitCube w x.1 s hs)
          (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      refine ((integrableOn_const (ne_of_lt hfin) (C := ‖h‖)).integrable_indicator
        (wordMask_measurableSet w x.1)).mono' ?_ ?_
      · have hcont_pt : Continuous (fun s : Fin (N + 1) → ℝ => wordPt w x.1 s) :=
          (wordPt_continuous w).comp (continuous_const.prodMk continuous_id)
        -- `wordMask w x.1 s` implies `wordPt w x.1 s ∈ simplex (n + 1)`!
        have hpt_mem : ∀ {M : ℕ} (v : Word n M) (y : Fin (n + 1) → ℝ) (r : Fin M → ℝ),
            y ∈ simplex (n + 1) → wordMask v y r → wordPt v y r ∈ simplex (n + 1) := by
          intro M; induction M with
          | zero => intro _ _ _ hy _; exact hy
          | succ M ih => intro v y r _ ⟨hm, hr⟩; exact ih (fun t => v t.succ) _ _ hm hr
        have hcont_on : ContinuousOn (fun s : Fin (N + 1) → ℝ => extSimplex h (wordPt w x.1 s))
            {s | wordMask w x.1 s} := by
          rw [continuousOn_iff_continuous_domRestrict]
          have hcomp : Continuous (fun s : {s : Fin (N + 1) → ℝ // wordMask w x.1 s} =>
              h ⟨wordPt w x.1 s.1, hpt_mem w x.1 s.1 x.2 s.2⟩) :=
            h.continuous.comp ((hcont_pt.comp continuous_subtype_val).subtype_mk _)
          exact hcomp.congr fun s => (extSimplex_of_mem h (hpt_mem w x.1 s.1 x.2 s.2)).symm
        have heq : (fun s : Fin (N + 1) → ℝ => if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0) =
            {s | wordMask w x.1 s}.indicator (fun s => extSimplex h (wordPt w x.1 s)) := by
          ext s; by_cases hm : wordMask w x.1 s <;> simp [hm]
        rw [heq]
        exact (aestronglyMeasurable_indicator_iff (wordMask_measurableSet w x.1)).mpr
          (hcont_on.aestronglyMeasurable (wordMask_measurableSet w x.1))
      · filter_upwards with s
        by_cases hm : wordMask w x.1 s
        · simp only [hm, ↓reduceIte, Set.indicator_of_mem (show s ∈ {s | wordMask w x.1 s} from hm),
            Real.norm_eq_abs]
          exact extSimplex_abs_le h _
        · simp [hm]
    have hprod : Integrable (fun p : ℝ × (Fin N → ℝ) =>
        if wordMask w x.1 (eN.symm p) then extSimplex h (wordPt w x.1 (eN.symm p)) else 0)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmpN.integrable_comp_emb eN.symm.measurableEmbedding).mpr hint_s
    simp only [wordOp_C, ContinuousLinearMap.comp_apply, A_C_op_apply, wordRaw]
    rw [← hmpN.integral_comp' (g := fun s => if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0),
      Measure.volume_eq_prod, integral_prod _ hprod]
    unfold A_raw T_op
    refine integral_congr_ae (Filter.Eventually.of_forall fun s₀ => ?_)
    have hupd : i.insertNth (α := fun _ => ℝ) s₀ (fun j => x.1 (i.succAbove j)) = Function.update x.1 i s₀ := by
      ext k; refine i.succAboveCases ?_ ?_ k
      · simp
      · intro r; simp [Fin.succAbove_ne]
    have he0 : ∀ s' : Fin N → ℝ, (eN.symm (s₀, s')) 0 = s₀ := fun s' =>
      Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s'
    have hes : ∀ s' : Fin N → ℝ, (fun t : Fin N => (eN.symm (s₀, s')) t.succ) = s' := fun s' => by
      ext t; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin (N + 1)) s₀ s' t
    dsimp only
    change onSimplex (n + 1) (extSimplex (wordOp_C w' h)) (i.insertNth s₀ (fun j => x.1 (i.succAbove j))) = _
    rw [onSimplex_extSimplex, hupd]
    by_cases hm : Function.update x.1 i s₀ ∈ simplex (n + 1)
    · rw [extSimplex_of_mem _ hm, wordOp_C_eq_wordRaw w' h ⟨Function.update x.1 i s₀, hm⟩]
      unfold wordRaw
      refine integral_congr_ae (Filter.Eventually.of_forall fun s' => ?_)
      simp only [wordMask, wordPt, he0, hes, hm, true_and, i, w']
    · rw [extSimplex_of_notMem _ hm]
      have h0 : (fun s' : Fin N → ℝ =>
          if wordMask w x.1 (eN.symm (s₀, s')) then extSimplex h (wordPt w x.1 (eN.symm (s₀, s'))) else 0) =
          fun _ => 0 := by
        ext s'; simp [wordMask, he0, hm, i]
      rw [h0, integral_zero]

/-! ### Step 4(ii)–(iv): Sup-Norm Contraction, Neumann Series, Strict Positivity & Global Lipschitz -/

/-- For any `h ∈ C(Δ_{n+1})`, `|wordOp_C w h x| ≤ wordOp_C w |h| x`. -/
lemma wordOp_C_nonneg {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) {h : CSimplex (n + 1)},
      (∀ x : simplex (n + 1), 0 ≤ h x) → ∀ x : simplex (n + 1), 0 ≤ wordOp_C w h x
  | 0, _, _, hh, x => hh x
  | _ + 1, w, _, hh, x => A_C_op_nonneg (w 0) (wordOp_C_nonneg (fun t => w t.succ) hh) x

lemma wordOp_C_mono {n : ℕ} {N : ℕ} (w : Word n N) {h₁ h₂ : CSimplex (n + 1)}
    (hle : ∀ x : simplex (n + 1), h₁ x ≤ h₂ x) (x : simplex (n + 1)) :
    wordOp_C w h₁ x ≤ wordOp_C w h₂ x := by
  have h := wordOp_C_nonneg w (h := h₂ - h₁) (fun y => sub_nonneg.mpr (hle y)) x
  rw [map_sub] at h
  change 0 ≤ wordOp_C w h₂ x - wordOp_C w h₁ x at h
  linarith

lemma A_u_C_nonneg {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {h : CSimplex (n + 1)} (hh : ∀ x : simplex (n + 1), 0 ≤ h x) (x : simplex (n + 1)) :
    0 ≤ A_u_C u h x := by
  simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  change 0 ≤ ∑ i : Fin (n + 1), u i * A_C_op i h x
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (A_C_op_nonneg i hh x)

lemma A_u_C_pow_nonneg {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (N : ℕ)
    {h : CSimplex (n + 1)} (hh : ∀ x : simplex (n + 1), 0 ≤ h x) (x : simplex (n + 1)) :
    0 ≤ ((A_u_C u) ^ N) h x := by
  induction N generalizing x with
  | zero => exact hh x
  | succ N ih =>
    rw [pow_succ']
    change 0 ≤ A_u_C u (((A_u_C u) ^ N) h) x
    exact A_u_C_nonneg hu ih x

/-- Pointwise absolute value `|h| ∈ C(Δ_k)`. -/
noncomputable def absC {k : ℕ} (h : CSimplex k) : CSimplex k :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => |h x|, continuous_abs.comp h.continuous⟩
    (2 * ‖h‖)
    (fun x y => by
      rw [Real.dist_eq]
      have h1 : |h x| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h x
      have h2 : |h y| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h y
      calc abs (|h x| - |h y|) ≤ |h x| + |h y| := by
            rw [abs_le]; constructor <;> linarith [abs_nonneg (h x), abs_nonneg (h y)]
        _ ≤ ‖h‖ + ‖h‖ := add_le_add h1 h2
        _ = 2 * ‖h‖ := by ring)

lemma absC_apply {k : ℕ} (h : CSimplex k) (x : simplex k) : absC h x = |h x| := rfl

lemma absC_norm {k : ℕ} (h : CSimplex k) : ‖absC h‖ = ‖h‖ := by
  refine le_antisymm ?_ ?_
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg h)]
    intro x; rw [absC_apply, Real.norm_eq_abs, abs_abs]
    simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h x
  · rw [BoundedContinuousFunction.norm_le (norm_nonneg (absC h))]
    intro x
    have h1 := BoundedContinuousFunction.norm_coe_le_norm (absC h) x
    simpa [absC_apply, Real.norm_eq_abs] using h1

/-- Constant `1` function in `C(Δ_k)`. -/
def oneC (k : ℕ) : CSimplex k :=
  BoundedContinuousFunction.const (simplex k) (1 : ℝ)

lemma oneC_apply {k : ℕ} (x : simplex k) : oneC k x = 1 := rfl

lemma wordOp_C_abs_le {n N : ℕ} (w : Word n N) (h : CSimplex (n + 1)) (x : simplex (n + 1)) :
    |wordOp_C w h x| ≤ wordOp_C w (absC h) x := by
  rw [abs_le]
  constructor
  · have hle := wordOp_C_mono w (h₁ := -absC h) (h₂ := h) (fun y => by
      change -|h y| ≤ h y; exact neg_abs_le (h y)) x
    rw [map_neg] at hle
    exact hle
  · exact wordOp_C_mono w (fun y => le_abs_self (h y)) x

/-- **Step 4(ii): Sup-Norm Contraction on `(T_del_C u m)^N`:**
Given a continuous everywhere positive eigenfunction `g_m ∈ C(Δ_{n+1})` for `delWeight u m`
with `0 < α ≤ g_m ≤ β`, every `N ≥ 1` obeys `‖(T_del_C u m)^N‖ ≤ (β / α) * (M_var (delWeight u m))^N`. -/
theorem T_del_C_pow_norm_le {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (m : Fin (n + 2)) {g_m : CSimplex (n + 1)} {α β : ℝ}
    (hα_pos : 0 < α) (hα : ∀ y : simplex (n + 1), α ≤ g_m y)
    (hβ : ∀ y : simplex (n + 1), g_m y ≤ β)
    (hg_eig : A_u_C (delWeight u m) g_m = M_var (delWeight u m) • g_m)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖(T_del_C u m) ^ N‖ ≤ (β / α) * (M_var (delWeight u m)) ^ N := by
  have hβ_nn : 0 ≤ β := le_trans (le_of_lt hα_pos) (le_trans (hα ⟨0, by simp [simplex]⟩) (hβ ⟨0, by simp [simplex]⟩))
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg hβ_nn (le_of_lt hα_pos)) (pow_nonneg (M_var_nonneg _) N)) fun h => ?_
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (div_nonneg hβ_nn (le_of_lt hα_pos))
    (pow_nonneg (M_var_nonneg _) N)) (norm_nonneg h))]
  intro x
  rw [Real.norm_eq_abs]
  -- Define the frozen-slice lifted function `gC(x) := g_m(x_{\setminus m} / (1 - x_m))` for `x_m < 1`
  -- Wait: for fixed `z := x.1 m`, if `z = 1`, then `(T_del_C u m f) x = 0` for ALL `f`!
  by_cases hxm1 : x.1 m = 1
  · -- At `x = e_m` (`x_m = 1`), for every `j ≠ m`, `1 - ∑_{ℓ ≠ j} x_ℓ = 0`, so `A_C_op j f x = 0`!
    have hzero_step : ∀ (f : CSimplex (n + 2)), T_del_C u m f x = 0 := fun f => by
      simp only [T_del_C, A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
      change ∑ i : Fin (n + 2), zeroAt u m i * A_C_op i f x = 0
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases him : i = m
      · simp [zeroAt, him]
      · rw [A_C_op_apply]; unfold A_raw T_op
        have hsum_ge1 : 1 ≤ ∑ j : Fin (n + 1), x.1 (i.succAbove j) := by
          have hex : ∃ j₀ : Fin (n + 1), i.succAbove j₀ = m := by
            have hne : m ≠ i := Ne.symm him
            revert hne
            refine i.succAboveCases ?_ ?_ m
            · intro h; exact absurd rfl h
            · intro j _; exact ⟨j, rfl⟩
          obtain ⟨j₀, hj₀⟩ := hex
          calc (1 : ℝ) = x.1 (i.succAbove j₀) := by rw [hj₀, hxm1]
            _ ≤ ∑ j : Fin (n + 1), x.1 (i.succAbove j) :=
                Finset.single_le_sum (fun j _ => x.2.1 (i.succAbove j)) (Finset.mem_univ j₀)
        have hae0 : (fun s : ℝ => onSimplex (n + 2) (extSimplex f) (i.insertNth s (fun j => x.1 (i.succAbove j)))) =ᵐ[volume]
            fun _ => (0 : ℝ) := by
          have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
            have hs0 : {a : ℝ | ¬ a ≠ 0} = {(0 : ℝ)} := by ext a; simp
            rw [ae_iff, hs0, Real.volume_singleton]
          filter_upwards [hne0] with s hs0
          have hnot : i.insertNth s (fun j => x.1 (i.succAbove j)) ∉ simplex (n + 2) := by
            rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩
            have : s = 0 := by linarith
            exact hs0 this
          rw [onSimplex, Set.indicator_of_notMem hnot]
        rw [integral_congr_ae hae0, integral_zero, mul_zero]
    cases N with
    | zero => omega
    | succ N' =>
      rw [pow_succ']
      change |T_del_C u m (((T_del_C u m) ^ N') h) x| ≤ _
      rw [hzero_step, abs_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg hβ_nn (le_of_lt hα_pos))
        (pow_nonneg (M_var_nonneg _) (N' + 1))) (norm_nonneg h)
  · -- Case `x.1 m < 1`: prove slicewise bound by induction on `k : ℕ` for ALL points with `y.1 m = z`!
    let z : ℝ := x.1 m
    have hz1 : z < 1 := lt_of_le_of_ne (simplex_subset_unitCube (n + 2) x.2 m (Set.mem_univ m)).2 hxm1
    have h1z : 0 < 1 - z := sub_pos.mpr hz1
    have hz0 : 0 ≤ z := x.2.1 m
    -- Slice projection `y ∈ Δ_{n+2}` with `y_m = z` maps to `π y := (1 - z)⁻¹ • y_{\setminus m} ∈ Δ_{n+1}`
    have hπ_mem : ∀ y : simplex (n + 2), y.1 m = z →
        (1 - z)⁻¹ • (fun j : Fin (n + 1) => y.1 (m.succAbove j)) ∈ simplex (n + 1) := by
      intro y hyz
      refine (mem_scaledSimplex_smul h1z _).mp ?_
      rw [smul_inv_smul₀ (ne_of_gt h1z)]
      refine ⟨fun j => y.2.1 _, ?_⟩
      have := Fin.sum_univ_succAbove y.1 m
      linarith [y.2.2, hyz]
    -- Prove by induction on `k` that for EVERY `y : simplex (n + 2)` with `y.1 m = z`:
    -- `|((T_del_C u m)^k h) y| ≤ (‖h‖ / α) * (1 - z)^k * (M_var (delWeight u m))^k * g_m ⟨π y, ...⟩`!
    have hslice_ind : ∀ (k : ℕ) (y : simplex (n + 2)) (hyz : y.1 m = z),
        |((T_del_C u m) ^ k) h y| ≤
          (‖h‖ / α) * (1 - z) ^ k * (M_var (delWeight u m)) ^ k *
            g_m ⟨(1 - z)⁻¹ • (fun j : Fin (n + 1) => y.1 (m.succAbove j)), hπ_mem y hyz⟩ := by
      intro k
      induction k with
      | zero =>
        intro y hyz
        simp only [pow_zero, mul_one]
        change |h y| ≤ _
        have h1 : |h y| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm h y
        have h2 := hα ⟨(1 - z)⁻¹ • (fun j => y.1 (m.succAbove j)), hπ_mem y hyz⟩
        have h3 : ‖h‖ = (‖h‖ / α) * α := by field_simp [ne_of_gt hα_pos]
        rw [h3] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (div_nonneg (norm_nonneg h) (le_of_lt hα_pos)))
      | succ k ih =>
        intro y hyz
        rw [pow_succ']
        change |T_del_C u m (((T_del_C u m) ^ k) h) y| ≤ _
        set Ck : ℝ := (‖h‖ / α) * (1 - z) ^ k * (M_var (delWeight u m)) ^ k
        have hCk_nn : 0 ≤ Ck := mul_nonneg (mul_nonneg (div_nonneg (norm_nonneg h) (le_of_lt hα_pos))
          (pow_nonneg (le_of_lt h1z) k)) (pow_nonneg (M_var_nonneg _) k)
        let f_k : CSimplex (n + 2) := ((T_del_C u m) ^ k) h
        let v_y : simplex (n + 1) := ⟨(1 - z)⁻¹ • (fun j => y.1 (m.succAbove j)), hπ_mem y hyz⟩
        -- For each `j : Fin (n + 1)`, bound `|A_C_op (m.succAbove j) f_k y| ≤ Ck * (1 - z) * A_C_op j g_m v_y`!
        have hcoord_bd : ∀ j : Fin (n + 1),
            |A_C_op (m.succAbove j) f_k y| ≤ Ck * (1 - z) * A_C_op j g_m v_y := by
          intro j
          let i := m.succAbove j
          rw [A_C_op_apply, A_C_op_apply]
          unfold A_raw T_op
          -- Rescale `s = (1 - z) * r` in the `A_C_op i` integral!
          have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
            (fun r : ℝ => onSimplex (n + 1) (extSimplex g_m) (j.insertNth r (fun q => v_y.1 (j.succAbove q))))
            (le_of_lt h1z)
          simp only [Module.finrank_self, pow_one, smul_eq_mul] at hscale
          rw [mul_assoc, ← hscale, ← integral_const_mul]
          -- Show `onSimplex f_k (i.insertNth s y_{\setminus i})` is bounded pointwise by `Ck * extSimplex g_m (...)`!
          let a : ℝ := 1 - ∑ r : Fin (n + 1), y.1 (i.succAbove r)
          have ha0 : 0 ≤ a := by simp only [a]; have := Fin.sum_univ_succAbove y.1 i; linarith [y.2.1 i, y.2.2]
          have hy_iff : ∀ s : ℝ, i.insertNth s (fun r => y.1 (i.succAbove r)) ∈ simplex (n + 2) ↔ s ∈ Icc (0 : ℝ) a := by
            intro s; rw [mem_simplex_insertNth]
            have hsy : (fun r : Fin (n + 1) => y.1 (i.succAbove r)) ∈ simplex (n + 1) :=
              ⟨fun r => y.2.1 _, by have := Fin.sum_univ_succAbove y.1 i; linarith [y.2.1 i, y.2.2]⟩
            simp [hsy, a]
          have hvec_eq : ∀ s : ℝ,
              (1 - z)⁻¹ • (fun r : Fin (n + 1) => (i.insertNth (α := fun _ => ℝ) s (fun q => y.1 (i.succAbove q))) (m.succAbove r)) =
              j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q)) := by
            intro s; ext r
            have hupd : i.insertNth (α := fun _ => ℝ) s (fun q => y.1 (i.succAbove q)) = Function.update y.1 i s := by
              ext t; refine i.succAboveCases ?_ ?_ t
              · simp
              · intro q; simp [Fin.succAbove_ne]
            rw [hupd]
            refine j.succAboveCases ?_ ?_ r
            · simp [i, Function.update]
            · intro q
              have hne : m.succAbove (j.succAbove q) ≠ i := fun h =>
                j.succAbove_ne q (Fin.succAbove_right_injective h)
              simp [Function.update, hne, v_y]
          have hm_unchanged : ∀ s : ℝ,
              (i.insertNth (α := fun _ => ℝ) s (fun q => y.1 (i.succAbove q))) m = z := fun s => by
            have hupd : i.insertNth (α := fun _ => ℝ) s (fun q => y.1 (i.succAbove q)) = Function.update y.1 i s := by
              ext t; refine i.succAboveCases ?_ ?_ t
              · simp
              · intro q; simp [Fin.succAbove_ne]
            rw [hupd, Function.update_of_ne (Ne.symm (m.succAbove_ne j)), hyz]
          -- Integrability of LHS and RHS in `s`
          have hint_L : Integrable (fun s : ℝ =>
              |onSimplex (n + 2) (extSimplex f_k) (i.insertNth s (fun q => y.1 (i.succAbove q)))|) volume := by
            rw [onSimplex_extSimplex]
            refine ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) a) (C := ‖f_k‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
            · have hmap : Continuous (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s (fun q => y.1 (i.succAbove q))) := by
                refine continuous_pi fun t => ?_; refine i.succAboveCases ?_ ?_ t
                · simp only [Fin.insertNth_apply_same]; exact continuous_id
                · intro q; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
              have hcont : ContinuousOn (fun s : ℝ => |extSimplex f_k (i.insertNth s (fun q => y.1 (i.succAbove q)))|) (Icc 0 a) := by
                rw [continuousOn_iff_continuous_domRestrict]
                have hcomp : Continuous (fun s : Icc (0 : ℝ) a => |f_k ⟨i.insertNth s.1 _, (hy_iff s.1).mpr s.2⟩|) :=
                  (continuous_abs.comp f_k.continuous).comp ((hmap.comp continuous_subtype_val).subtype_mk _)
                exact hcomp.congr fun s => by
                  change |f_k _| = |extSimplex f_k _|; rw [extSimplex_of_mem f_k ((hy_iff s.1).mpr s.2)]
              have heq : (fun s : ℝ => |extSimplex f_k (i.insertNth s (fun q => y.1 (i.succAbove q)))|) =
                  (Icc (0 : ℝ) a).indicator (fun s => |extSimplex f_k (i.insertNth s (fun q => y.1 (i.succAbove q)))|) := by
                ext s; by_cases hs : s ∈ Icc (0 : ℝ) a
                · simp [hs]
                · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem f_k (fun hm => hs ((hy_iff s).mp hm)), abs_zero]
              rw [heq]
              exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
                (hcont.aestronglyMeasurable measurableSet_Icc)
            · filter_upwards with s
              by_cases hs : s ∈ Icc (0 : ℝ) a
              · simp only [Set.indicator_of_mem hs, Real.norm_eq_abs, abs_abs]; exact extSimplex_abs_le f_k _
              · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem f_k (fun hm => hs ((hy_iff s).mp hm))]; simp
          have hint_R : Integrable (fun s : ℝ =>
              Ck * onSimplex (n + 1) (extSimplex g_m) (j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q)))) volume := by
            rw [onSimplex_extSimplex]
            have h1 : Integrable (fun r : ℝ => extSimplex g_m (j.insertNth r (fun q => v_y.1 (j.succAbove q)))) volume := by
              let av : ℝ := 1 - ∑ q : Fin n, v_y.1 (j.succAbove q)
              have hav_iff : ∀ r : ℝ, j.insertNth r (fun q => v_y.1 (j.succAbove q)) ∈ simplex (n + 1) ↔ r ∈ Icc (0 : ℝ) av := by
                intro r; rw [mem_simplex_insertNth]
                have hsv : (fun q : Fin n => v_y.1 (j.succAbove q)) ∈ simplex n :=
                  ⟨fun q => v_y.2.1 _, by have := Fin.sum_univ_succAbove v_y.1 j; linarith [v_y.2.1 j, v_y.2.2]⟩
                simp [hsv, av]
              refine ((integrableOn_const (μ := volume) (s := Icc (0 : ℝ) av) (C := ‖g_m‖) (by simp)).integrable_indicator measurableSet_Icc).mono' ?_ ?_
              · have hmap : Continuous (fun r : ℝ => j.insertNth (α := fun _ => ℝ) r (fun q => v_y.1 (j.succAbove q))) := by
                  refine continuous_pi fun t => ?_; refine j.succAboveCases ?_ ?_ t
                  · simp only [Fin.insertNth_apply_same]; exact continuous_id
                  · intro q; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
                have hcont : ContinuousOn (fun r : ℝ => extSimplex g_m (j.insertNth r (fun q => v_y.1 (j.succAbove q)))) (Icc 0 av) := by
                  rw [continuousOn_iff_continuous_domRestrict]
                  have hcomp : Continuous (fun r : Icc (0 : ℝ) av => g_m ⟨j.insertNth r.1 _, (hav_iff r.1).mpr r.2⟩) :=
                    g_m.continuous.comp ((hmap.comp continuous_subtype_val).subtype_mk _)
                  exact hcomp.congr fun r => (extSimplex_of_mem g_m ((hav_iff r.1).mpr r.2)).symm
                have heq : (fun r : ℝ => extSimplex g_m (j.insertNth r (fun q => v_y.1 (j.succAbove q)))) =
                    (Icc (0 : ℝ) av).indicator (fun r => extSimplex g_m (j.insertNth r (fun q => v_y.1 (j.succAbove q)))) := by
                  ext r; by_cases hr : r ∈ Icc (0 : ℝ) av
                  · simp [hr]
                  · rw [Set.indicator_of_notMem hr, extSimplex_of_notMem g_m (fun hm => hr ((hav_iff r).mp hm))]
                rw [heq]
                exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
                  (hcont.aestronglyMeasurable measurableSet_Icc)
              · filter_upwards with r
                by_cases hr : r ∈ Icc (0 : ℝ) av
                · simp only [Set.indicator_of_mem hr, Real.norm_eq_abs]; exact extSimplex_abs_le g_m _
                · rw [Set.indicator_of_notMem hr, extSimplex_of_notMem g_m (fun hm => hr ((hav_iff r).mp hm))]; simp
            exact (h1.comp_mul_left' (inv_ne_zero (ne_of_gt h1z))).const_mul Ck
          calc |∫ s : ℝ, onSimplex (n + 2) (extSimplex f_k) (i.insertNth s (fun q => y.1 (i.succAbove q)))|
              ≤ ∫ s : ℝ, |onSimplex (n + 2) (extSimplex f_k) (i.insertNth s (fun q => y.1 (i.succAbove q)))| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ s : ℝ, Ck * onSimplex (n + 1) (extSimplex g_m) (j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q))) := by
                refine integral_mono hint_L hint_R fun s => ?_
                rw [onSimplex_extSimplex, onSimplex_extSimplex]
                by_cases hs : i.insertNth s (fun q => y.1 (i.succAbove q)) ∈ simplex (n + 2)
                · let y_s : simplex (n + 2) := ⟨i.insertNth s (fun q => y.1 (i.succAbove q)), hs⟩
                  have hys_z : y_s.1 m = z := hm_unchanged s
                  have hmem_v : j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q)) ∈ simplex (n + 1) := by
                    rw [← hvec_eq s]; exact hπ_mem y_s hys_z
                  rw [extSimplex_of_mem f_k hs, extSimplex_of_mem g_m hmem_v]
                  have hsub_eq : (⟨j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q)), hmem_v⟩ : simplex (n + 1)) =
                      ⟨(1 - z)⁻¹ • (fun r => y_s.1 (m.succAbove r)), hπ_mem y_s hys_z⟩ :=
                    Subtype.ext (hvec_eq s).symm
                  rw [hsub_eq]
                  exact ih y_s hys_z
                · rw [extSimplex_of_notMem f_k hs, abs_zero]
                  refine mul_nonneg hCk_nn ?_
                  by_cases hm' : j.insertNth ((1 - z)⁻¹ * s) (fun q => v_y.1 (j.succAbove q)) ∈ simplex (n + 1)
                  · rw [extSimplex_of_mem g_m hm']; exact le_trans (le_of_lt hα_pos) (hα _)
                  · rw [extSimplex_of_notMem g_m hm']
        -- Sum `hcoord_bd` over `j : Fin (n + 1)` and apply `hg_eig`!
        simp only [T_del_C, A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
        change |∑ i : Fin (n + 2), zeroAt u m i * A_C_op i f_k y| ≤ _
        rw [Fin.sum_univ_succAbove (fun i => zeroAt u m i * A_C_op i f_k y) m]
        simp only [zeroAt, ↓reduceIte, zero_mul, zero_add, Fin.succAbove_ne]
        calc |∑ j : Fin (n + 1), u (m.succAbove j) * A_C_op (m.succAbove j) f_k y|
            ≤ ∑ j : Fin (n + 1), |u (m.succAbove j) * A_C_op (m.succAbove j) f_k y| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin (n + 1), delWeight u m j * |A_C_op (m.succAbove j) f_k y| := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_nonneg (hu _)]; rfl
          _ ≤ ∑ j : Fin (n + 1), delWeight u m j * (Ck * (1 - z) * A_C_op j g_m v_y) :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcoord_bd j) (hu _)
          _ = Ck * (1 - z) * (∑ j : Fin (n + 1), delWeight u m j * A_C_op j g_m v_y) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          _ = Ck * (1 - z) * (A_u_C (delWeight u m) g_m v_y) := by
              congr 1
              simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]; rfl
          _ = Ck * (1 - z) * (M_var (delWeight u m) * g_m v_y) := by
              rw [hg_eig]; rfl
          _ = (‖h‖ / α) * (1 - z) ^ (k + 1) * (M_var (delWeight u m)) ^ (k + 1) * g_m v_y := by
              simp only [Ck]; ring
    have hN_bd := hslice_ind N x rfl
    have h1z_pow : (1 - z) ^ N ≤ 1 := pow_le_one₀ (le_of_lt h1z) (by linarith)
    have hg_le : g_m ⟨(1 - z)⁻¹ • (fun j => x.1 (m.succAbove j)), hπ_mem x rfl⟩ ≤ β := hβ _
    have hcoeff_nn : 0 ≤ (‖h‖ / α) * (M_var (delWeight u m)) ^ N :=
      mul_nonneg (div_nonneg (norm_nonneg h) (le_of_lt hα_pos)) (pow_nonneg (M_var_nonneg _) N)
    calc |((T_del_C u m) ^ N) h x|
        ≤ (‖h‖ / α) * (1 - z) ^ N * (M_var (delWeight u m)) ^ N *
            g_m ⟨(1 - z)⁻¹ • (fun j => x.1 (m.succAbove j)), hπ_mem x rfl⟩ := hN_bd
      _ ≤ (‖h‖ / α) * 1 * (M_var (delWeight u m)) ^ N * β := by
          have h1 : (‖h‖ / α) * (1 - z) ^ N * (M_var (delWeight u m)) ^ N ≤
              (‖h‖ / α) * 1 * (M_var (delWeight u m)) ^ N := by
            have := mul_le_mul_of_nonneg_left h1z_pow (div_nonneg (norm_nonneg h) (le_of_lt hα_pos))
            exact mul_le_mul_of_nonneg_right this (pow_nonneg (M_var_nonneg _) N)
          exact mul_le_mul h1 hg_le (le_trans (le_of_lt hα_pos) (hα _)) (by linarith)
      _ = (β / α) * (M_var (delWeight u m)) ^ N * ‖h‖ := by ring

/-- Pointwise incomplete-word union bound in `C(Δ_{n+2})`:
`‖R_C u N‖ ≤ ∑ m, ‖(T_del_C u m)^N‖`. -/
lemma R_C_norm_le_sum_T_del_C {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (N : ℕ) :
    ‖R_C u N‖ ≤ ∑ m : Fin (n + 2), ‖(T_del_C u m) ^ N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun m _ => norm_nonneg ((T_del_C u m) ^ N)) fun h => ?_
  rw [BoundedContinuousFunction.norm_le
    (mul_nonneg (Finset.sum_nonneg fun m _ => norm_nonneg ((T_del_C u m) ^ N)) (norm_nonneg h))]
  intro x
  rw [Real.norm_eq_abs]
  have hsum_T : ∑ m : Fin (n + 2), ((T_del_C u m) ^ N) (absC h) x =
      ∑ w : Word (n + 1) N, (∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) * wordOp_C w (absC h) x := by
    have h1 : ∀ m : Fin (n + 2), ((T_del_C u m) ^ N) (absC h) x =
        ∑ w : Word (n + 1) N, wordWeight (zeroAt u m) w * wordOp_C w (absC h) x := fun m => by
      rw [T_del_C, A_u_C_pow_eq_word_sum]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]; rfl
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => by rw [Finset.sum_mul]
  have hcoeff : ∀ w : Word (n + 1) N,
      (if ¬ IsCompleteWord w then wordWeight u w else 0) ≤
        ∑ m : Fin (n + 2), wordWeight (zeroAt u m) w := by
    intro w
    have hnn_m : ∀ m : Fin (n + 2), 0 ≤ wordWeight (zeroAt u m) w := fun m =>
      wordWeight_nonneg (fun j => by simp only [zeroAt]; split_ifs <;> [exact le_rfl; exact hu j]) w
    by_cases hc : IsCompleteWord w
    · simp only [hc, not_true_eq_false, ↓reduceIte]; exact Finset.sum_nonneg fun m _ => hnn_m m
    · simp only [hc, not_false_eq_true, ↓reduceIte]
      have hinc : ∃ m₀ : Fin (n + 2), ∀ t : Fin N, w t ≠ m₀ := by
        unfold IsCompleteWord at hc; push Not at hc; exact hc
      obtain ⟨m₀, hm₀⟩ := hinc
      have heq : wordWeight u w = wordWeight (zeroAt u m₀) w := by
        unfold wordWeight; refine Finset.prod_congr rfl fun t _ => by simp [zeroAt, hm₀ t]
      rw [heq]
      exact Finset.single_le_sum (fun m _ => hnn_m m) (Finset.mem_univ m₀)
  have hR_le : |R_C u N h x| ≤ ∑ m : Fin (n + 2), ((T_del_C u m) ^ N) (absC h) x := by
    rw [hsum_T]
    simp only [R_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
    change |∑ w ∈ Finset.univ.filter (fun w : Word (n + 1) N => ¬ IsCompleteWord w),
      wordWeight u w * wordOp_C w h x| ≤ _
    calc |∑ w ∈ Finset.univ.filter (fun w : Word (n + 1) N => ¬ IsCompleteWord w),
            wordWeight u w * wordOp_C w h x|
        ≤ ∑ w ∈ Finset.univ.filter (fun w : Word (n + 1) N => ¬ IsCompleteWord w),
            |wordWeight u w * wordOp_C w h x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ Finset.univ.filter (fun w : Word (n + 1) N => ¬ IsCompleteWord w),
            wordWeight u w * wordOp_C w (absC h) x := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [abs_mul, abs_of_nonneg (wordWeight_nonneg hu w)]
          exact mul_le_mul_of_nonneg_left (wordOp_C_abs_le w h x) (wordWeight_nonneg hu w)
      _ = ∑ w : Word (n + 1) N, (if ¬ IsCompleteWord w then wordWeight u w else 0) * wordOp_C w (absC h) x := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun w _ => by split_ifs <;> simp
      _ ≤ ∑ w : Word (n + 1) N, (∑ m : Fin (n + 2), wordWeight (zeroAt u m) w) * wordOp_C w (absC h) x :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hcoeff w)
            (wordOp_C_nonneg w (fun y => abs_nonneg _) x)
  calc |R_C u N h x|
      ≤ ∑ m : Fin (n + 2), ((T_del_C u m) ^ N) (absC h) x := hR_le
    _ ≤ ∑ m : Fin (n + 2), ‖(T_del_C u m) ^ N‖ * ‖h‖ := by
        refine Finset.sum_le_sum fun m _ => ?_
        have h1 : ((T_del_C u m) ^ N) (absC h) x ≤ ‖((T_del_C u m) ^ N) (absC h)‖ :=
          le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (((T_del_C u m) ^ N) (absC h)) x)
        have h2 := ContinuousLinearMap.le_opNorm ((T_del_C u m) ^ N) (absC h)
        rw [absC_norm] at h2
        exact le_trans h1 h2
    _ = (∑ m : Fin (n + 2), ‖(T_del_C u m) ^ N‖) * ‖h‖ := by rw [Finset.sum_mul]

/-- Pointwise single-sweep origin bridge for continuous nonnegative functions:
`(wordOp_C (fun i => i) h) x ≥ ∫_{y ∈ (1 - ∑ x_i) Δ_{n+1}} extSimplex h y` for ALL `x ∈ Δ_{n+1}`! -/
lemma T_full_C_ge_scaledSimplex {n : ℕ} {h : CSimplex (n + 1)}
    (hh : ∀ y : simplex (n + 1), 0 ≤ h y) (x : simplex (n + 1)) :
    (∫ y in scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x.1 i), extSimplex h y) ≤
      wordOp_C (fun i : Fin (n + 1) => i) h x := by
  rw [wordOp_C_eq_wordRaw]
  unfold wordRaw
  have hw_comp : IsCompleteWord (fun i : Fin (n + 1) => i) := fun i => ⟨i, rfl⟩
  have hpt_id : ∀ s : Fin (n + 1) → ℝ, wordPt (fun i : Fin (n + 1) => i) x.1 s = s := fun s => by
    ext j
    rw [wordPt_complete_eq_lastIdx (fun i : Fin (n + 1) => i) hw_comp x.1 s j]
    have hidx : lastIdx (fun i : Fin (n + 1) => i) hw_comp j = j := lastIdx_spec _ hw_comp j
    rw [hidx]
  -- Show `s ∈ scaledSimplex (n + 1) (1 - ∑ x) → wordMask (fun i => i) x.1 s`!
  have hmask_of_scaled : ∀ {M : ℕ} (v : Word n M) (y : Fin (n + 1) → ℝ) (r : Fin M → ℝ),
      y ∈ simplex (n + 1) → (∀ t, 0 ≤ r t) →
      (∑ t : Fin M, r t) + ∑ i : Fin (n + 1), y i ≤ 1 → wordMask v y r := by
    intro M
    induction M with
    | zero => intro _ _ _ _ _ _; trivial
    | succ M ih =>
      intro v y r hy hr hsum
      have hupd_mem : Function.update y (v 0) (r 0) ∈ simplex (n + 1) := by
        refine ⟨fun k => ?_, ?_⟩
        · by_cases hk : k = v 0
          · subst hk; simp [Function.update, hr 0]
          · simp [Function.update, hk, hy.1 k]
        · have hsu : ∑ k : Fin (n + 1), Function.update y (v 0) (r 0) k =
              r 0 + ∑ k : Fin (n + 1), y k - y (v 0) := by
            rw [Fin.sum_univ_succAbove _ (v 0), Fin.sum_univ_succAbove y (v 0)]
            simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
            ring
          rw [hsu]
          have hr0 : r 0 ≤ ∑ t : Fin (M + 1), r t :=
            Finset.single_le_sum (fun t _ => hr t) (Finset.mem_univ 0)
          linarith [hy.1 (v 0)]
      refine ⟨hupd_mem, ih (fun t => v t.succ) (Function.update y (v 0) (r 0)) (fun t => r t.succ)
        hupd_mem (fun t => hr t.succ) ?_⟩
      have hsu : ∑ k : Fin (n + 1), Function.update y (v 0) (r 0) k =
          r 0 + ∑ k : Fin (n + 1), y k - y (v 0) := by
        rw [Fin.sum_univ_succAbove _ (v 0), Fin.sum_univ_succAbove y (v 0)]
        simp only [Function.update_self, Function.update_of_ne (Fin.succAbove_ne _ _)]
        ring
      rw [hsu]
      rw [Fin.sum_univ_succ] at hsum
      linarith [hy.1 (v 0)]
  have hmeas_sc : MeasurableSet (scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x.1 i)) := by
    have h1 : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} := by
      have heq : {y : Fin (n + 1) → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin (n + 1), {y | (0 : ℝ) ≤ y i} := by ext; simp
      rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (continuous_apply i).measurable
    have h2 : MeasurableSet {y : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), y i ≤ 1 - ∑ i : Fin (n + 1), x.1 i} :=
      measurableSet_le (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable) measurable_const
    exact h1.inter h2
  rw [← integral_indicator hmeas_sc]
  have hint_R : Integrable (fun s : Fin (n + 1) → ℝ =>
      if wordMask (fun i : Fin (n + 1) => i) x.1 s then extSimplex h (wordPt (fun i => i) x.1 s) else 0) volume := by
    have heq : (fun s : Fin (n + 1) → ℝ =>
        if wordMask (fun i : Fin (n + 1) => i) x.1 s then extSimplex h (wordPt (fun i => i) x.1 s) else 0) =
        {s | wordMask (fun i => i) x.1 s}.indicator (extSimplex h) := by
      ext s; by_cases hm : wordMask (fun i => i) x.1 s <;> simp [hm, hpt_id s]
    rw [heq]
    exact (extSimplex_integrable_vol h).indicator (wordMask_measurableSet _ x.1)
  refine integral_mono ((extSimplex_integrable_vol h).indicator hmeas_sc) hint_R fun s => ?_
  rw [hpt_id s]
  by_cases hs : s ∈ scaledSimplex (n + 1) (1 - ∑ i : Fin (n + 1), x.1 i)
  · have hmask : wordMask (fun i : Fin (n + 1) => i) x.1 s :=
      hmask_of_scaled (fun i => i) x.1 s x.2 hs.1 (by linarith [hs.2])
    simp only [Set.indicator_of_mem hs, hmask, ↓reduceIte, le_rfl]
  · rw [Set.indicator_of_notMem hs]
    split_ifs
    · by_cases hsm : s ∈ simplex (n + 1)
      · rw [extSimplex_of_mem h hsm]; exact hh _
      · rw [extSimplex_of_notMem h hsm]
    · exact le_rfl

/-- `l1Dist (wordPt w x s) (wordPt w x' s) ≤ l1Dist x x'`. -/
lemma l1Dist_wordPt_le {n : ℕ} :
    ∀ {N : ℕ} (w : Word n N) (x x' : Fin (n + 1) → ℝ) (s : Fin N → ℝ),
      l1Dist (wordPt w x s) (wordPt w x' s) ≤ l1Dist x x'
  | 0, _, _, _, _ => le_rfl
  | _ + 1, w, x, x', s =>
      le_trans (l1Dist_wordPt_le (fun t => w t.succ) _ _ _) (l1Dist_update_le x x' (w 0) (s 0))

/-- **Step 4(iv): Word-Level Modulus of Continuity Estimate:**
For any word `w : Word n N`, `h ∈ C(Δ_{n+1})`, `x, x' ∈ Δ_{n+1}`, and modulus bound `ω ≥ 0`
on `l1Dist ≤ d` (where `l1Dist x.1 x'.1 ≤ d`):
- if `IsCompleteWord w`: `|wordOp_C w h x - wordOp_C w h x'| ≤ ‖h‖ * N * l1Dist x.1 x'.1`;
- in general: `|wordOp_C w h x - wordOp_C w h x'| ≤ ‖h‖ * N * l1Dist x.1 x'.1 + ω * wordOp_C w (oneC (n + 1)) x`. -/
lemma wordOp_C_sub_le {n N : ℕ} (w : Word n N) (h : CSimplex (n + 1))
    {x x' : simplex (n + 1)} {d ω : ℝ} (hdist : l1Dist x.1 x'.1 ≤ d) (hω_nn : 0 ≤ ω)
    (hω : ∀ y y' : simplex (n + 1), l1Dist y.1 y'.1 ≤ d → |h y - h y'| ≤ ω) :
    |wordOp_C w h x - wordOp_C w h x'| ≤
      ‖h‖ * (N : ℝ) * l1Dist x.1 x'.1 +
        if IsCompleteWord w then 0 else ω * wordOp_C w (oneC (n + 1)) x := by
  rw [wordOp_C_eq_wordRaw, wordOp_C_eq_wordRaw, wordOp_C_eq_wordRaw]
  unfold wordRaw
  have hpt_mem : ∀ {M : ℕ} (v : Word n M) (y : Fin (n + 1) → ℝ) (r : Fin M → ℝ),
      y ∈ simplex (n + 1) → wordMask v y r → wordPt v y r ∈ simplex (n + 1) := by
    intro M; induction M with
    | zero => intro _ _ _ hy _; exact hy
    | succ M ih => intro v y r _ ⟨hm, hr⟩; exact ih (fun t => v t.succ) _ _ hm hr
  have hint_word : ∀ (f : CSimplex (n + 1)) (z : simplex (n + 1)),
      Integrable (fun s : Fin N → ℝ => if wordMask w z.1 s then extSimplex f (wordPt w z.1 s) else 0) volume := by
    intro f z
    have hfin : volume {s : Fin N → ℝ | wordMask w z.1 s} < ∞ :=
      lt_of_le_of_lt (measure_mono fun s hs => wordMask_imp_unitCube w z.1 s hs)
        (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    refine ((integrableOn_const (ne_of_lt hfin) (C := ‖f‖)).integrable_indicator
      (wordMask_measurableSet w z.1)).mono' ?_ ?_
    · have hcont_pt : Continuous (fun s : Fin N → ℝ => wordPt w z.1 s) :=
        (wordPt_continuous w).comp (continuous_const.prodMk continuous_id)
      have hcont_on : ContinuousOn (fun s : Fin N → ℝ => extSimplex f (wordPt w z.1 s))
          {s | wordMask w z.1 s} := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hcomp : Continuous (fun s : {s : Fin N → ℝ // wordMask w z.1 s} =>
            f ⟨wordPt w z.1 s.1, hpt_mem w z.1 s.1 z.2 s.2⟩) :=
          f.continuous.comp ((hcont_pt.comp continuous_subtype_val).subtype_mk _)
        exact hcomp.congr fun s => (extSimplex_of_mem f (hpt_mem w z.1 s.1 z.2 s.2)).symm
      have heq : (fun s : Fin N → ℝ => if wordMask w z.1 s then extSimplex f (wordPt w z.1 s) else 0) =
          {s | wordMask w z.1 s}.indicator (fun s => extSimplex f (wordPt w z.1 s)) := by
        ext s; by_cases hm : wordMask w z.1 s <;> simp [hm]
      rw [heq]
      exact (aestronglyMeasurable_indicator_iff (wordMask_measurableSet w z.1)).mpr
        (hcont_on.aestronglyMeasurable (wordMask_measurableSet w z.1))
    · filter_upwards with s
      by_cases hm : wordMask w z.1 s
      · simp only [hm, ↓reduceIte, Set.indicator_of_mem (show s ∈ {s | wordMask w z.1 s} from hm), Real.norm_eq_abs]
        exact extSimplex_abs_le f _
      · simp [hm]
  rw [← integral_sub (hint_word h x) (hint_word h x')]
  have hΦ_int : ∀ z : simplex (n + 1), Integrable (fun s : Fin N → ℝ => if wordMask w z.1 s then (1 : ℝ) else 0) volume := by
    intro z
    have h1 := hint_word (oneC (n + 1)) z
    refine h1.congr (Filter.Eventually.of_forall fun s => ?_)
    by_cases hm : wordMask w z.1 s
    · simp [hm, extSimplex_of_mem (oneC (n + 1)) (hpt_mem w z.1 s z.2 hm), oneC_apply]
    · simp [hm]
  let c_rem : ℝ := if IsCompleteWord w then 0 else ω
  have hc_rem_nn : 0 ≤ c_rem := by simp only [c_rem]; split_ifs <;> [exact le_rfl; exact hω_nn]
  let dom : (Fin N → ℝ) → ℝ := fun s =>
    ‖h‖ * |(if wordMask w x.1 s then (1 : ℝ) else 0) - (if wordMask w x'.1 s then (1 : ℝ) else 0)| +
      c_rem * (if wordMask w x.1 s then extSimplex (oneC (n + 1)) (wordPt w x.1 s) else 0)
  have hdom_int : Integrable dom volume :=
    (((hΦ_int x).sub (hΦ_int x')).norm.const_mul ‖h‖).add ((hint_word (oneC (n + 1)) x).const_mul c_rem)
  have hpt : ∀ s : Fin N → ℝ,
      |(if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0) -
       (if wordMask w x'.1 s then extSimplex h (wordPt w x'.1 s) else 0)| ≤ dom s := by
    intro s
    by_cases h1 : wordMask w x.1 s
    · by_cases h2 : wordMask w x'.1 s
      · have hmem1 := hpt_mem w x.1 s x.2 h1
        have hmem2 := hpt_mem w x'.1 s x'.2 h2
        simp only [dom, h1, h2, ↓reduceIte, sub_self, abs_zero, mul_zero, zero_add,
          extSimplex_of_mem h hmem1, extSimplex_of_mem h hmem2,
          extSimplex_of_mem (oneC (n + 1)) hmem1, oneC_apply, mul_one]
        by_cases hcomp : IsCompleteWord w
        · have heq_pt : wordPt w x.1 s = wordPt w x'.1 s := by
            ext j; rw [wordPt_complete_eq_lastIdx w hcomp x.1 s j, wordPt_complete_eq_lastIdx w hcomp x'.1 s j]
          have hsub : (⟨wordPt w x.1 s, hmem1⟩ : simplex (n + 1)) = ⟨wordPt w x'.1 s, hmem2⟩ := Subtype.ext heq_pt
          simp [c_rem, hcomp, hsub]
        · simp only [c_rem, hcomp, ↓reduceIte]
          exact hω ⟨wordPt w x.1 s, hmem1⟩ ⟨wordPt w x'.1 s, hmem2⟩
            (le_trans (l1Dist_wordPt_le w x.1 x'.1 s) hdist)
      · have hmem1 := hpt_mem w x.1 s x.2 h1
        simp only [dom, h1, h2, ↓reduceIte, sub_zero, abs_one, mul_one,
          extSimplex_of_mem (oneC (n + 1)) hmem1, oneC_apply]
        linarith [extSimplex_abs_le h (wordPt w x.1 s)]
    · by_cases h2 : wordMask w x'.1 s
      · simp only [dom, h1, h2, ↓reduceIte, zero_sub, abs_neg, abs_one, mul_one, mul_zero, add_zero]
        exact extSimplex_abs_le h (wordPt w x'.1 s)
      · simp [dom, h1, h2]
  calc |∫ s : Fin N → ℝ, ((if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0) -
          (if wordMask w x'.1 s then extSimplex h (wordPt w x'.1 s) else 0))|
      ≤ ∫ s : Fin N → ℝ, |(if wordMask w x.1 s then extSimplex h (wordPt w x.1 s) else 0) -
          (if wordMask w x'.1 s then extSimplex h (wordPt w x'.1 s) else 0)| := abs_integral_le_integral_abs
    _ ≤ ∫ s : Fin N → ℝ, dom s := integral_mono ((hint_word h x).sub (hint_word h x')).norm hdom_int hpt
    _ = ‖h‖ * (∫ s : Fin N → ℝ, |(if wordMask w x.1 s then (1 : ℝ) else 0) -
          (if wordMask w x'.1 s then (1 : ℝ) else 0)|) +
        c_rem * (∫ s : Fin N → ℝ, if wordMask w x.1 s then extSimplex (oneC (n + 1)) (wordPt w x.1 s) else 0) := by
        change ∫ s : Fin N → ℝ, (‖h‖ * |(if wordMask w x.1 s then (1 : ℝ) else 0) -
            (if wordMask w x'.1 s then (1 : ℝ) else 0)| +
          c_rem * (if wordMask w x.1 s then extSimplex (oneC (n + 1)) (wordPt w x.1 s) else 0)) = _
        have h1_int : Integrable (fun s : Fin N → ℝ =>
            ‖h‖ * |(if wordMask w x.1 s then (1 : ℝ) else 0) - (if wordMask w x'.1 s then (1 : ℝ) else 0)|) volume :=
          ((hΦ_int x).sub (hΦ_int x')).norm.const_mul ‖h‖
        rw [integral_add h1_int ((hint_word (oneC (n + 1)) x).const_mul c_rem),
          integral_const_mul, integral_const_mul]
    _ ≤ ‖h‖ * ((N : ℝ) * l1Dist x.1 x'.1) +
        c_rem * (∫ s : Fin N → ℝ, if wordMask w x.1 s then extSimplex (oneC (n + 1)) (wordPt w x.1 s) else 0) :=
        add_le_add (mul_le_mul_of_nonneg_left (wordMask_l1_diff_le w x.2 x'.2) (norm_nonneg h)) le_rfl
    _ = ‖h‖ * (N : ℝ) * l1Dist x.1 x'.1 +
        if IsCompleteWord w then 0 else ω * ∫ s : Fin N → ℝ,
          if wordMask w x.1 s then extSimplex (oneC (n + 1)) (wordPt w x.1 s) else 0 := by
        simp only [c_rem]; split_ifs <;> ring

/-- **Paper I Theorem 1.1(a), Step 4 (Continuous Representative, Pointwise Strict Positivity on
Closed `Δ_k`, and Global `ℓ¹`-Lipschitz Regularity):**
For every dimension `n + 1 ≥ 1` and every strictly positive weight vector `u ∈ (0, ∞)^{n+1}`,
there exists `gC ∈ C(Δ_{n+1})` satisfying:
1. `∀ x : simplex (n + 1), 0 < gC x` (strictly positive everywhere on closed `Δ_{n+1}`);
2. `A_u_C u gC = M_var u • gC` (pointwise eigenfunction everywhere on closed `Δ_{n+1}`);
3. `∃ L ≥ 0, ∀ x x' : simplex (n + 1), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1` (global Lipschitz);
4. `toL2 gC ≠ 0 ∧ A_u u (toL2 gC) = M_var u • toL2 gC` (represents the unique `L²` maximizer). -/
theorem maximizer_continuous_pos_lipschitz :
    ∀ (n : ℕ) (u : Fin (n + 1) → ℝ), (∀ i, 0 < u i) →
      ∃ gC : CSimplex (n + 1),
        (∀ x : simplex (n + 1), 0 < gC x) ∧
        A_u_C u gC = M_var u • gC ∧
        (∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 1), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) ∧
        (toL2 gC ≠ 0 ∧ A_u u (toL2 gC) = M_var u • toL2 gC)
  | 0, u, hu => by
    refine ⟨oneC 1, fun _ => zero_lt_one, ?_, ⟨0, le_rfl, fun x x' => by simp [oneC_apply]⟩, ?_⟩
    · have h1 := (M_var_dim1 (le_of_lt (hu 0))).1
      ext x
      simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, h1]
      change (∑ i : Fin 1, u i * A_C_op i (oneC 1) x) = u 0 * oneC 1 x
      rw [Fin.sum_univ_one, oneC_apply]
      rw [A_C_op_apply]; unfold A_raw T_op
      have heq : (fun s : ℝ => onSimplex 1 (extSimplex (oneC 1))
          ((0 : Fin 1).insertNth s (fun j : Fin 0 => x.1 ((0 : Fin 1).succAbove j)))) =
          (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
        ext s
        have hmem_iff : (0 : Fin 1).insertNth s (fun j : Fin 0 => x.1 ((0 : Fin 1).succAbove j)) ∈ simplex 1 ↔
            s ∈ Icc (0 : ℝ) 1 := by
          rw [mem_simplex_insertNth]; simp [simplex]
        rw [onSimplex_extSimplex]
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hs, extSimplex_of_mem (oneC 1) (hmem_iff.mpr hs), oneC_apply]
        · rw [Set.indicator_of_notMem hs, extSimplex_of_notMem (oneC 1) (fun h => hs (hmem_iff.mp h))]
      rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    · have htoL2 : toL2 (oneC 1) = oneL2 1 := by
        apply Lp.ext
        filter_upwards [toL2_ae_eq (oneC 1), oneL2_ae_eq 1, ae_restrict_mem (simplex_measurableSet 1)] with x h1 h2 hxs
        rw [h1, h2, extSimplex_of_mem (oneC 1) hxs, oneC_apply]
      rw [htoL2]
      refine ⟨oneL2_ne_zero 1, ?_⟩
      rw [← eigen_of_maximizer, inner_A_u_self]
      exact (M_var_dim1 (le_of_lt (hu 0))).2
  | n + 1, u, hu => by
    have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
    -- Step 4(ii): apply IH to each `delWeight u m` to get `c_m = β_m / α_m` and `‖R_C u N‖ ≤ (∑ c_m) B(u)^N`
    have hex_cm : ∀ m : Fin (n + 2), ∃ c : ℝ, 0 ≤ c ∧
        ∀ N : ℕ, 1 ≤ N → ‖(T_del_C u m) ^ N‖ ≤ c * (B_const u) ^ N := by
      intro m
      obtain ⟨g_m, hgm_pos, hgm_eig, _, _⟩ :=
        maximizer_continuous_pos_lipschitz n (delWeight u m) (fun j => hu (m.succAbove j))
      have hne : (Set.univ : Set (simplex (n + 1))).Nonempty := ⟨⟨0, by simp [simplex]⟩, Set.mem_univ _⟩
      obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne g_m.continuous.continuousOn
      obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne g_m.continuous.continuousOn
      have hα_pos : 0 < g_m x_min := hgm_pos x_min
      have hβ_nn : 0 ≤ g_m x_max := le_of_lt (hgm_pos x_max)
      refine ⟨g_m x_max / g_m x_min, div_nonneg hβ_nn (le_of_lt hα_pos), fun N hN => ?_⟩
      have h1 := T_del_C_pow_norm_le hu_nn m hα_pos (fun y => hmin (Set.mem_univ y))
        (fun y => hmax (Set.mem_univ y)) hgm_eig hN
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (M_var_nonneg _) (M_var_delWeight_le_B_const u m) N)
        (div_nonneg hβ_nn (le_of_lt hα_pos)))
    choose c_m hc_m_nn hc_m_bd using hex_cm
    let Csum : ℝ := ∑ m : Fin (n + 2), c_m m
    have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun m _ => hc_m_nn m
    have hRC_bd : ∀ N : ℕ, 1 ≤ N → ‖R_C u N‖ ≤ Csum * (B_const u) ^ N := fun N hN =>
      le_trans (R_C_norm_le_sum_T_del_C hu_nn N) (by
        calc ∑ m : Fin (n + 2), ‖(T_del_C u m) ^ N‖
            ≤ ∑ m : Fin (n + 2), c_m m * (B_const u) ^ N := Finset.sum_le_sum fun m _ => hc_m_bd m N hN
          _ = Csum * (B_const u) ^ N := by rw [Finset.sum_mul])
    -- Strict gap `B_const u < M_var u`
    have hgap : B_const u < M_var u := by
      rw [B_const_lt_iff]
      intro m
      have h1 := strict_dim_mono_all (fun j => hu (m.succAbove j)) (hu m)
      change M_var (delWeight u m) < M_var (Fin.snoc (delWeight u m) (u m)) at h1
      rwa [← comp_delPerm_eq_snoc u m, M_var_perm hu_nn (delPerm m)] at h1
    set lam : ℝ := M_var u
    have hlam_pos : 0 < lam := lt_of_le_of_lt (B_const_nonneg u) hgap
    -- Choose `N ≥ 1` such that `‖R_C u N‖ < lam^N` AND `‖R_op u N‖ < lam^N`!
    have hex_N : ∃ N : ℕ, 1 ≤ N ∧ ‖R_C u N‖ < lam ^ N ∧ ‖R_op u N‖ < lam ^ N := by
      have hq_nn : 0 ≤ B_const u / lam := div_nonneg (B_const_nonneg u) (le_of_lt hlam_pos)
      have hq_lt1 : B_const u / lam < 1 := (div_lt_one hlam_pos).mpr hgap
      let K_tot : ℝ := max Csum ((n + 2 : ℝ)) + 1
      have hK_pos : 0 < K_tot := by positivity
      have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
      have hmem := hlim (Iio_mem_nhds (show (0 : ℝ) < 1 / K_tot by positivity))
      rw [Filter.mem_map, Filter.mem_atTop_sets] at hmem
      obtain ⟨N₀, hN₀⟩ := hmem
      let N : ℕ := max N₀ 1
      have hN1 : 1 ≤ N := le_max_right N₀ 1
      have h1 : (B_const u / lam) ^ N < 1 / K_tot := hN₀ N (le_max_left N₀ 1)
      rw [div_pow, div_lt_div_iff₀ (pow_pos hlam_pos N) hK_pos, one_mul] at h1
      have hC_lt : Csum * (B_const u) ^ N < lam ^ N := by
        have hle : Csum ≤ K_tot := le_trans (le_max_left _ _) (by linarith)
        have h2 := mul_le_mul_of_nonneg_right hle (pow_nonneg (B_const_nonneg u) N)
        linarith
      have hL2_lt : (n + 2 : ℝ) * (B_const u) ^ N < lam ^ N := by
        have hle : (n + 2 : ℝ) ≤ K_tot := le_trans (le_max_right _ _) (by linarith)
        have h2 := mul_le_mul_of_nonneg_right hle (pow_nonneg (B_const_nonneg u) N)
        linarith
      exact ⟨N, hN1, lt_of_le_of_lt (hRC_bd N hN1) hC_lt, lt_of_le_of_lt (R_op_norm_le hu_nn N) hL2_lt⟩
    obtain ⟨N, hN1, hRC_lt, hRop_lt⟩ := hex_N
    -- Step 4(iii): Construct `gC ∈ C(Δ_{n+2})` via Neumann series from the `L²` positive maximizer `g`!
    obtain ⟨g, hg_ne, hg_nn, hg_eig⟩ := maximizer_exists_all_dim (n + 1) u hu
    have hlamN_pos : 0 < lam ^ N := pow_pos hlam_pos N
    let Q_C : CSimplex (n + 2) →L[ℝ] CSimplex (n + 2) := (lam ^ N)⁻¹ • R_C u N
    let Q_L2 : L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2) := (lam ^ N)⁻¹ • R_op u N
    have hQC_lt1 : ‖Q_C‖ < 1 := by
      have hle : ‖Q_C‖ ≤ (lam ^ N)⁻¹ * ‖R_C u N‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        change ‖(lam ^ N)⁻¹ • R_C u N h‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlamN_pos)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (R_C u N) h) (by positivity)
      exact lt_of_le_of_lt hle ((inv_mul_lt_iff₀ hlamN_pos).mpr (by linarith))
    have hQL2_lt1 : ‖Q_L2‖ < 1 := by
      have hle : ‖Q_L2‖ ≤ (lam ^ N)⁻¹ * ‖R_op u N‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
        change ‖(lam ^ N)⁻¹ • R_op u N h‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlamN_pos)), mul_assoc]
        exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (R_op u N) h) (by positivity)
      exact lt_of_le_of_lt hle ((inv_mul_lt_iff₀ hlamN_pos).mpr (by linarith))
    let v₀ : CSimplex (n + 2) := (lam ^ N)⁻¹ • C_to_C u N g
    have hsumm : Summable (fun j : ℕ => (Q_C ^ j) v₀) := by
      refine Summable.of_norm_bounded (g := fun j : ℕ => ‖Q_C‖ ^ j * ‖v₀‖)
        ((summable_geometric_of_lt_one (norm_nonneg Q_C) hQC_lt1).mul_right ‖v₀‖) fun j => ?_
      have hpow : ‖Q_C ^ j‖ ≤ ‖Q_C‖ ^ j := by
        cases j with
        | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
        | succ j => exact norm_pow_le' Q_C (Nat.succ_pos j)
      exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hpow (norm_nonneg v₀))
    let gC : CSimplex (n + 2) := ∑' j : ℕ, (Q_C ^ j) v₀
    -- Show `gC - Q_C gC = v₀` by shifting the convergent Neumann series!
    have hneumann_C : gC - Q_C gC = v₀ := by
      have hshift : Q_C gC = ∑' j : ℕ, (Q_C ^ (j + 1)) v₀ := by
        rw [Q_C.map_tsum hsumm]
        refine tsum_congr fun j => ?_
        rw [pow_succ']; rfl
      have hsplit := hsumm.tsum_eq_zero_add
      simp only [pow_zero] at hsplit
      change gC = v₀ + ∑' j : ℕ, (Q_C ^ (j + 1)) v₀ at hsplit
      rw [← hshift] at hsplit
      exact sub_eq_of_eq_add hsplit
    -- Push through `toL2` and prove `toL2 gC = g`!
    have htoL2_gC : toL2 gC = g := by
      have hQ_toL2 : toL2 (Q_C gC) = Q_L2 (toL2 gC) := by
        simp only [Q_C, Q_L2, FunLike.coe_smul, Pi.smul_apply, map_smul, toL2_R_C]
      have hv0_toL2 : toL2 v₀ = (lam ^ N)⁻¹ • C_op u N g := by
        simp only [v₀, map_smul, toL2_C_to_C]
      have h1 : toL2 gC - Q_L2 (toL2 gC) = (lam ^ N)⁻¹ • C_op u N g := by
        rw [← hQ_toL2, ← map_sub, hneumann_C, hv0_toL2]
      have hpow_g : ∀ k : ℕ, ((A_u u) ^ k) g = (lam ^ k) • g := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ']
          change A_u u (((A_u u) ^ k) g) = (lam ^ (k + 1)) • g
          rw [ih, map_smul, hg_eig, smul_smul, pow_succ']
          congr 1; change lam ^ k * lam = lam * lam ^ k; ring
      have h2 : g - Q_L2 g = (lam ^ N)⁻¹ • C_op u N g := by
        have hCR : (lam ^ N) • g = C_op u N g + R_op u N g := by
          rw [← hpow_g N, A_u_pow_eq_C_add_R]; rfl
        have hsub : (lam ^ N) • g - R_op u N g = C_op u N g := by rw [hCR, add_sub_cancel_right]
        calc g - Q_L2 g = (lam ^ N)⁻¹ • ((lam ^ N) • g - R_op u N g) := by
              rw [smul_sub, inv_smul_smul₀ (ne_of_gt hlamN_pos)]; rfl
          _ = (lam ^ N)⁻¹ • C_op u N g := by rw [hsub]
      have hdiff_eq : (toL2 gC - g) = Q_L2 (toL2 gC - g) := by
        rw [map_sub]
        have heq : toL2 gC - Q_L2 (toL2 gC) = g - Q_L2 g := h1.trans h2.symm
        calc toL2 gC - g = (toL2 gC - Q_L2 (toL2 gC)) + Q_L2 (toL2 gC) - g := by abel
          _ = (g - Q_L2 g) + Q_L2 (toL2 gC) - g := by rw [heq]
          _ = Q_L2 (toL2 gC) - Q_L2 g := by abel
      have hnorm0 : ‖toL2 gC - g‖ = 0 := by
        have hle : ‖toL2 gC - g‖ ≤ ‖Q_L2‖ * ‖toL2 gC - g‖ := by
          conv_lhs => rw [hdiff_eq]
          exact ContinuousLinearMap.le_opNorm Q_L2 (toL2 gC - g)
        nlinarith [norm_nonneg (toL2 gC - g), hQL2_lt1]
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    -- Pointwise eigenfunction `A_u_C u gC = lam • gC` and `gC ≥ 0` everywhere on closed `Δ_{n+2}`!
    have hgC_eig_C : A_u_C u gC = lam • gC :=
      toL2_injective (by rw [toL2_A_u_C, map_smul, htoL2_gC, hg_eig])
    have hgC_nn : ∀ x : simplex (n + 2), 0 ≤ gC x :=
      CSimplex.nonneg_of_toL2_nonneg (by rw [htoL2_gC]; exact hg_nn)
    have hgC_pow_eig_C : ∀ k : ℕ, ((A_u_C u) ^ k) gC = (lam ^ k) • gC := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change A_u_C u (((A_u_C u) ^ k) gC) = (lam ^ (k + 1)) • gC
        rw [ih, map_smul, hgC_eig_C, smul_smul, pow_succ', mul_comm (lam ^ k) lam]
    -- Pointwise strict positivity everywhere on closed `Δ_{n+2}`!
    have hgC_pos_interior : ∀ x : simplex (n + 2), ∑ i : Fin (n + 2), x.1 i < 1 → 0 < gC x := by
      -- First find `ε₀ ∈ (0, 1)` with `c₀ := ∫_{y ∈ (1 - ε₀) Δ_{n+2}} extSimplex gC y > 0`
      have hmeas_sc : ∀ r : ℝ, MeasurableSet (scaledSimplex (n + 2) r) := fun r => by
        have h1 : MeasurableSet {y : Fin (n + 2) → ℝ | ∀ i, 0 ≤ y i} := by
          have heq : {y : Fin (n + 2) → ℝ | ∀ i, 0 ≤ y i} = ⋂ i : Fin (n + 2), {y | (0 : ℝ) ≤ y i} := by ext; simp
          rw [heq]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (continuous_apply i).measurable
        have h2 : MeasurableSet {y : Fin (n + 2) → ℝ | ∑ i : Fin (n + 2), y i ≤ r} :=
          measurableSet_le (Finset.measurable_sum _ fun i _ => (continuous_apply i).measurable) measurable_const
        exact h1.inter h2
      have hpos_int_ex : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < ∫ y in scaledSimplex (n + 2) (1 - ε₀), extSimplex gC y := by
        have hnz : ∃ y₀ : simplex (n + 2), 0 < gC y₀ := by
          by_contra hall; push Not at hall
          have h0 : gC = 0 := by ext y; exact le_antisymm (hall y) (hgC_nn y)
          apply hg_ne; rw [← htoL2_gC, h0, map_zero]
        obtain ⟨y₀, hy₀_pos⟩ := hnz
        -- Move slightly inward from `y₀` by continuity to find `y₁` with `∑ y₁ < 1` and `gC y₁ > 0`!
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp gC.continuous.continuousAt (gC y₀ / 2) (half_pos hy₀_pos)
        let t : ℝ := min (1 / 2) (δ / 2)
        have ht0 : 0 < t := lt_min (by norm_num) (half_pos hδ_pos)
        have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        let y₁_vec : Fin (n + 2) → ℝ := (1 - t) • y₀.1
        have hy₁_mem : y₁_vec ∈ simplex (n + 2) := by
          refine ⟨fun i => mul_nonneg (by linarith) (y₀.2.1 i), ?_⟩
          change ∑ i : Fin (n + 2), (1 - t) * y₀.1 i ≤ 1
          rw [← Finset.mul_sum]; nlinarith [y₀.2.2]
        have hy₁_sum : ∑ i : Fin (n + 2), y₁_vec i ≤ 1 - t := by
          change ∑ i : Fin (n + 2), (1 - t) * y₀.1 i ≤ 1 - t
          rw [← Finset.mul_sum]; nlinarith [y₀.2.2]
        have hy₁_pos : 0 < gC ⟨y₁_vec, hy₁_mem⟩ := by
          have hdist : dist (⟨y₁_vec, hy₁_mem⟩ : simplex (n + 2)) y₀ < δ := by
            change dist ((1 - t) • y₀.1) y₀.1 < δ
            rw [dist_eq_norm]
            have hsub : (1 - t) • y₀.1 - y₀.1 = (-t) • y₀.1 := by ext i; simp; ring
            rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
            have hle1 : ‖y₀.1‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro i
              have hc := simplex_subset_unitCube (n + 2) y₀.2 i (Set.mem_univ i)
              rw [Real.norm_of_nonneg hc.1]; exact hc.2
            have htδ : t < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            nlinarith
          have hclose := hδ hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith [hclose.1]
        -- Pick `ε₀ := t / 2 ∈ (0, 1)`, so `y₁ ∈ int((1 - ε₀) Δ)` has a positive-measure neighborhood where `gC > gC y₁ / 2`!
        let ε₀ : ℝ := t / 2
        have hε₀_pos : 0 < ε₀ := half_pos ht0
        have hε₀_lt1 : ε₀ < 1 := by simp only [ε₀]; linarith
        refine ⟨ε₀, hε₀_pos, hε₀_lt1, ?_⟩
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp gC.continuous.continuousAt
          (gC ⟨y₁_vec, hy₁_mem⟩ / 2) (half_pos hy₁_pos)
        let s : ℝ := min ε₀ (δ₁ / 2)
        have hs_pos : 0 < s := lt_min hε₀_pos (half_pos hδ₁_pos)
        let S : Set (Fin (n + 2) → ℝ) := y₁_vec +ᵥ (s • simplex (n + 2))
        have hS_sub : S ⊆ scaledSimplex (n + 2) (1 - ε₀) := by
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          change (y₁_vec + s • v) ∈ scaledSimplex (n + 2) (1 - ε₀)
          refine ⟨fun i => add_nonneg (hy₁_mem.1 i) (mul_nonneg (le_of_lt hs_pos) (hv.1 i)), ?_⟩
          have hsum : ∑ i : Fin (n + 2), (y₁_vec i + s * v i) = ∑ i, y₁_vec i + s * ∑ i, v i := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          change ∑ i : Fin (n + 2), (y₁_vec i + s * v i) ≤ 1 - ε₀
          rw [hsum]
          have hs_le : s ≤ ε₀ := min_le_left _ _
          have hε₀_eq : ε₀ = t / 2 := rfl
          nlinarith [hy₁_sum, hv.2]
        have hS_pos : 0 < volume S := by
          simp only [S, measure_vadd, Measure.addHaar_smul]
          have hfin : Module.finrank ℝ (Fin (n + 2) → ℝ) = n + 2 := by simp
          rw [hfin, abs_of_pos (pow_pos hs_pos _)]
          exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hs_pos _)).ne'
            (ne_of_gt (volume_simplex_pos (n + 2)))
        have hS_lt : volume S < ∞ :=
          lt_of_le_of_lt (measure_mono (t := simplex (n + 2))
              (fun z hz => ⟨(hS_sub hz).1, le_trans (hS_sub hz).2 (by linarith)⟩))
            (volume_simplex_lt_top (n + 2))
        have hS_meas : MeasurableSet S := by
          have hS_eq : S = (fun v => y₁_vec + s • v) '' simplex (n + 2) := by
            ext z; simp only [S, Set.mem_vadd_set, Set.mem_smul_set, Set.mem_image, vadd_eq_add]
            constructor
            · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
            · rintro ⟨v, hv, rfl⟩; exact ⟨s • v, ⟨v, hv, rfl⟩, rfl⟩
          rw [hS_eq]
          exact ((simplex_isCompact (n + 2)).image (continuous_const.add (continuous_const_smul s))).isClosed.measurableSet
        have hS_lb : ∀ z ∈ S, gC ⟨y₁_vec, hy₁_mem⟩ / 2 ≤ extSimplex gC z := by
          rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
          have hz_sc : (y₁_vec + s • v) ∈ scaledSimplex (n + 2) (1 - ε₀) := hS_sub ⟨s • v, ⟨v, hv, rfl⟩, rfl⟩
          have hz_mem : (y₁_vec + s • v) ∈ simplex (n + 2) := ⟨hz_sc.1, le_trans hz_sc.2 (by linarith)⟩
          change gC ⟨y₁_vec, hy₁_mem⟩ / 2 ≤ extSimplex gC (y₁_vec + s • v)
          rw [extSimplex_of_mem gC hz_mem]
          have hdist : dist (⟨y₁_vec + s • v, hz_mem⟩ : simplex (n + 2)) ⟨y₁_vec, hy₁_mem⟩ < δ₁ := by
            change dist (y₁_vec + s • v) y₁_vec < δ₁
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
            have hv1 : ‖v‖ ≤ 1 := by
              rw [pi_norm_le_iff_of_nonneg zero_le_one]
              intro i; have hc := simplex_subset_unitCube (n + 2) hv i (Set.mem_univ i)
              rw [Real.norm_of_nonneg hc.1]; exact hc.2
            have hsδ : s < δ₁ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
            nlinarith
          have hclose := hδ₁ hdist
          rw [Real.dist_eq, abs_lt] at hclose
          linarith [hclose.1]
        have hmono1 : ∫ _z in S, (gC ⟨y₁_vec, hy₁_mem⟩ / 2) ≤ ∫ z in S, extSimplex gC z :=
          setIntegral_mono_on (integrableOn_const (ne_of_lt hS_lt))
            (extSimplex_integrable_vol gC).integrableOn hS_meas hS_lb
        have hmono2 : ∫ z in S, extSimplex gC z ≤ ∫ z in scaledSimplex (n + 2) (1 - ε₀), extSimplex gC z :=
          setIntegral_mono_set (extSimplex_integrable_vol gC).integrableOn
            (Filter.Eventually.of_forall fun z => by
              by_cases hm : z ∈ simplex (n + 2)
              · rw [extSimplex_of_mem gC hm]; exact hgC_nn _
              · rw [extSimplex_of_notMem gC hm]; exact le_rfl)
            (Filter.Eventually.of_forall hS_sub)
        have hpos_const : 0 < ∫ _z in S, (gC ⟨y₁_vec, hy₁_mem⟩ / 2) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
          exact mul_pos (ENNReal.toReal_pos (ne_of_gt hS_pos) (ne_of_lt hS_lt)) (half_pos hy₁_pos)
        linarith
      obtain ⟨ε₀, hε₀_pos, hε₀_lt1, hc₀_pos⟩ := hpos_int_ex
      set c₀ : ℝ := ∫ y in scaledSimplex (n + 2) (1 - ε₀), extSimplex gC y
      intro x hx_lt1
      let T_C : CSimplex (n + 2) →L[ℝ] CSimplex (n + 2) := wordOp_C (fun i : Fin (n + 2) => i)
      have hTC_nn : ∀ y : simplex (n + 2), 0 ≤ T_C gC y := wordOp_C_nonneg _ hgC_nn
      -- On `ε₀ Δ_{n+2}`, `T_C gC z ≥ c₀` pointwise!
      have hTC_ge_c₀ : ∀ z ∈ scaledSimplex (n + 2) ε₀, c₀ ≤ extSimplex (T_C gC) z := by
        intro z hz
        have hzm : z ∈ simplex (n + 2) := ⟨hz.1, le_trans hz.2 (le_of_lt hε₀_lt1)⟩
        rw [extSimplex_of_mem (T_C gC) hzm]
        have hsub : scaledSimplex (n + 2) (1 - ε₀) ⊆ scaledSimplex (n + 2) (1 - ∑ i : Fin (n + 2), z i) :=
          fun y hy => ⟨hy.1, le_trans hy.2 (by linarith [hz.2])⟩
        have hmono : c₀ ≤ ∫ y in scaledSimplex (n + 2) (1 - ∑ i : Fin (n + 2), z i), extSimplex gC y :=
          setIntegral_mono_set (extSimplex_integrable_vol gC).integrableOn
            (Filter.Eventually.of_forall fun y => by
              by_cases hm : y ∈ simplex (n + 2)
              · rw [extSimplex_of_mem gC hm]; exact hgC_nn _
              · rw [extSimplex_of_notMem gC hm]; exact le_rfl)
            (Filter.Eventually.of_forall hsub)
        exact le_trans hmono (T_full_C_ge_scaledSimplex hgC_nn ⟨z, hzm⟩)
      -- Apply `T_full_C_ge_scaledSimplex` a second time at `x`!
      let r : ℝ := min (1 - ∑ i : Fin (n + 2), x.1 i) ε₀
      have hr_pos : 0 < r := lt_min (sub_pos.mpr hx_lt1) hε₀_pos
      have hr_sub1 : scaledSimplex (n + 2) r ⊆ scaledSimplex (n + 2) (1 - ∑ i : Fin (n + 2), x.1 i) :=
        fun z hz => ⟨hz.1, le_trans hz.2 (min_le_left _ _)⟩
      have hr_sub2 : scaledSimplex (n + 2) r ⊆ scaledSimplex (n + 2) ε₀ :=
        fun z hz => ⟨hz.1, le_trans hz.2 (min_le_right _ _)⟩
      have hr_sub_simp : scaledSimplex (n + 2) r ⊆ simplex (n + 2) :=
        fun z hz => ⟨hz.1, le_trans hz.2 (le_trans (min_le_right _ _) (le_of_lt hε₀_lt1))⟩
      have hvol_lt : volume (scaledSimplex (n + 2) r) < ∞ :=
        lt_of_le_of_lt (measure_mono hr_sub_simp) (volume_simplex_lt_top (n + 2))
      have hTC2_pos : 0 < T_C (T_C gC) x := by
        have h1 : ∫ _z in scaledSimplex (n + 2) r, c₀ ≤ ∫ z in scaledSimplex (n + 2) r, extSimplex (T_C gC) z :=
          setIntegral_mono_on (integrableOn_const (ne_of_lt hvol_lt))
            (extSimplex_integrable_vol (T_C gC)).integrableOn (hmeas_sc r)
            fun z hz => hTC_ge_c₀ z (hr_sub2 hz)
        have h2 : ∫ z in scaledSimplex (n + 2) r, extSimplex (T_C gC) z ≤
            ∫ z in scaledSimplex (n + 2) (1 - ∑ i : Fin (n + 2), x.1 i), extSimplex (T_C gC) z :=
          setIntegral_mono_set (extSimplex_integrable_vol (T_C gC)).integrableOn
            (Filter.Eventually.of_forall fun z => by
              by_cases hm : z ∈ simplex (n + 2)
              · rw [extSimplex_of_mem (T_C gC) hm]; exact hTC_nn _
              · rw [extSimplex_of_notMem (T_C gC) hm]; exact le_rfl)
            (Filter.Eventually.of_forall hr_sub1)
        have h3 := T_full_C_ge_scaledSimplex hTC_nn x
        have hpos_int : 0 < ∫ _z in scaledSimplex (n + 2) r, c₀ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real]
          exact mul_pos (ENNReal.toReal_pos (ne_of_gt (volume_scaledSimplex_pos hr_pos)) (ne_of_lt hvol_lt)) hc₀_pos
        linarith
      -- Finally `lam^{2(n+2)} gC x = ((A_u_C u)^{2(n+2)} gC) x ≥ (∏ u_i)^2 * T_C (T_C gC) x > 0`!
      let w₂ : Word (n + 1) ((n + 2) + (n + 2)) :=
        Fin.append (fun i : Fin (n + 2) => i) (fun i : Fin (n + 2) => i)
      have hw₂_op : wordOp_C w₂ gC = T_C (T_C gC) :=
        toL2_injective (by rw [toL2_wordOp_C, wordOp_append]; simp [T_C, toL2_wordOp_C])
      have hw₂_wt : wordWeight u w₂ = (∏ i : Fin (n + 2), u i) ^ 2 := by
        rw [wordWeight_append]; simp only [wordWeight, sq]
      have hge : (∏ i : Fin (n + 2), u i) ^ 2 * T_C (T_C gC) x ≤ lam ^ ((n + 2) + (n + 2)) * gC x := by
        have heq_pow : lam ^ ((n + 2) + (n + 2)) * gC x = ((A_u_C u) ^ ((n + 2) + (n + 2))) gC x := by
          rw [hgC_pow_eig_C]; rfl
        rw [heq_pow, A_u_C_pow_eq_word_sum]
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
        change (∏ i : Fin (n + 2), u i) ^ 2 * T_C (T_C gC) x ≤
          ∑ w : Word (n + 1) ((n + 2) + (n + 2)), wordWeight u w * wordOp_C w gC x
        have hsingle := Finset.single_le_sum
          (f := fun w : Word (n + 1) ((n + 2) + (n + 2)) => wordWeight u w * wordOp_C w gC x)
          (fun w _ => mul_nonneg (wordWeight_nonneg hu_nn w) (wordOp_C_nonneg w hgC_nn x))
          (Finset.mem_univ w₂)
        rwa [hw₂_op, hw₂_wt] at hsingle
      have hprod_pos : 0 < (∏ i : Fin (n + 2), u i) ^ 2 :=
        sq_pos_of_pos (Finset.prod_pos fun i _ => hu i)
      have hlam2_pos : 0 < lam ^ ((n + 2) + (n + 2)) := pow_pos hlam_pos _
      nlinarith
    have hgC_pos : ∀ x : simplex (n + 2), 0 < gC x := by
      intro x
      by_cases hsum : ∑ i : Fin (n + 2), x.1 i < 1
      · exact hgC_pos_interior x hsum
      · have hsum1 : ∑ i : Fin (n + 2), x.1 i = 1 := le_antisymm x.2.2 (le_of_not_gt hsum)
        -- Outer face: choose `i` with `x.1 i > 0`
        have hex_i : ∃ i : Fin (n + 2), 0 < x.1 i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i : Fin (n + 2), x.1 i ≤ 0 := Finset.sum_nonpos fun i _ => hall i
          linarith
        obtain ⟨i, hxi_pos⟩ := hex_i
        have hterm_le : u i * A_C_op i gC x ≤ lam * gC x := by
          have heq : lam * gC x = A_u_C u gC x := by rw [hgC_eig_C]; rfl
          rw [heq]
          simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
          exact Finset.single_le_sum (f := fun j => u j * A_C_op j gC x)
            (fun j _ => mul_nonneg (hu_nn j) (A_C_op_nonneg j hgC_nn x)) (Finset.mem_univ i)
        have hAi_pos : 0 < A_C_op i gC x := by
          rw [A_C_op_apply]; unfold A_raw T_op
          have ha : 1 - ∑ j : Fin (n + 1), x.1 (i.succAbove j) = x.1 i := by
            have := Fin.sum_univ_succAbove x.1 i; linarith
          have hx_iff : ∀ s : ℝ, i.insertNth s (fun j => x.1 (i.succAbove j)) ∈ simplex (n + 2) ↔
              s ∈ Icc (0 : ℝ) (x.1 i) := by
            intro s; rw [mem_simplex_insertNth]
            have hsx : (fun j : Fin (n + 1) => x.1 (i.succAbove j)) ∈ simplex (n + 1) :=
              ⟨fun j => x.2.1 _, by linarith⟩
            simp [hsx, ha]
          have heq_int : ∫ s : ℝ, onSimplex (n + 2) (extSimplex gC) (i.insertNth s (fun j => x.1 (i.succAbove j))) =
              ∫ s in (0 : ℝ)..(x.1 i), extSimplex gC (i.insertNth s (fun j => x.1 (i.succAbove j))) := by
            rw [onSimplex_extSimplex, intervalIntegral.integral_of_le (le_of_lt hxi_pos),
              MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            by_cases hs : s ∈ Icc (0 : ℝ) (x.1 i)
            · simp [hs]
            · rw [Set.indicator_of_notMem hs]
              dsimp only
              exact extSimplex_of_notMem gC (fun hm => hs ((hx_iff s).mp hm))
          rw [heq_int]
          have hmap : Continuous (fun s : ℝ => i.insertNth (α := fun _ => ℝ) s (fun j => x.1 (i.succAbove j))) := by
            refine continuous_pi fun k => ?_; refine i.succAboveCases ?_ ?_ k
            · simp only [Fin.insertNth_apply_same]; exact continuous_id
            · intro r; simp only [Fin.insertNth_apply_succAbove]; exact continuous_const
          have hcont : ContinuousOn (fun s : ℝ => extSimplex gC (i.insertNth s (fun j => x.1 (i.succAbove j))))
              (Icc 0 (x.1 i)) := by
            rw [continuousOn_iff_continuous_domRestrict]
            have hcomp : Continuous (fun s : Icc (0 : ℝ) (x.1 i) => gC ⟨i.insertNth s.1 _, (hx_iff s.1).mpr s.2⟩) :=
              gC.continuous.comp ((hmap.comp continuous_subtype_val).subtype_mk _)
            exact hcomp.congr fun s => (extSimplex_of_mem gC ((hx_iff s.1).mpr s.2)).symm
          have h0_mem : i.insertNth (0 : ℝ) (fun j => x.1 (i.succAbove j)) ∈ simplex (n + 2) :=
            (hx_iff 0).mpr (left_mem_Icc.mpr (le_of_lt hxi_pos))
          have h0_sum : ∑ k : Fin (n + 2), (i.insertNth (α := fun _ => ℝ) (0 : ℝ) (fun j => x.1 (i.succAbove j))) k < 1 := by
            rw [Fin.sum_univ_succAbove _ i]
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_add]
            linarith
          refine intervalIntegral.integral_pos hxi_pos hcont (fun s hs => ?_)
            ⟨0, left_mem_Icc.mpr (le_of_lt hxi_pos), ?_⟩
          · rw [extSimplex_of_mem gC ((hx_iff s).mpr (Set.Ioc_subset_Icc_self hs))]; exact hgC_nn _
          · rw [extSimplex_of_mem gC h0_mem]; exact hgC_pos_interior ⟨_, h0_mem⟩ h0_sum
        have hpos_prod := mul_pos (hu i) hAi_pos
        nlinarith
    -- Step 4(iv): Global `ℓ¹`-Lipschitz regularity!
    have hgC_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1 := by
      let U : ℝ := ∑ i : Fin (n + 2), u i
      have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i _ => hu_nn i
      let L : ℝ := (N : ℝ) * U ^ N * ‖gC‖ / (lam ^ N - ‖R_C u N‖)
      have hden_pos : 0 < lam ^ N - ‖R_C u N‖ := sub_pos.mpr hRC_lt
      have hL_nn : 0 ≤ L := div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hU_nn N)) (norm_nonneg gC))
        (le_of_lt hden_pos)
      refine ⟨L, hL_nn, fun x x' => ?_⟩
      let d : ℝ := l1Dist x.1 x'.1
      have hd_nn : 0 ≤ d := l1Dist_nonneg x.1 x'.1
      let S_d : Set ℝ := {v | ∃ y y' : simplex (n + 2), l1Dist y.1 y'.1 ≤ d ∧ v = |gC y - gC y'|}
      have hSd_ne : S_d.Nonempty := ⟨|gC x - gC x'|, x, x', le_rfl, rfl⟩
      have hSd_bdd : BddAbove S_d := ⟨2 * ‖gC‖, by
        rintro _ ⟨y, y', _, rfl⟩
        have h1 : |gC y| ≤ ‖gC‖ := by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm gC y
        have h2 : |gC y'| ≤ ‖gC‖ := by simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm gC y'
        calc |gC y - gC y'| ≤ |gC y| + |gC y'| := abs_sub _ _
          _ ≤ 2 * ‖gC‖ := by linarith⟩
      let ω : ℝ := sSup S_d
      have hω_nn : 0 ≤ ω := le_trans (abs_nonneg _) (le_csSup hSd_bdd ⟨x, x', le_rfl, rfl⟩)
      have hω_ub : ∀ y y' : simplex (n + 2), l1Dist y.1 y'.1 ≤ d → |gC y - gC y'| ≤ ω :=
        fun y y' hy => le_csSup hSd_bdd ⟨y, y', hy, rfl⟩
      -- Show `lam^N * ω ≤ ‖R_C u N‖ * ω + N * U^N * ‖gC‖ * d`!
      have hω_ineq : lam ^ N * ω ≤ ‖R_C u N‖ * ω + (N : ℝ) * U ^ N * ‖gC‖ * d := by
        have hsup_le : ω ≤ (‖R_C u N‖ * ω + (N : ℝ) * U ^ N * ‖gC‖ * d) / lam ^ N := by
          refine csSup_le hSd_ne ?_
          rintro _ ⟨y, y', hy_dist, rfl⟩
          rw [le_div_iff₀ hlamN_pos, mul_comm]
          have hpow_diff : lam ^ N * |gC y - gC y'| = |((A_u_C u) ^ N) gC y - ((A_u_C u) ^ N) gC y'| := by
            rw [hgC_pow_eig_C]
            change lam ^ N * |gC y - gC y'| = |lam ^ N * gC y - lam ^ N * gC y'|
            rw [← mul_sub, abs_mul, abs_of_pos hlamN_pos]
          rw [hpow_diff, A_u_C_pow_eq_word_sum]
          simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
          change |∑ w : Word (n + 1) N, wordWeight u w * wordOp_C w gC y -
              ∑ w : Word (n + 1) N, wordWeight u w * wordOp_C w gC y'| ≤ _
          rw [← Finset.sum_sub_distrib]
          calc |∑ w : Word (n + 1) N, (wordWeight u w * wordOp_C w gC y - wordWeight u w * wordOp_C w gC y')|
              ≤ ∑ w : Word (n + 1) N, |wordWeight u w * wordOp_C w gC y - wordWeight u w * wordOp_C w gC y'| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = ∑ w : Word (n + 1) N, wordWeight u w * |wordOp_C w gC y - wordOp_C w gC y'| := by
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [← mul_sub, abs_mul, abs_of_nonneg (wordWeight_nonneg hu_nn w)]
            _ ≤ ∑ w : Word (n + 1) N, wordWeight u w * (‖gC‖ * (N : ℝ) * l1Dist y.1 y'.1 +
                  if IsCompleteWord w then 0 else ω * wordOp_C w (oneC (n + 2)) y) :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
                  (wordOp_C_sub_le w gC hy_dist hω_nn hω_ub) (wordWeight_nonneg hu_nn w)
            _ = (∑ w : Word (n + 1) N, wordWeight u w) * (‖gC‖ * (N : ℝ) * l1Dist y.1 y'.1) +
                ω * (R_C u N (oneC (n + 2)) y) := by
                simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
                congr 1
                simp only [R_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
                change ∑ w : Word (n + 1) N, wordWeight u w *
                    (if IsCompleteWord w then 0 else ω * wordOp_C w (oneC (n + 2)) y) =
                  ω * ∑ w ∈ Finset.univ.filter (fun w : Word (n + 1) N => ¬ IsCompleteWord w),
                    wordWeight u w * wordOp_C w (oneC (n + 2)) y
                rw [Finset.mul_sum, Finset.sum_filter]
                refine Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
            _ ≤ U ^ N * (‖gC‖ * (N : ℝ) * d) + ω * ‖R_C u N‖ := by
                rw [sum_wordWeight_eq_pow]
                have h1 : U ^ N * (‖gC‖ * (N : ℝ) * l1Dist y.1 y'.1) ≤ U ^ N * (‖gC‖ * (N : ℝ) * d) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hy_dist (mul_nonneg (norm_nonneg gC) (Nat.cast_nonneg N)))
                    (pow_nonneg hU_nn N)
                have h2 : R_C u N (oneC (n + 2)) y ≤ ‖R_C u N‖ := by
                  have hnorm1 : ‖oneC (n + 2)‖ ≤ 1 := by
                    rw [BoundedContinuousFunction.norm_le zero_le_one]; intro _; simp [oneC_apply]
                  calc R_C u N (oneC (n + 2)) y ≤ |R_C u N (oneC (n + 2)) y| := le_abs_self _
                    _ ≤ ‖R_C u N (oneC (n + 2))‖ := by
                        simpa [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (R_C u N (oneC (n + 2))) y
                    _ ≤ ‖R_C u N‖ * ‖oneC (n + 2)‖ := ContinuousLinearMap.le_opNorm (R_C u N) (oneC (n + 2))
                    _ ≤ ‖R_C u N‖ * 1 := mul_le_mul_of_nonneg_left hnorm1 (norm_nonneg (R_C u N))
                    _ = ‖R_C u N‖ := mul_one _
                exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hω_nn)
            _ = ‖R_C u N‖ * ω + (N : ℝ) * U ^ N * ‖gC‖ * d := by ring
        rwa [le_div_iff₀ hlamN_pos, mul_comm] at hsup_le
      have hω_le : ω ≤ L * d := by
        simp only [L]
        rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
        linarith
      exact le_trans (hω_ub x x' le_rfl) hω_le
    exact ⟨gC, hgC_pos, hgC_eig_C, hgC_lip, by rw [htoL2_gC]; exact ⟨hg_ne, hg_eig⟩⟩

/-! ### Paper I Theorem 1.3(b)–(c): Vertex Evaluation & Strict Equality Classifications -/

/-- The `j`-th standard simplex vertex `e_j ∈ Δ_{n+1}`. -/
def simplexVertex {n : ℕ} (j : Fin (n + 1)) : simplex (n + 1) :=
  ⟨fun i => if i = j then 1 else 0,
   ⟨fun i => by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

lemma A_C_op_vertex_ne {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) (h : CSimplex (n + 1)) :
    A_C_op i h (simplexVertex j) = 0 := by
  rw [A_C_op_apply]; unfold A_raw T_op
  have hex : ∃ k : Fin n, i.succAbove k = j := by
    have hne : j ≠ i := Ne.symm hij
    revert hne; refine i.succAboveCases ?_ ?_ j
    · intro h0; exact absurd rfl h0
    · intro k _; exact ⟨k, rfl⟩
  obtain ⟨k₀, hk₀⟩ := hex
  have hsum_ge1 : 1 ≤ ∑ k : Fin n, (simplexVertex j).1 (i.succAbove k) := by
    calc (1 : ℝ) = (simplexVertex j).1 (i.succAbove k₀) := by simp [simplexVertex, hk₀]
      _ ≤ ∑ k : Fin n, (simplexVertex j).1 (i.succAbove k) :=
          Finset.single_le_sum (fun k _ => (simplexVertex j).2.1 _) (Finset.mem_univ k₀)
  have hae0 : (fun s : ℝ => onSimplex (n + 1) (extSimplex h)
      (i.insertNth s (fun k => (simplexVertex j).1 (i.succAbove k)))) =ᵐ[volume] fun _ => (0 : ℝ) := by
    have hne0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by
      have hs0 : {a : ℝ | ¬ a ≠ 0} = {(0 : ℝ)} := by ext a; simp
      rw [ae_iff, hs0, Real.volume_singleton]
    filter_upwards [hne0] with s hs0
    have hnot : i.insertNth s (fun k => (simplexVertex j).1 (i.succAbove k)) ∉ simplex (n + 1) := by
      rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs0 (by linarith)
    rw [onSimplex, Set.indicator_of_notMem hnot]
  rw [integral_congr_ae hae0, integral_zero]

lemma A_u_C_vertex {n : ℕ} (u : Fin (n + 1) → ℝ) (h : CSimplex (n + 1)) (j : Fin (n + 1)) :
    A_u_C u h (simplexVertex j) = u j * A_C_op j h (simplexVertex j) := by
  simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  change ∑ i : Fin (n + 1), u i * A_C_op i h (simplexVertex j) = _
  rw [Finset.sum_eq_single j]
  · intro i _ hij; rw [A_C_op_vertex_ne hij h, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Paper I Theorem 1.3(b): Strict Subadditivity Equality Classification:**
For any nonzero `u, v ∈ [0, ∞)^{n+1}`, `M(u + v) = M(u) + M(v)` if and only if
`u` and `v` are positively proportional (`∃ c > 0, u = c • v`). -/
theorem strict_subadditivity_iff_proportional :
    ∀ {n : ℕ} {u v : Fin (n + 1) → ℝ},
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) →
      (∃ i, 0 < u i) → (∃ i, 0 < v i) →
      (M_var (u + v) = M_var u + M_var v ↔ ∃ c : ℝ, 0 < c ∧ u = c • v)
  | 0, u, v, hu, hv, ⟨iu, hiu⟩, ⟨iv, hiv⟩ => by
    have hiu0 : iu = 0 := by ext; omega
    have hiv0 : iv = 0 := by ext; omega
    subst hiu0; subst hiv0
    have hMuv := (M_var_dim1 (u := u + v) (add_nonneg (hu 0) (hv 0))).1
    have hMu := (M_var_dim1 (hu 0)).1
    have hMv := (M_var_dim1 (hv 0)).1
    constructor
    · intro _
      refine ⟨u 0 / v 0, div_pos hiu hiv, ?_⟩
      ext i; have hi : i = 0 := by ext; omega
      subst hi; simp [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt hiv)]
    · rintro ⟨c, hc, rfl⟩
      rw [hMuv, hMu, hMv]; simp [Pi.add_apply]
  | n + 1, u, v, hu, hv, ⟨iu, hiu⟩, ⟨iv, hiv⟩ => by
    constructor
    · intro heq
      by_cases hall : ∀ i : Fin (n + 2), 0 < u i + v i
      · -- Full support `u + v > 0`: use continuous everywhere positive eigenfunction `gC`!
        obtain ⟨gC, hgC_pos, hgC_eig_C, _, hgC_ne, hgC_eig_L2⟩ :=
          maximizer_continuous_pos_lipschitz (n + 1) (u + v) hall
        let g : L2Simplex (n + 2) := toL2 gC
        have hray_sum : ⟪g, A_u u g⟫ + ⟪g, A_u v g⟫ = (M_var u + M_var v) * ‖g‖ ^ 2 := by
          have hA_add : A_u (u + v) g = A_u u g + A_u v g := by
            simp only [A_u, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            change (u i + v i) • A_op i g = u i • A_op i g + v i • A_op i g
            exact add_smul _ _ _
          rw [← inner_add_right, ← hA_add, hgC_eig_L2, inner_smul_right, real_inner_self_eq_norm_sq, heq]
        have hle_u := inner_A_u_le_M_var u g
        have hle_v := inner_A_u_le_M_var v g
        have heq_u : ⟪g, A_u u g⟫ = M_var u * ‖g‖ ^ 2 := by linarith
        have heq_v : ⟪g, A_u v g⟫ = M_var v * ‖g‖ ^ 2 := by linarith
        have hu_pos : ∀ i : Fin (n + 2), 0 < u i :=
          (attainability_dichotomy hu ⟨iu, hiu⟩).mp ⟨g, hgC_ne, by rw [← inner_A_u_self, heq_u]⟩
        have hv_pos : ∀ i : Fin (n + 2), 0 < v i :=
          (attainability_dichotomy hv ⟨iv, hiv⟩).mp ⟨g, hgC_ne, by rw [← inner_A_u_self, heq_v]⟩
        have hg_eig_u : A_u u g = M_var u • g := (eigen_of_maximizer u g).mp heq_u
        have hg_eig_v : A_u v g = M_var v • g := (eigen_of_maximizer v g).mp heq_v
        have hgC_eig_u : A_u_C u gC = M_var u • gC :=
          toL2_injective (by rw [toL2_A_u_C, map_smul]; exact hg_eig_u)
        have hgC_eig_v : A_u_C v gC = M_var v • gC :=
          toL2_injective (by rw [toL2_A_u_C, map_smul]; exact hg_eig_v)
        have hMu_pos : 0 < M_var u := by
          have h0 : M_var (fun _ : Fin (n + 2) => (0 : ℝ)) = 0 := by
            unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => zero_smul ℝ (A_op i), norm_zero]
          rw [← h0]; exact strict_coord_mono_all (fun _ => le_rfl) hu ⟨iu, hiu⟩
        have hMv_pos : 0 < M_var v := by
          have h0 : M_var (fun _ : Fin (n + 2) => (0 : ℝ)) = 0 := by
            unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => zero_smul ℝ (A_op i), norm_zero]
          rw [← h0]; exact strict_coord_mono_all (fun _ => le_rfl) hv ⟨iv, hiv⟩
        refine ⟨M_var u / M_var v, div_pos hMu_pos hMv_pos, ?_⟩
        ext j
        have hev_u : u j * A_C_op j gC (simplexVertex j) = M_var u * gC (simplexVertex j) := by
          rw [← A_u_C_vertex u gC j, hgC_eig_u]; rfl
        have hev_v : v j * A_C_op j gC (simplexVertex j) = M_var v * gC (simplexVertex j) := by
          rw [← A_u_C_vertex v gC j, hgC_eig_v]; rfl
        have hAj_pos : 0 < A_C_op j gC (simplexVertex j) := by
          have hprod : 0 < u j * A_C_op j gC (simplexVertex j) := by
            rw [hev_u]; exact mul_pos hMu_pos (hgC_pos (simplexVertex j))
          nlinarith [hu_pos j]
        have hratio : u j / M_var u = v j / M_var v := by
          have h1 : u j / M_var u = gC (simplexVertex j) / A_C_op j gC (simplexVertex j) := by
            rw [div_eq_div_iff (ne_of_gt hMu_pos) (ne_of_gt hAj_pos)]; linarith
          have h2 : v j / M_var v = gC (simplexVertex j) / A_C_op j gC (simplexVertex j) := by
            rw [div_eq_div_iff (ne_of_gt hMv_pos) (ne_of_gt hAj_pos)]; linarith
          exact h1.trans h2.symm
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_eq_div_iff (ne_of_gt hMu_pos) (ne_of_gt hMv_pos)] at hratio
        rw [div_mul_eq_mul_div, eq_div_iff (ne_of_gt hMv_pos)]
        linarith
      · -- Some coordinate `m` has `u m = 0` and `v m = 0`: peel off `m` and apply IH!
        push Not at hall
        obtain ⟨m, hm⟩ := hall
        have hum0 : u m = 0 := by linarith [hu m, hv m]
        have hvm0 : v m = 0 := by linarith [hu m, hv m]
        have hu_eq : zeroAt u m = u := by ext j; simp only [zeroAt]; split_ifs with h <;> [rw [h, hum0]; rfl]
        have hv_eq : zeroAt v m = v := by ext j; simp only [zeroAt]; split_ifs with h <;> [rw [h, hvm0]; rfl]
        have huv_eq : zeroAt (u + v) m = u + v := by
          ext j; simp only [zeroAt, Pi.add_apply]; split_ifs with h <;> [rw [h, hum0, hvm0, add_zero]; rfl]
        have hdel_add : delWeight (u + v) m = delWeight u m + delWeight v m := rfl
        have hdel_eq : M_var (delWeight u m + delWeight v m) = M_var (delWeight u m) + M_var (delWeight v m) := by
          rw [← hdel_add, ← M_var_zeroAt (u := u + v) (fun i => add_nonneg (hu i) (hv i)) m, huv_eq,
            ← M_var_zeroAt hu m, hu_eq, ← M_var_zeroAt hv m, hv_eq]
          exact heq
        have hiu_ne : iu ≠ m := fun h => by rw [h, hum0] at hiu; exact lt_irrefl 0 hiu
        have hiv_ne : iv ≠ m := fun h => by rw [h, hvm0] at hiv; exact lt_irrefl 0 hiv
        have hex_ju : ∃ ju : Fin (n + 1), m.succAbove ju = iu := by
          revert hiu_ne; refine m.succAboveCases ?_ ?_ iu
          · intro h; exact absurd rfl h
          · intro j _; exact ⟨j, rfl⟩
        have hex_jv : ∃ jv : Fin (n + 1), m.succAbove jv = iv := by
          revert hiv_ne; refine m.succAboveCases ?_ ?_ iv
          · intro h; exact absurd rfl h
          · intro j _; exact ⟨j, rfl⟩
        obtain ⟨ju, hju⟩ := hex_ju
        obtain ⟨jv, hjv⟩ := hex_jv
        obtain ⟨c, hc_pos, hdel_prop⟩ := (strict_subadditivity_iff_proportional
          (fun j => hu (m.succAbove j)) (fun j => hv (m.succAbove j))
          ⟨ju, by simpa [delWeight, hju] using hiu⟩ ⟨jv, by simpa [delWeight, hjv] using hiv⟩).mp hdel_eq
        refine ⟨c, hc_pos, ?_⟩
        ext i
        refine m.succAboveCases ?_ ?_ i
        · simp [hum0, hvm0]
        · intro j
          have := congrFun hdel_prop j
          simpa [delWeight] using this
    · rintro ⟨c, hc_pos, rfl⟩
      have hsum : c • v + v = (c + 1) • v := by ext i; simp; ring
      rw [hsum, M_var_smul (by linarith : 0 ≤ c + 1), M_var_smul (le_of_lt hc_pos)]
      ring

/-- The unweighted constant `M_m` (`m ≥ 1`) for the Abel layer-cake bound. -/
noncomputable def Mk : ℕ → ℝ
  | 0 => 0
  | n + 1 => M_var (fun _ : Fin (n + 1) => (1 : ℝ))

lemma Mk_succ (n : ℕ) : Mk (n + 1) = M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := rfl

/-- Indicator vector `1_{\{0, ..., m\}} ∈ ℝ^{n+1}` for `m < n + 1`. -/
def prefixOne {n : ℕ} (m : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  fun i => if i.1 ≤ m.1 then 1 else 0

lemma M_var_prefixOne {n : ℕ} (m : Fin (n + 1)) :
    M_var (prefixOne m) = Mk (m.1 + 1) := by
  induction n with
  | zero =>
    have hm : m = 0 := by ext; omega
    subst hm
    have h1 : prefixOne (0 : Fin 1) = fun _ => (1 : ℝ) := by ext i; simp [prefixOne]
    rw [h1, Mk_succ]; rfl
  | succ n ih =>
    by_cases hlast : m = Fin.last (n + 1)
    · subst hlast
      have h1 : prefixOne (Fin.last (n + 1)) = fun _ => (1 : ℝ) := by
        ext i; simp only [prefixOne, Fin.val_last, Nat.le_of_lt_succ i.2, ↓reduceIte]
      rw [h1, Fin.val_last, Mk_succ]
    · have hm_lt : m.1 < n + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ m.2) (fun h => hlast (Fin.ext h))
      let m' : Fin (n + 1) := ⟨m.1, hm_lt⟩
      have hsnoc : prefixOne m = Fin.snoc (α := fun _ => ℝ) (prefixOne m') (0 : ℝ) := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [prefixOne, Fin.val_last, Fin.snoc_last]
          have hnot : ¬ (n + 1 ≤ m.1) := by omega
          simp only [hnot, ↓reduceIte]
        · intro j
          simp only [prefixOne, Fin.val_castSucc, Fin.snoc_castSucc, m']
      rw [hsnoc, M_var_snoc_zero (fun j => by simp only [prefixOne]; split_ifs <;> norm_num)]
      exact ih m'

private lemma abel_telescope {n : ℕ} (u : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    u i = ∑ m : Fin (n + 1),
      (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) * prefixOne m i := by
  have htele : ∀ (d : ℕ) (k : ℕ) (hk : k + d = n + 1),
      (∑ m : Fin (n + 1), if k ≤ m.1 then (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) else 0) =
      if h : k < n + 1 then u ⟨k, h⟩ else 0 := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hk_eq : k = n + 1 := by omega
      subst hk_eq
      have hzero : ∀ m : Fin (n + 1), ¬(n + 1 ≤ m.1) := fun m => by omega
      simp [hzero]
    | succ d ih =>
      intro k hk
      have hk_lt : k < n + 1 := by omega
      have hsplit : (∑ m : Fin (n + 1), if k ≤ m.1 then
            (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) else 0) =
          (u ⟨k, hk_lt⟩ - (if h : k + 1 < n + 1 then u ⟨k + 1, h⟩ else 0)) +
          (∑ m : Fin (n + 1), if k + 1 ≤ m.1 then
            (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨k, hk_lt⟩ : Fin (n + 1)))]
        simp only [le_refl, ↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase Finset.univ
          (fun m : Fin (n + 1) => if k + 1 ≤ m.1 then (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) else 0)
          (Finset.mem_univ (⟨k, hk_lt⟩ : Fin (n + 1)))]
        simp only [show ¬(k + 1 ≤ k) by omega, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hne : m.1 ≠ k := fun h => (Finset.mem_erase.mp hm).1 (Fin.ext h)
        have hiff : k ≤ m.1 ↔ k + 1 ≤ m.1 := by omega
        simp only [hiff]
      rw [hsplit, ih (k + 1) (by omega), show (if h : k < n + 1 then u ⟨k, h⟩ else 0) = u ⟨k, hk_lt⟩ by simp [hk_lt]]
      ring
  have hi := htele (n + 1 - i.1) i.1 (by omega)
  simp only [i.2, ↓reduceDIte, Fin.eta] at hi
  rw [← hi]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [prefixOne]; split_ifs <;> ring

/-- **Abel Layer-Cake Upper Bound (Paper I eq. (2.4)):**
For any antitone nonnegative weight vector `u 0 ≥ u 1 ≥ ⋯ ≥ u n ≥ 0`:
`M_var u ≤ ∑ m : Fin (n + 1), (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) * Mk (m.1 + 1)`. -/
theorem abel_layer_cake_le {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hanti : Antitone u) :
    M_var u ≤ ∑ m : Fin (n + 1),
      (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) * Mk (m.1 + 1) := by
  let Δ : Fin (n + 1) → ℝ := fun m => u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)
  have hΔ_nn : ∀ m : Fin (n + 1), 0 ≤ Δ m := fun m => by
    simp only [Δ]; split_ifs with h
    · exact sub_nonneg.mpr (hanti (show m ≤ ⟨m.1 + 1, h⟩ by simp [Fin.le_def]))
    · exact sub_nonneg.mpr (by linarith [hu m])
  have hu_decomp : u = ∑ m : Fin (n + 1), Δ m • prefixOne m := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact abel_telescope u i
  have hsubadd : ∀ s : Finset (Fin (n + 1)),
      M_var (∑ m ∈ s, Δ m • prefixOne m) ≤ ∑ m ∈ s, Δ m * Mk (m.1 + 1) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : M_var (0 : Fin (n + 1) → ℝ) = 0 := by unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply]; exact zero_smul ℝ (A_op i), norm_zero]
      rw [h0]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      calc M_var (Δ a • prefixOne a + ∑ m ∈ s, Δ m • prefixOne m)
          ≤ M_var (Δ a • prefixOne a) + M_var (∑ m ∈ s, Δ m • prefixOne m) := M_var_add_le _ _
        _ = Δ a * Mk (a.1 + 1) + M_var (∑ m ∈ s, Δ m • prefixOne m) := by
            rw [M_var_smul (hΔ_nn a), M_var_prefixOne]
        _ ≤ Δ a * Mk (a.1 + 1) + ∑ m ∈ s, Δ m * Mk (m.1 + 1) := add_le_add le_rfl ih
  conv_lhs => rw [hu_decomp]
  exact hsubadd Finset.univ

/-- **Paper I Theorem 1.3(c): Strict Abel Layer-Cake Equality Classification:**
For any nonzero antitone `u : Fin (n + 1) → ℝ` (`u 0 ≥ ⋯ ≥ u n ≥ 0`), equality holds in the
Abel layer-cake bound if and only if `u` is a positive multiple of a prefix indicator `prefixOne m`. -/
theorem strict_abel_layer_cake_iff {n : ℕ} {u : Fin (n + 1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hanti : Antitone u) (hu_ne : ∃ i, 0 < u i) :
    (M_var u = ∑ m : Fin (n + 1),
        (u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)) * Mk (m.1 + 1)) ↔
      ∃ (c : ℝ) (m : Fin (n + 1)), 0 < c ∧ u = c • prefixOne m := by
  let Δ : Fin (n + 1) → ℝ := fun m => u m - (if h : m.1 + 1 < n + 1 then u ⟨m.1 + 1, h⟩ else 0)
  have hΔ_nn : ∀ m : Fin (n + 1), 0 ≤ Δ m := fun m => by
    simp only [Δ]; split_ifs with h
    · exact sub_nonneg.mpr (hanti (show m ≤ ⟨m.1 + 1, h⟩ by simp [Fin.le_def]))
    · exact sub_nonneg.mpr (by linarith [hu m])
  constructor
  · intro heq
    -- Suppose for contradiction there exist two distinct `m₁ < m₂` with `Δ m₁ > 0` and `Δ m₂ > 0`
    by_cases htwo : ∃ m₁ m₂ : Fin (n + 1), m₁ < m₂ ∧ 0 < Δ m₁ ∧ 0 < Δ m₂
    · exfalso
      obtain ⟨m₁, m₂, hm12, hΔ1, hΔ2⟩ := htwo
      let w₁ : Fin (n + 1) → ℝ := Δ m₁ • prefixOne m₁
      let w₂ : Fin (n + 1) → ℝ := u - w₁
      have hu_split : u = w₁ + w₂ := by ext i; simp [w₂]
      have hw₁_nn : ∀ i, 0 ≤ w₁ i := fun i => mul_nonneg (le_of_lt hΔ1) (by simp only [prefixOne]; split_ifs <;> norm_num)
      have hw₁_pos : ∃ i, 0 < w₁ i := ⟨m₁, by simp [w₁, prefixOne, hΔ1]⟩
      -- Show `w₂` is nonnegative, has `w₂ m₂ > 0`, and its Abel sum is `∑_{m ≠ m₁} Δ m * Mk (m+1)`!
      have hw₂_eq_sum : ∀ i : Fin (n + 1), w₂ i = ∑ m ∈ Finset.univ.erase m₁, Δ m * prefixOne m i := by
        intro i
        have hu_sum : u i = ∑ m : Fin (n + 1), Δ m * prefixOne m i := abel_telescope u i
        rw [show w₂ i = u i - Δ m₁ * prefixOne m₁ i from rfl, hu_sum,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁), add_sub_cancel_left]
      have hw₂_nn : ∀ i, 0 ≤ w₂ i := fun i => by
        rw [hw₂_eq_sum i]
        exact Finset.sum_nonneg fun m _ => mul_nonneg (hΔ_nn m) (by simp only [prefixOne]; split_ifs <;> norm_num)
      have hw₂_m2_pos : 0 < w₂ m₂ := by
        rw [hw₂_eq_sum m₂]
        have hm2_mem : m₂ ∈ Finset.univ.erase m₁ := Finset.mem_erase.mpr ⟨ne_of_gt hm12, Finset.mem_univ m₂⟩
        have hsingle := Finset.single_le_sum
          (f := fun m : Fin (n + 1) => Δ m * prefixOne m m₂)
          (fun m _ => mul_nonneg (hΔ_nn m) (by simp only [prefixOne]; split_ifs <;> norm_num)) hm2_mem
        have hpref : prefixOne m₂ m₂ = 1 := by simp [prefixOne]
        rw [hpref, mul_one] at hsingle
        linarith
      have hw₂_pos : ∃ i, 0 < w₂ i := ⟨m₂, hw₂_m2_pos⟩
      have hnot_prop : ¬ ∃ c : ℝ, 0 < c ∧ w₁ = c • w₂ := by
        rintro ⟨c, hc_pos, hcw⟩
        have hm2_val := congrFun hcw m₂
        have hw1_m2 : w₁ m₂ = 0 := by
          simp only [w₁, Pi.smul_apply, smul_eq_mul, prefixOne]
          have hnot : ¬(m₂.1 ≤ m₁.1) := by omega
          simp only [hnot, ↓reduceIte, mul_zero]
        simp only [hw1_m2, Pi.smul_apply, smul_eq_mul] at hm2_val
        nlinarith
      have hstrict : M_var (w₁ + w₂) < M_var w₁ + M_var w₂ :=
        lt_of_le_of_ne (M_var_add_le w₁ w₂)
          (fun h => hnot_prop ((strict_subadditivity_iff_proportional hw₁_nn hw₂_nn hw₁_pos hw₂_pos).mp h))
      have hMw₂_le : M_var w₂ ≤ ∑ m ∈ Finset.univ.erase m₁, Δ m * Mk (m.1 + 1) := by
        have hw₂_fun : w₂ = ∑ m ∈ Finset.univ.erase m₁, Δ m • prefixOne m := by
          ext i; rw [hw₂_eq_sum i]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsubadd : ∀ s : Finset (Fin (n + 1)),
            M_var (∑ m ∈ s, Δ m • prefixOne m) ≤ ∑ m ∈ s, Δ m * Mk (m.1 + 1) := by
          classical
          intro s; induction s using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            have h0 : M_var (0 : Fin (n + 1) → ℝ) = 0 := by unfold M_var A_u; rw [Finset.sum_eq_zero fun i _ => by rw [Pi.zero_apply]; exact zero_smul ℝ (A_op i), norm_zero]
            rw [h0]
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha]
            calc M_var (Δ a • prefixOne a + ∑ m ∈ s, Δ m • prefixOne m)
                ≤ M_var (Δ a • prefixOne a) + M_var (∑ m ∈ s, Δ m • prefixOne m) := M_var_add_le _ _
              _ = Δ a * Mk (a.1 + 1) + M_var (∑ m ∈ s, Δ m • prefixOne m) := by
                  rw [M_var_smul (hΔ_nn a), M_var_prefixOne]
              _ ≤ Δ a * Mk (a.1 + 1) + ∑ m ∈ s, Δ m * Mk (m.1 + 1) := add_le_add le_rfl ih
        rw [hw₂_fun]; exact hsubadd _
      have hMw₁_eq : M_var w₁ = Δ m₁ * Mk (m₁.1 + 1) := by
        rw [show w₁ = Δ m₁ • prefixOne m₁ from rfl, M_var_smul (le_of_lt hΔ1), M_var_prefixOne]
      rw [← hu_split] at hstrict
      have hsum_full : Δ m₁ * Mk (m₁.1 + 1) + ∑ m ∈ Finset.univ.erase m₁, Δ m * Mk (m.1 + 1) =
          ∑ m : Fin (n + 1), Δ m * Mk (m.1 + 1) :=
        Finset.add_sum_erase Finset.univ (fun m : Fin (n + 1) => Δ m * Mk (m.1 + 1)) (Finset.mem_univ m₁)
      linarith
    · -- At most one `m` has `Δ m > 0`, and since `u ≠ 0` at least one `m` has `Δ m > 0`!
      push Not at htwo
      have hu_sum : ∀ i : Fin (n + 1), u i = ∑ m : Fin (n + 1), Δ m * prefixOne m i :=
        abel_telescope u
      have hex_m : ∃ m : Fin (n + 1), 0 < Δ m := by
        by_contra hall; push Not at hall
        obtain ⟨i₀, hi₀⟩ := hu_ne
        have h0 : u i₀ = 0 := by
          rw [hu_sum i₀]
          refine Finset.sum_eq_zero fun m _ => ?_
          rw [le_antisymm (hall m) (hΔ_nn m), zero_mul]
        linarith
      obtain ⟨m₀, hm₀⟩ := hex_m
      have hother0 : ∀ m : Fin (n + 1), m ≠ m₀ → Δ m = 0 := by
        intro m hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · by_contra hne0
          have hpos : 0 < Δ m := lt_of_le_of_ne (hΔ_nn m) (Ne.symm hne0)
          linarith [htwo m m₀ hlt hpos]
        · exact le_antisymm (htwo m₀ m hgt hm₀) (hΔ_nn m)
      refine ⟨Δ m₀, m₀, hm₀, ?_⟩
      ext i
      rw [hu_sum i, Finset.sum_eq_single m₀]
      · simp
      · intro m _ hne; rw [hother0 m hne, zero_mul]
      · intro hm; exact absurd (Finset.mem_univ m₀) hm
  · rintro ⟨c, m₀, hc_pos, rfl⟩
    rw [M_var_smul (le_of_lt hc_pos), M_var_prefixOne]
    have hΔ_eq : ∀ m : Fin (n + 1),
        ((c • prefixOne m₀) m - (if h : m.1 + 1 < n + 1 then (c • prefixOne m₀) ⟨m.1 + 1, h⟩ else 0)) =
        if m = m₀ then c else 0 := by
      intro m
      simp only [Pi.smul_apply, smul_eq_mul, prefixOne]
      by_cases hm : m = m₀
      · subst hm
        simp only [le_refl, ↓reduceIte, mul_one]
        split_ifs <;> [omega; ring; ring]
      · simp only [hm, ↓reduceIte]
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · have h1 : m.1 ≤ m₀.1 := le_of_lt hlt
          have h2 : m.1 + 1 < n + 1 := by omega
          have h3 : m.1 + 1 ≤ m₀.1 := by omega
          simp [h1, h2, h3]
        · have h1 : ¬(m.1 ≤ m₀.1) := not_le.mpr hgt
          simp only [h1, ↓reduceIte, mul_zero, zero_sub]
          split_ifs <;> [omega; ring; ring]
    simp_rw [hΔ_eq]
    rw [Finset.sum_eq_single m₀]
    · simp
    · intro m _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ m₀) hm

end MaynardTaoAnalytic



