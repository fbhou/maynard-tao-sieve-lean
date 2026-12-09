module

public import MaynardTaoAnalytic.PositivityLipschitz
public import MaynardTaoAnalytic.EssentialSpectrum
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Arbitrary-Order Smoothness `C^∞(Δ_k)`, Uniform Strict Coordinate Decrease, and Iterated Directional Derivatives

Formalizes Paper I Theorem 1.1(a) Step 5 and the directional-derivative / `mathscrT_m` machinery of
Step 6(i)–(iii) in Lean 4 + Mathlib4.
-/

namespace MaynardTaoAnalytic

open MeasureTheory Set Filter Topology BigOperators
open scoped Classical

/-! ## Section 1: Simplex Geometry, Boundary Maps, and `A_C_op` as `intervalIntegral` -/

/-- Upper limit `1 - ∑_{ℓ ≠ i} x_ℓ` of the `i`-th coordinate fiber at `x`. -/
def fiberUpper {k : ℕ} (i : Fin k) (x : Fin k → ℝ) : ℝ :=
  1 - ∑ ℓ ∈ Finset.univ.erase i, x ℓ

lemma fiberUpper_eq_sub {k : ℕ} (i : Fin k) (x : Fin k → ℝ) :
    fiberUpper i x = 1 - ((∑ ℓ : Fin k, x ℓ) - x i) := by
  unfold fiberUpper
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]

lemma fiberUpper_nonneg {k : ℕ} (i : Fin k) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    0 ≤ fiberUpper i x := by
  rw [fiberUpper_eq_sub]
  linarith [hx.2, hx.1 i]

lemma coord_le_fiberUpper {k : ℕ} (i : Fin k) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    x i ≤ fiberUpper i x := by
  rw [fiberUpper_eq_sub]
  linarith [hx.2]

lemma fiberUpper_le_one {k : ℕ} (i : Fin k) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    fiberUpper i x ≤ 1 := by
  unfold fiberUpper
  have hnn : 0 ≤ ∑ ℓ ∈ Finset.univ.erase i, x ℓ := Finset.sum_nonneg fun ℓ _ => hx.1 ℓ
  linarith

lemma fiberUpper_update_same {k : ℕ} (i : Fin k) (x : Fin k → ℝ) (t : ℝ) :
    fiberUpper i (Function.update x i t) = fiberUpper i x := by
  unfold fiberUpper
  congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x

/-- Coordinate step `x + h e_j`, written via `Function.update` to avoid `Pi.single` instance clashes. -/
def coordStep {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (h : ℝ) : Fin k → ℝ :=
  Function.update x j (x j + h)

lemma coordStep_apply_same {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (h : ℝ) :
    coordStep x j h j = x j + h := by simp [coordStep]

lemma coordStep_apply_ne {k : ℕ} (x : Fin k → ℝ) {j ℓ : Fin k} (hℓ : ℓ ≠ j) (h : ℝ) :
    coordStep x j h ℓ = x ℓ := by simp [coordStep, Function.update_of_ne hℓ]

lemma coordStep_add {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (h₁ h₂ : ℝ) :
    coordStep (coordStep x j h₁) j h₂ = coordStep x j (h₁ + h₂) := by
  ext ℓ
  by_cases hℓ : ℓ = j
  · subst hℓ; simp [coordStep, add_assoc]
  · simp [coordStep, Function.update_of_ne hℓ]

lemma coordStep_zero {k : ℕ} (x : Fin k → ℝ) (j : Fin k) :
    coordStep x j 0 = x := by
  ext ℓ
  by_cases hℓ : ℓ = j
  · subst hℓ; simp [coordStep]
  · simp [coordStep, Function.update_of_ne hℓ]

lemma coordStep_sub_norm {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (h : ℝ) :
    ‖coordStep x j h - x‖ = |h| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg h)]
    intro ℓ
    by_cases hℓ : ℓ = j
    · subst hℓ; simp [coordStep, Pi.sub_apply]
    · simp [coordStep, Pi.sub_apply, Function.update_of_ne hℓ]
  · have h1 := norm_le_pi_norm (coordStep x j h - x) j
    simpa only [Pi.sub_apply, coordStep_apply_same, add_sub_cancel_left, Real.norm_eq_abs] using h1

lemma l1Dist_coordStep {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (h : ℝ) :
    l1Dist x (coordStep x j h) = |h| := by
  unfold l1Dist
  rw [Finset.sum_eq_single j]
  · simp [coordStep_apply_same, abs_neg]
  · intro ℓ _ hℓj; simp [coordStep_apply_ne x hℓj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma fiberUpper_coordStep_ne {k : ℕ} {i j : Fin k} (hij : j ≠ i) (x : Fin k → ℝ) (h : ℝ) :
    fiberUpper i (coordStep x j h) = fiberUpper i x - h := by
  unfold fiberUpper
  have hmem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩
  have hsum : ∑ ℓ ∈ Finset.univ.erase i, coordStep x j h ℓ =
      (∑ ℓ ∈ Finset.univ.erase i, x ℓ) + h := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, coordStep_apply_same]
    have hrest : ∑ ℓ ∈ (Finset.univ.erase i).erase j, coordStep x j h ℓ =
        ∑ ℓ ∈ (Finset.univ.erase i).erase j, x ℓ :=
      Finset.sum_congr rfl fun ℓ hℓ => coordStep_apply_ne x (Finset.ne_of_mem_erase hℓ) h
    rw [hrest]; ring
  rw [hsum]; ring

lemma fiberUpper_coordStep_same {k : ℕ} (i : Fin k) (x : Fin k → ℝ) (h : ℝ) :
    fiberUpper i (coordStep x i h) = fiberUpper i x := by
  unfold fiberUpper
  congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ => coordStep_apply_ne x (Finset.ne_of_mem_erase hℓ) h

lemma update_mem_simplex_iff {k : ℕ} (i : Fin k) {x : Fin k → ℝ} (hx : ∀ ℓ ≠ i, 0 ≤ x ℓ)
    (t : ℝ) :
    Function.update x i t ∈ simplex k ↔ 0 ≤ t ∧ t ≤ fiberUpper i x := by
  constructor
  · intro h
    refine ⟨by simpa only [Function.update_self] using h.1 i, ?_⟩
    have hsum := h.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self] at hsum
    have hrest : ∑ ℓ ∈ Finset.univ.erase i, Function.update x i t ℓ =
        ∑ ℓ ∈ Finset.univ.erase i, x ℓ :=
      Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x
    rw [hrest] at hsum
    unfold fiberUpper; linarith
  · rintro ⟨ht0, ht1⟩
    refine ⟨fun ℓ => ?_, ?_⟩
    · by_cases hℓ : ℓ = i
      · subst hℓ; simpa only [Function.update_self] using ht0
      · rw [Function.update_of_ne hℓ]; exact hx ℓ hℓ
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
      have hrest : ∑ ℓ ∈ Finset.univ.erase i, Function.update x i t ℓ =
          ∑ ℓ ∈ Finset.univ.erase i, x ℓ :=
        Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x
      rw [hrest]; unfold fiberUpper at ht1; linarith

lemma coordStep_mem_simplex_iff {k : ℕ} (j : Fin k) {x : Fin k → ℝ} (hx : x ∈ simplex k)
    {h : ℝ} (hh : 0 ≤ h) :
    coordStep x j h ∈ simplex k ↔ ∑ ℓ : Fin k, x ℓ + h ≤ 1 := by
  have hsum : ∑ ℓ : Fin k, coordStep x j h ℓ = ∑ ℓ : Fin k, x ℓ + h := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      coordStep_apply_same]
    have hrest : ∑ ℓ ∈ Finset.univ.erase j, coordStep x j h ℓ = ∑ ℓ ∈ Finset.univ.erase j, x ℓ :=
      Finset.sum_congr rfl fun ℓ hℓ => coordStep_apply_ne x (Finset.ne_of_mem_erase hℓ) h
    rw [hrest]; ring
  constructor
  · intro hm; rw [← hsum]; exact hm.2
  · intro hle
    refine ⟨fun ℓ => ?_, by rw [hsum]; exact hle⟩
    by_cases hℓ : ℓ = j
    · subst hℓ; rw [coordStep_apply_same]; linarith [hx.1 ℓ]
    · rw [coordStep_apply_ne x hℓ]; exact hx.1 ℓ

/-- Affine boundary projection `b_i : Δ_k → Δ_k` mapping `x` to the outer face along coordinate `i`. -/
def bMapRaw {k : ℕ} (i : Fin k) (x : Fin k → ℝ) : Fin k → ℝ :=
  Function.update x i (fiberUpper i x)

lemma bMapRaw_mem {k : ℕ} (i : Fin k) {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    bMapRaw i x ∈ simplex k :=
  (update_mem_simplex_iff i (fun ℓ _ => hx.1 ℓ) (fiberUpper i x)).mpr
    ⟨fiberUpper_nonneg i hx, le_rfl⟩

def bMap {k : ℕ} (i : Fin k) (x : simplex k) : simplex k :=
  ⟨bMapRaw i x.1, bMapRaw_mem i x.2⟩

lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma continuousOn_finset_sum' {α ι : Type*} [TopologicalSpace α] {S : Set α} (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousOn_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun b hb => hf b (Finset.mem_cons_of_mem hb))

lemma bMapRaw_continuous {k : ℕ} (i : Fin k) : Continuous (bMapRaw (k := k) i) := by
  refine continuous_pi fun ℓ => ?_
  rcases eq_or_ne ℓ i with rfl | hℓ
  · have heq : (fun x : Fin k → ℝ => bMapRaw ℓ x ℓ) = fun x => 1 - ∑ r ∈ Finset.univ.erase ℓ, x r := by
      ext x; simp [bMapRaw, fiberUpper]
    rw [heq]
    exact continuous_const.sub (continuous_finset_sum' _ fun r _ => continuous_apply r)
  · have heq : (fun x : Fin k → ℝ => bMapRaw i x ℓ) = fun x => x ℓ := by
      ext x; simp [bMapRaw, Function.update_of_ne hℓ]
    rw [heq]; exact continuous_apply ℓ

lemma bMap_continuous {k : ℕ} (i : Fin k) : Continuous (bMap (k := k) i) :=
  ((bMapRaw_continuous i).comp continuous_subtype_val).subtype_mk _

lemma l1Dist_bMapRaw_le {k : ℕ} (i : Fin k) (x y : Fin k → ℝ) :
    l1Dist (bMapRaw i x) (bMapRaw i y) ≤ 2 * l1Dist x y := by
  unfold l1Dist
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : |bMapRaw i x i - bMapRaw i y i| ≤ ∑ ℓ ∈ Finset.univ.erase i, |x ℓ - y ℓ| := by
    simp only [bMapRaw, Function.update_self, fiberUpper]
    have hdiff : (1 - ∑ ℓ ∈ Finset.univ.erase i, x ℓ) - (1 - ∑ ℓ ∈ Finset.univ.erase i, y ℓ) =
        -(∑ ℓ ∈ Finset.univ.erase i, (x ℓ - y ℓ)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdiff, abs_neg]
    exact Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ ℓ ∈ Finset.univ.erase i, |bMapRaw i x ℓ - bMapRaw i y ℓ| =
      ∑ ℓ ∈ Finset.univ.erase i, |x ℓ - y ℓ| :=
    Finset.sum_congr rfl fun ℓ hℓ => by
      simp only [bMapRaw, Function.update_of_ne (Finset.ne_of_mem_erase hℓ)]
  have h3 : ∑ ℓ ∈ Finset.univ.erase i, |x ℓ - y ℓ| ≤ ∑ ℓ : Fin k, |x ℓ - y ℓ| :=
    Finset.sum_le_univ_sum_of_nonneg fun ℓ => abs_nonneg _
  linarith

/-- Composition with `bMap i` as a bounded linear contraction on `CSimplex k`. -/
noncomputable def compB {k : ℕ} (i : Fin k) : CSimplex k →L[ℝ] CSimplex k :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.compContinuous f (ContinuousMap.mk (bMap i) (bMap_continuous i))
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
    1
    (fun f => by
      rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
      intro x
      exact BoundedContinuousFunction.norm_coe_le_norm f (bMap i x))

lemma compB_apply {k : ℕ} (i : Fin k) (f : CSimplex k) (x : simplex k) :
    compB i f x = f (bMap i x) := rfl

lemma compB_opNorm_le {k : ℕ} (i : Fin k) : ‖compB (k := k) i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Express `A_C_op i h x` directly as an `intervalIntegral` over `0 .. fiberUpper i x.1`. -/
lemma A_C_op_eq_intervalIntegral {n : ℕ} (i : Fin (n + 1)) (h : CSimplex (n + 1))
    (x : simplex (n + 1)) :
    A_C_op i h x =
      ∫ t in (0 : ℝ)..(fiberUpper i x.1), extSimplex h (Function.update x.1 i t) := by
  rw [A_C_op_apply]; unfold A_raw T_op
  have hup_nn : 0 ≤ fiberUpper i x.1 := fiberUpper_nonneg i x.2
  have hins : ∀ t : ℝ,
      i.insertNth t (fun j : Fin n => x.1 (i.succAbove j)) = Function.update x.1 i t := by
    intro t; ext ℓ
    refine Fin.succAboveCases i ?_ ?_ ℓ
    · simp only [Fin.insertNth_apply_same, Function.update_self]
    · intro j
      simp only [Fin.insertNth_apply_succAbove, Function.update_of_ne (i.succAbove_ne j)]
  simp_rw [hins, onSimplex_extSimplex]
  rw [intervalIntegral.integral_of_le hup_nn]
  have hIcc : (fun t : ℝ => extSimplex h (Function.update x.1 i t)) =
      (Icc (0 : ℝ) (fiberUpper i x.1)).indicator (fun t => extSimplex h (Function.update x.1 i t)) := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) (fiberUpper i x.1)
    · rw [Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      exact extSimplex_of_notMem h fun hm =>
        ht ((update_mem_simplex_iff i (fun ℓ _ => x.2.1 ℓ) t).mp hm)
  conv_lhs => rw [hIcc]
  rw [integral_indicator measurableSet_Icc]
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-- Linear segment point `(1 - t) • x + t • y`. -/
def segPt {k : ℕ} (x y : Fin k → ℝ) (t : ℝ) : Fin k → ℝ :=
  (1 - t) • x + t • y

lemma segPt_zero {k : ℕ} (x y : Fin k → ℝ) : segPt x y 0 = x := by
  simp [segPt]

lemma segPt_one {k : ℕ} (x y : Fin k → ℝ) : segPt x y 1 = y := by
  simp [segPt]

lemma segPt_continuous {k : ℕ} (x y : Fin k → ℝ) : Continuous (segPt x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)

lemma segPt_mem_simplex {k : ℕ} {x y : Fin k → ℝ} (hx : x ∈ simplex k) (hy : y ∈ simplex k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segPt x y t ∈ simplex k := by
  refine ⟨fun j => ?_, ?_⟩
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hx.1 j, hy.1 j]
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

lemma bMapRaw_segPt {k : ℕ} (i : Fin k) (x y : Fin k → ℝ) (t : ℝ) :
    bMapRaw i (segPt x y t) = segPt (bMapRaw i x) (bMapRaw i y) t := by
  ext ℓ
  by_cases hℓ : ℓ = i
  · subst hℓ
    simp only [bMapRaw, Function.update_self, fiberUpper, segPt, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  · simp only [bMapRaw, Function.update_of_ne hℓ, segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

lemma mem_interior_ball_iff {α : Type*} [PseudoMetricSpace α] {x : α} {s : Set α} :
    x ∈ interior s ↔ ∃ r > 0, Metric.ball x r ⊆ s := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]

/-- Explicit characterization of the open interior of `simplex k`. -/
lemma mem_interior_simplex_iff {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ) :
    x ∈ interior (simplex k) ↔ (∀ j : Fin k, 0 < x j) ∧ ∑ j : Fin k, x j < 1 := by
  constructor
  · intro hx
    rw [mem_interior_ball_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    refine ⟨fun j => ?_, ?_⟩
    · have hpt : coordStep x j (-(ε / 2)) ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, coordStep_sub_norm, abs_neg, abs_of_pos (half_pos hε)]
        linarith
      have hmem := hball hpt
      have hnn := hmem.1 j
      rw [coordStep_apply_same] at hnn
      linarith
    · have hpt : x + (ε / 2) • (fun _ : Fin k => (1 : ℝ)) ∈ Metric.ball x ε := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by linarith)]
        have h1 : ‖(fun _ : Fin k => (1 : ℝ))‖ ≤ 1 := by
          rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; norm_num
        nlinarith
      have hmem := hball hpt
      have hsum := hmem.2
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      nlinarith
  · rintro ⟨hpos, hsum⟩
    have hmin : ∃ δ > 0, (∀ j : Fin k, δ ≤ x j) ∧ (k : ℝ) * δ ≤ 1 - ∑ j : Fin k, x j := by
      let S : Finset ℝ := Finset.univ.image x
      have hS_ne : S.Nonempty := by
        refine ⟨x ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
      let m := S.min' hS_ne
      have hm_pos : 0 < m := by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
        dsimp only [m]; rw [← hj]; exact hpos j
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      refine ⟨min m ((1 - ∑ j : Fin k, x j) / (k : ℝ)),
        lt_min hm_pos (div_pos (sub_pos.mpr hsum) hk_pos), fun j => ?_, ?_⟩
      · exact le_trans (min_le_left _ _) (Finset.min'_le S _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
      · calc (k : ℝ) * min m ((1 - ∑ j : Fin k, x j) / (k : ℝ))
            ≤ (k : ℝ) * ((1 - ∑ j : Fin k, x j) / (k : ℝ)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hk_pos)
          _ = 1 - ∑ j : Fin k, x j := mul_div_cancel₀ _ (ne_of_gt hk_pos)
    obtain ⟨δ, hδ, hδ1, hδ2⟩ := hmin
    rw [mem_interior_ball_iff]
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have hcoord : ∀ j : Fin k, |y j - x j| < δ := fun j =>
      lt_of_le_of_lt (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (y - x) j) hy
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := (abs_lt.mp (hcoord j)).1; linarith [hδ1 j]
    · have hsum_le : ∑ j : Fin k, y j ≤ ∑ j : Fin k, (x j + δ) :=
        Finset.sum_le_sum fun j _ => by linarith [(abs_lt.mp (hcoord j)).2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
      linarith

/-- Explicit interior center `p₀ = (1 / (2k), ..., 1 / (2k)) ∈ interior (simplex k)`. -/
noncomputable def simplexCenter (k : ℕ) : Fin k → ℝ :=
  fun _ => (1 : ℝ) / (2 * (k : ℝ))

lemma simplexCenter_mem_interior {k : ℕ} (hk : 1 ≤ k) :
    simplexCenter k ∈ interior (simplex k) := by
  rw [mem_interior_simplex_iff hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun _ => by unfold simplexCenter; positivity, ?_⟩
  unfold simplexCenter
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2 := by field_simp
  linarith

lemma segPt_mem_interior_of_mem {k : ℕ} (hk : 1 ≤ k) {x y : Fin k → ℝ}
    (hx : x ∈ interior (simplex k)) (hy : y ∈ interior (simplex k))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    segPt x y t ∈ interior (simplex k) := by
  rw [mem_interior_simplex_iff hk] at hx hy ⊢
  refine ⟨fun j => ?_, ?_⟩
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ht : t = 0
    · subst ht; simpa using hx.1 j
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * x j := mul_nonneg (by linarith) (le_of_lt (hx.1 j))
      have h2 : 0 < t * y j := mul_pos ht_pos (hy.1 j)
      linarith
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    by_cases ht : t = 0
    · subst ht; simpa using hx.2
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith [hx.2, hy.2]

lemma convex_combo_mem_interior {k : ℕ} (hk : 1 ≤ k) {x p : Fin k → ℝ}
    (hx : x ∈ simplex k) (hp : p ∈ interior (simplex k)) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    segPt x p η ∈ interior (simplex k) := by
  rw [mem_interior_simplex_iff hk] at hp ⊢
  refine ⟨fun j => ?_, ?_⟩
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 - η) * x j := mul_nonneg (by linarith) (hx.1 j)
    have h2 : 0 < η * p j := mul_pos hη0 (hp.1 j)
    linarith
  · simp only [segPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hp.2]

/-! ## Section 2: Closed-Simplex Gradient `HasSimplexGrad` and Finite-Difference Bridge -/

/-- Closed-simplex `C¹` gradient predicate: `f` is continuous on `Δ_k`, each `df j` is continuous on
`Δ_k`, and the exact line-integral FTC identity holds along every segment in closed `Δ_k`. -/
def HasSimplexGrad {k : ℕ} (f : CSimplex k) (df : Fin k → CSimplex k) : Prop :=
  ∀ (x y : simplex k),
    f y - f x =
      ∫ t in (0 : ℝ)..1, ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t)

lemma continuousOn_extSimplex {k : ℕ} (g : CSimplex k) :
    ContinuousOn (extSimplex g) (simplex k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (simplex k).domRestrict (extSimplex g) = fun y : simplex k => g y := by
    ext y; exact extSimplex_of_mem g y.2
  rw [heq]; exact g.continuous

lemma continuousOn_extSimplex_segPt {k : ℕ} (g : CSimplex k) (x y : simplex k) :
    ContinuousOn (fun t : ℝ => extSimplex g (segPt x.1 y.1 t)) (Icc 0 1) :=
  (continuousOn_extSimplex g).comp (segPt_continuous x.1 y.1).continuousOn
    fun _ ht => segPt_mem_simplex x.2 y.2 ht.1 ht.2

lemma intervalIntegrable_extSimplex_segPt {k : ℕ} (g : CSimplex k) (x y : simplex k) :
    IntervalIntegrable (fun t : ℝ => extSimplex g (segPt x.1 y.1 t)) volume 0 1 :=
  (continuousOn_extSimplex_segPt g x y).intervalIntegrable_of_Icc zero_le_one

lemma extSimplex_zero {k : ℕ} (y : Fin k → ℝ) :
    extSimplex (0 : CSimplex k) y = 0 := by
  unfold extSimplex; split_ifs <;> rfl

lemma HasSimplexGrad.zero {k : ℕ} :
    HasSimplexGrad (0 : CSimplex k) (fun _ => (0 : CSimplex k)) := by
  intro x y
  simp [extSimplex_zero]

lemma HasSimplexGrad.add {k : ℕ} {f₁ f₂ : CSimplex k} {df₁ df₂ : Fin k → CSimplex k}
    (h₁ : HasSimplexGrad f₁ df₁) (h₂ : HasSimplexGrad f₂ df₂) :
    HasSimplexGrad (f₁ + f₂) (fun j => df₁ j + df₂ j) := by
  intro x y
  have hi1 : IntervalIntegrable
      (fun t : ℝ => ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df₁ j) (segPt x.1 y.1 t)) volume 0 1 :=
    (continuousOn_finset_sum' _ fun j _ =>
      continuousOn_const.mul (continuousOn_extSimplex_segPt (df₁ j) x y)).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable
      (fun t : ℝ => ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df₂ j) (segPt x.1 y.1 t)) volume 0 1 :=
    (continuousOn_finset_sum' _ fun j _ =>
      continuousOn_const.mul (continuousOn_extSimplex_segPt (df₂ j) x y)).intervalIntegrable_of_Icc zero_le_one
  have hcongr : EqOn
      (fun t : ℝ => ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df₁ j + df₂ j) (segPt x.1 y.1 t))
      (fun t : ℝ => (∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df₁ j) (segPt x.1 y.1 t)) +
        (∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df₂ j) (segPt x.1 y.1 t)))
      (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem := segPt_mem_simplex x.2 y.2 ht.1 ht.2
    dsimp only
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extSimplex_of_mem _ hmem, extSimplex_of_mem _ hmem, extSimplex_of_mem _ hmem]
    simp only [FunLike.coe_add, Pi.add_apply]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2, ← h₁ x y, ← h₂ x y]
  simp only [FunLike.coe_add, Pi.add_apply]; ring

lemma HasSimplexGrad.smul {k : ℕ} (c : ℝ) {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) :
    HasSimplexGrad (c • f) (fun j => c • df j) := by
  intro x y
  have hcongr : EqOn
      (fun t : ℝ => ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (c • df j) (segPt x.1 y.1 t))
      (fun t : ℝ => c * ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t))
      (uIcc 0 1) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hmem := segPt_mem_simplex x.2 y.2 ht.1 ht.2
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extSimplex_of_mem _ hmem, extSimplex_of_mem _ hmem]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, ← hf x y]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma extSimplex_neg {k : ℕ} (f : CSimplex k) (y : Fin k → ℝ) :
    extSimplex (-f) y = -(extSimplex f y) := by
  unfold extSimplex; split_ifs
  · rfl
  · simp

lemma HasSimplexGrad.neg {k : ℕ} {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) :
    HasSimplexGrad (-f) (fun j => -df j) := by
  intro x y
  have hcongr : EqOn
      (fun t : ℝ => ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (-df j) (segPt x.1 y.1 t))
      (fun t : ℝ => -(∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t)))
      (uIcc 0 1) := by
    intro t _
    dsimp only
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [extSimplex_neg]; ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_neg, ← hf x y]
  simp only [FunLike.coe_neg, Pi.neg_apply]; ring

lemma HasSimplexGrad.sub {k : ℕ} {f₁ f₂ : CSimplex k} {df₁ df₂ : Fin k → CSimplex k}
    (h₁ : HasSimplexGrad f₁ df₁) (h₂ : HasSimplexGrad f₂ df₂) :
    HasSimplexGrad (f₁ - f₂) (fun j => df₁ j - df₂ j) := by
  have h := h₁.add h₂.neg
  simpa only [sub_eq_add_neg] using h

lemma HasSimplexGrad.sum {k : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → CSimplex k} {dF : ι → Fin k → CSimplex k}
    (hF : ∀ a ∈ s, HasSimplexGrad (F a) (dF a)) :
    HasSimplexGrad (∑ a ∈ s, F a) (fun j => ∑ a ∈ s, dF a j) := by
  induction s using Finset.cons_induction with
  | empty => simpa using HasSimplexGrad.zero
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hF a (Finset.mem_cons_self a s)).add
      (ih fun b hb => hF b (Finset.mem_cons_of_mem hb))

/-- Any function with `HasSimplexGrad` is globally `ℓ¹`-Lipschitz on closed `Δ_k`. -/
lemma HasSimplexGrad.lipschitz {k : ℕ} {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) :
    ∀ x y : simplex k, |f y - f x| ≤ (∑ j : Fin k, ‖df j‖) * l1Dist x.1 y.1 := by
  intro x y
  rw [hf x y, ← Real.norm_eq_abs]
  have hbd : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t)‖ ≤
        (∑ j : Fin k, ‖df j‖) * l1Dist x.1 y.1 := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hmem := segPt_mem_simplex x.2 y.2 (le_of_lt ht.1) ht.2
    rw [Real.norm_eq_abs]
    calc |∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t)|
        ≤ ∑ j : Fin k, |(y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin k, |x.1 j - y.1 j| * ‖df j‖ := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_sub_comm, extSimplex_of_mem _ hmem]
          exact mul_le_mul_of_nonneg_left
            (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (df j) _)
            (abs_nonneg _)
      _ ≤ ∑ j : Fin k, l1Dist x.1 y.1 * ‖df j‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun r => |x.1 r - y.1 r|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
              (norm_nonneg (df j))
      _ = (∑ j : Fin k, ‖df j‖) * l1Dist x.1 y.1 := by rw [← Finset.mul_sum, mul_comm]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa only [sub_zero, abs_one, mul_one] using h1

/-- Exact affine chain rule on `compB i f` directly on closed `Δ_k` (no boundary mollification needed). -/
lemma HasSimplexGrad.comp_bMap {k : ℕ} (i : Fin k) {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) :
    HasSimplexGrad (compB i f) (fun j => if j = i then 0 else compB i (df j) - compB i (df i)) := by
  intro x y
  rw [compB_apply, compB_apply, hf (bMap i x) (bMap i y)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  have hmem := segPt_mem_simplex x.2 y.2 ht.1 ht.2
  have hbmem := bMapRaw_mem i hmem
  have hseg : segPt (bMap i x).1 (bMap i y).1 t = bMapRaw i (segPt x.1 y.1 t) :=
    (bMapRaw_segPt i x.1 y.1 t).symm
  rw [hseg]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, extSimplex_zero, mul_zero, zero_add]
  have hi_diff : (bMap i y).1 i - (bMap i x).1 i = -∑ j ∈ Finset.univ.erase i, (y.1 j - x.1 j) := by
    simp only [bMap, bMapRaw, Function.update_self, fiberUpper]
    rw [Finset.sum_sub_distrib]; ring
  rw [hi_diff, neg_mul, Finset.sum_mul]
  have hrest_lhs : ∑ j ∈ Finset.univ.erase i,
      ((bMap i y).1 j - (bMap i x).1 j) * extSimplex (df j) (bMapRaw i (segPt x.1 y.1 t)) =
      ∑ j ∈ Finset.univ.erase i, (y.1 j - x.1 j) * extSimplex (df j) (bMapRaw i (segPt x.1 y.1 t)) :=
    Finset.sum_congr rfl fun j hj => by
      simp only [bMap, bMapRaw, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hrest_lhs, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp only [hji, ↓reduceIte]
  rw [extSimplex_of_mem _ hmem, extSimplex_of_mem _ hbmem, extSimplex_of_mem _ hbmem]
  simp only [FunLike.coe_sub, Pi.sub_apply, compB_apply, bMap]
  ring

/-- `HasSimplexGrad f df` immediately yields classical total Fréchet differentiability on `interior (simplex k)`. -/
lemma HasSimplexGrad.hasFDerivAt_interior {k : ℕ} {f : CSimplex k} {df : Fin k → CSimplex k}
    (hf : HasSimplexGrad f df) {x : Fin k → ℝ} (hx : x ∈ interior (simplex k)) :
    HasFDerivAt (extSimplex f)
      (∑ j : Fin k, (df j ⟨x, interior_subset hx⟩) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨r, hr, hball⟩ := mem_interior_ball_iff.mp hx
  have hcont : ∀ j : Fin k, ContinuousAt (fun y : Fin k → ℝ => extSimplex (df j) y) x := fun j =>
    ((continuousOn_extSimplex (df j)).mono interior_subset).continuousAt (isOpen_interior.mem_nhds hx)
  have hδ_each : ∀ j : Fin k, ∃ δ > 0, ∀ y : Fin k → ℝ, ‖y - x‖ < δ →
      |extSimplex (df j) y - df j ⟨x, interior_subset hx⟩| ≤ c / ((k : ℝ) + 1) := by
    intro j
    have hlim := Metric.continuousAt_iff.mp (hcont j) (c / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨δ, hδ, h⟩ := hlim
    refine ⟨δ, hδ, fun y hy => ?_⟩
    have h1 := h (by rwa [dist_eq_norm])
    rw [Real.dist_eq, extSimplex_of_mem (df j) (interior_subset hx)] at h1
    exact le_of_lt h1
  choose δj hδj_pos hδj_bd using hδ_each
  by_cases hk : k = 0
  · subst hk
    refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun h _ => ?_⟩
    have hh0 : h = 0 := Subsingleton.elim h 0
    subst hh0
    simp only [add_zero, sub_self, map_zero, norm_zero, mul_zero, le_rfl]
  · have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let δ' : ℝ := min r (Finset.univ.inf' hne δj)
    have hδ'_pos : 0 < δ' := lt_min hr ((Finset.lt_inf'_iff hne).mpr fun j _ => hδj_pos j)
    refine Metric.eventually_nhds_iff.mpr ⟨δ', hδ'_pos, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    have hx_mem : x ∈ simplex k := interior_subset hx
    have hxh_mem : x + h ∈ simplex k :=
      hball (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact lt_of_lt_of_le hh (min_le_left _ _))
    rw [extSimplex_of_mem f hxh_mem, extSimplex_of_mem f hx_mem]
    have hgrad := hf ⟨x, hx_mem⟩ ⟨x + h, hxh_mem⟩
    have hlin : (∑ j : Fin k, (df j ⟨x, hx_mem⟩) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) h =
        ∑ j : Fin k, h j * df j ⟨x, hx_mem⟩ := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    rw [hgrad, hlin]
    have hconst_int : ∑ j : Fin k, h j * df j ⟨x, hx_mem⟩ =
        ∫ _t in (0 : ℝ)..1, ∑ j : Fin k, h j * df j ⟨x, hx_mem⟩ := by
      simp [intervalIntegral.integral_const]
    have hint_grad : IntervalIntegrable
        (fun t : ℝ => ∑ j : Fin k, ((x + h) j - x j) * extSimplex (df j) (segPt x (x + h) t)) volume 0 1 :=
      (continuousOn_finset_sum' _ fun j _ =>
        continuousOn_const.mul (continuousOn_extSimplex_segPt (df j) ⟨x, hx_mem⟩ ⟨x + h, hxh_mem⟩)).intervalIntegrable_of_Icc zero_le_one
    have hdiff_eq : (∫ t in (0 : ℝ)..1, ∑ j : Fin k, ((x + h) j - x j) * extSimplex (df j) (segPt x (x + h) t)) -
        (∑ j : Fin k, h j * df j ⟨x, hx_mem⟩) =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin k, h j * (extSimplex (df j) (segPt x (x + h) t) - df j ⟨x, hx_mem⟩) := by
      rw [hconst_int, ← intervalIntegral.integral_sub hint_grad intervalIntegrable_const]
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply]; ring
    rw [hdiff_eq]
    have hbd : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖∑ j : Fin k, h j * (extSimplex (df j) (segPt x (x + h) t) - df j ⟨x, hx_mem⟩)‖ ≤ c * ‖h‖ := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have hseg_dist : ‖segPt x (x + h) t - x‖ < δ' := by
        have hseg_eq : segPt x (x + h) t - x = t • h := by
          ext j; simp [segPt]; ring
        rw [hseg_eq, norm_smul, Real.norm_of_nonneg (le_of_lt ht.1)]
        calc t * ‖h‖ ≤ 1 * ‖h‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg h)
          _ = ‖h‖ := one_mul _
          _ < δ' := hh
      rw [Real.norm_eq_abs]
      calc |∑ j : Fin k, h j * (extSimplex (df j) (segPt x (x + h) t) - df j ⟨x, hx_mem⟩)|
          ≤ ∑ j : Fin k, |h j * (extSimplex (df j) (segPt x (x + h) t) - df j ⟨x, hx_mem⟩)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, ‖h‖ * (c / ((k : ℝ) + 1)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]
            refine mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h j)
              (hδj_bd j _ (lt_of_lt_of_le hseg_dist (le_trans (min_le_right _ _) (Finset.inf'_le δj (Finset.mem_univ j)))))
              (abs_nonneg _) (norm_nonneg h)
        _ = (k : ℝ) * (‖h‖ * (c / ((k : ℝ) + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ c * ‖h‖ := by
            have hk1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have hrew : (k : ℝ) * (‖h‖ * (c / ((k : ℝ) + 1))) = ((k : ℝ) / ((k : ℝ) + 1)) * (c * ‖h‖) := by ring
            rw [hrew]
            calc ((k : ℝ) / ((k : ℝ) + 1)) * (c * ‖h‖) ≤ 1 * (c * ‖h‖) :=
                  mul_le_mul_of_nonneg_right hk1 (mul_nonneg (le_of_lt hc) (norm_nonneg h))
              _ = c * ‖h‖ := one_mul _
    simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- **Key Bridge (`hasSimplexGrad_of_unif_finDiff`):**
Uniform convergence of right-hand coordinate finite differences on closed `Δ_k` to continuous
functions `df j ∈ C(Δ_k)` implies `HasSimplexGrad f df` (without mollification or Rademacher). -/
theorem hasSimplexGrad_of_unif_finDiff {k : ℕ} (hk : 1 ≤ k) (f : CSimplex k) (df : Fin k → CSimplex k)
    (hfin : ∀ (j : Fin k) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ (h : ℝ), h ∈ Ioo 0 δ →
      ∀ (x : simplex k) (hx' : coordStep x.1 j h ∈ simplex k),
        |(f ⟨coordStep x.1 j h, hx'⟩ - f x) / h - df j x| ≤ ε) :
    HasSimplexGrad f df := by
  -- Step 1: Classical 1D partial derivative along coordinate `j` at every interior point
  have hpart : ∀ (x : Fin k → ℝ) (hx : x ∈ interior (simplex k)) (j : Fin k),
      HasDerivAt (fun t : ℝ => extSimplex f (Function.update x j t))
        (df j ⟨x, interior_subset hx⟩) (x j) := by
    intro x hx j
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hfin₁⟩ := hfin j (ε / 2) (half_pos hε)
    obtain ⟨r, hr, hball⟩ := mem_interior_ball_iff.mp hx
    have hcont_df : ContinuousAt (fun y : Fin k → ℝ => extSimplex (df j) y) x :=
      ((continuousOn_extSimplex (df j)).mono interior_subset).continuousAt (isOpen_interior.mem_nhds hx)
    obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp hcont_df (ε / 2) (half_pos hε)
    refine ⟨min δ₁ (min r δ₂), lt_min hδ₁ (lt_min hr hδ₂), fun t ht hdist => ?_⟩
    have ht_ne : t ≠ x j := Set.mem_compl_singleton_iff.mp ht
    rw [Real.dist_eq] at hdist ⊢
    set h : ℝ := t - x j
    have hh_ne : h ≠ 0 := sub_ne_zero.mpr ht_ne
    have hh_abs : |h| < min δ₁ (min r δ₂) := hdist
    have hupd_eq : Function.update x j t = coordStep x j h := by
      unfold coordStep; congr 1; ring
    have hupd_self : Function.update x j (x j) = x := Function.update_eq_self j x
    have hx_mem : x ∈ simplex k := interior_subset hx
    have hxh_mem : coordStep x j h ∈ simplex k := by
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, coordStep_sub_norm]
      exact lt_of_lt_of_le hh_abs (le_trans (min_le_right _ _) (min_le_left _ _))
    rw [slope_def_field, hupd_eq, hupd_self, extSimplex_of_mem f hxh_mem, extSimplex_of_mem f hx_mem]
    change |(f ⟨coordStep x j h, hxh_mem⟩ - f ⟨x, hx_mem⟩) / h - df j ⟨x, hx_mem⟩| < ε
    rcases lt_or_gt_of_ne hh_ne with hneg | hpos
    · set h' : ℝ := -h
      have hh'_pos : 0 < h' := neg_pos.mpr hneg
      have hh'_lt : h' < δ₁ := by
        have : |h| = h' := abs_of_neg hneg
        linarith [lt_of_lt_of_le hh_abs (min_le_left _ _)]
      have hback : coordStep (coordStep x j h) j h' = x := by
        rw [coordStep_add]; simp only [h', add_neg_cancel]; exact coordStep_zero x j
      have hquot : (f ⟨coordStep x j h, hxh_mem⟩ - f ⟨x, hx_mem⟩) / h =
          (f ⟨coordStep (coordStep x j h) j h', by rwa [hback]⟩ -
            f ⟨coordStep x j h, hxh_mem⟩) / h' := by
        have hfeq : f ⟨coordStep (coordStep x j h) j h', by rwa [hback]⟩ =
            f ⟨x, hx_mem⟩ := congrArg f (Subtype.ext hback)
        rw [hfeq]; simp only [h']; field_simp [hh_ne]; ring
      rw [hquot]
      have h1 := hfin₁ h' ⟨hh'_pos, hh'_lt⟩ ⟨coordStep x j h, hxh_mem⟩ (by rwa [hback])
      have h2 : |df j ⟨coordStep x j h, hxh_mem⟩ - df j ⟨x, hx_mem⟩| < ε / 2 := by
        have hdist_x : dist (coordStep x j h) x < δ₂ := by
          rw [dist_eq_norm, coordStep_sub_norm]
          exact lt_of_lt_of_le hh_abs (le_trans (min_le_right _ _) (min_le_right _ _))
        have hc := hcont₂ hdist_x
        rwa [Real.dist_eq, extSimplex_of_mem (df j) hxh_mem, extSimplex_of_mem (df j) hx_mem] at hc
      calc |(f ⟨coordStep (coordStep x j h) j h', _⟩ - f ⟨coordStep x j h, hxh_mem⟩) / h' -
            df j ⟨x, hx_mem⟩|
          ≤ |(f ⟨coordStep (coordStep x j h) j h', _⟩ - f ⟨coordStep x j h, hxh_mem⟩) / h' -
            df j ⟨coordStep x j h, hxh_mem⟩| +
            |df j ⟨coordStep x j h, hxh_mem⟩ - df j ⟨x, hx_mem⟩| := abs_sub_le _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
        _ = ε := add_halves ε
    · have hh_lt : h < δ₁ := by
        have : |h| = h := abs_of_pos hpos
        linarith [lt_of_lt_of_le hh_abs (min_le_left _ _)]
      have h1 := hfin₁ h ⟨hpos, hh_lt⟩ ⟨x, hx_mem⟩ hxh_mem
      linarith
  -- Step 2: Total Fréchet derivative on `interior (simplex k)` by telescoping coordinates
  have hfderiv : ∀ (x : Fin k → ℝ) (hx : x ∈ interior (simplex k)),
      HasFDerivAt (extSimplex f)
        (∑ j : Fin k, (df j ⟨x, interior_subset hx⟩) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) x := by
    intro x hx
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r, hr, hball⟩ := mem_interior_ball_iff.mp hx
    have hcont_df : ∀ j : Fin k, ContinuousAt (fun y : Fin k → ℝ => extSimplex (df j) y) x := fun j =>
      ((continuousOn_extSimplex (df j)).mono interior_subset).continuousAt (isOpen_interior.mem_nhds hx)
    have hδ_each : ∀ j : Fin k, ∃ δ > 0, ∀ y : Fin k → ℝ, ‖y - x‖ < δ →
        |extSimplex (df j) y - df j ⟨x, interior_subset hx⟩| ≤ c / ((k : ℝ) + 1) := by
      intro j
      obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hcont_df j) (c / ((k : ℝ) + 1)) (by positivity)
      refine ⟨δ, hδ, fun y hy => ?_⟩
      have h1 := h (by rwa [dist_eq_norm])
      rw [Real.dist_eq, extSimplex_of_mem (df j) (interior_subset hx)] at h1
      exact le_of_lt h1
    choose δj hδj_pos hδj_bd using hδ_each
    have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let δ : ℝ := min r (Finset.univ.inf' hne δj)
    have hδ_pos : 0 < δ := lt_min hr ((Finset.lt_inf'_iff hne).mpr fun j _ => hδj_pos j)
    refine Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh => ?_⟩
    rw [dist_zero_right] at hh
    -- Define the coordinate-telescoping path `z m` from `x` (`m = 0`) to `x + h` (`m = k`)
    let z : Fin (k + 1) → (Fin k → ℝ) := fun m j => if j.1 < m.1 then (x + h) j else x j
    have hz_ball : ∀ m : Fin (k + 1), ‖z m - x‖ < δ := fun m => by
      refine lt_of_le_of_lt ?_ hh
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
      intro j
      simp only [z, Pi.sub_apply, Pi.add_apply]
      split_ifs
      · simpa only [add_sub_cancel_left] using norm_le_pi_norm h j
      · simp [norm_nonneg]
    have hz_int : ∀ m : Fin (k + 1), z m ∈ interior (simplex k) := fun m => by
      have hsub : Metric.ball x r ⊆ interior (simplex k) := interior_maximal hball Metric.isOpen_ball
      exact hsub (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le (hz_ball m) (min_le_left _ _))
    have hz0 : z 0 = x := by ext j; simp [z]
    have hzk : z (Fin.last k) = x + h := by ext j; simp [z, j.2]
    have hstep_ftc : ∀ j : Fin k,
        extSimplex f (z j.succ) - extSimplex f (z j.castSucc) =
          ∫ t in (x j)..(x j + h j), extSimplex (df j) (Function.update (z j.castSucc) j t) := by
      intro j
      have hupd_end : Function.update (z j.castSucc) j (x j + h j) = z j.succ := by
        ext ℓ
        by_cases hℓ : ℓ = j
        · subst hℓ; simp [z, Function.update_self]
        · rw [Function.update_of_ne hℓ]; simp only [z]
          have : (ℓ.1 < j.1 + 1) ↔ (ℓ.1 < j.1) := by
            have hne' : ℓ.1 ≠ j.1 := fun heq => hℓ (Fin.ext heq)
            omega
          simp [this]
      have hupd_start : Function.update (z j.castSucc) j (x j) = z j.castSucc := by
        have hxj : z j.castSucc j = x j := by simp [z]
        rw [← hxj, Function.update_eq_self]
      have hseg_norm : ∀ t ∈ uIcc (x j) (x j + h j),
          ‖Function.update (z j.castSucc) j t - x‖ ≤ ‖h‖ := by
        intro t ht
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
        intro ℓ
        by_cases hℓ : ℓ = j
        · subst hℓ
          rw [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
          have h1 : |t - x ℓ| ≤ |h ℓ| := by
            rcases le_or_gt (x ℓ) (x ℓ + h ℓ) with hle | hgt
            · rw [uIcc_of_le hle] at ht
              rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
              linarith [ht.2]
            · rw [uIcc_of_ge (le_of_lt hgt)] at ht
              rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
              linarith [ht.1]
          exact le_trans h1 (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h ℓ)
        · rw [Pi.sub_apply, Function.update_of_ne hℓ]
          simp only [z, Pi.add_apply]
          split_ifs
          · simpa only [add_sub_cancel_left] using norm_le_pi_norm h ℓ
          · simp [norm_nonneg]
      have hseg_in : ∀ t ∈ uIcc (x j) (x j + h j),
          Function.update (z j.castSucc) j t ∈ interior (simplex k) := by
        intro t ht
        have hsub : Metric.ball x r ⊆ interior (simplex k) := interior_maximal hball Metric.isOpen_ball
        refine hsub ?_
        rw [Metric.mem_ball, dist_eq_norm]
        exact lt_of_le_of_lt (hseg_norm t ht) (lt_of_lt_of_le hh (min_le_left _ _))
      have hderiv_seg : ∀ t ∈ uIcc (x j) (x j + h j),
          HasDerivAt (fun s : ℝ => extSimplex f (Function.update (z j.castSucc) j s))
            (extSimplex (df j) (Function.update (z j.castSucc) j t)) t := by
        intro t ht
        have hin := hseg_in t ht
        have hp := hpart (Function.update (z j.castSucc) j t) hin j
        simp only [Function.update_self, Function.update_idem] at hp
        rw [extSimplex_of_mem (df j) (interior_subset hin)]
        exact hp
      have hcont_seg : ContinuousOn
          (fun t : ℝ => extSimplex (df j) (Function.update (z j.castSucc) j t))
          (uIcc (x j) (x j + h j)) := by
        have hcont_df_on : ContinuousOn (extSimplex (df j)) (simplex k) := by
          rw [continuousOn_iff_continuous_domRestrict]
          have heq : (simplex k).domRestrict (extSimplex (df j)) = fun y : simplex k => df j y := by
            ext y; exact extSimplex_of_mem (df j) y.2
          rw [heq]; exact (df j).continuous
        have hupd_cont : Continuous (fun t : ℝ => Function.update (z j.castSucc) j t) := by
          refine continuous_pi fun ℓ => ?_
          by_cases hℓ : ℓ = j
          · subst hℓ; simpa only [Function.update_self] using continuous_id'
          · simpa only [Function.update_of_ne hℓ] using continuous_const
        exact hcont_df_on.comp hupd_cont.continuousOn fun t ht => interior_subset (hseg_in t ht)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_seg hcont_seg.intervalIntegrable
      rw [hupd_end, hupd_start] at hftc
      exact hftc.symm
    have htelescope : extSimplex f (x + h) - extSimplex f x =
        ∑ j : Fin k, (extSimplex f (z j.succ) - extSimplex f (z j.castSucc)) := by
      have htel : ∀ (m : ℕ) (F : Fin (m + 1) → ℝ),
          ∑ j : Fin m, (F j.succ - F j.castSucc) = F (Fin.last m) - F 0 := by
        intro m
        induction m with
        | zero => intro F; simp
        | succ m ih =>
          intro F
          rw [Fin.sum_univ_castSucc]
          simp_rw [← Fin.castSucc_succ]
          rw [ih (fun r => F r.castSucc)]
          simp only [Fin.castSucc_zero, Fin.succ_last]
          ring
      rw [htel k (fun m => extSimplex f (z m)), hzk, hz0]
    have hlin : (∑ j : Fin k, (df j ⟨x, interior_subset hx⟩) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) h =
        ∑ j : Fin k, h j * df j ⟨x, interior_subset hx⟩ := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    rw [htelescope, hlin, ← Finset.sum_sub_distrib]
    calc ‖∑ j : Fin k, ((extSimplex f (z j.succ) - extSimplex f (z j.castSucc)) -
            h j * df j ⟨x, interior_subset hx⟩)‖
        ≤ ∑ j : Fin k, ‖(extSimplex f (z j.succ) - extSimplex f (z j.castSucc)) -
            h j * df j ⟨x, interior_subset hx⟩‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin k, ‖h‖ * (c / ((k : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [hstep_ftc j]
          have hconst : h j * df j ⟨x, interior_subset hx⟩ =
              ∫ _t in (x j)..(x j + h j), df j ⟨x, interior_subset hx⟩ := by
            simp [intervalIntegral.integral_const]
          have hseg_norm : ∀ t ∈ uIcc (x j) (x j + h j),
              ‖Function.update (z j.castSucc) j t - x‖ ≤ ‖h‖ := by
            intro t ht
            rw [pi_norm_le_iff_of_nonneg (norm_nonneg h)]
            intro ℓ
            by_cases hℓ : ℓ = j
            · subst hℓ
              rw [Pi.sub_apply, Function.update_self, Real.norm_eq_abs]
              have h1 : |t - x ℓ| ≤ |h ℓ| := by
                rcases le_or_gt (x ℓ) (x ℓ + h ℓ) with hle | hgt
                · rw [uIcc_of_le hle] at ht
                  rw [abs_of_nonneg (by linarith [ht.1]), abs_of_nonneg (by linarith)]
                  linarith [ht.2]
                · rw [uIcc_of_ge (le_of_lt hgt)] at ht
                  rw [abs_of_nonpos (by linarith [ht.2]), abs_of_nonpos (by linarith)]
                  linarith [ht.1]
              exact le_trans h1 (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm h ℓ)
            · rw [Pi.sub_apply, Function.update_of_ne hℓ]
              simp only [z, Pi.add_apply]
              split_ifs
              · simpa only [add_sub_cancel_left] using norm_le_pi_norm h ℓ
              · simp [norm_nonneg]
          have hcont_seg : ContinuousOn
              (fun t : ℝ => extSimplex (df j) (Function.update (z j.castSucc) j t))
              (uIcc (x j) (x j + h j)) := by
            have hcont_df_on : ContinuousOn (extSimplex (df j)) (simplex k) := by
              rw [continuousOn_iff_continuous_domRestrict]
              have heq : (simplex k).domRestrict (extSimplex (df j)) = fun y : simplex k => df j y := by
                ext y; exact extSimplex_of_mem (df j) y.2
              rw [heq]; exact (df j).continuous
            have hupd_cont : Continuous (fun t : ℝ => Function.update (z j.castSucc) j t) := by
              refine continuous_pi fun ℓ => ?_
              by_cases hℓ : ℓ = j
              · subst hℓ; simpa only [Function.update_self] using continuous_id'
              · simpa only [Function.update_of_ne hℓ] using continuous_const
            exact hcont_df_on.comp hupd_cont.continuousOn fun t ht =>
              hball (by rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_le_of_lt (hseg_norm t ht) (lt_of_lt_of_le hh (min_le_left _ _)))
          rw [hconst, ← intervalIntegral.integral_sub hcont_seg.intervalIntegrable intervalIntegrable_const]
          have hbd : ∀ t ∈ uIoc (x j) (x j + h j),
              ‖extSimplex (df j) (Function.update (z j.castSucc) j t) - df j ⟨x, interior_subset hx⟩‖ ≤
                c / ((k : ℝ) + 1) := by
            intro t ht
            rw [Real.norm_eq_abs]
            exact hδj_bd j _ (lt_of_le_of_lt (hseg_norm t (Set.uIoc_subset_uIcc ht))
              (lt_of_lt_of_le hh (le_trans (min_le_right _ _) (Finset.inf'_le δj (Finset.mem_univ j)))))
          have hint_bd := intervalIntegral.norm_integral_le_of_norm_le_const hbd
          have hlen : |x j + h j - x j| ≤ ‖h‖ := by
            rw [add_sub_cancel_left]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm h j
          calc ‖∫ t in (x j)..(x j + h j),
                  (extSimplex (df j) (Function.update (z j.castSucc) j t) - df j ⟨x, interior_subset hx⟩)‖
              ≤ (c / ((k : ℝ) + 1)) * |x j + h j - x j| := hint_bd
            _ ≤ (c / ((k : ℝ) + 1)) * ‖h‖ := mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = ‖h‖ * (c / ((k : ℝ) + 1)) := mul_comm _ _
      _ = (k : ℝ) * (‖h‖ * (c / ((k : ℝ) + 1))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ c * ‖h‖ := by
          have hk1 : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
          have hrew : (k : ℝ) * (‖h‖ * (c / ((k : ℝ) + 1))) = ((k : ℝ) / ((k : ℝ) + 1)) * (c * ‖h‖) := by ring
          rw [hrew]
          calc ((k : ℝ) / ((k : ℝ) + 1)) * (c * ‖h‖) ≤ 1 * (c * ‖h‖) :=
                mul_le_mul_of_nonneg_right hk1 (mul_nonneg (le_of_lt hc) (norm_nonneg h))
            _ = c * ‖h‖ := one_mul _
  -- Step 3: Contract any closed-simplex segment `[x, y]` into `interior (simplex k)`, apply 1D FTC, and pass `η → 0⁺`
  intro x y
  let p₀ : Fin k → ℝ := simplexCenter k
  have hp₀ : p₀ ∈ interior (simplex k) := simplexCenter_mem_interior hk
  let xη : ℕ → Fin k → ℝ := fun m => segPt x.1 p₀ (1 / ((m : ℝ) + 2))
  let yη : ℕ → Fin k → ℝ := fun m => segPt y.1 p₀ (1 / ((m : ℝ) + 2))
  have hη_pos : ∀ m : ℕ, 0 < (1 : ℝ) / ((m : ℝ) + 2) := fun m => by positivity
  have hη_le : ∀ m : ℕ, (1 : ℝ) / ((m : ℝ) + 2) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]; linarith
  have hxη_int : ∀ m : ℕ, xη m ∈ interior (simplex k) := fun m =>
    convex_combo_mem_interior hk x.2 hp₀ (hη_pos m) (hη_le m)
  have hyη_int : ∀ m : ℕ, yη m ∈ interior (simplex k) := fun m =>
    convex_combo_mem_interior hk y.2 hp₀ (hη_pos m) (hη_le m)
  have hftc_m : ∀ m : ℕ,
      extSimplex f (yη m) - extSimplex f (xη m) =
        ∫ t in (0 : ℝ)..1, ∑ j : Fin k,
          (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t) := by
    intro m
    have hderiv_t : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => extSimplex f (segPt (xη m) (yη m) s))
          (∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t)) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hseg_in : segPt (xη m) (yη m) t ∈ interior (simplex k) :=
        segPt_mem_interior_of_mem hk (hxη_int m) (hyη_int m) ht.1 ht.2
      have hseg_deriv : HasDerivAt (segPt (xη m) (yη m)) (yη m - xη m) t := by
        rw [hasDerivAt_iff_tendsto_slope]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hst : s - t ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
        rw [slope_def_module]
        ext j
        simp only [segPt, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
        field_simp [hst]; ring
      have hcomp := (hfderiv (segPt (xη m) (yη m) t) hseg_in).comp_hasDerivAt t hseg_deriv
      have hval : (∑ j : Fin k, (df j ⟨segPt (xη m) (yη m) t, interior_subset hseg_in⟩) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) (yη m - xη m) =
          ∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t) := by
        simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          ContinuousLinearMap.proj_apply, Pi.sub_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [extSimplex_of_mem (df j) (interior_subset hseg_in), mul_comm]
      rwa [hval] at hcomp
    have hint_m : IntervalIntegrable
        (fun t : ℝ => ∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t))
        volume 0 1 :=
      (continuousOn_finset_sum' _ fun j _ =>
        continuousOn_const.mul (continuousOn_extSimplex_segPt (df j)
          ⟨xη m, interior_subset (hxη_int m)⟩ ⟨yη m, interior_subset (hyη_int m)⟩)).intervalIntegrable_of_Icc zero_le_one
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hint_m
    rw [segPt_one, segPt_zero] at h1
    exact h1.symm
  -- Pass `m → ∞`: LHS → f y - f x, RHS → integral by dominated convergence
  have hη_zero : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hxη_tend : Tendsto (fun m : ℕ => (⟨xη m, interior_subset (hxη_int m)⟩ : simplex k)) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have heq : (fun m : ℕ => xη m j) = fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) * x.1 j + ((1 : ℝ) / ((m : ℝ) + 2)) * p₀ j := by
      ext m; simp [xη, segPt]
    rw [heq]
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hη_zero).mul (tendsto_const_nhds (x := x.1 j))).add
        (hη_zero.mul (tendsto_const_nhds (x := p₀ j)))
  have hyη_tend : Tendsto (fun m : ℕ => (⟨yη m, interior_subset (hyη_int m)⟩ : simplex k)) atTop (𝓝 y) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro j
    have heq : (fun m : ℕ => yη m j) = fun m : ℕ => (1 - (1 : ℝ) / ((m : ℝ) + 2)) * y.1 j + ((1 : ℝ) / ((m : ℝ) + 2)) * p₀ j := by
      ext m; simp [yη, segPt]
    rw [heq]
    simpa only [sub_zero, one_mul, zero_mul, add_zero] using
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hη_zero).mul (tendsto_const_nhds (x := y.1 j))).add
        (hη_zero.mul (tendsto_const_nhds (x := p₀ j)))
  have hlhs_tend : Tendsto (fun m : ℕ => extSimplex f (yη m) - extSimplex f (xη m)) atTop (𝓝 (f y - f x)) := by
    have heq : (fun m : ℕ => extSimplex f (yη m) - extSimplex f (xη m)) =
        fun m => f ⟨yη m, interior_subset (hyη_int m)⟩ - f ⟨xη m, interior_subset (hxη_int m)⟩ := by
      ext m; rw [extSimplex_of_mem f (interior_subset (hyη_int m)), extSimplex_of_mem f (interior_subset (hxη_int m))]
    rw [heq]
    exact (f.continuous.continuousAt.tendsto.comp hyη_tend).sub (f.continuous.continuousAt.tendsto.comp hxη_tend)
  have hrhs_tend : Tendsto
      (fun m : ℕ => ∫ t in (0 : ℝ)..1, ∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t))
      atTop
      (𝓝 (∫ t in (0 : ℝ)..1, ∑ j : Fin k, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t))) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine tendsto_integral_of_dominated_convergence
      (fun _ : ℝ => ∑ j : Fin k, 2 * ‖df j‖) ?_ ?_ ?_ ?_
    · intro m
      exact ((continuousOn_finset_sum' _ fun j _ =>
        continuousOn_const.mul (continuousOn_extSimplex_segPt (df j)
          ⟨xη m, interior_subset (hxη_int m)⟩ ⟨yη m, interior_subset (hyη_int m)⟩)).mono
        Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · intro m
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have hmem := segPt_mem_simplex (interior_subset (hxη_int m)) (interior_subset (hyη_int m)) (le_of_lt ht.1) ht.2
      rw [Real.norm_eq_abs]
      calc |∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t)|
          ≤ ∑ j : Fin k, |(yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, 2 * ‖df j‖ := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, extSimplex_of_mem (df j) hmem]
            have hy_bd : yη m j ≤ 1 := by
              have h1 := (interior_subset (hyη_int m)).2
              have h2 : yη m j ≤ ∑ r, yη m r :=
                Finset.single_le_sum (fun r _ => (interior_subset (hyη_int m)).1 r) (Finset.mem_univ j)
              linarith
            have hx_bd : xη m j ≤ 1 := by
              have h1 := (interior_subset (hxη_int m)).2
              have h2 : xη m j ≤ ∑ r, xη m r :=
                Finset.single_le_sum (fun r _ => (interior_subset (hxη_int m)).1 r) (Finset.mem_univ j)
              linarith
            have hdiff_le : |yη m j - xη m j| ≤ 2 := by
              rw [abs_le]
              constructor <;> linarith [(interior_subset (hxη_int m)).1 j, (interior_subset (hyη_int m)).1 j]
            exact mul_le_mul hdiff_le
              (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (df j) _)
              (abs_nonneg _) (by positivity)
    · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
      have hterm_tend : ∀ j : Fin k,
          Tendsto (fun m : ℕ => (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t))
            atTop (𝓝 ((y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t))) := fun j => by
        have hseg_tend : Tendsto (fun m : ℕ => (⟨segPt (xη m) (yη m) t,
            segPt_mem_simplex (interior_subset (hxη_int m)) (interior_subset (hyη_int m))
              (le_of_lt ht.1) ht.2⟩ : simplex k))
            atTop (𝓝 ⟨segPt x.1 y.1 t, segPt_mem_simplex x.2 y.2 (le_of_lt ht.1) ht.2⟩) := by
          rw [tendsto_subtype_rng]
          have hx_t : Tendsto xη atTop (𝓝 x.1) := tendsto_subtype_rng.mp hxη_tend
          have hy_t : Tendsto yη atTop (𝓝 y.1) := tendsto_subtype_rng.mp hyη_tend
          exact (tendsto_const_nhds.smul hx_t).add (tendsto_const_nhds.smul hy_t)
        have hcoeff_tend : Tendsto (fun m : ℕ => yη m j - xη m j) atTop (𝓝 (y.1 j - x.1 j)) :=
          ((continuous_apply j).continuousAt.tendsto.comp (tendsto_subtype_rng.mp hyη_tend)).sub
            ((continuous_apply j).continuousAt.tendsto.comp (tendsto_subtype_rng.mp hxη_tend))
        have hdf_tend : Tendsto (fun m : ℕ => extSimplex (df j) (segPt (xη m) (yη m) t))
            atTop (𝓝 (extSimplex (df j) (segPt x.1 y.1 t))) := by
          have heq : (fun m : ℕ => extSimplex (df j) (segPt (xη m) (yη m) t)) =
              fun m => df j ⟨segPt (xη m) (yη m) t,
                segPt_mem_simplex (interior_subset (hxη_int m)) (interior_subset (hyη_int m))
                  (le_of_lt ht.1) ht.2⟩ := by
            ext m; exact extSimplex_of_mem (df j) _
          rw [heq, extSimplex_of_mem (df j) (segPt_mem_simplex x.2 y.2 (le_of_lt ht.1) ht.2)]
          exact (df j).continuous.continuousAt.tendsto.comp hseg_tend
        exact hcoeff_tend.mul hdf_tend
      have hsum_tend : ∀ s : Finset (Fin k),
          Tendsto (fun m : ℕ => ∑ j ∈ s, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t))
            atTop (𝓝 (∑ j ∈ s, (y.1 j - x.1 j) * extSimplex (df j) (segPt x.1 y.1 t))) := fun s => by
        induction s using Finset.cons_induction with
        | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
        | cons a s ha ih =>
          simp only [Finset.sum_cons]
          exact (hterm_tend a).add ih
      exact hsum_tend Finset.univ
  have h1 : (fun m : ℕ => extSimplex f (yη m) - extSimplex f (xη m)) =
      fun m => ∫ t in (0 : ℝ)..1, ∑ j : Fin k, (yη m j - xη m j) * extSimplex (df j) (segPt (xη m) (yη m) t) :=
    funext hftc_m
  rw [h1] at hlhs_tend
  exact tendsto_nhds_unique hlhs_tend hrhs_tend

/-! ## Section 3: Single-Step Weighted Sup-Norm Contraction, `C¹` Regularity, and Strict Coordinate Decrease -/

/-- Frozen-slice projection of `x ∈ Δ_{n+2}` (with `x_j < 1`) onto `Δ_{n+1}` by deleting coordinate `j`
and dividing by `1 - x_j`. -/
noncomputable def slicePt {n : ℕ} (j : Fin (n + 2)) (x : simplex (n + 2)) (hxj : x.1 j < 1) : simplex (n + 1) :=
  ⟨(1 - x.1 j)⁻¹ • fun r : Fin (n + 1) => x.1 (j.succAbove r), by
    have h1j : 0 < 1 - x.1 j := sub_pos.mpr hxj
    refine ⟨fun r => mul_nonneg (inv_nonneg.mpr (le_of_lt h1j)) (x.2.1 _), ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hsum : ∑ r : Fin (n + 1), x.1 (j.succAbove r) = (∑ ℓ : Fin (n + 2), x.1 ℓ) - x.1 j := by
      have h1 := Fin.sum_univ_succAbove x.1 j; linarith
    rw [hsum, inv_mul_le_iff₀ h1j, mul_one]
    linarith [x.2.2]⟩

/-- Exact frozen-slice integral identity for the lifted lower-dimensional eigenfunction
`ψ_j(x) := g_j(slicePt j x)`:
`∑_{i ≠ j} u_i ∫_0^{fiberUpper i x} ψ_j(update x i t) dt = (1 - x_j) M(delWeight u j) ψ_j(x)`. -/
lemma slicePt_eigen_integral {n : ℕ} {u : Fin (n + 2) → ℝ} (j : Fin (n + 2))
    {g_j : CSimplex (n + 1)} (hg_eig : A_u_C (delWeight u j) g_j = M_var (delWeight u j) • g_j)
    {x : simplex (n + 2)} (hxj : x.1 j < 1) :
    ∑ i ∈ Finset.univ.erase j,
      u i * ∫ t in (0 : ℝ)..(fiberUpper i x.1),
        (if h : Function.update x.1 i t ∈ simplex (n + 2) ∧ (Function.update x.1 i t) j < 1
         then g_j (slicePt j ⟨Function.update x.1 i t, h.1⟩ h.2) else 0) =
      (1 - x.1 j) * M_var (delWeight u j) * g_j (slicePt j x hxj) := by
  have h1j : 0 < 1 - x.1 j := sub_pos.mpr hxj
  have hsum_er : ∀ (F : Fin (n + 2) → ℝ),
      ∑ i ∈ Finset.univ.erase j, F i = ∑ r : Fin (n + 1), F (j.succAbove r) := by
    intro F
    have h1 := Fin.sum_univ_succAbove F j
    have h2 := Finset.add_sum_erase Finset.univ F (Finset.mem_univ j)
    linarith
  rw [hsum_er]
  have hterm : ∀ r : Fin (n + 1),
      ∫ t in (0 : ℝ)..(fiberUpper (j.succAbove r) x.1),
        (if h : Function.update x.1 (j.succAbove r) t ∈ simplex (n + 2) ∧
            (Function.update x.1 (j.succAbove r) t) j < 1
         then g_j (slicePt j ⟨Function.update x.1 (j.succAbove r) t, h.1⟩ h.2) else 0) =
      (1 - x.1 j) * A_C_op r g_j (slicePt j x hxj) := by
    intro r
    set i : Fin (n + 2) := j.succAbove r
    have hij : i ≠ j := j.succAbove_ne r
    have hfib_scale : fiberUpper i x.1 = (1 - x.1 j) * fiberUpper r (slicePt j x hxj).1 := by
      rw [fiberUpper_eq_sub, fiberUpper_eq_sub]
      have hsum_sl : ∑ s : Fin (n + 1), (slicePt j x hxj).1 s =
          (1 - x.1 j)⁻¹ * ((∑ ℓ : Fin (n + 2), x.1 ℓ) - x.1 j) := by
        simp only [slicePt, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        congr 1
        have h1 := Fin.sum_univ_succAbove x.1 j; linarith
      have hcoord_sl : (slicePt j x hxj).1 r = (1 - x.1 j)⁻¹ * x.1 i := rfl
      rw [hsum_sl, hcoord_sl]
      field_simp [ne_of_gt h1j]
      ring
    rw [A_C_op_eq_intervalIntegral r g_j (slicePt j x hxj), hfib_scale]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ =>
        if h : Function.update x.1 i t ∈ simplex (n + 2) ∧ (Function.update x.1 i t) j < 1
        then g_j (slicePt j ⟨Function.update x.1 i t, h.1⟩ h.2) else 0)
      (a := 0) (b := fiberUpper r (slicePt j x hxj).1) (ne_of_gt h1j)
    rw [mul_zero] at hcomp
    have hcongr : EqOn
        (fun s : ℝ =>
          if h : Function.update x.1 i ((1 - x.1 j) * s) ∈ simplex (n + 2) ∧
              (Function.update x.1 i ((1 - x.1 j) * s)) j < 1
          then g_j (slicePt j ⟨Function.update x.1 i ((1 - x.1 j) * s), h.1⟩ h.2) else 0)
        (fun s : ℝ => extSimplex g_j (Function.update (slicePt j x hxj).1 r s))
        (uIcc 0 (fiberUpper r (slicePt j x hxj).1)) := by
      intro s hs
      rw [uIcc_of_le (fiberUpper_nonneg r (slicePt j x hxj).2)] at hs
      have hupd_sl_mem : Function.update (slicePt j x hxj).1 r s ∈ simplex (n + 1) :=
        (update_mem_simplex_iff r (fun ℓ _ => (slicePt j x hxj).2.1 ℓ) s).mpr hs
      have hupd_x_mem : Function.update x.1 i ((1 - x.1 j) * s) ∈ simplex (n + 2) := by
        refine (update_mem_simplex_iff i (fun ℓ _ => x.2.1 ℓ) ((1 - x.1 j) * s)).mpr ?_
        rw [hfib_scale]
        exact ⟨mul_nonneg (le_of_lt h1j) hs.1, mul_le_mul_of_nonneg_left hs.2 (le_of_lt h1j)⟩
      have hupd_xj : (Function.update x.1 i ((1 - x.1 j) * s)) j < 1 := by
        rw [Function.update_of_ne hij.symm]; exact hxj
      simp only [hupd_x_mem, hupd_xj, and_self, ↓reduceDIte]
      rw [extSimplex_of_mem g_j hupd_sl_mem]
      congr 1; ext s'
      have hupd_j : Function.update x.1 i ((1 - x.1 j) * s) j = x.1 j :=
        Function.update_of_ne hij.symm _ _
      by_cases hs' : s' = r
      · subst hs'
        simp only [slicePt, Pi.smul_apply, smul_eq_mul, hupd_j, i, Function.update_self]
        exact inv_mul_cancel_left₀ (ne_of_gt h1j) s
      · have hne : j.succAbove s' ≠ j.succAbove r := fun heq => hs' (j.succAbove_right_injective heq)
        simp only [slicePt, Pi.smul_apply, smul_eq_mul, hupd_j, i, Function.update_of_ne hne,
          Function.update_of_ne hs']
    have hcomp' : ∫ s in (0 : ℝ)..(fiberUpper r (slicePt j x hxj).1),
        (if h : Function.update x.1 i ((1 - x.1 j) * s) ∈ simplex (n + 2) ∧
            (Function.update x.1 i ((1 - x.1 j) * s)) j < 1
         then g_j (slicePt j ⟨Function.update x.1 i ((1 - x.1 j) * s), h.1⟩ h.2) else 0) =
        (1 - x.1 j)⁻¹ * ∫ t in (0 : ℝ)..((1 - x.1 j) * fiberUpper r (slicePt j x hxj).1),
          (if h : Function.update x.1 i t ∈ simplex (n + 2) ∧ (Function.update x.1 i t) j < 1
           then g_j (slicePt j ⟨Function.update x.1 i t, h.1⟩ h.2) else 0) := by
      simpa only [smul_eq_mul] using hcomp
    rw [← intervalIntegral.integral_congr hcongr, hcomp', mul_inv_cancel_left₀ (ne_of_gt h1j)]
  simp_rw [hterm]
  have hfactor : ∑ r : Fin (n + 1), u (j.succAbove r) * ((1 - x.1 j) * A_C_op r g_j (slicePt j x hxj)) =
      (1 - x.1 j) * ∑ r : Fin (n + 1), delWeight u j r * A_C_op r g_j (slicePt j x hxj) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_; unfold delWeight; ring
  rw [hfactor]
  have heig_pt := congrArg (fun f : CSimplex (n + 1) => f (slicePt j x hxj)) hg_eig
  simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at heig_pt
  change (1 - x.1 j) * (∑ r : Fin (n + 1), delWeight u j r * A_C_op r g_j (slicePt j x hxj)) = _
  rw [heig_pt]; ring

/-- **Single-Step Weighted Sup-Norm Contraction (`weighted_sup_contraction`):**
For any strictly positive `u : Fin (n + 2) → ℝ`, coordinate `j`, step `h > 0`, and nonnegative
function `E` bounded above on `Δ_{n+2}(h, j) := {x ∈ Δ_{n+2} : x + h e_j ∈ Δ_{n+2}}` that is
continuous along each coordinate fiber and obeys
`M_var u * E x ≤ ∑_{i ≠ j} u_i ∫_0^{fiberUpper i x - h} E(update x i t) dt + δ`,
we get the explicit one-step contraction bound `E x ≤ C_j * δ` uniformly on `Δ_{n+2}(h, j)`! -/
theorem weighted_sup_contraction {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (j : Fin (n + 2)) :
    ∃ C > 0, ∀ {h δ M : ℝ}, 0 < h → 0 ≤ δ → 0 ≤ M →
      ∀ (E : (Fin (n + 2) → ℝ) → ℝ),
        (∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) → 0 ≤ E x ∧ E x ≤ M) →
        (∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          ∀ i ∈ Finset.univ.erase j,
            IntervalIntegrable (fun t => E (Function.update x i t)) volume 0 (fiberUpper i x - h)) →
        (∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          M_var u * E x ≤
            (∑ i ∈ Finset.univ.erase j,
              u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + δ) →
        ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          E x ≤ C * δ := by
  have hdel_pos : ∀ r : Fin (n + 1), 0 < delWeight u j r := fun r => hu (j.succAbove r)
  obtain ⟨g_j, hg_pos, hg_eig, _, _⟩ := maximizer_continuous_pos_lipschitz n (delWeight u j) hdel_pos
  have hne_s : (Set.univ : Set (simplex (n + 1))).Nonempty := ⟨⟨0, by simp [simplex]⟩, trivial⟩
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn hne_s g_j.continuous.continuousOn
  obtain ⟨xmax, _, hxmax⟩ := isCompact_univ.exists_isMaxOn hne_s g_j.continuous.continuousOn
  set α : ℝ := g_j xmin
  set β : ℝ := g_j xmax
  have hα_pos : 0 < α := hg_pos xmin
  have hα_le : ∀ y : simplex (n + 1), α ≤ g_j y := fun y => hxmin trivial
  have hβ_le : ∀ y : simplex (n + 1), g_j y ≤ β := fun y => hxmax trivial
  have hβ_pos : 0 < β := lt_of_lt_of_le hα_pos (hβ_le xmin)
  have hgap : M_var (delWeight u j) < M_var u :=
    lt_of_le_of_lt (le_trans (M_var_delWeight_le_B_const u j) (B_const_le_lambda2 hu))
      (lambda2_lt_M_var hu)
  refine ⟨β / (α * (M_var u - M_var (delWeight u j))), by positivity, ?_⟩
  intro h δ M hh hδ hM E hE_bd hE_int hE_rec
  let D : Set (Fin (n + 2) → ℝ) := {x | x ∈ simplex (n + 2) ∧ coordStep x j h ∈ simplex (n + 2)}
  have hD_xj : ∀ x ∈ D, x j < 1 := by
    intro x hx
    have h1 := (coordStep_mem_simplex_iff j hx.1 (le_of_lt hh)).mp hx.2
    have h2 : x j ≤ ∑ ℓ : Fin (n + 2), x ℓ :=
      Finset.single_le_sum (fun ℓ _ => hx.1.1 ℓ) (Finset.mem_univ j)
    linarith
  let ψ : ∀ x ∈ D, ℝ := fun x hx => g_j (slicePt j ⟨x, hx.1⟩ (hD_xj x hx))
  have hψ_lo : ∀ x (hx : x ∈ D), α ≤ ψ x hx := fun x hx => hα_le _
  have hψ_hi : ∀ x (hx : x ∈ D), ψ x hx ≤ β := fun x hx => hβ_le _
  have hψ_pos : ∀ x (hx : x ∈ D), 0 < ψ x hx := fun x hx => lt_of_lt_of_le hα_pos (hψ_lo x hx)
  let S : Set ℝ := {r | ∃ (x : Fin (n + 2) → ℝ) (hx : x ∈ D), r = E x / ψ x hx}
  have hS_bdd : BddAbove S := by
    refine ⟨M / α, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact div_le_div₀ hM (hE_bd x hx.1 hx.2).2 hα_pos (hψ_lo x hx)
  set K : ℝ := sSup S
  intro x₀ hx₀_1 hx₀_2
  have hx₀D : x₀ ∈ D := ⟨hx₀_1, hx₀_2⟩
  have hS_ne : S.Nonempty := ⟨E x₀ / ψ x₀ hx₀D, x₀, hx₀D, rfl⟩
  have hK_nn : 0 ≤ K :=
    le_trans (div_nonneg (hE_bd x₀ hx₀_1 hx₀_2).1 (le_of_lt (hψ_pos x₀ hx₀D)))
      (le_csSup hS_bdd ⟨x₀, hx₀D, rfl⟩)
  have hstep : ∀ x (hx : x ∈ D),
      E x / ψ x hx ≤ (M_var (delWeight u j) / M_var u) * K + δ / (M_var u * α) := by
    intro x hx
    have hlam_pos : 0 < M_var u := lt_of_le_of_lt (M_var_nonneg _) hgap
    have hrec := hE_rec x hx.1 hx.2
    have hsum_le : ∑ i ∈ Finset.univ.erase j,
          u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) ≤
        K * ((1 - x j) * M_var (delWeight u j) * ψ x hx) := by
      have heig_sl := slicePt_eigen_integral j hg_eig (x := ⟨x, hx.1⟩) (hD_xj x hx)
      dsimp only [ψ]
      rw [← heig_sl, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have hij : i ≠ j := Finset.ne_of_mem_erase hi
      have hfib_h_nn : 0 ≤ fiberUpper i x - h := by
        have h1 := (coordStep_mem_simplex_iff j hx.1 (le_of_lt hh)).mp hx.2
        rw [fiberUpper_eq_sub]; linarith [hx.1.1 i]
      have hfib_le : fiberUpper i x - h ≤ fiberUpper i x := by linarith
      let ψext : ℝ → ℝ := fun t =>
        if h : Function.update x i t ∈ simplex (n + 2) ∧ (Function.update x i t) j < 1
        then g_j (slicePt j ⟨Function.update x i t, h.1⟩ h.2) else 0
      have hψext_cont : ContinuousOn ψext (Icc 0 (fiberUpper i x)) := by
        let slMap : ℝ → Fin (n + 1) → ℝ := fun t => (1 - x j)⁻¹ • fun r => Function.update x i t (j.succAbove r)
        have hcongr_c : EqOn ψext (fun t => extSimplex g_j (slMap t)) (Icc 0 (fiberUpper i x)) := by
          intro t ht
          have hm := (update_mem_simplex_iff i (fun ℓ _ => hx.1.1 ℓ) t).mpr ht
          have hxj' : (Function.update x i t) j < 1 := by
            rw [Function.update_of_ne hij.symm]; exact hD_xj x hx
          have hxj_eq : Function.update x i t j = x j := Function.update_of_ne hij.symm _ _
          have hsl_eq : (slicePt j ⟨Function.update x i t, hm⟩ hxj').1 = slMap t := by
            ext r; simp [slicePt, slMap, hxj_eq]
          have hsl_mem : slMap t ∈ simplex (n + 1) := hsl_eq ▸ (slicePt j ⟨Function.update x i t, hm⟩ hxj').2
          simp only [ψext, hm, hxj', and_self, ↓reduceDIte]
          rw [extSimplex_of_mem g_j hsl_mem]
          exact congrArg g_j (Subtype.ext hsl_eq)
        refine ContinuousOn.congr ?_ hcongr_c
        have hsl_cont : Continuous slMap := by
          refine Continuous.smul (M := ℝ) continuous_const (continuous_pi fun r : Fin (n + 1) => ?_)
          by_cases hr : j.succAbove r = i
          · rw [hr]; simpa only [Function.update_self] using continuous_id'
          · simpa only [Function.update_of_ne hr] using continuous_const
        exact (continuousOn_extSimplex g_j).comp hsl_cont.continuousOn fun t ht => by
          have hm := (update_mem_simplex_iff i (fun ℓ _ => hx.1.1 ℓ) t).mpr ht
          have hxj' : (Function.update x i t) j < 1 := by
            rw [Function.update_of_ne hij.symm]; exact hD_xj x hx
          have hxj_eq : Function.update x i t j = x j := Function.update_of_ne hij.symm _ _
          have hsl_eq : (slicePt j ⟨Function.update x i t, hm⟩ hxj').1 = slMap t := by
            ext r; simp [slicePt, slMap, hxj_eq]
          exact hsl_eq ▸ (slicePt j ⟨Function.update x i t, hm⟩ hxj').2
      have hψext_int_sub : IntervalIntegrable ψext volume 0 (fiberUpper i x - h) :=
        (hψext_cont.mono (Icc_subset_Icc_right hfib_le)).intervalIntegrable_of_Icc hfib_h_nn
      have hψext_nn : ∀ t ∈ Icc (fiberUpper i x - h) (fiberUpper i x), 0 ≤ ψext t := by
        intro t ht
        have ht0 : 0 ≤ t := le_trans hfib_h_nn ht.1
        have hm := (update_mem_simplex_iff i (fun ℓ _ => hx.1.1 ℓ) t).mpr ⟨ht0, ht.2⟩
        have hxj' : (Function.update x i t) j < 1 := by
          rw [Function.update_of_ne hij.symm]; exact hD_xj x hx
        simp only [ψext, hm, hxj', and_self, ↓reduceDIte]
        exact le_of_lt (hg_pos _)
      have hmono_int : ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) ≤
          K * ∫ t in (0 : ℝ)..(fiberUpper i x), ψext t := by
        have h1 : ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) ≤
            ∫ t in (0 : ℝ)..(fiberUpper i x - h), K * ψext t := by
          refine intervalIntegral.integral_mono_on hfib_h_nn (hE_int x hx.1 hx.2 i hi)
            (hψext_int_sub.const_mul K) fun t ht => ?_
          have hm : Function.update x i t ∈ simplex (n + 2) :=
            (update_mem_simplex_iff i (fun ℓ _ => hx.1.1 ℓ) t).mpr ⟨ht.1, le_trans ht.2 hfib_le⟩
          have hm_h : coordStep (Function.update x i t) j h ∈ simplex (n + 2) := by
            refine (coordStep_mem_simplex_iff j hm (le_of_lt hh)).mpr ?_
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
            have hrest : ∑ ℓ ∈ Finset.univ.erase i, Function.update x i t ℓ =
                ∑ ℓ ∈ Finset.univ.erase i, x ℓ :=
              Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x
            rw [hrest]; unfold fiberUpper at ht; linarith [ht.2]
          have hmemD : Function.update x i t ∈ D := ⟨hm, hm_h⟩
          have hxj' : (Function.update x i t) j < 1 := hD_xj _ hmemD
          have hleK : E (Function.update x i t) / ψ (Function.update x i t) hmemD ≤ K :=
            le_csSup hS_bdd ⟨Function.update x i t, hmemD, rfl⟩
          have hmul := (div_le_iff₀ (hψ_pos _ hmemD)).mp hleK
          have hψeq : ψext t = ψ (Function.update x i t) hmemD := by
            simp only [ψext, hm, hxj', and_self, ↓reduceDIte, ψ]
          rw [hψeq]; exact hmul
        have h2 : ∫ t in (0 : ℝ)..(fiberUpper i x - h), ψext t ≤
            ∫ t in (0 : ℝ)..(fiberUpper i x), ψext t := by
          have htail_int : IntervalIntegrable ψext volume (fiberUpper i x - h) (fiberUpper i x) :=
            (hψext_cont.mono (Icc_subset_Icc_left hfib_h_nn)).intervalIntegrable_of_Icc hfib_le
          have htail_nn : 0 ≤ ∫ t in (fiberUpper i x - h)..(fiberUpper i x), ψext t :=
            intervalIntegral.integral_nonneg hfib_le hψext_nn
          have hadd := intervalIntegral.integral_add_adjacent_intervals hψext_int_sub htail_int
          linarith
        rw [intervalIntegral.integral_const_mul] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hK_nn)
      have hrew : K * (u i * ∫ t in (0 : ℝ)..(fiberUpper i x), ψext t) =
          u i * (K * ∫ t in (0 : ℝ)..(fiberUpper i x), ψext t) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_left hmono_int (le_of_lt (hu i))
    have h1xj : 1 - x j ≤ 1 := by linarith [hx.1.1 j]
    have hsum_le' : M_var u * E x ≤ K * M_var (delWeight u j) * ψ x hx + δ := by
      have hmul_le : K * ((1 - x j) * M_var (delWeight u j) * ψ x hx) ≤
          K * M_var (delWeight u j) * ψ x hx := by
        have hnn : 0 ≤ K * M_var (delWeight u j) * ψ x hx :=
          mul_nonneg (mul_nonneg hK_nn (M_var_nonneg _)) (le_of_lt (hψ_pos x hx))
        have hrew : K * ((1 - x j) * M_var (delWeight u j) * ψ x hx) =
            (1 - x j) * (K * M_var (delWeight u j) * ψ x hx) := by ring
        rw [hrew]
        exact le_trans (mul_le_mul_of_nonneg_right h1xj hnn) (by rw [one_mul])
      linarith
    have hδ_le : δ ≤ (δ / α) * ψ x hx := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos]
      exact mul_le_mul_of_nonneg_left (hψ_lo x hx) hδ
    have hcomb : M_var u * E x ≤ (K * M_var (delWeight u j) + δ / α) * ψ x hx := by linarith
    rw [div_le_iff₀ (hψ_pos x hx)]
    have hdiv : E x ≤ ((K * M_var (delWeight u j) + δ / α) / M_var u) * ψ x hx := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam_pos, mul_comm]; exact hcomb
    have halg : (K * M_var (delWeight u j) + δ / α) / M_var u =
        (M_var (delWeight u j) / M_var u) * K + δ / (M_var u * α) := by
      field_simp [ne_of_gt hlam_pos, ne_of_gt hα_pos]
    rwa [← halg]
  -- Take `sSup` over `S` and rearrange!
  have hK_le : K ≤ (M_var (delWeight u j) / M_var u) * K + δ / (M_var u * α) := by
    refine csSup_le hS_ne ?_
    rintro r ⟨x, hx, rfl⟩
    exact hstep x hx
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (M_var_nonneg _) hgap
  have hK_final : K ≤ δ / (α * (M_var u - M_var (delWeight u j))) := by
    have hdiff_pos : 0 < M_var u - M_var (delWeight u j) := sub_pos.mpr hgap
    have hmul : M_var u * K ≤ M_var (delWeight u j) * K + δ / α := by
      have h1 := mul_le_mul_of_nonneg_left hK_le (le_of_lt hlam_pos)
      have halg : M_var u * ((M_var (delWeight u j) / M_var u) * K + δ / (M_var u * α)) =
          M_var (delWeight u j) * K + δ / α := by
        field_simp [ne_of_gt hlam_pos, ne_of_gt hα_pos]
      linarith
    have h2 : (M_var u - M_var (delWeight u j)) * K ≤ δ / α := by linarith
    rw [le_div_iff₀ (mul_pos hα_pos hdiff_pos)]
    have h3 := mul_le_mul_of_nonneg_left h2 (le_of_lt hα_pos)
    rw [mul_div_cancel₀ _ (ne_of_gt hα_pos)] at h3
    linarith
  have hEx_le : E x₀ ≤ K * ψ x₀ hx₀D :=
    (div_le_iff₀ (hψ_pos x₀ hx₀D)).mp (le_csSup hS_bdd ⟨x₀, hx₀D, rfl⟩)
  calc E x₀ ≤ K * ψ x₀ hx₀D := hEx_le
    _ ≤ (δ / (α * (M_var u - M_var (delWeight u j)))) * β :=
        mul_le_mul hK_final (hψ_hi x₀ hx₀D) (le_of_lt (hψ_pos x₀ hx₀D)) (by positivity)
    _ = (β / (α * (M_var u - M_var (delWeight u j)))) * δ := by ring

/-- Nonnegativity preservation of `T_del_C u j` and its powers. -/
lemma T_del_C_nonneg {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (j : Fin (n + 2))
    {f : CSimplex (n + 2)} (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ T_del_C u j f x := by
  refine A_u_C_nonneg (fun i => ?_) hf
  simp only [zeroAt]; split_ifs
  · exact le_rfl
  · exact hu i

lemma T_del_C_pow_nonneg {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (j : Fin (n + 2))
    (m : ℕ) {f : CSimplex (n + 2)} (hf : ∀ x, 0 ≤ f x) :
    ∀ x, 0 ≤ ((T_del_C u j) ^ m) f x :=
  A_u_C_pow_nonneg (fun i => by simp only [zeroAt]; split_ifs <;> [exact le_rfl; exact hu i]) m hf

/-- Pointwise evaluation of `T_del_C u j f x` as the sum over `i ≠ j`. -/
lemma T_del_C_apply_erase {n : ℕ} (u : Fin (n + 2) → ℝ) (j : Fin (n + 2))
    (f : CSimplex (n + 2)) (x : simplex (n + 2)) :
    T_del_C u j f x = ∑ i ∈ Finset.univ.erase j, u i * A_C_op i f x := by
  simp only [T_del_C, A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  change ∑ i : Fin (n + 2), zeroAt u j i * A_C_op i f x = _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [zeroAt, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  simp only [hij, ↓reduceIte]

/-- Existence of `N ≥ 1` with `‖(T_del_C u j)^N‖ < (M_var u)^N` and `‖R_C u N‖ < (M_var u)^N`. -/
lemma exists_contraction_power {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    ∃ N : ℕ, 1 ≤ N ∧
      ‖R_C u N‖ < (M_var u) ^ N ∧
      ∀ j : Fin (n + 2), ‖(T_del_C u j) ^ N‖ < (M_var u) ^ N := by
  have hB_lt : B_const u < M_var u := lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu)
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u) hB_lt
  -- Obtain uniform `c_j` constants for every `j` from `(n+1)`-dimensional positive maximizers
  have hc_each : ∀ j : Fin (n + 2), ∃ c > 0, ∀ N ≥ 1,
      ‖(T_del_C u j) ^ N‖ ≤ c * (B_const u) ^ N := by
    intro j
    obtain ⟨g_j, hg_pos, hg_eig, _, _⟩ := maximizer_continuous_pos_lipschitz n (delWeight u j)
      (fun r => hu (j.succAbove r))
    have hne_s : (Set.univ : Set (simplex (n + 1))).Nonempty := ⟨⟨0, by simp [simplex]⟩, trivial⟩
    obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn hne_s g_j.continuous.continuousOn
    obtain ⟨xmax, _, hxmax⟩ := isCompact_univ.exists_isMaxOn hne_s g_j.continuous.continuousOn
    have hα_pos : 0 < g_j xmin := hg_pos xmin
    have hβ_pos : 0 < g_j xmax := hg_pos xmax
    refine ⟨g_j xmax / g_j xmin, div_pos hβ_pos hα_pos, fun N hN => ?_⟩
    have h1 := T_del_C_pow_norm_le (fun i => le_of_lt (hu i)) j hα_pos
      (fun y => hxmin trivial) (fun y => hxmax trivial) hg_eig hN
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (M_var_nonneg _) (M_var_delWeight_le_B_const u j) N)
      (div_nonneg (le_of_lt hβ_pos) (le_of_lt hα_pos)))
  choose cj hcj_pos hcj_bd using hc_each
  let Ctot : ℝ := ∑ j : Fin (n + 2), cj j
  have hCtot_pos : 0 < Ctot := Finset.sum_pos (fun j _ => hcj_pos j) Finset.univ_nonempty
  have hratio_nn : 0 ≤ B_const u / M_var u := div_nonneg (B_const_nonneg u) (le_of_lt hlam_pos)
  have hratio_lt : B_const u / M_var u < 1 := (div_lt_one hlam_pos).mpr hB_lt
  have htend : Tendsto (fun N : ℕ => Ctot * (B_const u / M_var u) ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hratio_nn hratio_lt)
  obtain ⟨N0, hN0⟩ := (tendsto_order.mp htend).2 1 zero_lt_one |>.exists_forall_of_atTop
  let N : ℕ := max 1 N0
  have hN1 : 1 ≤ N := le_max_left 1 N0
  have hsmall : Ctot * (B_const u / M_var u) ^ N < 1 := hN0 N (le_max_right 1 N0)
  have hsmall' : Ctot * (B_const u) ^ N < (M_var u) ^ N := by
    rw [div_pow, mul_div_assoc', div_lt_one (pow_pos hlam_pos N)] at hsmall
    exact hsmall
  refine ⟨N, hN1, ?_, fun j => ?_⟩
  · calc ‖R_C u N‖ ≤ ∑ j : Fin (n + 2), ‖(T_del_C u j) ^ N‖ := R_C_norm_le_sum_T_del_C (fun i => le_of_lt (hu i)) N
      _ ≤ ∑ j : Fin (n + 2), cj j * (B_const u) ^ N := Finset.sum_le_sum fun j _ => hcj_bd j N hN1
      _ = Ctot * (B_const u) ^ N := by rw [← Finset.sum_mul]
      _ < (M_var u) ^ N := hsmall'
  · have hcj_le : cj j ≤ Ctot :=
      Finset.single_le_sum (fun r _ => le_of_lt (hcj_pos r)) (Finset.mem_univ j)
    calc ‖(T_del_C u j) ^ N‖ ≤ cj j * (B_const u) ^ N := hcj_bd j N hN1
      _ ≤ Ctot * (B_const u) ^ N := mul_le_mul_of_nonneg_right hcj_le (pow_nonneg (B_const_nonneg u) N)
      _ < (M_var u) ^ N := hsmall'

/-- Abstract Neumann-series resolvent `(λ I - T)⁻¹` on any Banach space whenever `‖T^N‖ < λ^N`
(`λ > 0`, `N ≥ 1`). -/
noncomputable def neumannResolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) (lam : ℝ) (N : ℕ) : E →L[ℝ] E :=
  let Q : E →L[ℝ] E := (lam ^ N)⁻¹ • (T ^ N)
  let P : E →L[ℝ] E := ∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)
  (lam ^ N)⁻¹ • (∑' r : ℕ, Q ^ r).comp P

lemma neumannResolvent_geom_summable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {lam : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hTN : ‖T ^ N‖ < lam ^ N) :
    Summable (fun r : ℕ => ((lam ^ N)⁻¹ • (T ^ N)) ^ r) := by
  set Q : E →L[ℝ] E := (lam ^ N)⁻¹ • (T ^ N)
  have hQ_norm : ‖Q‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (pow_pos hlam N)))]
    exact (inv_mul_lt_iff₀ (pow_pos hlam N)).mpr (by rwa [mul_one])
  refine Summable.of_norm_bounded (g := fun r => ‖Q‖ ^ r)
    (summable_geometric_of_lt_one (norm_nonneg Q) hQ_norm) fun r => ?_
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
  · exact norm_pow_le' Q hr

/-- Helper identity `(lam • 1 - T) * ∑_{s=0}^{N-1} lam^{N-1-s} T^s = lam^N • 1 - T^N` in `E →L[ℝ] E`. -/
lemma sub_mul_geom_sum_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (lam : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (lam • ContinuousLinearMap.id ℝ E - T) *
        (∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)) =
      (lam ^ N) • ContinuousLinearMap.id ℝ E - T ^ N := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_self,
        pow_zero, one_smul, pow_one, mul_one]
    · have hsplit : ∑ s ∈ Finset.range (m + 1), (lam ^ (m - s)) • (T ^ s) =
          lam • (∑ s ∈ Finset.range m, (lam ^ (m - 1 - s)) • (T ^ s)) + T ^ m := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_smul, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs_lt : s < m := Finset.mem_range.mp hs
        rw [smul_smul, ← pow_succ']
        congr 2; omega
      have hsub_eq : ∑ s ∈ Finset.range (m + 1), (lam ^ (m + 1 - 1 - s)) • (T ^ s) =
          ∑ s ∈ Finset.range (m + 1), (lam ^ (m - s)) • (T ^ s) := rfl
      rw [hsub_eq, hsplit, mul_add, mul_smul_comm, ih hm]
      have hid_mul : ContinuousLinearMap.id ℝ E * T ^ m = T ^ m := by
        rw [← ContinuousLinearMap.one_def, one_mul]
      simp only [smul_sub, sub_mul, smul_mul_assoc, smul_smul, ← pow_succ', hid_mul]
      abel

lemma geom_sum_mul_sub_clm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (lam : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    (∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)) *
        (lam • ContinuousLinearMap.id ℝ E - T) =
      (lam ^ N) • ContinuousLinearMap.id ℝ E - T ^ N := by
  have hcomm : Commute (lam • ContinuousLinearMap.id ℝ E - T)
      (∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)) := by
    refine Commute.sum_right _ _ _ fun s _ => ?_
    refine Commute.smul_right ?_ _
    refine Commute.sub_left ?_ (Commute.pow_right (Commute.refl T) s)
    exact Commute.smul_left (Commute.one_left _) _
  rw [← hcomm.eq]
  exact sub_mul_geom_sum_clm T lam N hN

/-- Left and right inverse equations for `neumannResolvent`. -/
lemma neumannResolvent_right_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 0 < lam) (hTN : ‖T ^ N‖ < lam ^ N) (q : E) :
    lam • (neumannResolvent T lam N q) - T (neumannResolvent T lam N q) = q := by
  set Q : E →L[ℝ] E := (lam ^ N)⁻¹ • (T ^ N)
  set P : E →L[ℝ] E := ∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)
  set S : E →L[ℝ] E := ∑' r : ℕ, Q ^ r
  have hsum : Summable (fun r : ℕ => Q ^ r) := neumannResolvent_geom_summable hlam hTN
  have h1Q : (1 - Q) * S = 1 := by
    have hmul : Q * S = ∑' r : ℕ, Q ^ (r + 1) := by
      rw [← hsum.tsum_mul_left]
      congr 1; funext r; exact (pow_succ' Q r).symm
    have hsplit : S = 1 + ∑' r : ℕ, Q ^ (r + 1) := by
      have h0 := hsum.tsum_eq_zero_add
      simpa only [pow_zero] using h0
    rw [sub_mul, one_mul, hmul]; nth_rw 1 [hsplit]; abel
  have hcomm_QP : Commute Q P := by
    refine Commute.smul_left ?_ _
    refine Commute.sum_right _ _ _ fun s _ => Commute.smul_right (Commute.pow_pow_self T N s) _
  have hcomm_SP : Commute S P := by
    have hmulL : S * P = ∑' r : ℕ, (Q ^ r) * P := (hsum.tsum_mul_right P).symm
    have hmulR : P * S = ∑' r : ℕ, P * (Q ^ r) := (hsum.tsum_mul_left P).symm
    rw [Commute, SemiconjBy, hmulL, hmulR]
    congr 1; funext r; exact (hcomm_QP.pow_left r).eq
  have hcomm_QS : Commute (lam • ContinuousLinearMap.id ℝ E - T) S := by
    have hQ : Commute (lam • ContinuousLinearMap.id ℝ E - T) Q :=
      Commute.smul_right (Commute.sub_left (Commute.smul_left (Commute.one_left _) _)
        (Commute.pow_right (Commute.refl T) N)) _
    have hmulL : (lam • ContinuousLinearMap.id ℝ E - T) * S =
        ∑' r : ℕ, (lam • ContinuousLinearMap.id ℝ E - T) * (Q ^ r) := (hsum.tsum_mul_left _).symm
    have hmulR : S * (lam • ContinuousLinearMap.id ℝ E - T) =
        ∑' r : ℕ, (Q ^ r) * (lam • ContinuousLinearMap.id ℝ E - T) := (hsum.tsum_mul_right _).symm
    rw [Commute, SemiconjBy, hmulL, hmulR]
    congr 1; funext r; exact (hQ.pow_right r).eq
  have hop : (lam • ContinuousLinearMap.id ℝ E - T) * neumannResolvent T lam N = 1 := by
    change (lam • ContinuousLinearMap.id ℝ E - T) * ((lam ^ N)⁻¹ • (S * P)) = 1
    rw [mul_smul_comm, ← mul_assoc, hcomm_QS.eq, mul_assoc, sub_mul_geom_sum_clm T lam N hN,
      ← mul_smul_comm, smul_sub, smul_smul,
      inv_mul_cancel₀ (ne_of_gt (pow_pos hlam N)), one_smul]
    have h1Q' : S * (1 - Q) = 1 := by
      have hcomm1 : Commute (1 - Q) S := by
        rw [Commute, SemiconjBy]
        have hmulL : Q * S = ∑' r : ℕ, Q ^ (r + 1) := by
          rw [← hsum.tsum_mul_left]; congr 1; funext r; exact (pow_succ' Q r).symm
        have hmulR : S * Q = ∑' r : ℕ, Q ^ (r + 1) := by
          dsimp only [S]; rw [← hsum.tsum_mul_right]; rfl
        rw [sub_mul, mul_sub, one_mul, mul_one, hmulL, hmulR]
      rw [← hcomm1.eq]; exact h1Q
    simpa only [ContinuousLinearMap.one_def, Q] using h1Q'
  have hpt := congrArg (fun L : E →L[ℝ] E => L q) hop
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, one_apply_eq_self] using hpt

lemma neumannResolvent_left_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {lam : ℝ} {N : ℕ}
    (hN : 1 ≤ N) (hlam : 0 < lam) (hTN : ‖T ^ N‖ < lam ^ N) (x : E) :
    neumannResolvent T lam N (lam • x - T x) = x := by
  set Q : E →L[ℝ] E := (lam ^ N)⁻¹ • (T ^ N)
  set P : E →L[ℝ] E := ∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)
  set S : E →L[ℝ] E := ∑' r : ℕ, Q ^ r
  have hsum : Summable (fun r : ℕ => Q ^ r) := neumannResolvent_geom_summable hlam hTN
  have h1Q : S * (1 - Q) = 1 := by
    have hmul : S * Q = ∑' r : ℕ, Q ^ (r + 1) := by
      dsimp only [S]
      rw [← hsum.tsum_mul_right]
      rfl
    have hsplit : S = 1 + ∑' r : ℕ, Q ^ (r + 1) := by
      simpa only [pow_zero] using hsum.tsum_eq_zero_add
    rw [mul_sub, mul_one, hmul]; nth_rw 1 [hsplit]; abel
  have hop : neumannResolvent T lam N * (lam • ContinuousLinearMap.id ℝ E - T) = 1 := by
    change ((lam ^ N)⁻¹ • (S * P)) * (lam • ContinuousLinearMap.id ℝ E - T) = 1
    rw [smul_mul_assoc, mul_assoc, geom_sum_mul_sub_clm T lam N hN, ← mul_smul_comm, smul_sub,
      smul_smul, inv_mul_cancel₀ (ne_of_gt (pow_pos hlam N)), one_smul]
    simpa only [ContinuousLinearMap.one_def, Q] using h1Q
  have hpt := congrArg (fun L : E →L[ℝ] E => L x) hop
  simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, one_apply_eq_self] using hpt

/-- Explicit operator-norm bound on `neumannResolvent T lam N` whenever `‖T‖ ≤ U` and `‖T^N‖ ≤ R < lam^N`. -/
lemma neumannResolvent_opNorm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : E →L[ℝ] E} {lam U R : ℝ} {N : ℕ}
    (hlam : 0 < lam) (hU : 0 ≤ U) (hT : ‖T‖ ≤ U)
    (hR : ‖T ^ N‖ ≤ R) (hR_lt : R < lam ^ N) :
    ‖neumannResolvent T lam N‖ ≤
      (∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s) / (lam ^ N - R) := by
  have hTN : ‖T ^ N‖ < lam ^ N := lt_of_le_of_lt hR hR_lt
  set Q : E →L[ℝ] E := (lam ^ N)⁻¹ • (T ^ N)
  set P : E →L[ℝ] E := ∑ s ∈ Finset.range N, (lam ^ (N - 1 - s)) • (T ^ s)
  have hQ_le : ‖Q‖ ≤ R / lam ^ N := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (pow_pos hlam N))),
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hR (le_of_lt (pow_pos hlam N))
  have hR_nn : 0 ≤ R := le_trans (norm_nonneg (T ^ N)) hR
  have hratio_lt : R / lam ^ N < 1 := (div_lt_one (pow_pos hlam N)).mpr hR_lt
  have hS_norm : ‖∑' r : ℕ, Q ^ r‖ ≤ (1 - R / lam ^ N)⁻¹ := by
    have hbound : ∀ r : ℕ, ‖Q ^ r‖ ≤ (R / lam ^ N) ^ r := by
      intro r
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [pow_zero, pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact le_trans (norm_pow_le' Q hr) (pow_le_pow_left₀ (norm_nonneg Q) hQ_le r)
    have hgeom := summable_geometric_of_lt_one (div_nonneg hR_nn (le_of_lt (pow_pos hlam N))) hratio_lt
    have hsum_norm : Summable (fun r : ℕ => ‖Q ^ r‖) :=
      hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    calc ‖∑' r : ℕ, Q ^ r‖ ≤ ∑' r : ℕ, ‖Q ^ r‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' r : ℕ, (R / lam ^ N) ^ r := hsum_norm.tsum_le_tsum hbound hgeom
      _ = (1 - R / lam ^ N)⁻¹ := tsum_geometric_of_lt_one (div_nonneg hR_nn (le_of_lt (pow_pos hlam N))) hratio_lt
  have hP_norm : ‖P‖ ≤ ∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s := by
    calc ‖P‖ ≤ ∑ s ∈ Finset.range N, ‖(lam ^ (N - 1 - s)) • (T ^ s)‖ := norm_sum_le _ _
      _ ≤ ∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (le_of_lt hlam) _)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (le_of_lt hlam) _)
          rcases Nat.eq_zero_or_pos s with rfl | hs
          · rw [pow_zero, pow_zero]; exact ContinuousLinearMap.norm_id_le
          · exact le_trans (norm_pow_le' T hs) (pow_le_pow_left₀ (norm_nonneg T) hT s)
  have hP_nn : 0 ≤ ∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s :=
    Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg (le_of_lt hlam) _) (pow_nonneg hU _)
  have hden_pos : 0 < lam ^ N - R := sub_pos.mpr hR_lt
  have halg : (lam ^ N)⁻¹ * (1 - R / lam ^ N)⁻¹ = (lam ^ N - R)⁻¹ := by
    have h1 : lam ^ N * (1 - R / lam ^ N) = lam ^ N - R := by
      field_simp [ne_of_gt (pow_pos hlam N)]
    rw [← mul_inv_rev, mul_comm, h1]
  calc ‖neumannResolvent T lam N‖
      = ‖(lam ^ N)⁻¹ • ((∑' r : ℕ, Q ^ r).comp P)‖ := rfl
    _ = (lam ^ N)⁻¹ * ‖(∑' r : ℕ, Q ^ r).comp P‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt (pow_pos hlam N)))]
    _ ≤ (lam ^ N)⁻¹ * (‖∑' r : ℕ, Q ^ r‖ * ‖P‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
          (inv_nonneg.mpr (le_of_lt (pow_pos hlam N)))
    _ ≤ (lam ^ N)⁻¹ * ((1 - R / lam ^ N)⁻¹ * ∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (le_of_lt (pow_pos hlam N)))
        exact mul_le_mul hS_norm hP_norm (norm_nonneg P) (inv_nonneg.mpr (by linarith))
    _ = ((lam ^ N)⁻¹ * (1 - R / lam ^ N)⁻¹) * ∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s := by ring
    _ = (∑ s ∈ Finset.range N, lam ^ (N - 1 - s) * U ^ s) / (lam ^ N - R) := by
        rw [halg, div_eq_inv_mul]

/-- **Paper I Theorem 1.1(a), Step 5(ii) (`C¹` Regularity and Uniform Strict Coordinatewise Decrease):**
For every `k = n + 2 ≥ 2`, strictly positive `u ∈ (0, ∞)^{n+2}`, and its continuous strictly
positive Lipschitz maximizer `gC ∈ C(Δ_{n+2})` (with `m_u := min_{Δ_{n+2}} gC > 0`), there exist
continuous partial derivatives `w : Fin (n + 2) → CSimplex (n + 2)` such that:
1. `HasSimplexGrad gC w` (hence `gC` is classically `C¹` on `interior (simplex (n + 2))` with
   `∂_j gC = w j`, extending continuously to closed `Δ_{n+2}`);
2. `(M_var u) • w j - T_del_C u j (w j) = -(∑ i ∈ Finset.univ.erase j, u i • compB i gC)` pointwise on `Δ_{n+2}`;
3. **Uniform strict coordinatewise decrease (Paper I eq. (1.3)):**
   `∀ j x, w j x ≤ -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) < 0`. -/
theorem maximizer_C1_and_strict_decrease {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) :
    ∃ (w : Fin (n + 2) → CSimplex (n + 2)) (m_u : ℝ),
      0 < m_u ∧ (∀ x : simplex (n + 2), m_u ≤ gC x) ∧
      HasSimplexGrad gC w ∧
      (∀ j : Fin (n + 2), M_var u • w j - T_del_C u j (w j) =
        -(∑ i ∈ Finset.univ.erase j, u i • compB i gC)) ∧
      (∀ j : Fin (n + 2), ∀ x : simplex (n + 2),
        w j x ≤ -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) ∧
        -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) < 0) := by
  obtain ⟨Lg, hLg_nn, hLg⟩ := hg_lip
  obtain ⟨N, hN1, _, hT_lt⟩ := exists_contraction_power hu
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  -- Minimum `m_u > 0` of `gC` on compact `Δ_{n+2}`
  have hne_s : (Set.univ : Set (simplex (n + 2))).Nonempty := ⟨⟨0, by simp [simplex]⟩, trivial⟩
  obtain ⟨xmin, _, hxmin⟩ := isCompact_univ.exists_isMinOn hne_s gC.continuous.continuousOn
  set m_u : ℝ := gC xmin
  have hm_pos : 0 < m_u := hg_pos xmin
  have hm_le : ∀ x : simplex (n + 2), m_u ≤ gC x := fun x => hxmin trivial
  -- Define `q_j := ∑_{i ≠ j} u_i • compB i gC ≥ 0` and `w_j := -(λ I - T_del_C u j)⁻¹ q_j`
  let qj : Fin (n + 2) → CSimplex (n + 2) := fun j => ∑ i ∈ Finset.univ.erase j, u i • compB i gC
  let w : Fin (n + 2) → CSimplex (n + 2) := fun j => -(neumannResolvent (T_del_C u j) (M_var u) N (qj j))
  have hw_eq : ∀ j : Fin (n + 2), M_var u • w j - T_del_C u j (w j) = -(qj j) := fun j => by
    have hinv := neumannResolvent_right_inv hN1 hlam_pos (hT_lt j) (qj j)
    set v := neumannResolvent (T_del_C u j) (M_var u) N (qj j)
    calc M_var u • (-v) - T_del_C u j (-v)
        = -(M_var u • v - T_del_C u j v) := by rw [smul_neg, map_neg]; abel
      _ = -(qj j) := congrArg Neg.neg hinv
  -- Prove uniform strict coordinatewise decrease by retaining only the `r = 0, s = 0` term of Neumann series!
  have hstrict : ∀ j : Fin (n + 2), ∀ x : simplex (n + 2),
      w j x ≤ -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) ∧
      -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) < 0 := by
    intro j x
    have hsum_u_pos : 0 < ∑ i ∈ Finset.univ.erase j, u i := by
      have her_ne : (Finset.univ.erase j).Nonempty := by
        by_cases hj : j = 0
        · exact ⟨1, Finset.mem_erase.mpr ⟨by simp [hj], Finset.mem_univ _⟩⟩
        · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ _⟩⟩
      exact Finset.sum_pos (fun i _ => hu i) her_ne
    have hneg_lt : -(m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) < 0 := by
      have : 0 < (m_u / M_var u) * (∑ i ∈ Finset.univ.erase j, u i) :=
        mul_pos (div_pos hm_pos hlam_pos) hsum_u_pos
      linarith
    refine ⟨?_, hneg_lt⟩
    -- Evaluate `neumannResolvent (T_del_C u j) (M_var u) N (qj j) x ≥ (M_var u)⁻¹ * qj j x`
    have hqj_nn : ∀ y : simplex (n + 2), 0 ≤ qj j y := fun y => by
      simp only [qj, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, compB_apply]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hu i)) (le_of_lt (hg_pos _))
    set Q := ((M_var u) ^ N)⁻¹ • ((T_del_C u j) ^ N)
    set P := ∑ s ∈ Finset.range N, ((M_var u) ^ (N - 1 - s)) • ((T_del_C u j) ^ s)
    have hP_ge : ∀ y : simplex (n + 2), (M_var u) ^ (N - 1) * qj j y ≤ P (qj j) y := by
      intro y
      simp only [P, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hterm0 : (M_var u) ^ (N - 1 - 0) * (((T_del_C u j) ^ 0) (qj j) y) = (M_var u) ^ (N - 1) * qj j y := by
        simp [ContinuousLinearMap.one_def]
      rw [← hterm0]
      exact Finset.single_le_sum (f := fun s => (M_var u) ^ (N - 1 - s) * (((T_del_C u j) ^ s) (qj j) y))
        (fun s _ => mul_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (T_del_C_pow_nonneg (fun i => le_of_lt (hu i)) j s hqj_nn y))
        h0_mem
    have hP_nn : ∀ y : simplex (n + 2), 0 ≤ P (qj j) y := fun y =>
      le_trans (mul_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (hqj_nn y)) (hP_ge y)
    have hQ_pow_nn : ∀ r : ℕ, ∀ y : simplex (n + 2), 0 ≤ (Q ^ r) (P (qj j)) y := by
      intro r
      induction r with
      | zero => intro y; simpa [ContinuousLinearMap.one_def] using hP_nn y
      | succ r ih =>
        intro y
        have hstep_q : (Q ^ (r + 1)) (P (qj j)) y =
            ((M_var u) ^ N)⁻¹ * ((T_del_C u j) ^ N) ((Q ^ r) (P (qj j))) y := by
          rw [pow_succ', mul_apply_eq_comp]; rfl
        rw [hstep_q]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt (pow_pos hlam_pos N)))
          (T_del_C_pow_nonneg (fun i => le_of_lt (hu i)) j N ih y)
    have hsumQ : Summable (fun r : ℕ => Q ^ r) := neumannResolvent_geom_summable hlam_pos (hT_lt j)
    let ev : (CSimplex (n + 2) →L[ℝ] CSimplex (n + 2)) →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun (L : CSimplex (n + 2) →L[ℝ] CSimplex (n + 2)) => L (P (qj j)) x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        ‖P (qj j)‖
        (fun (L : CSimplex (n + 2) →L[ℝ] CSimplex (n + 2)) =>
          le_trans (BoundedContinuousFunction.norm_coe_le_norm (L (P (qj j))) x)
            (by rw [mul_comm]; exact ContinuousLinearMap.le_opNorm L (P (qj j))))
    have hsum_pt : Summable (fun r : ℕ => (Q ^ r) (P (qj j)) x) := ev.summable hsumQ
    have htsum_pt : (∑' r : ℕ, Q ^ r) (P (qj j)) x = ∑' r : ℕ, (Q ^ r) (P (qj j)) x :=
      ev.map_tsum hsumQ
    have htsum_ge : P (qj j) x ≤ (∑' r : ℕ, Q ^ r) (P (qj j)) x := by
      rw [htsum_pt]
      have h0 := hsum_pt.le_tsum 0 (fun r _ => hQ_pow_nn r x)
      simpa [ContinuousLinearMap.one_def] using h0
    have hres_ge : (M_var u)⁻¹ * qj j x ≤ neumannResolvent (T_del_C u j) (M_var u) N (qj j) x := by
      change (M_var u)⁻¹ * qj j x ≤ ((M_var u) ^ N)⁻¹ * ((∑' r : ℕ, Q ^ r) (P (qj j)) x)
      have hpow_eq : ((M_var u) ^ N)⁻¹ * ((M_var u) ^ (N - 1) * qj j x) = (M_var u)⁻¹ * qj j x := by
        have hNsplit : (M_var u) ^ N = (M_var u) ^ (N - 1) * M_var u := by
          rw [← pow_succ, Nat.sub_add_cancel hN1]
        rw [hNsplit]
        field_simp [ne_of_gt hlam_pos]
      rw [← hpow_eq]
      exact mul_le_mul_of_nonneg_left (le_trans (hP_ge x) htsum_ge)
        (inv_nonneg.mpr (le_of_lt (pow_pos hlam_pos N)))
    have hqj_ge : m_u * ∑ i ∈ Finset.univ.erase j, u i ≤ qj j x := by
      simp only [qj, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, compB_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hm_le (bMap i x)) (le_of_lt (hu i))
    have hge_final : (m_u / M_var u) * ∑ i ∈ Finset.univ.erase j, u i ≤
        neumannResolvent (T_del_C u j) (M_var u) N (qj j) x := by
      have h1 : (m_u / M_var u) * ∑ i ∈ Finset.univ.erase j, u i =
          (M_var u)⁻¹ * (m_u * ∑ i ∈ Finset.univ.erase j, u i) := by ring
      rw [h1]
      exact le_trans (mul_le_mul_of_nonneg_left hqj_ge (inv_nonneg.mpr (le_of_lt hlam_pos))) hres_ge
    change -(neumannResolvent (T_del_C u j) (M_var u) N (qj j) x) ≤ _
    linarith
  -- Prove `HasSimplexGrad gC w` via `hasSimplexGrad_of_unif_finDiff` + `weighted_sup_contraction`!
  have hgrad : HasSimplexGrad gC w := by
    refine hasSimplexGrad_of_unif_finDiff (by omega) gC w ?_
    intro j ε hε
    obtain ⟨Cj, hCj_pos, hCj_bd⟩ := weighted_sup_contraction hu j
    set U : ℝ := ∑ i : Fin (n + 2), u i
    have hU_pos : 0 < U := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
    set Kδ : ℝ := U * (Lg + ‖w j‖)
    have hKδ_nn : 0 ≤ Kδ := mul_nonneg (le_of_lt hU_pos) (add_nonneg hLg_nn (norm_nonneg (w j)))
    refine ⟨ε / (Cj * (Kδ + 1)), div_pos hε (mul_pos hCj_pos (by linarith)), fun h hh => ?_⟩
    have hh_pos : 0 < h := hh.1
    -- Define the finite-difference error `E x := |(gC(x + h e_j) - gC x) / h - w j x|`
    let E : (Fin (n + 2) → ℝ) → ℝ := fun x =>
      if hm : x ∈ simplex (n + 2) ∧ coordStep x j h ∈ simplex (n + 2)
      then |(gC ⟨coordStep x j h, hm.2⟩ - gC ⟨x, hm.1⟩) / h - w j ⟨x, hm.1⟩|
      else 0
    have hE_bd : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
        0 ≤ E x ∧ E x ≤ Lg + ‖w j‖ := by
      intro x hx1 hx2
      simp only [E, hx1, hx2, and_self, ↓reduceDIte]
      refine ⟨abs_nonneg _, ?_⟩
      have hl1 : l1Dist x (coordStep x j h) = h := by
        rw [l1Dist_coordStep, abs_of_pos hh_pos]
      have hlip_q : |(gC ⟨coordStep x j h, hx2⟩ - gC ⟨x, hx1⟩) / h| ≤ Lg := by
        rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, abs_sub_comm]
        simpa only [hl1] using hLg ⟨x, hx1⟩ ⟨coordStep x j h, hx2⟩
      have hw_le : |w j ⟨x, hx1⟩| ≤ ‖w j‖ := by
        simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (w j) ⟨x, hx1⟩
      calc |(gC ⟨coordStep x j h, hx2⟩ - gC ⟨x, hx1⟩) / h - w j ⟨x, hx1⟩|
          ≤ |(gC ⟨coordStep x j h, hx2⟩ - gC ⟨x, hx1⟩) / h| + |w j ⟨x, hx1⟩| := abs_sub _ _
        _ ≤ Lg + ‖w j‖ := add_le_add hlip_q hw_le
    have hE_int : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
        ∀ i ∈ Finset.univ.erase j,
          IntervalIntegrable (fun t => E (Function.update x i t)) volume 0 (fiberUpper i x - h) := by
      intro x hx1 hx2 i hi
      have hfib_nn : 0 ≤ fiberUpper i x - h := by
        have h1 := (coordStep_mem_simplex_iff j hx1 (le_of_lt hh_pos)).mp hx2
        rw [fiberUpper_eq_sub]; linarith [hx1.1 i]
      have hcont : ContinuousOn (fun t => E (Function.update x i t)) (Icc 0 (fiberUpper i x - h)) := by
        have hupd_mem : ∀ t ∈ Icc (0 : ℝ) (fiberUpper i x - h),
            Function.update x i t ∈ simplex (n + 2) ∧
            coordStep (Function.update x i t) j h ∈ simplex (n + 2) := by
          intro t ht
          have hm1 : Function.update x i t ∈ simplex (n + 2) :=
            (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨ht.1, by linarith [ht.2]⟩
          refine ⟨hm1, (coordStep_mem_simplex_iff j hm1 (le_of_lt hh_pos)).mpr ?_⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          have hrest : ∑ ℓ ∈ Finset.univ.erase i, Function.update x i t ℓ =
              ∑ ℓ ∈ Finset.univ.erase i, x ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x
          rw [hrest]; unfold fiberUpper at ht; linarith [ht.2]
        rw [continuousOn_iff_continuous_domRestrict]
        have hmap1 : Continuous (fun t : Icc (0 : ℝ) (fiberUpper i x - h) =>
            (⟨Function.update x i t.1, (hupd_mem t.1 t.2).1⟩ : simplex (n + 2))) := by
          refine Continuous.subtype_mk (continuous_pi fun ℓ => ?_) _
          by_cases hℓ : ℓ = i
          · subst hℓ; simpa only [Function.update_self] using continuous_subtype_val
          · simpa only [Function.update_of_ne hℓ] using continuous_const
        have hmap2 : Continuous (fun t : Icc (0 : ℝ) (fiberUpper i x - h) =>
            (⟨coordStep (Function.update x i t.1) j h, (hupd_mem t.1 t.2).2⟩ : simplex (n + 2))) := by
          refine Continuous.subtype_mk (continuous_pi fun ℓ => ?_) _
          rcases eq_or_ne ℓ j with rfl | hℓj
          · have hij : ℓ ≠ i := (Finset.ne_of_mem_erase hi).symm
            have heq : (fun t : Icc (0 : ℝ) (fiberUpper i x - h) => coordStep (Function.update x i t.1) ℓ h ℓ) =
                fun _ => x ℓ + h := by
              ext t; rw [coordStep_apply_same, Function.update_of_ne hij]
            rw [heq]; exact continuous_const
          · have heq : (fun t : Icc (0 : ℝ) (fiberUpper i x - h) => coordStep (Function.update x i t.1) j h ℓ) =
                fun t => Function.update x i t.1 ℓ := by
              ext t; exact coordStep_apply_ne _ hℓj h
            rw [heq]
            by_cases hℓi : ℓ = i
            · subst hℓi; simpa only [Function.update_self] using continuous_subtype_val
            · simpa only [Function.update_of_ne hℓi] using continuous_const
        have heq : (Icc (0 : ℝ) (fiberUpper i x - h)).domRestrict (fun t => E (Function.update x i t)) =
            fun t => |(gC ⟨coordStep (Function.update x i t.1) j h, (hupd_mem t.1 t.2).2⟩ -
              gC ⟨Function.update x i t.1, (hupd_mem t.1 t.2).1⟩) / h -
              w j ⟨Function.update x i t.1, (hupd_mem t.1 t.2).1⟩| := by
          ext t
          simp only [Set.domRestrict, E, hupd_mem t.1 t.2, and_self, ↓reduceDIte]
        rw [heq]
        exact ((((gC.continuous.comp hmap2).sub (gC.continuous.comp hmap1)).div_const h).sub
          ((w j).continuous.comp hmap1)).abs
      exact hcont.intervalIntegrable_of_Icc hfib_nn
    have hE_rec : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
        M_var u * E x ≤
          (∑ i ∈ Finset.univ.erase j,
            u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + Kδ * h := by
      intro x hx1 hx2
      set x' : simplex (n + 2) := ⟨coordStep x j h, hx2⟩
      set xs : simplex (n + 2) := ⟨x, hx1⟩
      have heig_x : M_var u * gC xs = ∑ i : Fin (n + 2), u i * A_C_op i gC xs := by
        have h1 := congrArg (fun f : CSimplex (n + 2) => f xs) hg_eig
        simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul] at h1
        exact h1.symm
      have heig_x' : M_var u * gC x' = ∑ i : Fin (n + 2), u i * A_C_op i gC x' := by
        have h1 := congrArg (fun f : CSimplex (n + 2) => f x') hg_eig
        simp only [A_u_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul] at h1
        exact h1.symm
      have hw_x : M_var u * w j xs =
          ∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (w j) xs - gC (bMap i xs)) := by
        have h1 := congrArg (fun f : CSimplex (n + 2) => f xs) (hw_eq j)
        simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_neg, FunLike.coe_sum,
          Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          T_del_C_apply_erase, compB_apply, qj] at h1
        have hsub : ∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (w j) xs - gC (bMap i xs)) =
            (∑ i ∈ Finset.univ.erase j, u i * A_C_op i (w j) xs) -
              ∑ i ∈ Finset.univ.erase j, u i * gC (bMap i xs) := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        linarith
      have hAj_eq : A_C_op j gC x' = A_C_op j gC xs := by
        rw [A_C_op_eq_intervalIntegral, A_C_op_eq_intervalIntegral, fiberUpper_coordStep_same]
        refine intervalIntegral.integral_congr fun t _ => ?_
        congr 1; ext ℓ
        by_cases hℓ : ℓ = j
        · subst hℓ; simp [Function.update_self]
        · simp [x', xs, Function.update_of_ne hℓ, coordStep_apply_ne x hℓ]
      have hdiff_expr : M_var u * ((gC x' - gC xs) / h - w j xs) =
          ∑ i ∈ Finset.univ.erase j,
            u i * ((A_C_op i gC x' - A_C_op i gC xs) / h - A_C_op i (w j) xs + gC (bMap i xs)) := by
        have h1 : M_var u * (gC x' - gC xs) =
            ∑ i ∈ Finset.univ.erase j, u i * (A_C_op i gC x' - A_C_op i gC xs) := by
          have hsub : M_var u * gC x' - M_var u * gC xs =
              ∑ i : Fin (n + 2), u i * (A_C_op i gC x' - A_C_op i gC xs) := by
            rw [heig_x', heig_x, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hAj_eq, sub_self, mul_zero, zero_add] at hsub
          linarith
        have hdiv : M_var u * ((gC x' - gC xs) / h) =
            ∑ i ∈ Finset.univ.erase j, u i * ((A_C_op i gC x' - A_C_op i gC xs) / h) := by
          rw [← mul_div_assoc, h1, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [mul_sub, hdiv, hw_x, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      have hterm_bd : ∀ i ∈ Finset.univ.erase j,
          |(A_C_op i gC x' - A_C_op i gC xs) / h - A_C_op i (w j) xs + gC (bMap i xs)| ≤
            (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (Lg + ‖w j‖) * h := by
        intro i hi
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        have hfib_nn : 0 ≤ fiberUpper i x - h := by
          have h1 := (coordStep_mem_simplex_iff j hx1 (le_of_lt hh_pos)).mp hx2
          rw [fiberUpper_eq_sub]; linarith [hx1.1 i]
        have hfib_le : fiberUpper i x - h ≤ fiberUpper i x := by linarith
        have hfib_x' : fiberUpper i x'.1 = fiberUpper i x - h := fiberUpper_coordStep_ne hij.symm x h
        rw [A_C_op_eq_intervalIntegral i gC x', A_C_op_eq_intervalIntegral i gC xs,
          A_C_op_eq_intervalIntegral i (w j) xs, hfib_x']
        have hcont_fib : ∀ (f : CSimplex (n + 2)),
            ContinuousOn (fun t : ℝ => extSimplex f (Function.update x i t)) (Icc 0 (fiberUpper i x)) := by
          intro f
          have hupd_c : Continuous (fun t : ℝ => Function.update x i t) := by
            refine continuous_pi fun ℓ => ?_
            by_cases hℓ : ℓ = i
            · subst hℓ; simpa only [Function.update_self] using continuous_id'
            · simpa only [Function.update_of_ne hℓ] using continuous_const
          exact (continuousOn_extSimplex f).comp hupd_c.continuousOn fun t ht =>
            (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ht
        have hint_g_sub : IntervalIntegrable (fun t => extSimplex gC (Function.update x i t)) volume 0 (fiberUpper i x - h) :=
          ((hcont_fib gC).mono (Icc_subset_Icc_right hfib_le)).intervalIntegrable_of_Icc hfib_nn
        have hint_g_tail : IntervalIntegrable (fun t => extSimplex gC (Function.update x i t)) volume (fiberUpper i x - h) (fiberUpper i x) :=
          ((hcont_fib gC).mono (Icc_subset_Icc_left hfib_nn)).intervalIntegrable_of_Icc hfib_le
        have hint_w_sub : IntervalIntegrable (fun t => extSimplex (w j) (Function.update x i t)) volume 0 (fiberUpper i x - h) :=
          ((hcont_fib (w j)).mono (Icc_subset_Icc_right hfib_le)).intervalIntegrable_of_Icc hfib_nn
        have hint_w_tail : IntervalIntegrable (fun t => extSimplex (w j) (Function.update x i t)) volume (fiberUpper i x - h) (fiberUpper i x) :=
          ((hcont_fib (w j)).mono (Icc_subset_Icc_left hfib_nn)).intervalIntegrable_of_Icc hfib_le
        have hint_g'_sub : IntervalIntegrable (fun t => extSimplex gC (Function.update x'.1 i t)) volume 0 (fiberUpper i x - h) := by
          have hupd_c : Continuous (fun t : ℝ => Function.update x'.1 i t) := by
            refine continuous_pi fun ℓ => ?_
            by_cases hℓ : ℓ = i
            · subst hℓ; simpa only [Function.update_self] using continuous_id'
            · simpa only [Function.update_of_ne hℓ] using continuous_const
          exact ((continuousOn_extSimplex gC).comp hupd_c.continuousOn fun t ht =>
            (update_mem_simplex_iff i (fun ℓ _ => hx2.1 ℓ) t).mpr (by rwa [hfib_x'])).intervalIntegrable_of_Icc hfib_nn
        have hsplit_g := (intervalIntegral.integral_add_adjacent_intervals hint_g_sub hint_g_tail).symm
        have hsplit_w := (intervalIntegral.integral_add_adjacent_intervals hint_w_sub hint_w_tail).symm
        rw [hsplit_g, hsplit_w]
        have hmain_int :
            ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x'.1 i t)) -
              (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x i t))) / h -
              (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex (w j) (Function.update x i t)) =
            ∫ t in (0 : ℝ)..(fiberUpper i x - h),
              ((extSimplex gC (Function.update x'.1 i t) - extSimplex gC (Function.update x i t)) / h -
                extSimplex (w j) (Function.update x i t)) := by
          rw [← intervalIntegral.integral_sub hint_g'_sub hint_g_sub, ← intervalIntegral.integral_div,
            ← intervalIntegral.integral_sub ((hint_g'_sub.sub hint_g_sub).div_const h) hint_w_sub]
        have htail_g_eq :
            gC (bMap i xs) - (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex gC (Function.update x i t)) / h =
            (∫ t in (fiberUpper i x - h)..(fiberUpper i x),
              (gC (bMap i xs) - extSimplex gC (Function.update x i t))) / h := by
          have hc : gC (bMap i xs) = (∫ _t in (fiberUpper i x - h)..(fiberUpper i x), gC (bMap i xs)) / h := by
            simp [intervalIntegral.integral_const, ne_of_gt hh_pos]
          nth_rw 1 [hc]
          rw [← sub_div, ← intervalIntegral.integral_sub intervalIntegrable_const hint_g_tail]
        have halg_split :
            ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x'.1 i t)) -
              ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x i t)) +
                ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex gC (Function.update x i t))) / h -
              ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex (w j) (Function.update x i t)) +
                ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex (w j) (Function.update x i t)) +
              gC (bMap i xs) =
            (((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x'.1 i t)) -
              (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex gC (Function.update x i t))) / h -
              (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex (w j) (Function.update x i t))) +
            (gC (bMap i xs) - (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex gC (Function.update x i t)) / h) -
            (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex (w j) (Function.update x i t)) := by ring
        rw [halg_split, hmain_int, htail_g_eq]
        have hb1 : |∫ t in (0 : ℝ)..(fiberUpper i x - h),
              ((extSimplex gC (Function.update x'.1 i t) - extSimplex gC (Function.update x i t)) / h -
                extSimplex (w j) (Function.update x i t))| ≤
            ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) := by
          calc |∫ t in (0 : ℝ)..(fiberUpper i x - h), _|
              ≤ ∫ t in (0 : ℝ)..(fiberUpper i x - h),
                  |(extSimplex gC (Function.update x'.1 i t) - extSimplex gC (Function.update x i t)) / h -
                    extSimplex (w j) (Function.update x i t)| :=
                intervalIntegral.abs_integral_le_integral_abs hfib_nn
            _ = ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) := by
                refine intervalIntegral.integral_congr fun t ht => ?_
                rw [uIcc_of_le hfib_nn] at ht
                have hm1 : Function.update x i t ∈ simplex (n + 2) :=
                  (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨ht.1, le_trans ht.2 hfib_le⟩
                have hupd_eq : Function.update x'.1 i t = coordStep (Function.update x i t) j h := by
                  ext ℓ
                  by_cases hℓi : ℓ = i
                  · subst hℓi
                    rw [Function.update_self, coordStep_apply_ne _ hij, Function.update_self]
                  · by_cases hℓj : ℓ = j
                    · subst hℓj
                      rw [Function.update_of_ne hℓi, coordStep_apply_same, Function.update_of_ne hℓi]
                      exact coordStep_apply_same x ℓ h
                    · rw [Function.update_of_ne hℓi, coordStep_apply_ne _ hℓj, Function.update_of_ne hℓi]
                      exact coordStep_apply_ne x hℓj h
                have hm2 : coordStep (Function.update x i t) j h ∈ simplex (n + 2) := by
                  rw [← hupd_eq]
                  exact (update_mem_simplex_iff i (fun ℓ _ => hx2.1 ℓ) t).mpr (by rwa [hfib_x'])
                simp only [E, hm1, hm2, and_self, ↓reduceDIte]
                rw [hupd_eq, extSimplex_of_mem gC hm2, extSimplex_of_mem gC hm1, extSimplex_of_mem (w j) hm1]
        have hb2 : |(∫ t in (fiberUpper i x - h)..(fiberUpper i x),
              (gC (bMap i xs) - extSimplex gC (Function.update x i t))) / h| ≤ Lg * h := by
          rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, ← Real.norm_eq_abs]
          have hbd_g : ∀ t ∈ uIoc (fiberUpper i x - h) (fiberUpper i x),
              ‖gC (bMap i xs) - extSimplex gC (Function.update x i t)‖ ≤ Lg * h := by
            intro t ht
            rw [uIoc_of_le hfib_le] at ht
            have hm1 : Function.update x i t ∈ simplex (n + 2) :=
              (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨le_trans hfib_nn (le_of_lt ht.1), ht.2⟩
            rw [extSimplex_of_mem gC hm1, Real.norm_eq_abs]
            have hl1 : l1Dist (bMap i xs).1 (Function.update x i t) = fiberUpper i x - t := by
              unfold l1Dist
              rw [Finset.sum_eq_single i]
              · simp [bMap, bMapRaw, xs, Function.update_self, abs_of_nonneg (sub_nonneg.mpr ht.2)]
              · intro ℓ _ hℓi; simp [bMap, bMapRaw, xs, Function.update_of_ne hℓi]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            calc |gC (bMap i xs) - gC ⟨Function.update x i t, hm1⟩|
                ≤ Lg * l1Dist (bMap i xs).1 (Function.update x i t) := hLg _ _
              _ = Lg * (fiberUpper i x - t) := by rw [hl1]
              _ ≤ Lg * h := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hLg_nn
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_g
          have hlen : |fiberUpper i x - (fiberUpper i x - h)| = h := by
            rw [sub_sub_cancel, abs_of_pos hh_pos]
          rwa [hlen] at h1
        have hb3 : |∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex (w j) (Function.update x i t)| ≤
            ‖w j‖ * h := by
          rw [← Real.norm_eq_abs]
          have hbd_w : ∀ t ∈ uIoc (fiberUpper i x - h) (fiberUpper i x),
              ‖extSimplex (w j) (Function.update x i t)‖ ≤ ‖w j‖ := by
            intro t ht
            rw [uIoc_of_le hfib_le] at ht
            have hm1 : Function.update x i t ∈ simplex (n + 2) :=
              (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨le_trans hfib_nn (le_of_lt ht.1), ht.2⟩
            rw [extSimplex_of_mem (w j) hm1]
            exact BoundedContinuousFunction.norm_coe_le_norm (w j) _
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_w
          have hlen : |fiberUpper i x - (fiberUpper i x - h)| = h := by
            rw [sub_sub_cancel, abs_of_pos hh_pos]
          rwa [hlen] at h1
        set term1 : ℝ := ∫ t in (0 : ℝ)..(fiberUpper i x - h),
          ((extSimplex gC (Function.update x'.1 i t) - extSimplex gC (Function.update x i t)) / h -
            extSimplex (w j) (Function.update x i t))
        set term2 : ℝ := (∫ t in (fiberUpper i x - h)..(fiberUpper i x),
          (gC (bMap i xs) - extSimplex gC (Function.update x i t))) / h
        set term3 : ℝ := ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex (w j) (Function.update x i t)
        calc |term1 + term2 - term3| ≤ |term1 + term2| + |term3| := abs_sub _ _
          _ ≤ (|term1| + |term2|) + |term3| := add_le_add (abs_add_le _ _) le_rfl
          _ ≤ (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + Lg * h + ‖w j‖ * h :=
              add_le_add (add_le_add hb1 hb2) hb3
          _ = (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (Lg + ‖w j‖) * h := by ring
      have hEx_eq : M_var u * E x = |M_var u * ((gC x' - gC xs) / h - w j xs)| := by
        simp only [E, hx1, hx2, and_self, ↓reduceDIte, abs_mul, abs_of_pos hlam_pos, x', xs]
      rw [hEx_eq, hdiff_expr]
      calc |∑ i ∈ Finset.univ.erase j, u i * ((A_C_op i gC x' - A_C_op i gC xs) / h - A_C_op i (w j) xs + gC (bMap i xs))|
          ≤ ∑ i ∈ Finset.univ.erase j, |u i * ((A_C_op i gC x' - A_C_op i gC xs) / h - A_C_op i (w j) xs + gC (bMap i xs))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.erase j,
              u i * ((∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (Lg + ‖w j‖) * h) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [abs_mul, abs_of_pos (hu i)]
            exact mul_le_mul_of_nonneg_left (hterm_bd i hi) (le_of_lt (hu i))
        _ = (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
            (∑ i ∈ Finset.univ.erase j, u i) * ((Lg + ‖w j‖) * h) := by
            simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
            Kδ * h := by
            have hsum_le : ∑ i ∈ Finset.univ.erase j, u i ≤ U :=
              Finset.sum_le_univ_sum_of_nonneg fun i => le_of_lt (hu i)
            have hrew : Kδ * h = U * ((Lg + ‖w j‖) * h) := by unfold Kδ; ring
            rw [hrew]
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (add_nonneg hLg_nn (norm_nonneg (w j))) (le_of_lt hh_pos)))
    intro x hx'
    have hbd := hCj_bd hh_pos (mul_nonneg hKδ_nn (le_of_lt hh_pos)) (add_nonneg hLg_nn (norm_nonneg (w j)))
      E hE_bd hE_int hE_rec x.1 x.2 hx'
    simp only [E, x.2, hx', and_self, ↓reduceDIte] at hbd
    have hlt : |(gC ⟨coordStep x.1 j h, hx'⟩ - gC x) / h - w j x| < ε :=
      calc |(gC ⟨coordStep x.1 j h, hx'⟩ - gC x) / h - w j x|
          ≤ Cj * (Kδ * h) := hbd
        _ ≤ Cj * ((Kδ + 1) * h) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCj_pos)
            nlinarith
        _ < Cj * ((Kδ + 1) * (ε / (Cj * (Kδ + 1)))) := by
            refine mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hh.2 (by linarith)) hCj_pos
        _ = ε := by field_simp [ne_of_gt hCj_pos, ne_of_gt (by linarith : 0 < Kδ + 1)]
    exact le_of_lt hlt
  exact ⟨w, m_u, hm_pos, hm_le, hgrad, hw_eq, hstrict⟩

/-! ## Section 4: Boundary-Closed Finite Direction Set `DirIdx`, Joint Operator `T_dir`, and `m`-Uniform Resolvent -/

/-- Finite index set representing all directions `e_a - e_b` (`0 ≤ a, b ≤ k`, where `0` is the zero
vector `e_0 = 0` and `j.succ` is the `j`-th standard basis vector `e_j`). -/
abbrev DirIdx (k : ℕ) := Fin (k + 1) × Fin (k + 1)

/-- Zero-direction predicate: `e_a - e_b = 0 ↔ a = b`. -/
def IsZeroDir {k : ℕ} (d : DirIdx k) : Prop := d.1 = d.2

/-- Zero-word predicate: an `m`-tuple of directions contains a zero direction. -/
def IsZeroWord {k m : ℕ} (V : Fin m → DirIdx k) : Prop := ∃ r : Fin m, IsZeroDir (V r)

/-- Standard coordinate basis direction `e_j = e_{j+1} - e_0`. -/
def eDir {k : ℕ} (j : Fin k) : DirIdx k := (j.succ, 0)

/-- Coordinate-deletion index contraction `π_i` (Paper I §4 Step 6(i)). -/
def piIdx {k : ℕ} (i : Fin k) (r : Fin (k + 1)) : Fin (k + 1) :=
  if r = i.succ then 0 else r

/-- Boundary-map index contraction `β_i` (Paper I §4 Step 6(i)). -/
def betaIdx {k : ℕ} (i : Fin k) (r : Fin (k + 1)) : Fin (k + 1) :=
  if r = 0 ∨ r = i.succ then i.succ else r

/-- Action of `P_i` on `DirIdx k`. -/
def P_dir {k : ℕ} (i : Fin k) (d : DirIdx k) : DirIdx k :=
  (piIdx i d.1, piIdx i d.2)

/-- Action of `B_i = Db_i` on `DirIdx k`. -/
def B_dir {k : ℕ} (i : Fin k) (d : DirIdx k) : DirIdx k :=
  (betaIdx i d.1, betaIdx i d.2)

/-- Complementary coordinate sum `s_i(e_a - e_b) = 1_{a ∉ {0, i}} - 1_{b ∉ {0, i}} ∈ {-1, 0, 1}`. -/
def s_dir {k : ℕ} (i : Fin k) (d : DirIdx k) : ℝ :=
  (if d.1 ≠ 0 ∧ d.1 ≠ i.succ then (1 : ℝ) else 0) -
  (if d.2 ≠ 0 ∧ d.2 ≠ i.succ then (1 : ℝ) else 0)

lemma abs_s_dir_le_one {k : ℕ} (i : Fin k) (d : DirIdx k) : |s_dir i d| ≤ 1 := by
  unfold s_dir; split_ifs <;> norm_num

lemma s_dir_eDir {k : ℕ} (i j : Fin k) :
    s_dir i (eDir j) = if j = i then 0 else 1 := by
  unfold s_dir eDir
  have h1 : j.succ ≠ (0 : Fin (k + 1)) := Fin.succ_ne_zero j
  by_cases hji : j = i
  · subst hji; simp [h1]
  · have h2 : j.succ ≠ i.succ := fun heq => hji (Fin.succ_injective _ heq)
    simp [hji, h1, h2]

lemma s_dir_zero_of_zero {k : ℕ} (i : Fin k) {d : DirIdx k} (hd : IsZeroDir d) :
    s_dir i d = 0 := by
  unfold s_dir; rw [hd]; ring

lemma s_dir_split {k : ℕ} (i : Fin k) (a b : Fin (k + 1)) :
    s_dir i (a, b) = s_dir i (a, 0) - s_dir i (b, 0) := by
  unfold s_dir; simp

lemma P_dir_zero_of_zero {k : ℕ} (i : Fin k) {d : DirIdx k} (hd : IsZeroDir d) :
    IsZeroDir (P_dir i d) := by
  unfold IsZeroDir P_dir; rw [hd]

lemma B_dir_zero_of_zero {k : ℕ} (i : Fin k) {d : DirIdx k} (hd : IsZeroDir d) :
    IsZeroDir (B_dir i d) := by
  unfold IsZeroDir B_dir; rw [hd]

lemma P_dir_eDir_same {k : ℕ} (i : Fin k) : P_dir i (eDir i) = (0, 0) := by
  simp [P_dir, eDir, piIdx, (Fin.succ_ne_zero i).symm]

lemma P_dir_eDir_ne {k : ℕ} {i j : Fin k} (hji : j ≠ i) : P_dir i (eDir j) = eDir j := by
  have hne : j.succ ≠ i.succ := fun heq => hji (Fin.succ_injective _ heq)
  simp [P_dir, eDir, piIdx, hne, (Fin.succ_ne_zero i).symm]

lemma B_dir_eDir_same {k : ℕ} (i : Fin k) : B_dir i (eDir i) = (i.succ, i.succ) := by
  simp [B_dir, eDir, betaIdx]

lemma B_dir_eDir_ne {k : ℕ} {i j : Fin k} (hji : j ≠ i) : B_dir i (eDir j) = (j.succ, i.succ) := by
  have hne : j.succ ≠ i.succ := fun heq => hji (Fin.succ_injective _ heq)
  simp [B_dir, eDir, betaIdx, Fin.succ_ne_zero j, hne]

/-- Entrywise `P_i` on an `m`-tuple of directions. -/
def P_word {k m : ℕ} (i : Fin k) (V : Fin m → DirIdx k) : Fin m → DirIdx k :=
  fun r => P_dir i (V r)

lemma IsZeroWord_P_word {k m : ℕ} (i : Fin k) {V : Fin m → DirIdx k} (hV : IsZeroWord V) :
    IsZeroWord (P_word i V) := by
  obtain ⟨r, hr⟩ := hV
  exact ⟨r, P_dir_zero_of_zero i hr⟩

/-- Fold `P_word` along a word `w : Word n N` (matching `wordOp_C w = A_{w 0} ∘ ... ∘ A_{w (N-1)}`). -/
def P_word_fold {n m : ℕ} : {N : ℕ} → Word n N → (Fin m → DirIdx (n + 1)) → (Fin m → DirIdx (n + 1))
  | 0, _, V => V
  | _ + 1, w, V => P_word_fold (fun t => w t.succ) (P_word (w 0) V)

/-- Index-level fold of `piIdx` along `w : Word n N`. -/
def piIdx_fold {n : ℕ} : {N : ℕ} → Word n N → Fin (n + 2) → Fin (n + 2)
  | 0, _, r => r
  | _ + 1, w, r => piIdx_fold (fun t => w t.succ) (piIdx (w 0) r)

lemma piIdx_fold_zero {n : ℕ} : ∀ {N : ℕ} (w : Word n N), piIdx_fold w 0 = 0
  | 0, _ => rfl
  | _ + 1, w => by
      simp only [piIdx_fold, piIdx, (Fin.succ_ne_zero (w 0)).symm, ↓reduceIte]
      exact piIdx_fold_zero (fun t => w t.succ)

lemma piIdx_fold_kills_mem {n : ℕ} : ∀ {N : ℕ} (w : Word n N) (j : Fin (n + 1)),
    (∃ t : Fin N, w t = j) → piIdx_fold w j.succ = 0
  | 0, _, _, ⟨t, _⟩ => Fin.elim0 t
  | _ + 1, w, j, ⟨t, ht⟩ => by
      revert ht
      refine Fin.cases ?_ ?_ t
      · intro h0
        simp only [piIdx_fold, piIdx, h0, ↓reduceIte]
        exact piIdx_fold_zero _
      · intro t' ht'
        simp only [piIdx_fold, piIdx]
        split_ifs
        · exact piIdx_fold_zero _
        · exact piIdx_fold_kills_mem (fun s => w s.succ) j ⟨t', ht'⟩

lemma P_word_fold_apply {n m : ℕ} : ∀ {N : ℕ} (w : Word n N) (V : Fin m → DirIdx (n + 1)) (r : Fin m),
    P_word_fold w V r = (piIdx_fold w (V r).1, piIdx_fold w (V r).2)
  | 0, _, _, _ => rfl
  | _ + 1, w, V, r => P_word_fold_apply (fun t => w t.succ) (P_word (w 0) V) r

/-- **Complete-Word Annihilation on `DirIdx` (Paper I §4 Step 6(iii)):**
Every complete word `w : Word n N` sends every nonempty direction tuple `V` to a zero word. -/
theorem complete_word_P_word_fold_zero {n m N : ℕ} {w : Word n N} (hw : IsCompleteWord w)
    (V : Fin (m + 1) → DirIdx (n + 1)) :
    IsZeroWord (P_word_fold w V) := by
  refine ⟨0, ?_⟩
  unfold IsZeroDir
  rw [P_word_fold_apply]
  have hkill : ∀ a : Fin (n + 2), piIdx_fold w a = 0 := fun a =>
    Fin.cases (piIdx_fold_zero w) (fun j => piIdx_fold_kills_mem w j (hw j)) a
  rw [hkill (V 0).1, hkill (V 0).2]

/-- Banach space `X_m = (Fin m → DirIdx k) → C(Δ_k)` equipped with the sup norm over all `V`. -/
abbrev DirSpace (k m : ℕ) := (Fin m → DirIdx k) → CSimplex k

/-- Mask out zero-direction words. -/
noncomputable def maskZero {k m : ℕ} (h : DirSpace k m) (V : Fin m → DirIdx k) : CSimplex k :=
  if IsZeroWord V then 0 else h V

lemma maskZero_norm_le {k m : ℕ} (h : DirSpace k m) (V : Fin m → DirIdx k) :
    ‖maskZero h V‖ ≤ ‖h‖ := by
  unfold maskZero
  split_ifs
  · rw [norm_zero]; exact norm_nonneg h
  · exact norm_le_pi_norm h V

lemma maskZero_of_not {k m : ℕ} (h : DirSpace k m) {V : Fin m → DirIdx k} (hV : ¬ IsZeroWord V) :
    maskZero h V = h V := by
  simp [maskZero, hV]

lemma maskZero_of_zero {k m : ℕ} (h : DirSpace k m) {V : Fin m → DirIdx k} (hV : IsZeroWord V) :
    maskZero h V = 0 := by
  simp [maskZero, hV]

lemma maskZero_add {k m : ℕ} (h₁ h₂ : DirSpace k m) (V : Fin m → DirIdx k) :
    maskZero (h₁ + h₂) V = maskZero h₁ V + maskZero h₂ V := by
  unfold maskZero; split_ifs <;> simp

lemma maskZero_smul {k m : ℕ} (c : ℝ) (h : DirSpace k m) (V : Fin m → DirIdx k) :
    maskZero (c • h) V = c • maskZero h V := by
  unfold maskZero; split_ifs <;> simp

/-- Joint derivative operator `mathscrT_m : X_m →L[ℝ] X_m` (Paper I §4 Step 6(iii)). -/
noncomputable def T_dir {n : ℕ} (u : Fin (n + 1) → ℝ) (m : ℕ) :
    DirSpace (n + 1) m →L[ℝ] DirSpace (n + 1) m :=
  LinearMap.mkContinuous
    { toFun := fun h V => ∑ i : Fin (n + 1), u i • A_C_op i (maskZero h (P_word i V))
      map_add' := fun h₁ h₂ => by
        ext V x
        simp only [maskZero_add, map_add, smul_add, Finset.sum_add_distrib,
          Pi.add_apply, FunLike.coe_add]
      map_smul' := fun c h => by
        ext V x
        simp only [maskZero_smul, map_smul, smul_comm c, Finset.smul_sum, RingHom.id_apply,
          Pi.smul_apply] }
    (∑ i : Fin (n + 1), |u i|)
    (fun h => by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (norm_nonneg h))]
      intro V
      calc ‖∑ i : Fin (n + 1), u i • A_C_op i (maskZero h (P_word i V))‖
          ≤ ∑ i : Fin (n + 1), ‖u i • A_C_op i (maskZero h (P_word i V))‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin (n + 1), |u i| * ‖h‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            calc ‖A_C_op i (maskZero h (P_word i V))‖
                ≤ ‖A_C_op i‖ * ‖maskZero h (P_word i V)‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ 1 * ‖h‖ := by
                  have hAi : ‖A_C_op (n := n) i‖ ≤ 1 := by
                    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
                    rw [one_mul, BoundedContinuousFunction.norm_le (norm_nonneg f)]
                    intro x
                    rw [Real.norm_eq_abs, A_C_op_eq_intervalIntegral]
                    have hbd : ∀ t ∈ uIoc (0 : ℝ) (fiberUpper i x.1),
                        ‖extSimplex f (Function.update x.1 i t)‖ ≤ ‖f‖ := by
                      intro t ht
                      rw [uIoc_of_le (fiberUpper_nonneg i x.2)] at ht
                      have hm := (update_mem_simplex_iff i (fun ℓ _ => x.2.1 ℓ) t).mpr ⟨le_of_lt ht.1, ht.2⟩
                      rw [extSimplex_of_mem f hm]
                      exact BoundedContinuousFunction.norm_coe_le_norm f _
                    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
                    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (fiberUpper_nonneg i x.2)] at h1
                    exact le_trans h1 (mul_le_of_le_one_right (norm_nonneg f) (fiberUpper_le_one i x.2))
                  exact mul_le_mul hAi (maskZero_norm_le h _) (norm_nonneg _) zero_le_one
              _ = ‖h‖ := one_mul _
        _ = (∑ i : Fin (n + 1), |u i|) * ‖h‖ := by rw [← Finset.sum_mul])

lemma T_dir_apply {n m : ℕ} (u : Fin (n + 1) → ℝ) (h : DirSpace (n + 1) m) (V : Fin m → DirIdx (n + 1)) :
    T_dir u m h V = ∑ i : Fin (n + 1), u i • A_C_op i (maskZero h (P_word i V)) := rfl

lemma T_dir_zero_word {n m : ℕ} (u : Fin (n + 1) → ℝ) (h : DirSpace (n + 1) m)
    {V : Fin m → DirIdx (n + 1)} (hV : IsZeroWord V) :
    T_dir u m h V = 0 := by
  rw [T_dir_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [maskZero_of_zero h (IsZeroWord_P_word i hV), map_zero, smul_zero]

lemma T_dir_opNorm_le {n m : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    ‖T_dir u m‖ ≤ ∑ i : Fin (n + 1), u i := by
  have h1 : ‖T_dir u m‖ ≤ ∑ i : Fin (n + 1), |u i| :=
    LinearMap.mkContinuous_norm_le _ (Finset.sum_nonneg fun _ _ => abs_nonneg _) _
  have h2 : ∑ i : Fin (n + 1), |u i| = ∑ i : Fin (n + 1), u i :=
    Finset.sum_congr rfl fun i _ => abs_of_nonneg (hu i)
  rwa [h2] at h1

/-- Explicit word-sum expansion of `(T_dir u m)^N` for all `N ≥ 1`. -/
lemma T_dir_pow_apply {n m : ℕ} (u : Fin (n + 1) → ℝ) :
    ∀ {N : ℕ}, 1 ≤ N → ∀ (h : DirSpace (n + 1) m) (V : Fin m → DirIdx (n + 1)),
      ((T_dir u m) ^ N) h V =
        ∑ w : Word n N, wordWeight u w • wordOp_C w (maskZero h (P_word_fold w V))
  | 0, hN, _, _ => absurd hN (by omega)
  | 1, _, h, V => by
      rw [pow_one, T_dir_apply]
      let e1 : Fin (n + 1) ≃ Word n 1 :=
        { toFun := fun i _ => i
          invFun := fun w => w 0
          left_inv := fun _ => rfl
          right_inv := fun w => by ext t; fin_cases t; rfl }
      rw [← Equiv.sum_comp e1]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hw : wordWeight u (e1 i) = u i := by
        simp [wordWeight, e1]
      have hop : wordOp_C (e1 i) = A_C_op i := by
        ext f x; simp [wordOp_C, e1]
      have hpf : P_word_fold (e1 i) V = P_word i V := rfl
      rw [hw, hop, hpf]
  | N + 2, _, h, V => by
      have hpow : ((T_dir u m) ^ (N + 2)) h V = T_dir u m (((T_dir u m) ^ (N + 1)) h) V := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hpow, T_dir_apply]
      have ih := T_dir_pow_apply u (N := N + 1) (by omega) h
      have hmask_ih : ∀ W : Fin m → DirIdx (n + 1),
          maskZero (((T_dir u m) ^ (N + 1)) h) W = ((T_dir u m) ^ (N + 1)) h W := by
        intro W
        by_cases hW : IsZeroWord W
        · rw [maskZero_of_zero _ hW]
          have hpow1 : ((T_dir u m) ^ (N + 1)) h W = T_dir u m (((T_dir u m) ^ N) h) W := by
            rw [pow_succ', mul_apply_eq_comp]
          rw [hpow1, T_dir_zero_word u _ hW]
        · exact maskZero_of_not _ hW
      have hlhs : ∑ i : Fin (n + 1), u i • A_C_op i (maskZero (((T_dir u m) ^ (N + 1)) h) (P_word i V)) =
          ∑ i : Fin (n + 1), ∑ w' : Word n (N + 1),
            (u i * wordWeight u w') • (A_C_op i (wordOp_C w' (maskZero h (P_word_fold w' (P_word i V))))) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hmask_ih, ih (P_word i V), map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        rw [map_smul, smul_smul]
      rw [hlhs, ← Finset.sum_product']
      let eCons : Fin (n + 1) × Word n (N + 1) ≃ Word n (N + 2) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun w => (w 0, fun t => w t.succ)
          left_inv := fun ⟨i, w'⟩ => by ext <;> simp
          right_inv := fun w => by ext t; refine Fin.cases ?_ ?_ t <;> simp }
      rw [← Equiv.sum_comp eCons]
      refine Finset.sum_congr rfl fun ⟨i, w'⟩ _ => ?_
      have hwt : wordWeight u (eCons (i, w')) = u i * wordWeight u w' := by
        simp [wordWeight, eCons, Fin.prod_univ_succ]
      have hop : wordOp_C (eCons (i, w')) = (A_C_op i).comp (wordOp_C w') := by
        simp [wordOp_C, eCons]
      have hpf : P_word_fold (eCons (i, w')) V = P_word_fold w' (P_word i V) := by
        simp [P_word_fold, eCons]
      rw [hwt, hop, hpf, ContinuousLinearMap.comp_apply]

/-- **`m`-Uniform Power Bound (`T_dir_pow_opNorm_le_R_C`, Paper I §4 Step 6(iii)):**
For every `m ≥ 1` (`m + 1`) and `N ≥ 1`, complete words annihilate `DirSpace`, so
`‖(T_dir u (m + 1)) ^ N‖ ≤ ‖R_C u N‖` uniformly in `m`. -/
theorem T_dir_pow_opNorm_le_R_C {n m N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 ≤ u i) (hN : 1 ≤ N) :
    ‖(T_dir u (m + 1)) ^ N‖ ≤ ‖R_C u N‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (R_C u N)) fun h => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg (R_C u N)) (norm_nonneg h))]
  intro V
  rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg (R_C u N)) (norm_nonneg h))]
  intro x
  rw [Real.norm_eq_abs, T_dir_pow_apply u hN h V]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : |∑ w : Word (n + 1) N, wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) x| ≤
      ∑ w : Word (n + 1) N,
        (if ¬ IsCompleteWord w then wordWeight u w else 0) * (‖h‖ * wordOp_C w (oneC (n + 2)) x) := by
    calc |∑ w : Word (n + 1) N, wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) x|
        ≤ ∑ w : Word (n + 1) N, |wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w : Word (n + 1) N,
            (if ¬ IsCompleteWord w then wordWeight u w else 0) * (‖h‖ * wordOp_C w (oneC (n + 2)) x) := by
          refine Finset.sum_le_sum fun w _ => ?_
          by_cases hc : IsCompleteWord w
          · have hzero := complete_word_P_word_fold_zero hc V
            rw [maskZero_of_zero h hzero, map_zero]
            simp [hc]
          · simp only [hc, not_false_eq_true, ↓reduceIte]
            rw [abs_mul, abs_of_nonneg (wordWeight_nonneg hu w)]
            refine mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg hu w)
            have hle_abs : |wordOp_C w (maskZero h (P_word_fold w V)) x| ≤
                wordOp_C w (absC (maskZero h (P_word_fold w V))) x := wordOp_C_abs_le w _ x
            have hmono : wordOp_C w (absC (maskZero h (P_word_fold w V))) x ≤
                wordOp_C w (‖h‖ • oneC (n + 2)) x := by
              refine wordOp_C_mono w (fun y => ?_) x
              rw [absC_apply]
              simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, oneC_apply, mul_one]
              exact le_trans (by simpa only [Real.norm_eq_abs] using
                BoundedContinuousFunction.norm_coe_le_norm (maskZero h (P_word_fold w V)) y)
                (maskZero_norm_le h _)
            rw [map_smul] at hmono
            exact le_trans hle_abs hmono
  have h2 : ∑ w : Word (n + 1) N,
        (if ¬ IsCompleteWord w then wordWeight u w else 0) * (‖h‖ * wordOp_C w (oneC (n + 2)) x) =
      ‖h‖ * R_C u N (oneC (n + 2)) x := by
    simp only [R_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  have h3 : R_C u N (oneC (n + 2)) x ≤ ‖R_C u N‖ := by
    have hone_norm : ‖oneC (n + 2)‖ ≤ 1 := by
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro y; simp [oneC_apply]
    calc R_C u N (oneC (n + 2)) x
        ≤ |R_C u N (oneC (n + 2)) x| := le_abs_self _
      _ ≤ ‖R_C u N (oneC (n + 2))‖ := by
          simpa only [Real.norm_eq_abs] using
            BoundedContinuousFunction.norm_coe_le_norm (R_C u N (oneC (n + 2))) x
      _ ≤ ‖R_C u N‖ * ‖oneC (n + 2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖R_C u N‖ * 1 := mul_le_mul_of_nonneg_left hone_norm (norm_nonneg (R_C u N))
      _ = ‖R_C u N‖ := mul_one _
  calc |∑ w : Word (n + 1) N, wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) x|
      ≤ ‖h‖ * R_C u N (oneC (n + 2)) x := h2 ▸ h1
    _ ≤ ‖h‖ * ‖R_C u N‖ := mul_le_mul_of_nonneg_left h3 (norm_nonneg h)
    _ = ‖R_C u N‖ * ‖h‖ := mul_comm _ _

/-- `A_C_op i` preserves global `ℓ¹`-Lipschitzness on closed `Δ_{n+1}` (length-1 case of `wordOp_C_sub_le`). -/
lemma A_C_op_lipschitz {n : ℕ} (i : Fin (n + 1)) {f : CSimplex (n + 1)} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y : simplex (n + 1), |f x - f y| ≤ L * l1Dist x.1 y.1) :
    ∀ x y : simplex (n + 1), |A_C_op i f x - A_C_op i f y| ≤ (‖f‖ + L) * l1Dist x.1 y.1 := by
  intro x y
  let w1 : Word n 1 := fun _ => i
  have hop : wordOp_C w1 = A_C_op i := by
    ext g z; simp [wordOp_C, w1]
  have h1 := wordOp_C_sub_le w1 f (x := x) (x' := y) (d := l1Dist x.1 y.1)
    (ω := L * l1Dist x.1 y.1) le_rfl (mul_nonneg hL (l1Dist_nonneg x.1 y.1))
    (fun a b hab => le_trans (hf a b) (mul_le_mul_of_nonneg_left hab hL))
  rw [hop] at h1
  have hone : A_C_op i (oneC (n + 1)) x ≤ 1 := by
    rw [A_C_op_eq_intervalIntegral]
    have hbd : ∀ t ∈ uIoc (0 : ℝ) (fiberUpper i x.1),
        ‖extSimplex (oneC (n + 1)) (Function.update x.1 i t)‖ ≤ 1 := by
      intro t ht
      rw [uIoc_of_le (fiberUpper_nonneg i x.2)] at ht
      have hm := (update_mem_simplex_iff i (fun ℓ _ => x.2.1 ℓ) t).mpr ⟨le_of_lt ht.1, ht.2⟩
      rw [extSimplex_of_mem _ hm, oneC_apply, Real.norm_of_nonneg zero_le_one]
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg (fiberUpper_nonneg i x.2), one_mul] at h2
    exact le_trans (le_abs_self _) (le_trans h2 (fiberUpper_le_one i x.2))
  have h2 : (if IsCompleteWord w1 then (0 : ℝ) else L * l1Dist x.1 y.1 * A_C_op i (oneC (n + 1)) x) ≤
      L * l1Dist x.1 y.1 := by
    split_ifs
    · exact mul_nonneg hL (l1Dist_nonneg x.1 y.1)
    · exact mul_le_of_le_one_right (mul_nonneg hL (l1Dist_nonneg x.1 y.1)) hone
  simp only [Nat.cast_one, mul_one] at h1
  linarith

/-- `T_dir u m` preserves global `ℓ¹`-Lipschitzness on `DirSpace`. -/
lemma T_dir_preserves_lipschitz {n m : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {h : DirSpace (n + 1) m} (hL : ∃ L : ℝ, 0 ≤ L ∧ ∀ V x y, |h V x - h V y| ≤ L * l1Dist x.1 y.1) :
    ∃ L' : ℝ, 0 ≤ L' ∧ ∀ V x y, |T_dir u m h V x - T_dir u m h V y| ≤ L' * l1Dist x.1 y.1 := by
  obtain ⟨L, hL_nn, hLip⟩ := hL
  refine ⟨(∑ i : Fin (n + 1), u i) * (‖h‖ + L),
    mul_nonneg (Finset.sum_nonneg fun i _ => hu i) (add_nonneg (norm_nonneg h) hL_nn), fun V x y => ?_⟩
  rw [T_dir_apply]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib]
  calc |∑ i : Fin (n + 1), (u i * A_C_op i (maskZero h (P_word i V)) x -
          u i * A_C_op i (maskZero h (P_word i V)) y)|
      ≤ ∑ i : Fin (n + 1), |u i * (A_C_op i (maskZero h (P_word i V)) x -
          A_C_op i (maskZero h (P_word i V)) y)| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        rw [mul_sub]
    _ ≤ ∑ i : Fin (n + 1), u i * ((‖h‖ + L) * l1Dist x.1 y.1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hu i)]
        refine mul_le_mul_of_nonneg_left ?_ (hu i)
        have hmask_lip : ∀ a b : simplex (n + 1),
            |maskZero h (P_word i V) a - maskZero h (P_word i V) b| ≤ L * l1Dist a.1 b.1 := by
          intro a b; unfold maskZero; split_ifs
          · simp [mul_nonneg hL_nn (l1Dist_nonneg a.1 b.1)]
          · exact hLip _ a b
        have hAi := A_C_op_lipschitz i hL_nn hmask_lip x y
        have hmn := maskZero_norm_le h (P_word i V)
        exact le_trans hAi (mul_le_mul_of_nonneg_right (add_le_add hmn le_rfl) (l1Dist_nonneg x.1 y.1))
    _ = (∑ i : Fin (n + 1), u i) * (‖h‖ + L) * l1Dist x.1 y.1 := by
        rw [← Finset.sum_mul]; ring

/-- Auxiliary Lipschitz Lemma on `DirSpace` (Paper I §4 Step 5(iii) generalized to `T_dir`):
if `M_var u • h - T_dir u (m + 1) h = q` and `q` is globally `ℓ¹`-Lipschitz on `Δ_{n+2}`,
then `h` is globally `ℓ¹`-Lipschitz on `Δ_{n+2}`. -/
lemma T_dir_sol_lipschitz {n m N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {h q : DirSpace (n + 2) (m + 1)}
    (heq : M_var u • h - T_dir u (m + 1) h = q)
    (hq_lip : ∃ Lq : ℝ, 0 ≤ Lq ∧ ∀ V x y, |q V x - q V y| ≤ Lq * l1Dist x.1 y.1) :
    ∃ Lh : ℝ, 0 ≤ Lh ∧ ∀ V x y, |h V x - h V y| ≤ Lh * l1Dist x.1 y.1 := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  -- Expand `(M_var u)^N • h = (T_dir u (m + 1))^N h + Q_N` where `Q_N = P q` is Lipschitz
  set T := T_dir u (m + 1)
  set P : DirSpace (n + 2) (m + 1) →L[ℝ] DirSpace (n + 2) (m + 1) :=
    ∑ s ∈ Finset.range N, ((M_var u) ^ (N - 1 - s)) • (T ^ s)
  have hpow_eq : (M_var u) ^ N • h - (T ^ N) h = P q := by
    have h1 := geom_sum_mul_sub_clm T (M_var u) N hN1
    have hpt := congrArg (fun L : DirSpace (n + 2) (m + 1) →L[ℝ] DirSpace (n + 2) (m + 1) => L h) h1
    simp only [mul_apply_eq_comp, sub_apply, smul_apply,
      ContinuousLinearMap.id_apply] at hpt
    rw [heq] at hpt
    exact hpt.symm
  -- Show `P q` is Lipschitz by induction on `s`
  have hT_pow_lip : ∀ s : ℕ, ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ V x y, |((T ^ s) q) V x - ((T ^ s) q) V y| ≤ Ls * l1Dist x.1 y.1 := by
    intro s
    induction s with
    | zero => simpa [ContinuousLinearMap.one_def] using hq_lip
    | succ s ih =>
      have hrew : (T ^ (s + 1)) q = T ((T ^ s) q) := by
        rw [pow_succ', mul_apply_eq_comp]
      rw [hrew]
      exact T_dir_preserves_lipschitz hu_nn ih
  choose Ls hLs_nn hLs_bd using hT_pow_lip
  set LQ : ℝ := ∑ s ∈ Finset.range N, (M_var u) ^ (N - 1 - s) * Ls s
  have hLQ_nn : 0 ≤ LQ := Finset.sum_nonneg fun s _ => mul_nonneg (pow_nonneg (le_of_lt hlam_pos) _) (hLs_nn s)
  have hP_lip : ∀ V x y, |P q V x - P q V y| ≤ LQ * l1Dist x.1 y.1 := by
    intro V x y
    simp only [P, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    calc |∑ s ∈ Finset.range N, ((M_var u) ^ (N - 1 - s) * (T ^ s) q V x - (M_var u) ^ (N - 1 - s) * (T ^ s) q V y)|
        ≤ ∑ s ∈ Finset.range N, |(M_var u) ^ (N - 1 - s) * ((T ^ s) q V x - (T ^ s) q V y)| := by
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun s _ => ?_)
          rw [mul_sub]
      _ ≤ ∑ s ∈ Finset.range N, (M_var u) ^ (N - 1 - s) * (Ls s * l1Dist x.1 y.1) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hlam_pos) _)]
          exact mul_le_mul_of_nonneg_left (hLs_bd s V x y) (pow_nonneg (le_of_lt hlam_pos) _)
      _ = LQ * l1Dist x.1 y.1 := by
          unfold LQ; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
  -- Modulus-of-continuity contraction using `wordOp_C_sub_le`
  set U : ℝ := ∑ i : Fin (n + 2), u i
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun i _ => hu_nn i
  set Cnum : ℝ := ‖h‖ * (N : ℝ) * U ^ N + LQ
  have hCnum_nn : 0 ≤ Cnum := add_nonneg (mul_nonneg (mul_nonneg (norm_nonneg h) (Nat.cast_nonneg N)) (pow_nonneg hU_nn N)) hLQ_nn
  have hden_pos : 0 < (M_var u) ^ N - ‖R_C u N‖ := sub_pos.mpr hR_lt
  refine ⟨Cnum / ((M_var u) ^ N - ‖R_C u N‖), div_nonneg hCnum_nn (le_of_lt hden_pos), fun V₀ x₀ y₀ => ?_⟩
  set d : ℝ := l1Dist x₀.1 y₀.1
  have hd_nn : 0 ≤ d := l1Dist_nonneg x₀.1 y₀.1
  let S : Set ℝ := {r | ∃ (V : Fin (m + 1) → DirIdx (n + 2)) (x y : simplex (n + 2)),
    l1Dist x.1 y.1 ≤ d ∧ r = |h V x - h V y|}
  have hS_ne : S.Nonempty := ⟨|h V₀ x₀ - h V₀ y₀|, V₀, x₀, y₀, le_rfl, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨2 * ‖h‖, ?_⟩
    rintro r ⟨V, x, y, _, rfl⟩
    have hx := le_trans (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (h V) x) (norm_le_pi_norm h V)
    have hy := le_trans (by simpa only [Real.norm_eq_abs] using BoundedContinuousFunction.norm_coe_le_norm (h V) y) (norm_le_pi_norm h V)
    calc |h V x - h V y| ≤ |h V x| + |h V y| := abs_sub _ _
      _ ≤ ‖h‖ + ‖h‖ := add_le_add hx hy
      _ = 2 * ‖h‖ := by ring
  set ω : ℝ := sSup S
  have hω_nn : 0 ≤ ω := le_trans (abs_nonneg _) (le_csSup hS_bdd ⟨V₀, x₀, y₀, le_rfl, rfl⟩)
  have hω_bd : ∀ V x y, l1Dist x.1 y.1 ≤ d → |h V x - h V y| ≤ ω := fun V x y hxy =>
    le_csSup hS_bdd ⟨V, x, y, hxy, rfl⟩
  have hstep : ∀ V x y, l1Dist x.1 y.1 ≤ d →
      (M_var u) ^ N * |h V x - h V y| ≤ ‖R_C u N‖ * ω + Cnum * d := by
    intro V x y hxy
    have hptx := congrArg (fun F : DirSpace (n + 2) (m + 1) => F V x) hpow_eq
    have hpty := congrArg (fun F : DirSpace (n + 2) (m + 1) => F V y) hpow_eq
    simp only [Pi.sub_apply, Pi.smul_apply, FunLike.coe_sub, FunLike.coe_smul, smul_eq_mul] at hptx hpty
    have hdiff_h : (M_var u) ^ N * (h V x - h V y) = ((T ^ N) h V x - (T ^ N) h V y) + (P q V x - P q V y) := by
      linarith
    have hT_diff : |(T ^ N) h V x - (T ^ N) h V y| ≤ ‖R_C u N‖ * ω + ‖h‖ * (N : ℝ) * U ^ N * d := by
      change |((T_dir u (m + 1)) ^ N) h V x - ((T_dir u (m + 1)) ^ N) h V y| ≤ _
      rw [T_dir_pow_apply u hN1 h V]
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.sum_sub_distrib]
      have hsum_bd : |∑ w : Word (n + 1) N,
            (wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) x -
              wordWeight u w * wordOp_C w (maskZero h (P_word_fold w V)) y)| ≤
          ∑ w : Word (n + 1) N,
            (if ¬ IsCompleteWord w then wordWeight u w * (‖h‖ * (N : ℝ) * d + ω * wordOp_C w (oneC (n + 2)) x) else 0) := by
        calc |∑ w : Word (n + 1) N, _|
            ≤ ∑ w : Word (n + 1) N, |wordWeight u w * (wordOp_C w (maskZero h (P_word_fold w V)) x -
                wordOp_C w (maskZero h (P_word_fold w V)) y)| := by
              refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun w _ => ?_)
              rw [mul_sub]
          _ ≤ ∑ w : Word (n + 1) N, _ := by
              refine Finset.sum_le_sum fun w _ => ?_
              by_cases hc : IsCompleteWord w
              · have hz := complete_word_P_word_fold_zero hc V
                rw [maskZero_of_zero h hz, map_zero]
                simp [hc]
              · simp only [hc, not_false_eq_true, ↓reduceIte]
                rw [abs_mul, abs_of_nonneg (wordWeight_nonneg hu_nn w)]
                refine mul_le_mul_of_nonneg_left ?_ (wordWeight_nonneg hu_nn w)
                have hmask_ω : ∀ a b : simplex (n + 2), l1Dist a.1 b.1 ≤ d →
                    |maskZero h (P_word_fold w V) a - maskZero h (P_word_fold w V) b| ≤ ω := by
                  intro a b hab; unfold maskZero; split_ifs
                  · simpa using hω_nn
                  · exact hω_bd _ a b hab
                have hw_le := wordOp_C_sub_le w (maskZero h (P_word_fold w V)) hxy hω_nn hmask_ω
                simp only [hc, ↓reduceIte] at hw_le
                have h1 : ‖maskZero h (P_word_fold w V)‖ * (N : ℝ) * l1Dist x.1 y.1 ≤ ‖h‖ * (N : ℝ) * d :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (maskZero_norm_le h _) (Nat.cast_nonneg N))
                    hxy (l1Dist_nonneg x.1 y.1) (mul_nonneg (norm_nonneg h) (Nat.cast_nonneg N))
                linarith
      have hsplit_sum : ∑ w : Word (n + 1) N,
            (if ¬ IsCompleteWord w then wordWeight u w * (‖h‖ * (N : ℝ) * d + ω * wordOp_C w (oneC (n + 2)) x) else 0) ≤
          (∑ w : Word (n + 1) N, wordWeight u w) * (‖h‖ * (N : ℝ) * d) +
            ω * R_C u N (oneC (n + 2)) x := by
        have hrew : ∑ w : Word (n + 1) N,
              (if ¬ IsCompleteWord w then wordWeight u w * (‖h‖ * (N : ℝ) * d + ω * wordOp_C w (oneC (n + 2)) x) else 0) =
            (∑ w : Word (n + 1) N, if ¬ IsCompleteWord w then wordWeight u w * (‖h‖ * (N : ℝ) * d) else 0) +
            (∑ w : Word (n + 1) N, if ¬ IsCompleteWord w then wordWeight u w * (ω * wordOp_C w (oneC (n + 2)) x) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          split_ifs <;> ring
        rw [hrew]
        refine add_le_add ?_ ?_
        · rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · exact mul_nonneg (wordWeight_nonneg hu_nn w) (mul_nonneg (mul_nonneg (norm_nonneg h) (Nat.cast_nonneg N)) hd_nn)
          · exact le_rfl
        · simp only [R_C, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          rw [Finset.mul_sum, Finset.sum_filter]
          refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
          split_ifs <;> ring
      have hwt_sum : ∑ w : Word (n + 1) N, wordWeight u w = U ^ N := by
        unfold wordWeight U
        exact (Fintype.sum_pow u N).symm
      have hR_one : R_C u N (oneC (n + 2)) x ≤ ‖R_C u N‖ := by
        have hone_norm : ‖oneC (n + 2)‖ ≤ 1 := by
          rw [BoundedContinuousFunction.norm_le zero_le_one]
          intro z; simp [oneC_apply]
        calc R_C u N (oneC (n + 2)) x ≤ |R_C u N (oneC (n + 2)) x| := le_abs_self _
          _ ≤ ‖R_C u N (oneC (n + 2))‖ := by
              simpa only [Real.norm_eq_abs] using
                BoundedContinuousFunction.norm_coe_le_norm (R_C u N (oneC (n + 2))) x
          _ ≤ ‖R_C u N‖ * ‖oneC (n + 2)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖R_C u N‖ * 1 := mul_le_mul_of_nonneg_left hone_norm (norm_nonneg (R_C u N))
          _ = ‖R_C u N‖ := mul_one _
      have h3 : ω * R_C u N (oneC (n + 2)) x ≤ ‖R_C u N‖ * ω := by
        rw [mul_comm (‖R_C u N‖) ω]; exact mul_le_mul_of_nonneg_left hR_one hω_nn
      rw [hwt_sum] at hsplit_sum
      linarith
    have hP_diff : |P q V x - P q V y| ≤ LQ * d :=
      le_trans (hP_lip V x y) (mul_le_mul_of_nonneg_left hxy hLQ_nn)
    calc (M_var u) ^ N * |h V x - h V y|
        = |(M_var u) ^ N * (h V x - h V y)| := by rw [abs_mul, abs_of_pos (pow_pos hlam_pos N)]
      _ = |((T ^ N) h V x - (T ^ N) h V y) + (P q V x - P q V y)| := by rw [hdiff_h]
      _ ≤ |(T ^ N) h V x - (T ^ N) h V y| + |P q V x - P q V y| := abs_add_le _ _
      _ ≤ ‖R_C u N‖ * ω + Cnum * d := by unfold Cnum; linarith
  have hω_le : (M_var u) ^ N * ω ≤ ‖R_C u N‖ * ω + Cnum * d := by
    have hle_div : ω ≤ (‖R_C u N‖ * ω + Cnum * d) / (M_var u) ^ N := by
      refine csSup_le hS_ne ?_
      rintro r ⟨V, x, y, hxy, rfl⟩
      rw [le_div_iff₀ (pow_pos hlam_pos N), mul_comm]
      exact hstep V x y hxy
    rwa [le_div_iff₀ (pow_pos hlam_pos N), mul_comm] at hle_div
  have hω_final : ω ≤ (Cnum / ((M_var u) ^ N - ‖R_C u N‖)) * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
    linarith
  exact le_trans (hω_bd V₀ x₀ y₀ le_rfl) hω_final

/-! ## Section 5: Unified Inductive Bootstrap `m → m + 1` and `C^∞(Δ_k^\circ)` -/

/-- Transformed `(m)`-tuple obtained by deleting slot `q` from `V : Fin (m + 1) → DirIdx k`,
applying `P_dir i` to indices `< q` and `B_dir i` to indices `> q` (Paper I eq. (4.3)). -/
def W_dir {k m : ℕ} (i : Fin k) (q : Fin (m + 1)) (V : Fin (m + 1) → DirIdx k) : Fin m → DirIdx k :=
  fun r => if r.1 < q.1 then P_dir i (V r.castSucc) else B_dir i (V r.succ)

/-- Right-hand side `q^{(m+1)}` of the iterated directional Leibniz system (Paper I §4 Step 6(ii)–(iii)). -/
noncomputable def q_dir {n : ℕ} (u : Fin (n + 2) → ℝ) (m : ℕ) (prev : DirSpace (n + 2) m) :
    DirSpace (n + 2) (m + 1) :=
  fun V =>
    if IsZeroWord V then 0
    else -(∑ i : Fin (n + 2), u i •
      ∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V)))

/-- Recursive construction of all iterated directional derivatives `D_V gC` for every order `m ≥ 0`
using the `m`-independent contraction power `N`. -/
noncomputable def iterDir {n : ℕ} (u : Fin (n + 2) → ℝ) (N : ℕ) (gC : CSimplex (n + 2)) :
    ∀ m : ℕ, DirSpace (n + 2) m
  | 0 => fun _ => gC
  | m + 1 => neumannResolvent (T_dir u (m + 1)) (M_var u) N (q_dir u m (iterDir u N gC m))

/-- Every `m ≥ 1` obeys the exact iterated directional Leibniz equation `(λ I - T_dir) F_m = q_dir`. -/
lemma iterDir_eq {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2)) (m : ℕ) :
    M_var u • iterDir u N gC (m + 1) - T_dir u (m + 1) (iterDir u N gC (m + 1)) =
      q_dir u m (iterDir u N gC m) := by
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  have hTN : ‖(T_dir u (m + 1)) ^ N‖ < (M_var u) ^ N :=
    lt_of_le_of_lt (T_dir_pow_opNorm_le_R_C (fun i => le_of_lt (hu i)) hN1) hR_lt
  exact neumannResolvent_right_inv hN1 hlam_pos hTN (q_dir u m (iterDir u N gC m))

/-- `iterDir` vanishes on every zero-direction word `V` for all `m`. -/
lemma iterDir_zero_word {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2)) :
    ∀ (m : ℕ) (V : Fin m → DirIdx (n + 2)), IsZeroWord V → iterDir u N gC m V = 0
  | 0, V, ⟨r, _⟩ => Fin.elim0 r
  | m + 1, V, hV => by
      have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
        (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
      have heq := congrFun (iterDir_eq hu hN1 hR_lt gC m) V
      simp only [Pi.sub_apply, Pi.smul_apply] at heq
      rw [T_dir_zero_word u _ hV, sub_zero] at heq
      have hq0 : q_dir u m (iterDir u N gC m) V = 0 := by simp [q_dir, hV]
      rw [hq0] at heq
      exact (smul_eq_zero.mp heq).resolve_left (ne_of_gt hlam_pos)

lemma maskZero_iterDir {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2))
    (m : ℕ) (V : Fin m → DirIdx (n + 2)) :
    maskZero (iterDir u N gC m) V = iterDir u N gC m V := by
  unfold maskZero
  split_ifs with hV
  · exact (iterDir_zero_word hu hN1 hR_lt gC m V hV).symm
  · rfl

/-- `q_dir` written without the outer `if IsZeroWord V` guard (since `s_dir` and `maskZero` already
annihilate zero words). -/
lemma q_dir_eq_sum {n : ℕ} (u : Fin (n + 2) → ℝ) (m : ℕ) (prev : DirSpace (n + 2) m)
    (V : Fin (m + 1) → DirIdx (n + 2)) :
    q_dir u m prev V = -(∑ i : Fin (n + 2), u i •
      ∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V))) := by
  unfold q_dir
  split_ifs with hV
  · symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hinner : ∑ q : Fin (m + 1), s_dir i (V q) • compB i (maskZero prev (W_dir i q V)) = 0 := by
      refine Finset.sum_eq_zero fun q _ => ?_
      obtain ⟨r, hr⟩ := hV
      by_cases hrq : r = q
      · subst hrq; rw [s_dir_zero_of_zero i hr, zero_smul]
      · have hW0 : IsZeroWord (W_dir i q V) := by
          rcases lt_or_gt_of_ne hrq with hlt | hgt
          · refine ⟨⟨r.1, by omega⟩, ?_⟩
            unfold W_dir
            have hlt' : r.1 < q.1 := hlt
            simp only [hlt', ↓reduceIte]
            have hcast : (⟨r.1, by omega⟩ : Fin m).castSucc = r := Fin.ext rfl
            rw [hcast]; exact P_dir_zero_of_zero i hr
          · refine ⟨⟨r.1 - 1, by omega⟩, ?_⟩
            unfold W_dir
            have hnotlt : ¬ (r.1 - 1 < q.1) := by omega
            simp only [hnotlt, ↓reduceIte]
            have hsucc : (⟨r.1 - 1, by omega⟩ : Fin m).succ = r := Fin.ext (by simp; omega)
            rw [hsucc]; exact B_dir_zero_of_zero i hr
        rw [maskZero_of_zero prev hW0, map_zero, smul_zero]
    rw [hinner, smul_zero]
  · rfl

private lemma smul_sub_csimplex {k : ℕ} (r : ℝ) (a b : CSimplex k) :
    r • a - r • b = r • (a - b) :=
  (smul_sub r a b).symm

private lemma sub_smul_csimplex {k : ℕ} (r₁ r₂ : ℝ) (a : CSimplex k) :
    r₁ • a - r₂ • a = (r₁ - r₂) • a :=
  (sub_smul r₁ r₂ a).symm

/-- Pure algebraic additivity of `iterDir` in its last direction slot:
`F_{m+1}(V, (a, b)) = F_{m+1}(V, (a, 0)) - F_{m+1}(V, (b, 0))` for all `m ≥ 0`. -/
lemma iterDir_last_additive {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N) (gC : CSimplex (n + 2)) :
    ∀ (m : ℕ) (V : Fin m → DirIdx (n + 2)) (a b : Fin (n + 3)),
      iterDir u N gC (m + 1) (Fin.snoc V (a, b)) =
        iterDir u N gC (m + 1) (Fin.snoc V (a, 0)) - iterDir u N gC (m + 1) (Fin.snoc V (b, 0)) := by
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  intro m
  induction m with
  | zero =>
    -- At `m = 0`, form the difference function `H(W) := F_1(W) - (F_1(W 0.1, 0) - F_1(W 0.2, 0))` and prove `(λI - T) H = 0`!
    let H : DirSpace (n + 2) 1 := fun W =>
      iterDir u N gC 1 W - (iterDir u N gC 1 (fun _ => ((W 0).1, 0)) - iterDir u N gC 1 (fun _ => ((W 0).2, 0)))
    have hH_zero : M_var u • H - T_dir u 1 H = 0 := by
      ext W x
      have h1 := congrFun (iterDir_eq hu hN1 hR_lt gC 0) W
      have h2 := congrFun (iterDir_eq hu hN1 hR_lt gC 0) (fun _ => ((W 0).1, 0))
      have h3 := congrFun (iterDir_eq hu hN1 hR_lt gC 0) (fun _ => ((W 0).2, 0))
      -- Compare `q_dir` and `T_dir` term by term!
      have hq_add : q_dir u 0 (iterDir u N gC 0) W =
          q_dir u 0 (iterDir u N gC 0) (fun _ => ((W 0).1, 0)) -
          q_dir u 0 (iterDir u N gC 0) (fun _ => ((W 0).2, 0)) := by
        rw [q_dir_eq_sum, q_dir_eq_sum, q_dir_eq_sum]
        have hsum1 : ∀ (f : Fin 1 → CSimplex (n + 2)), (∑ q : Fin (0 + 1), f q) = f 0 := fun f => Fin.sum_univ_one f
        simp_rw [hsum1]
        have hW_eq : ∀ (i : Fin (n + 2)) (U : Fin 1 → DirIdx (n + 2)),
            maskZero (iterDir u N gC 0) (W_dir i 0 U) = gC := fun i U => by
          rw [maskZero_iterDir hu hN1 hR_lt gC 0]; rfl
        simp_rw [hW_eq]
        rw [neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub_csimplex, sub_smul_csimplex, ← s_dir_split i (W 0).1 (W 0).2]
      have hT_H : T_dir u 1 H W =
          T_dir u 1 (iterDir u N gC 1) W -
          (T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).1, 0)) -
           T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).2, 0))) := by
        rw [T_dir_apply, T_dir_apply, T_dir_apply, T_dir_apply]
        simp_rw [maskZero_iterDir hu hN1 hR_lt gC 1]
        have hmask_H : ∀ (i : Fin (n + 2)),
            maskZero H (P_word i W) =
              iterDir u N gC 1 (P_word i W) -
              (iterDir u N gC 1 (P_word i (fun _ => ((W 0).1, 0))) -
               iterDir u N gC 1 (P_word i (fun _ => ((W 0).2, 0)))) := by
          intro i
          have hP1 : (fun _ : Fin 1 => ((P_word i W 0).1, (0 : Fin (n + 3)))) =
              P_word i (fun _ => ((W 0).1, 0)) := by
            funext r; simp [P_word, P_dir, piIdx, (Fin.succ_ne_zero i).symm]
          have hP2 : (fun _ : Fin 1 => ((P_word i W 0).2, (0 : Fin (n + 3)))) =
              P_word i (fun _ => ((W 0).2, 0)) := by
            funext r; simp [P_word, P_dir, piIdx, (Fin.succ_ne_zero i).symm]
          by_cases hZ : IsZeroWord (P_word i W)
          · rw [maskZero_of_zero H hZ, iterDir_zero_word hu hN1 hR_lt gC 1 _ hZ]
            obtain ⟨r, hr⟩ := hZ
            have hr0 : r = 0 := Subsingleton.elim r 0
            subst hr0
            unfold IsZeroDir at hr
            have heq12 : P_word (m := 1) i (fun _ => ((W 0).1, 0)) = P_word (m := 1) i (fun _ => ((W 0).2, 0)) := by
              rw [← hP1, ← hP2, hr]
            rw [heq12, sub_self, sub_zero]
          · rw [maskZero_of_not H hZ]
            dsimp only [H]
            rw [hP1, hP2]
        simp_rw [hmask_H, map_sub, smul_sub, Finset.sum_sub_distrib]
      have hcomb : M_var u • H W - T_dir u 1 H W = 0 := by
        dsimp only [H]
        rw [smul_sub, smul_sub, hT_H]
        simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2 h3
        have hstep : M_var u • iterDir u N gC 1 W -
            (M_var u • iterDir u N gC 1 (fun _ => ((W 0).1, 0)) - M_var u • iterDir u N gC 1 (fun _ => ((W 0).2, 0))) -
            (T_dir u 1 (iterDir u N gC 1) W -
              (T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).1, 0)) -
               T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).2, 0)))) =
            (M_var u • iterDir u N gC 1 W - T_dir u 1 (iterDir u N gC 1) W) -
            ((M_var u • iterDir u N gC 1 (fun _ => ((W 0).1, 0)) - T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).1, 0))) -
             (M_var u • iterDir u N gC 1 (fun _ => ((W 0).2, 0)) - T_dir u 1 (iterDir u N gC 1) (fun _ => ((W 0).2, 0)))) := by abel
        rw [hstep, h1, h2, h3, hq_add, sub_self]
      have hpt := congrArg (fun f : CSimplex (n + 2) => f x) hcomb
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, FunLike.coe_zero] using hpt
    have hTN : ‖(T_dir u 1) ^ N‖ < (M_var u) ^ N :=
      lt_of_le_of_lt (T_dir_pow_opNorm_le_R_C (fun i => le_of_lt (hu i)) hN1) hR_lt
    have hH0 : H = 0 := by
      have hinv := neumannResolvent_left_inv hN1 hlam_pos hTN H
      rw [hH_zero, map_zero] at hinv; exact hinv.symm
    intro V a b
    have hpt := congrFun hH0 (Fin.snoc V (a, b))
    have hsnoc_eq : ∀ d : DirIdx (n + 2), Fin.snoc V d = fun _ : Fin 1 => d := fun d => by
      funext r; fin_cases r; exact Fin.snoc_last (α := fun _ => DirIdx (n + 2)) d V
    have h0 : Fin.snoc (α := fun _ => DirIdx (n + 2)) V (a, b) 0 = (a, b) :=
      Fin.snoc_last (α := fun _ => DirIdx (n + 2)) (a, b) V
    dsimp only [H] at hpt
    rw [h0, Pi.zero_apply, sub_eq_zero, ← hsnoc_eq (a, 0), ← hsnoc_eq (b, 0)] at hpt
    exact hpt
  | succ m ih =>
    -- General inductive step `m + 1 → m + 2`: define `H(W)` as the additivity defect in the last slot!
    let splitL : (Fin (m + 2) → DirIdx (n + 2)) → (Fin (m + 2) → DirIdx (n + 2)) :=
      fun W => Fin.snoc (Fin.init W) ((W (Fin.last (m + 1))).1, 0)
    let splitR : (Fin (m + 2) → DirIdx (n + 2)) → (Fin (m + 2) → DirIdx (n + 2)) :=
      fun W => Fin.snoc (Fin.init W) ((W (Fin.last (m + 1))).2, 0)
    let H : DirSpace (n + 2) (m + 2) := fun W =>
      iterDir u N gC (m + 2) W - (iterDir u N gC (m + 2) (splitL W) - iterDir u N gC (m + 2) (splitR W))
    have hH_zero : M_var u • H - T_dir u (m + 2) H = 0 := by
      ext W x
      have h1 := congrFun (iterDir_eq hu hN1 hR_lt gC (m + 1)) W
      have h2 := congrFun (iterDir_eq hu hN1 hR_lt gC (m + 1)) (splitL W)
      have h3 := congrFun (iterDir_eq hu hN1 hR_lt gC (m + 1)) (splitR W)
      have hq_add : q_dir u (m + 1) (iterDir u N gC (m + 1)) W =
          q_dir u (m + 1) (iterDir u N gC (m + 1)) (splitL W) -
          q_dir u (m + 1) (iterDir u N gC (m + 1)) (splitR W) := by
        rw [q_dir_eq_sum, q_dir_eq_sum, q_dir_eq_sum]
        simp_rw [maskZero_iterDir hu hN1 hR_lt gC (m + 1)]
        rw [neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_sub_csimplex, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun q _ => ?_
        refine Fin.lastCases ?_ ?_ q
        · -- `q = Fin.last (m + 1)`: `W_dir` only depends on `Fin.init W`, and `s_dir` splits!
          have hWL : W_dir i (Fin.last (m + 1)) (splitL W) = W_dir i (Fin.last (m + 1)) W := by
            funext r; unfold W_dir
            have hlt : r.1 < (Fin.last (m + 1)).1 := r.2
            simp only [hlt, ↓reduceIte, splitL, Fin.snoc_castSucc, Fin.init]
          have hWR : W_dir i (Fin.last (m + 1)) (splitR W) = W_dir i (Fin.last (m + 1)) W := by
            funext r; unfold W_dir
            have hlt : r.1 < (Fin.last (m + 1)).1 := r.2
            simp only [hlt, ↓reduceIte, splitR, Fin.snoc_castSucc, Fin.init]
          have hvL : splitL W (Fin.last (m + 1)) = ((W (Fin.last (m + 1))).1, 0) := by
            simp [splitL]
          have hvR : splitR W (Fin.last (m + 1)) = ((W (Fin.last (m + 1))).2, 0) := by
            simp [splitR]
          rw [hWL, hWR, hvL, hvR, sub_smul_csimplex, ← s_dir_split i (W (Fin.last (m + 1))).1 (W (Fin.last (m + 1))).2]
        · -- `q = q'.castSucc`: `V q` is unchanged, and `W_dir i q` splits in its last slot via `ih`!
          intro q'
          have hvL : splitL W q'.castSucc = W q'.castSucc := by simp [splitL, Fin.init]
          have hvR : splitR W q'.castSucc = W q'.castSucc := by simp [splitR, Fin.init]
          rw [hvL, hvR, smul_sub_csimplex, ← map_sub]
          congr 2
          -- Express `W_dir i q'.castSucc` as `Fin.snoc (Fin.init ...) (B_dir i (last))`
          let baseW : Fin m → DirIdx (n + 2) := Fin.init (W_dir i q'.castSucc W)
          have hW_snoc : ∀ (U : Fin (m + 2) → DirIdx (n + 2)),
              Fin.init U = Fin.init W →
              W_dir i q'.castSucc U = Fin.snoc baseW (B_dir i (U (Fin.last (m + 1)))) := by
            intro U hU
            funext r
            refine Fin.lastCases ?_ ?_ r
            · simp only [Fin.snoc_last, W_dir]
              have hnotlt : ¬ ((Fin.last m).1 < q'.castSucc.1) := by
                have := q'.2; simp; omega
              simp only [hnotlt, ↓reduceIte, Fin.succ_last]
            · intro r'
              simp only [Fin.snoc_castSucc, baseW, Fin.init, W_dir]
              have h1 : U r'.castSucc.castSucc = W r'.castSucc.castSucc :=
                congrFun hU r'.castSucc
              have h2 : U r'.castSucc.succ = W r'.castSucc.succ := by
                have hs : r'.castSucc.succ = r'.succ.castSucc := Fin.castSucc_succ r' |>.symm
                rw [hs]; exact congrFun hU r'.succ
              rw [h1, h2]
          have hW0 := hW_snoc W rfl
          have hWL := hW_snoc (splitL W) (by funext r; simp [splitL, Fin.init])
          have hWR := hW_snoc (splitR W) (by funext r; simp [splitR, Fin.init])
          have hlastL : splitL W (Fin.last (m + 1)) = ((W (Fin.last (m + 1))).1, 0) := by simp [splitL]
          have hlastR : splitR W (Fin.last (m + 1)) = ((W (Fin.last (m + 1))).2, 0) := by simp [splitR]
          rw [hW0, hWL, hWR, hlastL, hlastR]
          simp only [B_dir, show betaIdx i (0 : Fin (n + 3)) = i.succ by simp [betaIdx]]
          rw [ih baseW (betaIdx i (W (Fin.last (m + 1))).1) (betaIdx i (W (Fin.last (m + 1))).2),
            ih baseW (betaIdx i (W (Fin.last (m + 1))).1) i.succ,
            ih baseW (betaIdx i (W (Fin.last (m + 1))).2) i.succ]
          abel
      have hT_H : T_dir u (m + 2) H W =
          T_dir u (m + 2) (iterDir u N gC (m + 2)) W -
          (T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitL W) -
           T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitR W)) := by
        rw [T_dir_apply, T_dir_apply, T_dir_apply, T_dir_apply]
        simp_rw [maskZero_iterDir hu hN1 hR_lt gC (m + 2)]
        have hmask_H : ∀ i : Fin (n + 2),
            maskZero H (P_word i W) =
              iterDir u N gC (m + 2) (P_word i W) -
              (iterDir u N gC (m + 2) (P_word i (splitL W)) -
               iterDir u N gC (m + 2) (P_word i (splitR W))) := by
          intro i
          have hPL : splitL (P_word i W) = P_word i (splitL W) := by
            funext r; refine Fin.lastCases ?_ ?_ r
            · simp [splitL, P_word, P_dir, piIdx, (Fin.succ_ne_zero i).symm]
            · intro r'; simp [splitL, P_word, Fin.init]
          have hPR : splitR (P_word i W) = P_word i (splitR W) := by
            funext r; refine Fin.lastCases ?_ ?_ r
            · simp [splitR, P_word, P_dir, piIdx, (Fin.succ_ne_zero i).symm]
            · intro r'; simp [splitR, P_word, Fin.init]
          by_cases hZ : IsZeroWord (P_word i W)
          · rw [maskZero_of_zero H hZ, iterDir_zero_word hu hN1 hR_lt gC (m + 2) _ hZ]
            obtain ⟨r, hr⟩ := hZ
            refine Fin.lastCases ?_ ?_ r hr
            · intro hlast
              unfold IsZeroDir at hlast
              have h12 : P_word i (splitL W) = P_word i (splitR W) := by
                rw [← hPL, ← hPR]; unfold splitL splitR; rw [hlast]
              rw [h12, sub_self, sub_zero]
            · intro r' hr'
              have hZL : IsZeroWord (P_word i (splitL W)) := by
                refine ⟨r'.castSucc, ?_⟩; rw [← hPL]; simpa [splitL, Fin.init] using hr'
              have hZR : IsZeroWord (P_word i (splitR W)) := by
                refine ⟨r'.castSucc, ?_⟩; rw [← hPR]; simpa [splitR, Fin.init] using hr'
              rw [iterDir_zero_word hu hN1 hR_lt gC (m + 2) _ hZL,
                iterDir_zero_word hu hN1 hR_lt gC (m + 2) _ hZR, sub_self, sub_zero]
          · rw [maskZero_of_not H hZ]; dsimp only [H]; rw [hPL, hPR]
        simp_rw [hmask_H, map_sub, smul_sub, Finset.sum_sub_distrib]
      have hcomb : M_var u • H W - T_dir u (m + 2) H W = 0 := by
        dsimp only [H]
        rw [smul_sub, smul_sub, hT_H]
        simp only [Pi.sub_apply, Pi.smul_apply] at h1 h2 h3
        have hstep : M_var u • iterDir u N gC (m + 2) W -
            (M_var u • iterDir u N gC (m + 2) (splitL W) - M_var u • iterDir u N gC (m + 2) (splitR W)) -
            (T_dir u (m + 2) (iterDir u N gC (m + 2)) W -
              (T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitL W) -
               T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitR W))) =
            (M_var u • iterDir u N gC (m + 2) W - T_dir u (m + 2) (iterDir u N gC (m + 2)) W) -
            ((M_var u • iterDir u N gC (m + 2) (splitL W) - T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitL W)) -
             (M_var u • iterDir u N gC (m + 2) (splitR W) - T_dir u (m + 2) (iterDir u N gC (m + 2)) (splitR W))) := by abel
        rw [hstep, h1, h2, h3, hq_add, sub_self]
      have hpt := congrArg (fun f : CSimplex (n + 2) => f x) hcomb
      simpa only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, FunLike.coe_zero] using hpt
    have hTN : ‖(T_dir u (m + 2)) ^ N‖ < (M_var u) ^ N :=
      lt_of_le_of_lt (T_dir_pow_opNorm_le_R_C (fun i => le_of_lt (hu i)) hN1) hR_lt
    have hH0 : H = 0 := by
      have hinv := neumannResolvent_left_inv hN1 hlam_pos hTN H
      rw [hH_zero, map_zero] at hinv; exact hinv.symm
    intro V a b
    have hpt := congrFun hH0 (Fin.snoc V (a, b))
    have hL : splitL (Fin.snoc V (a, b)) = Fin.snoc V (a, 0) := by
      funext r; refine Fin.lastCases ?_ ?_ r <;> simp [splitL, Fin.init]
    have hR : splitR (Fin.snoc V (a, b)) = Fin.snoc V (b, 0) := by
      funext r; refine Fin.lastCases ?_ ?_ r <;> simp [splitR, Fin.init]
    dsimp only [H] at hpt
    rw [hL, hR, Pi.zero_apply, sub_eq_zero] at hpt
    exact hpt

/-- **Unified Inductive Bootstrap (`iterDir_hasSimplexGrad`, Paper I §4 Steps 5–6):**
For every order `m : ℕ` and every direction tuple `V : Fin m → DirIdx (n + 2)`,
`iterDir u N gC m V` satisfies `HasSimplexGrad` with coordinate partials
`fun j => iterDir u N gC (m + 1) (Fin.snoc V (eDir j))`. -/
theorem iterDir_hasSimplexGrad {n N : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i)
    (hN1 : 1 ≤ N) (hR_lt : ‖R_C u N‖ < (M_var u) ^ N)
    {gC : CSimplex (n + 2)} (hg_pos : ∀ x : simplex (n + 2), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 2), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) :
    ∀ (m : ℕ) (V : Fin m → DirIdx (n + 2)),
      HasSimplexGrad (iterDir u N gC m V)
        (fun j : Fin (n + 2) => iterDir u N gC (m + 1) (Fin.snoc V (eDir j))) := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hlam_pos : 0 < M_var u := lt_of_le_of_lt (B_const_nonneg u)
    (lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu))
  intro m
  induction m with
  | zero =>
    obtain ⟨w, _, _, _, hgrad_w, hw_eq, _⟩ := maximizer_C1_and_strict_decrease hu hg_pos hg_eig hg_lip
    -- Show `iterDir u N gC 1 (fun _ => eDir j) = w j` by `neumannResolvent_left_inv`!
    have h1_eq_w : ∀ j : Fin (n + 2), iterDir u N gC 1 (fun _ => eDir j) = w j := by
      -- Build the full candidate `W1 : DirSpace (n + 2) 1` matching `w` on `eDir`
      let W1 : DirSpace (n + 2) 1 := fun U =>
        (Fin.cases (0 : CSimplex (n + 2)) w (U 0).1) - (Fin.cases (0 : CSimplex (n + 2)) w (U 0).2)
      have hW1_eq : M_var u • W1 - T_dir u 1 W1 = q_dir u 0 (iterDir u N gC 0) := by
        -- First check on `(j.succ, 0) = eDir j`, then extend by additivity!
        have hW1_eDir : ∀ j : Fin (n + 2), W1 (fun _ => eDir j) = w j := fun j => by
          simp [W1, eDir]
        have hW1_zero : ∀ U : Fin 1 → DirIdx (n + 2), IsZeroWord U → W1 U = 0 := by
          intro U ⟨r, hr⟩
          have hr0 : r = 0 := Subsingleton.elim r 0
          subst hr0; unfold IsZeroDir at hr; simp [W1, hr]
        have hW1_eDir_eq : ∀ j : Fin (n + 2),
            M_var u • W1 (fun _ => eDir j) - T_dir u 1 W1 (fun _ => eDir j) =
              q_dir u 0 (iterDir u N gC 0) (fun _ => eDir j) := by
          intro j
          rw [hW1_eDir j, T_dir_apply, q_dir_eq_sum]
          have hT_eq : ∑ i : Fin (n + 2), u i • A_C_op i (maskZero W1 (P_word i (fun _ => eDir j))) =
              T_del_C u j (w j) := by
            ext x
            rw [T_del_C_apply_erase]
            simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
            have hsame : P_word (m := 1) j (fun _ => eDir j) = fun _ => (0, 0) := by
              funext r; simp [P_word, P_dir_eDir_same]
            have hZsame : IsZeroWord (P_word (m := 1) j (fun _ => eDir j)) := ⟨0, by rw [hsame]; rfl⟩
            rw [maskZero_of_zero W1 hZsame, map_zero, FunLike.coe_zero, Pi.zero_apply, mul_zero, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
            have hPne : P_word (m := 1) i (fun _ => eDir j) = fun _ => eDir j := by
              funext r; simp [P_word, P_dir_eDir_ne hji]
            have hnotZ : ¬ IsZeroWord (P_word (m := 1) i (fun _ => eDir j)) := by
              rintro ⟨r, hr⟩; rw [hPne] at hr; exact Fin.succ_ne_zero j hr
            rw [maskZero_of_not W1 hnotZ, hPne, hW1_eDir j]
          have hq_eq : -(∑ i : Fin (n + 2), u i • ∑ q : Fin 1,
                s_dir i ((fun _ : Fin 1 => eDir j) q) • compB i (maskZero (iterDir u N gC 0) (W_dir i q (fun _ => eDir j)))) =
              -(∑ i ∈ Finset.univ.erase j, u i • compB i gC) := by
            congr 1
            simp only [Fin.sum_univ_one]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), s_dir_eDir j j]
            simp only [↓reduceIte, zero_smul, smul_zero, zero_add]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
            rw [s_dir_eDir i j, ite_eq_right_iff.mpr (fun h => absurd h hji), one_smul,
              maskZero_iterDir hu hN1 hR_lt gC 0]
            rfl
          rw [hT_eq, hq_eq]
          exact hw_eq j
        -- Now prove for every `U : Fin 1 → DirIdx (n + 2)` by decomposing `(a, b) = (a, 0) - (b, 0)`!
        have hW1_a0 : ∀ a : Fin (n + 3),
            M_var u • W1 (fun _ => (a, 0)) - T_dir u 1 W1 (fun _ => (a, 0)) =
              q_dir u 0 (iterDir u N gC 0) (fun _ => (a, 0)) := fun a =>
          Fin.cases (by
            have hZ : IsZeroWord (fun _ : Fin 1 => ((0 : Fin (n + 3)), 0)) := ⟨0, rfl⟩
            rw [hW1_zero _ hZ, smul_zero, T_dir_zero_word u _ hZ, sub_zero]
            simp [q_dir, hZ])
            (fun j => hW1_eDir_eq j) a
        ext U x
        have hW1_split : W1 U = W1 (fun _ => ((U 0).1, 0)) - W1 (fun _ => ((U 0).2, 0)) := by
          simp [W1]
        have hT_split : T_dir u 1 W1 U =
            T_dir u 1 W1 (fun _ => ((U 0).1, 0)) - T_dir u 1 W1 (fun _ => ((U 0).2, 0)) := by
          rw [T_dir_apply, T_dir_apply, T_dir_apply, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub_csimplex, ← map_sub]
          congr 2
          have hmask : ∀ W : Fin 1 → DirIdx (n + 2), maskZero W1 W = W1 W := fun W => by
            unfold maskZero; split_ifs with hZ
            · exact (hW1_zero W hZ).symm
            · rfl
          rw [hmask, hmask, hmask]
          simp [W1, P_word, P_dir, piIdx, (Fin.succ_ne_zero i).symm]
        have hq_split : q_dir u 0 (iterDir u N gC 0) U =
            q_dir u 0 (iterDir u N gC 0) (fun _ => ((U 0).1, 0)) -
            q_dir u 0 (iterDir u N gC 0) (fun _ => ((U 0).2, 0)) := by
          rw [q_dir_eq_sum, q_dir_eq_sum, q_dir_eq_sum]
          have hsum1 : ∀ (f : Fin 1 → CSimplex (n + 2)), (∑ q : Fin (0 + 1), f q) = f 0 := fun f => Fin.sum_univ_one f
          simp_rw [hsum1]
          have hW_eq : ∀ (i : Fin (n + 2)) (U' : Fin 1 → DirIdx (n + 2)),
              maskZero (iterDir u N gC 0) (W_dir i 0 U') = gC := fun i U' => by
            rw [maskZero_iterDir hu hN1 hR_lt gC 0]; rfl
          simp_rw [hW_eq]
          rw [neg_sub_neg, ← neg_sub, ← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_sub_csimplex, sub_smul_csimplex, ← s_dir_split i (U 0).1 (U 0).2]
        have hcomb : M_var u • W1 U - T_dir u 1 W1 U = q_dir u 0 (iterDir u N gC 0) U := by
          rw [hW1_split, smul_sub, hT_split, hq_split, ← hW1_a0 (U 0).1, ← hW1_a0 (U 0).2]; abel
        exact congrArg (fun f : CSimplex (n + 2) => f x) hcomb
      have hTN : ‖(T_dir u 1) ^ N‖ < (M_var u) ^ N :=
        lt_of_le_of_lt (T_dir_pow_opNorm_le_R_C hu_nn hN1) hR_lt
      have hW1_eq_iter : W1 = iterDir u N gC 1 := by
        have hinv := neumannResolvent_left_inv hN1 hlam_pos hTN W1
        rw [hW1_eq] at hinv; exact hinv.symm
      intro j
      rw [← hW1_eq_iter]; simp [W1, eDir]
    intro V
    have hsnoc : ∀ j : Fin (n + 2), Fin.snoc V (eDir j) = fun _ : Fin 1 => eDir j := fun j => by
      funext r; fin_cases r; exact Fin.snoc_last (α := fun _ => DirIdx (n + 2)) (eDir j) V
    have heq_f : (fun j : Fin (n + 2) => iterDir u N gC 1 (Fin.snoc V (eDir j))) = w := by
      ext j x; rw [hsnoc j, h1_eq_w j]
    rw [heq_f]; exact hgrad_w
  | succ m ih =>
    -- Step `m → m + 1`:
    -- 1. First establish `HasSimplexGrad` for `q_dir u m (iterDir u N gC m) V`, with explicit partial `dq V j`!
    let dq : (Fin (m + 1) → DirIdx (n + 2)) → Fin (n + 2) → CSimplex (n + 2) := fun V j =>
      -(∑ i : Fin (n + 2), u i • ∑ q : Fin (m + 1), s_dir i (V q) •
        compB i (iterDir u N gC (m + 1) (Fin.snoc (W_dir i q V) (B_dir i (eDir j)))))
    have hq_grad : ∀ V : Fin (m + 1) → DirIdx (n + 2),
        HasSimplexGrad (q_dir u m (iterDir u N gC m) V) (dq V) := by
      intro V
      rw [q_dir_eq_sum]
      refine HasSimplexGrad.neg (HasSimplexGrad.sum Finset.univ fun i _ => ?_)
      refine HasSimplexGrad.smul (u i) (HasSimplexGrad.sum Finset.univ fun q _ => ?_)
      refine HasSimplexGrad.smul (s_dir i (V q)) ?_
      rw [maskZero_iterDir hu hN1 hR_lt gC m]
      have hcomp := (ih (W_dir i q V)).comp_bMap i
      -- Identify `(if j = i then 0 else compB i (df j) - compB i (df i))` with `compB i (F_{m+1} (snoc (W_dir) (B_dir i (eDir j))))`!
      have heq_df : (fun j : Fin (n + 2) =>
          if j = i then (0 : CSimplex (n + 2))
          else compB i (iterDir u N gC (m + 1) (Fin.snoc (W_dir i q V) (eDir j))) -
            compB i (iterDir u N gC (m + 1) (Fin.snoc (W_dir i q V) (eDir i)))) =
          fun j => compB i (iterDir u N gC (m + 1) (Fin.snoc (W_dir i q V) (B_dir i (eDir j)))) := by
        ext j x
        by_cases hji : j = i
        · subst hji
          simp only [↓reduceIte, B_dir_eDir_same]
          have hZ : IsZeroWord (Fin.snoc (W_dir j q V) (j.succ, j.succ)) := ⟨Fin.last m, by simp [IsZeroDir]⟩
          rw [iterDir_zero_word hu hN1 hR_lt gC (m + 1) _ hZ, map_zero]
        · simp only [hji, ↓reduceIte, B_dir_eDir_ne hji]
          rw [iterDir_last_additive hu hN1 hR_lt gC m (W_dir i q V) j.succ i.succ, map_sub]
          rfl
      rw [← heq_df]; exact hcomp
    -- 2. Relate `dq V j` to `q_dir u (m + 1) (iterDir u N gC (m + 1)) (Fin.snoc V (eDir j))`!
    have hq_next_split : ∀ (V : Fin (m + 1) → DirIdx (n + 2)) (j : Fin (n + 2)),
        q_dir u (m + 1) (iterDir u N gC (m + 1)) (Fin.snoc V (eDir j)) =
          dq V j - ∑ i ∈ Finset.univ.erase j, u i • compB i (iterDir u N gC (m + 1) (P_word i V)) := by
      intro V j
      rw [q_dir_eq_sum]
      simp_rw [maskZero_iterDir hu hN1 hR_lt gC (m + 1)]
      have hsplit_i : ∀ i : Fin (n + 2),
          ∑ q : Fin (m + 2), s_dir i (Fin.snoc (α := fun _ => DirIdx (n + 2)) V (eDir j) q) •
              compB i (iterDir u N gC (m + 1) (W_dir i q (Fin.snoc V (eDir j)))) =
            (∑ q : Fin (m + 1), s_dir i (V q) •
              compB i (iterDir u N gC (m + 1) (Fin.snoc (W_dir i q V) (B_dir i (eDir j))))) +
            (s_dir i (eDir j) • compB i (iterDir u N gC (m + 1) (P_word i V))) := by
        intro i
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun q _ => ?_
          rw [Fin.snoc_castSucc]
          have hW_eq : W_dir i q.castSucc (Fin.snoc V (eDir j)) = Fin.snoc (W_dir i q V) (B_dir i (eDir j)) := by
            funext r
            refine Fin.lastCases ?_ ?_ r
            · simp only [Fin.snoc_last, W_dir]
              have hnotlt : ¬ ((Fin.last m).1 < q.castSucc.1) := by have := q.2; simp; omega
              simp only [hnotlt, ↓reduceIte, Fin.succ_last, Fin.snoc_last]
            · intro r'
              simp only [Fin.snoc_castSucc, W_dir, Fin.val_castSucc]
              have h2 : Fin.snoc (α := fun _ => DirIdx (n + 2)) V (eDir j) r'.castSucc.succ = V r'.succ := by
                rw [← Fin.castSucc_succ]; exact Fin.snoc_castSucc (α := fun _ => DirIdx (n + 2)) (eDir j) V r'.succ
              rw [h2]
          rw [hW_eq]
        · rw [Fin.snoc_last]
          have hW_last : W_dir i (Fin.last (m + 1)) (Fin.snoc V (eDir j)) = P_word i V := by
            funext r; unfold W_dir P_word
            have hlt : r.1 < (Fin.last (m + 1)).1 := r.2
            simp only [hlt, ↓reduceIte, Fin.snoc_castSucc]
          rw [hW_last]
      simp_rw [hsplit_i, smul_add, Finset.sum_add_distrib]
      rw [neg_add, ← sub_eq_add_neg]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), s_dir_eDir j j]
      simp only [↓reduceIte, zero_smul, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
      rw [s_dir_eDir i j, ite_eq_right_iff.mpr (fun h => absurd h hji), one_smul]
    -- 3. `q_dir u m (iterDir u N gC m)` is globally Lipschitz, hence `iterDir u N gC (m + 1)` is globally Lipschitz!
    have hq_lip : ∃ Lq : ℝ, 0 ≤ Lq ∧ ∀ V x y,
        |q_dir u m (iterDir u N gC m) V x - q_dir u m (iterDir u N gC m) V y| ≤ Lq * l1Dist x.1 y.1 := by
      set Lq : ℝ := ∑ V : Fin (m + 1) → DirIdx (n + 2), ∑ j : Fin (n + 2), ‖dq V j‖
      refine ⟨Lq, Finset.sum_nonneg fun V _ => Finset.sum_nonneg fun j _ => norm_nonneg _, fun V x y => ?_⟩
      have h1 := (hq_grad V).lipschitz x y
      rw [abs_sub_comm] at h1
      have hle : ∑ j : Fin (n + 2), ‖dq V j‖ ≤ Lq :=
        Finset.single_le_sum (f := fun W => ∑ j : Fin (n + 2), ‖dq W j‖)
          (fun W _ => Finset.sum_nonneg fun j _ => norm_nonneg _) (Finset.mem_univ V)
      exact le_trans h1 (mul_le_mul_of_nonneg_right hle (l1Dist_nonneg x.1 y.1))
    obtain ⟨LF, hLF_nn, hLF_lip⟩ := T_dir_sol_lipschitz hu hN1 hR_lt (iterDir_eq hu hN1 hR_lt gC m) hq_lip
    -- 4. Prove uniform convergence of finite differences for ALL `V` simultaneously via `weighted_sup_contraction`!
    set F1 := iterDir u N gC (m + 1)
    set F2 := iterDir u N gC (m + 2)
    have hunif_all : ∀ (j : Fin (n + 2)) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ (h : ℝ), h ∈ Ioo 0 δ →
        ∀ (V : Fin (m + 1) → DirIdx (n + 2)) (x : simplex (n + 2)) (hx' : coordStep x.1 j h ∈ simplex (n + 2)),
          |(F1 V ⟨coordStep x.1 j h, hx'⟩ - F1 V x) / h - F2 (Fin.snoc V (eDir j)) x| ≤ ε := by
      intro j ε hε
      obtain ⟨Cj, hCj_pos, hCj_bd⟩ := weighted_sup_contraction hu j
      set U : ℝ := ∑ i : Fin (n + 2), u i
      have hU_pos : 0 < U := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
      -- Uniform continuity of `dq V j` on compact `Δ_{n+2}` gives `η_q > 0` so `l1Dist x y ≤ η_q → |dq V j y - dq V j x| ≤ ε / (2 Cj)`
      have huc_each : ∀ V : Fin (m + 1) → DirIdx (n + 2), ∃ δV > 0,
          ∀ x y : simplex (n + 2), dist x y < δV → |dq V j x - dq V j y| ≤ ε / (2 * Cj) := by
        intro V
        have huc := isCompact_univ.uniformContinuousOn_of_continuous (dq V j).continuous.continuousOn
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δV, hδV, hbdV⟩ := huc (ε / (2 * Cj)) (div_pos hε (mul_pos two_pos hCj_pos))
        exact ⟨δV, hδV, fun x y hxy => le_of_lt (by simpa only [Real.dist_eq] using hbdV x trivial y trivial hxy)⟩
      choose δV hδV_pos hδV_bd using huc_each
      let δq : ℝ := Finset.univ.inf' Finset.univ_nonempty δV
      have hδq_pos : 0 < δq := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun V _ => hδV_pos V
      set K_int : ℝ := U * (LF + ‖F2‖)
      have hK_int_nn : 0 ≤ K_int := mul_nonneg (le_of_lt hU_pos) (add_nonneg hLF_nn (norm_nonneg F2))
      let δ : ℝ := min δq (ε / (2 * Cj * (K_int + 1)))
      have hδ_pos : 0 < δ := lt_min hδq_pos (div_pos hε (mul_pos (mul_pos two_pos hCj_pos) (by linarith)))
      refine ⟨δ, hδ_pos, fun h hh => ?_⟩
      have hh_pos : 0 < h := hh.1
      have hh_lt_δq : h < δq := lt_of_lt_of_le hh.2 (min_le_left _ _)
      -- Define `E x := sup'_V |(F1 V (x + h e_j) - F1 V x) / h - F2 (snoc V (eDir j)) x|`
      let eV : (Fin (m + 1) → DirIdx (n + 2)) → (Fin (n + 2) → ℝ) → ℝ := fun V x =>
        if hm : x ∈ simplex (n + 2) ∧ coordStep x j h ∈ simplex (n + 2)
        then |(F1 V ⟨coordStep x j h, hm.2⟩ - F1 V ⟨x, hm.1⟩) / h - F2 (Fin.snoc V (eDir j)) ⟨x, hm.1⟩|
        else 0
      let E : (Fin (n + 2) → ℝ) → ℝ := fun x =>
        Finset.univ.sup' Finset.univ_nonempty (fun V => eV V x)
      have hE_ge : ∀ V x, eV V x ≤ E x := fun V x => Finset.le_sup' (fun W => eV W x) (Finset.mem_univ V)
      have hE_bd : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          0 ≤ E x ∧ E x ≤ LF + ‖F2‖ := by
        intro x hx1 hx2
        refine ⟨le_trans (by simp [eV, hx1, hx2]) (hE_ge (fun _ => (0, 0)) x), ?_⟩
        refine Finset.sup'_le _ _ fun V _ => ?_
        simp only [eV, hx1, hx2, and_self, ↓reduceDIte]
        have hl1 : l1Dist x (coordStep x j h) = h := by rw [l1Dist_coordStep, abs_of_pos hh_pos]
        have hlip_q : |(F1 V ⟨coordStep x j h, hx2⟩ - F1 V ⟨x, hx1⟩) / h| ≤ LF := by
          rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, abs_sub_comm]
          simpa only [hl1] using hLF_lip V ⟨x, hx1⟩ ⟨coordStep x j h, hx2⟩
        have hF2_le : |F2 (Fin.snoc V (eDir j)) ⟨x, hx1⟩| ≤ ‖F2‖ :=
          le_trans (by simpa only [Real.norm_eq_abs] using
            BoundedContinuousFunction.norm_coe_le_norm (F2 (Fin.snoc V (eDir j))) ⟨x, hx1⟩)
            (norm_le_pi_norm F2 _)
        calc |(F1 V ⟨coordStep x j h, hx2⟩ - F1 V ⟨x, hx1⟩) / h - F2 (Fin.snoc V (eDir j)) ⟨x, hx1⟩|
            ≤ |(F1 V ⟨coordStep x j h, hx2⟩ - F1 V ⟨x, hx1⟩) / h| + |F2 (Fin.snoc V (eDir j)) ⟨x, hx1⟩| := abs_sub _ _
          _ ≤ LF + ‖F2‖ := add_le_add hlip_q hF2_le
      have hE_int : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          ∀ i ∈ Finset.univ.erase j,
            IntervalIntegrable (fun t => E (Function.update x i t)) volume 0 (fiberUpper i x - h) := by
        intro x hx1 hx2 i hi
        have hfib_nn : 0 ≤ fiberUpper i x - h := by
          have h1 := (coordStep_mem_simplex_iff j hx1 (le_of_lt hh_pos)).mp hx2
          rw [fiberUpper_eq_sub]; linarith [hx1.1 i]
        have hupd_mem : ∀ t ∈ Icc (0 : ℝ) (fiberUpper i x - h),
            Function.update x i t ∈ simplex (n + 2) ∧
            coordStep (Function.update x i t) j h ∈ simplex (n + 2) := by
          intro t ht
          have hm1 : Function.update x i t ∈ simplex (n + 2) :=
            (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨ht.1, by linarith [ht.2]⟩
          refine ⟨hm1, (coordStep_mem_simplex_iff j hm1 (le_of_lt hh_pos)).mpr ?_⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
          have hrest : ∑ ℓ ∈ Finset.univ.erase i, Function.update x i t ℓ =
              ∑ ℓ ∈ Finset.univ.erase i, x ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => Function.update_of_ne (Finset.ne_of_mem_erase hℓ) t x
          rw [hrest]; unfold fiberUpper at ht; linarith [ht.2]
        have heV_cont : ∀ V : Fin (m + 1) → DirIdx (n + 2),
            ContinuousOn (fun t => eV V (Function.update x i t)) (Icc 0 (fiberUpper i x - h)) := by
          intro V
          rw [continuousOn_iff_continuous_domRestrict]
          let map1 : Icc (0 : ℝ) (fiberUpper i x - h) → simplex (n + 2) :=
            fun t => ⟨Function.update x i t.1, (hupd_mem t.1 t.2).1⟩
          let map2 : Icc (0 : ℝ) (fiberUpper i x - h) → simplex (n + 2) :=
            fun t => ⟨coordStep (Function.update x i t.1) j h, (hupd_mem t.1 t.2).2⟩
          have hmap1 : Continuous map1 := by
            refine Continuous.subtype_mk (continuous_pi fun ℓ => ?_) _
            by_cases hℓ : ℓ = i
            · subst hℓ; simpa only [Function.update_self] using continuous_subtype_val
            · simpa only [Function.update_of_ne hℓ] using continuous_const
          have hmap2 : Continuous map2 := by
            refine Continuous.subtype_mk (continuous_pi fun ℓ => ?_) _
            rcases eq_or_ne ℓ j with rfl | hℓj
            · have hij : ℓ ≠ i := (Finset.ne_of_mem_erase hi).symm
              have heq : (fun t : Icc (0 : ℝ) (fiberUpper i x - h) => coordStep (Function.update x i t.1) ℓ h ℓ) =
                  fun _ => x ℓ + h := by
                ext t; rw [coordStep_apply_same, Function.update_of_ne hij]
              rw [heq]; exact continuous_const
            · have heq : (fun t : Icc (0 : ℝ) (fiberUpper i x - h) => coordStep (Function.update x i t.1) j h ℓ) =
                  fun t => Function.update x i t.1 ℓ := by
                ext t; exact coordStep_apply_ne _ hℓj h
              rw [heq]
              by_cases hℓi : ℓ = i
              · subst hℓi; simpa only [Function.update_self] using continuous_subtype_val
              · simpa only [Function.update_of_ne hℓi] using continuous_const
          have heq : (Icc (0 : ℝ) (fiberUpper i x - h)).domRestrict (fun t => eV V (Function.update x i t)) =
              fun t => |(F1 V (map2 t) - F1 V (map1 t)) / h - F2 (Fin.snoc V (eDir j)) (map1 t)| := by
            ext t; simp only [Set.domRestrict, eV, hupd_mem t.1 t.2, and_self, ↓reduceDIte, map1, map2]
          rw [heq]
          exact (((((F1 V).continuous.comp hmap2).sub ((F1 V).continuous.comp hmap1)).div_const h).sub
            ((F2 (Fin.snoc V (eDir j))).continuous.comp hmap1)).abs
        have hE_cont : ContinuousOn (fun t => E (Function.update x i t)) (Icc 0 (fiberUpper i x - h)) := by
          have hsup_cont : ∀ (s : Finset (Fin (m + 1) → DirIdx (n + 2))) (hs : s.Nonempty),
              ContinuousOn (fun t => s.sup' hs (fun V => eV V (Function.update x i t))) (Icc 0 (fiberUpper i x - h)) := by
            intro s
            induction s using Finset.cons_induction with
            | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
            | cons a s ha ihs =>
              intro hcons
              by_cases hs : s.Nonempty
              · have heq : (fun t => (Finset.cons a s ha).sup' hcons (fun V => eV V (Function.update x i t))) =
                    fun t => ((eV a (Function.update x i t) + s.sup' hs (fun V => eV V (Function.update x i t))) +
                      |eV a (Function.update x i t) - s.sup' hs (fun V => eV V (Function.update x i t))|) / 2 := by
                  ext t
                  rw [Finset.sup'_cons hs _]
                  rcases le_total (eV a (Function.update x i t)) (s.sup' hs (fun V => eV V (Function.update x i t))) with hle | hle
                  · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
                  · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
                rw [heq]
                exact (((heV_cont a).add (ihs hs)).add ((heV_cont a).sub (ihs hs)).abs).div_const 2
              · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
                simpa using heV_cont a
          exact hsup_cont Finset.univ Finset.univ_nonempty
        exact hE_cont.intervalIntegrable_of_Icc hfib_nn
      -- Recurrence: `M_var u * E x ≤ ∑_{i ≠ j} u_i ∫_0^{fib - h} E(update x i t) dt + (K_int * h + ε / (2 * Cj))`
      have hE_rec : ∀ x, x ∈ simplex (n + 2) → coordStep x j h ∈ simplex (n + 2) →
          M_var u * E x ≤
            (∑ i ∈ Finset.univ.erase j,
              u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
            (K_int * h + ε / (2 * Cj)) := by
        intro x hx1 hx2
        set x' : simplex (n + 2) := ⟨coordStep x j h, hx2⟩
        set xs : simplex (n + 2) := ⟨x, hx1⟩
        -- Since `E x = sup'_V eV V x`, it suffices to prove the bound for each `V`!
        have hmul_sup : M_var u * E x =
            Finset.univ.sup' Finset.univ_nonempty (fun V => M_var u * eV V x) := by
          refine le_antisymm ?_ ?_
          · rw [← le_div_iff₀' hlam_pos]
            refine Finset.sup'_le _ _ fun V _ => ?_
            rw [le_div_iff₀' hlam_pos]
            exact Finset.le_sup' (fun W => M_var u * eV W x) (Finset.mem_univ V)
          · refine Finset.sup'_le _ _ fun V _ =>
              mul_le_mul_of_nonneg_left (hE_ge V x) (le_of_lt hlam_pos)
        rw [hmul_sup]
        refine Finset.sup'_le _ _ fun V _ => ?_
        -- Exact algebraic equations for `F1 V` at `x', xs` and `F2 (snoc V (eDir j))` at `xs`
        have heq1_x := congrArg (fun f : CSimplex (n + 2) => f xs) (congrFun (iterDir_eq hu hN1 hR_lt gC m) V)
        have heq1_x' := congrArg (fun f : CSimplex (n + 2) => f x') (congrFun (iterDir_eq hu hN1 hR_lt gC m) V)
        have heq2_x := congrArg (fun f : CSimplex (n + 2) => f xs)
          (congrFun (iterDir_eq hu hN1 hR_lt gC (m + 1)) (Fin.snoc V (eDir j)))
        simp only [Pi.sub_apply, Pi.smul_apply, FunLike.coe_sub, FunLike.coe_smul, smul_eq_mul,
          T_dir_apply, maskZero_iterDir hu hN1 hR_lt gC, FunLike.coe_sum, Finset.sum_apply] at heq1_x heq1_x' heq2_x
        rw [hq_next_split V j] at heq2_x
        simp only [FunLike.coe_sub, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul, compB_apply] at heq2_x
        -- For `i = j`, `A_C_op j (F1 (P_word j V)) x' = A_C_op j (F1 (P_word j V)) xs` and `F2 (P_word j (snoc V (eDir j))) = 0`!
        have hAj_eq : A_C_op j (F1 (P_word j V)) x' = A_C_op j (F1 (P_word j V)) xs := by
          rw [A_C_op_eq_intervalIntegral, A_C_op_eq_intervalIntegral, fiberUpper_coordStep_same]
          refine intervalIntegral.integral_congr fun t _ => ?_
          congr 1; ext ℓ
          by_cases hℓ : ℓ = j
          · subst hℓ; simp [Function.update_self]
          · simp [x', xs, Function.update_of_ne hℓ, coordStep_apply_ne x hℓ]
        have hF2_j0 : F2 (P_word j (Fin.snoc V (eDir j))) = 0 := by
          refine iterDir_zero_word hu hN1 hR_lt gC (m + 2) _ ⟨Fin.last (m + 1), ?_⟩
          simp [P_word, P_dir_eDir_same, IsZeroDir]
        have hP_snoc_ne : ∀ i ∈ Finset.univ.erase j,
            P_word i (Fin.snoc V (eDir j)) = Fin.snoc (P_word i V) (eDir j) := by
          intro i hi
          have hji : j ≠ i := (Finset.ne_of_mem_erase hi).symm
          funext r; refine Fin.lastCases ?_ ?_ r
          · simp [P_word, P_dir_eDir_ne hji]
          · intro r'; simp [P_word]
        -- Combine into the exact residual identity!
        set qV := q_dir u m (iterDir u N gC m) V
        have hres_id : M_var u * ((F1 V x' - F1 V xs) / h - F2 (Fin.snoc V (eDir j)) xs) =
            (∑ i ∈ Finset.univ.erase j,
              u i * ((A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h -
                A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs + F1 (P_word i V) (bMap i xs))) +
            ((qV x' - qV xs) / h - dq V j xs) := by
          have hF1_diff : M_var u * (F1 V x' - F1 V xs) =
              (∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs)) +
              (qV x' - qV xs) := by
            have hsub : M_var u * F1 V x' - M_var u * F1 V xs =
                (∑ i : Fin (n + 2), u i * (A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs)) +
                (qV x' - qV xs) := by
              have hsum_sub : (∑ i : Fin (n + 2), u i * A_C_op i (F1 (P_word i V)) x') -
                  (∑ i : Fin (n + 2), u i * A_C_op i (F1 (P_word i V)) xs) =
                  ∑ i : Fin (n + 2), u i * (A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) := by
                rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
              linarith
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hAj_eq, sub_self, mul_zero, zero_add] at hsub
            linarith
          have hF2_sum : ∑ i : Fin (n + 2), u i * A_C_op i (F2 (P_word i (Fin.snoc V (eDir j)))) xs =
              ∑ i ∈ Finset.univ.erase j, u i * A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), hF2_j0, map_zero, FunLike.coe_zero,
              Pi.zero_apply, mul_zero, zero_add]
            exact Finset.sum_congr rfl fun i hi => by rw [hP_snoc_ne i hi]
          have hdiv : M_var u * ((F1 V x' - F1 V xs) / h) =
              (∑ i ∈ Finset.univ.erase j, u i * ((A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h)) +
              (qV x' - qV xs) / h := by
            rw [← mul_div_assoc, hF1_diff, add_div, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
          rw [hF2_sum] at heq2_x
          have hF2_x : M_var u * F2 (Fin.snoc V (eDir j)) xs =
              (∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs -
                F1 (P_word i V) (bMap i xs))) + dq V j xs := by
            have hcomb : (∑ i ∈ Finset.univ.erase j, u i * A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs) -
                (∑ i ∈ Finset.univ.erase j, u i * F1 (P_word i V) (bMap i xs)) =
                ∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs -
                  F1 (P_word i V) (bMap i xs)) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
            linarith
          rw [mul_sub, hdiv, hF2_x]
          have hsub_s : (∑ i ∈ Finset.univ.erase j, u i * ((A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h)) -
              (∑ i ∈ Finset.univ.erase j, u i * (A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs - F1 (P_word i V) (bMap i xs))) =
              ∑ i ∈ Finset.univ.erase j, u i * ((A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h -
                A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs + F1 (P_word i V) (bMap i xs)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
          linarith
        -- Bound the `qV` difference term using `hq_grad V` + uniform continuity of `dq V j`!
        have hq_err : |(qV x' - qV xs) / h - dq V j xs| ≤ ε / (2 * Cj) := by
          have hq_ftc := hq_grad V xs x'
          have hseg_eq : ∀ t : ℝ, (∑ r : Fin (n + 2), (x'.1 r - xs.1 r) * extSimplex (dq V r) (segPt xs.1 x'.1 t)) =
              h * extSimplex (dq V j) (segPt xs.1 x'.1 t) := by
            intro t
            rw [Finset.sum_eq_single j]
            · simp [x', xs, coordStep_apply_same]
            · intro r _ hrj; simp [x', xs, coordStep_apply_ne x hrj]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          simp_rw [hseg_eq, intervalIntegral.integral_const_mul] at hq_ftc
          have hquot : (qV x' - qV xs) / h = ∫ t in (0 : ℝ)..1, extSimplex (dq V j) (segPt xs.1 x'.1 t) := by
            rw [hq_ftc, mul_div_cancel_left₀ _ (ne_of_gt hh_pos)]
          have hconst : dq V j xs = ∫ _t in (0 : ℝ)..1, dq V j xs := by simp [intervalIntegral.integral_const]
          rw [hquot, hconst, ← intervalIntegral.integral_sub (intervalIntegrable_extSimplex_segPt (dq V j) xs x')
            intervalIntegrable_const, ← Real.norm_eq_abs]
          have hbd_dq : ∀ t ∈ uIoc (0 : ℝ) 1,
              ‖extSimplex (dq V j) (segPt xs.1 x'.1 t) - dq V j xs‖ ≤ ε / (2 * Cj) := by
            intro t ht
            rw [uIoc_of_le zero_le_one] at ht
            have hmem := segPt_mem_simplex xs.2 x'.2 (le_of_lt ht.1) ht.2
            rw [extSimplex_of_mem (dq V j) hmem, Real.norm_eq_abs]
            have hdist_seg : dist (⟨segPt xs.1 x'.1 t, hmem⟩ : simplex (n + 2)) xs < δV V := by
              rw [Subtype.dist_eq, dist_eq_norm]
              have hseg_sub : segPt xs.1 x'.1 t - xs.1 = t • (x'.1 - xs.1) := by
                ext r; simp [segPt]; ring
              rw [hseg_sub, norm_smul, Real.norm_of_nonneg (le_of_lt ht.1), coordStep_sub_norm,
                abs_of_pos hh_pos]
              have hle_h : t * h ≤ h := mul_le_of_le_one_left (le_of_lt hh_pos) ht.2
              have hδq_le : δq ≤ δV V := Finset.inf'_le δV (Finset.mem_univ V)
              linarith
            exact hδV_bd V _ xs hdist_seg
          simpa only [sub_zero, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbd_dq
        -- Bound each `i ≠ j` integral term exactly as in Base Step!
        have hterm_bd : ∀ i ∈ Finset.univ.erase j,
            |(A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h -
                A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs + F1 (P_word i V) (bMap i xs)| ≤
              (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (LF + ‖F2‖) * h := by
          intro i hi
          set Fi := F1 (P_word i V)
          set Gi := F2 (Fin.snoc (P_word i V) (eDir j))
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          have hfib_nn : 0 ≤ fiberUpper i x - h := by
            have h1 := (coordStep_mem_simplex_iff j hx1 (le_of_lt hh_pos)).mp hx2
            rw [fiberUpper_eq_sub]; linarith [hx1.1 i]
          have hfib_le : fiberUpper i x - h ≤ fiberUpper i x := by linarith
          have hfib_x' : fiberUpper i x'.1 = fiberUpper i x - h := fiberUpper_coordStep_ne hij.symm x h
          rw [A_C_op_eq_intervalIntegral i Fi x', A_C_op_eq_intervalIntegral i Fi xs,
            A_C_op_eq_intervalIntegral i Gi xs, hfib_x']
          have hcont_fib : ∀ (f : CSimplex (n + 2)),
              ContinuousOn (fun t : ℝ => extSimplex f (Function.update x i t)) (Icc 0 (fiberUpper i x)) := by
            intro f
            have hupd_c : Continuous (fun t : ℝ => Function.update x i t) := by
              refine continuous_pi fun ℓ => ?_
              by_cases hℓ : ℓ = i
              · subst hℓ; simpa only [Function.update_self] using continuous_id'
              · simpa only [Function.update_of_ne hℓ] using continuous_const
            exact (continuousOn_extSimplex f).comp hupd_c.continuousOn fun t ht =>
              (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ht
          have hint_F_sub : IntervalIntegrable (fun t => extSimplex Fi (Function.update x i t)) volume 0 (fiberUpper i x - h) :=
            ((hcont_fib Fi).mono (Icc_subset_Icc_right hfib_le)).intervalIntegrable_of_Icc hfib_nn
          have hint_F_tail : IntervalIntegrable (fun t => extSimplex Fi (Function.update x i t)) volume (fiberUpper i x - h) (fiberUpper i x) :=
            ((hcont_fib Fi).mono (Icc_subset_Icc_left hfib_nn)).intervalIntegrable_of_Icc hfib_le
          have hint_G_sub : IntervalIntegrable (fun t => extSimplex Gi (Function.update x i t)) volume 0 (fiberUpper i x - h) :=
            ((hcont_fib Gi).mono (Icc_subset_Icc_right hfib_le)).intervalIntegrable_of_Icc hfib_nn
          have hint_G_tail : IntervalIntegrable (fun t => extSimplex Gi (Function.update x i t)) volume (fiberUpper i x - h) (fiberUpper i x) :=
            ((hcont_fib Gi).mono (Icc_subset_Icc_left hfib_nn)).intervalIntegrable_of_Icc hfib_le
          have hint_F'_sub : IntervalIntegrable (fun t => extSimplex Fi (Function.update x'.1 i t)) volume 0 (fiberUpper i x - h) := by
            have hupd_c : Continuous (fun t : ℝ => Function.update x'.1 i t) := by
              refine continuous_pi fun ℓ => ?_
              by_cases hℓ : ℓ = i
              · subst hℓ; simpa only [Function.update_self] using continuous_id'
              · simpa only [Function.update_of_ne hℓ] using continuous_const
            exact ((continuousOn_extSimplex Fi).comp hupd_c.continuousOn fun t ht =>
              (update_mem_simplex_iff i (fun ℓ _ => hx2.1 ℓ) t).mpr (by rwa [hfib_x'])).intervalIntegrable_of_Icc hfib_nn
          have hsplit_F := (intervalIntegral.integral_add_adjacent_intervals hint_F_sub hint_F_tail).symm
          have hsplit_G := (intervalIntegral.integral_add_adjacent_intervals hint_G_sub hint_G_tail).symm
          rw [hsplit_F, hsplit_G]
          have hmain_int :
              ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x'.1 i t)) -
                (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x i t))) / h -
                (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Gi (Function.update x i t)) =
              ∫ t in (0 : ℝ)..(fiberUpper i x - h),
                ((extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
                  extSimplex Gi (Function.update x i t)) := by
            rw [← intervalIntegral.integral_sub hint_F'_sub hint_F_sub, ← intervalIntegral.integral_div,
              ← intervalIntegral.integral_sub ((hint_F'_sub.sub hint_F_sub).div_const h) hint_G_sub]
          have htail_F_eq :
              Fi (bMap i xs) - (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Fi (Function.update x i t)) / h =
              (∫ t in (fiberUpper i x - h)..(fiberUpper i x),
                (Fi (bMap i xs) - extSimplex Fi (Function.update x i t))) / h := by
            have hc : Fi (bMap i xs) = (∫ _t in (fiberUpper i x - h)..(fiberUpper i x), Fi (bMap i xs)) / h := by
              simp [intervalIntegral.integral_const, ne_of_gt hh_pos]
            nth_rw 1 [hc]
            rw [← sub_div, ← intervalIntegral.integral_sub intervalIntegrable_const hint_F_tail]
          have halg_split :
              ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x'.1 i t)) -
                ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x i t)) +
                  ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Fi (Function.update x i t))) / h -
                ((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Gi (Function.update x i t)) +
                  ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Gi (Function.update x i t)) +
                Fi (bMap i xs) =
              (((∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x'.1 i t)) -
                (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Fi (Function.update x i t))) / h -
                (∫ t in (0 : ℝ)..(fiberUpper i x - h), extSimplex Gi (Function.update x i t))) +
              (Fi (bMap i xs) - (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Fi (Function.update x i t)) / h) -
              (∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Gi (Function.update x i t)) := by ring
          rw [halg_split, hmain_int, htail_F_eq]
          have hb1 : |∫ t in (0 : ℝ)..(fiberUpper i x - h),
                ((extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
                  extSimplex Gi (Function.update x i t))| ≤
              ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) := by
            have hint_abs : IntervalIntegrable (fun t =>
                |(extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
                  extSimplex Gi (Function.update x i t)|) volume 0 (fiberUpper i x - h) :=
              (((hint_F'_sub.sub hint_F_sub).div_const h).sub hint_G_sub).abs
            calc |∫ t in (0 : ℝ)..(fiberUpper i x - h), _|
                ≤ ∫ t in (0 : ℝ)..(fiberUpper i x - h),
                    |(extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
                      extSimplex Gi (Function.update x i t)| :=
                  intervalIntegral.abs_integral_le_integral_abs hfib_nn
              _ ≤ ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t) := by
                  refine intervalIntegral.integral_mono_on hfib_nn hint_abs (hE_int x hx1 hx2 i hi) fun t ht => ?_
                  have hm1 : Function.update x i t ∈ simplex (n + 2) :=
                    (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨ht.1, le_trans ht.2 hfib_le⟩
                  have hupd_eq : Function.update x'.1 i t = coordStep (Function.update x i t) j h := by
                    ext ℓ
                    by_cases hℓi : ℓ = i
                    · subst hℓi
                      rw [Function.update_self, coordStep_apply_ne _ hij, Function.update_self]
                    · by_cases hℓj : ℓ = j
                      · subst hℓj
                        rw [Function.update_of_ne hℓi, coordStep_apply_same, Function.update_of_ne hℓi]
                        exact coordStep_apply_same x ℓ h
                      · rw [Function.update_of_ne hℓi, coordStep_apply_ne _ hℓj, Function.update_of_ne hℓi]
                        exact coordStep_apply_ne x hℓj h
                  have hm2 : coordStep (Function.update x i t) j h ∈ simplex (n + 2) := by
                    rw [← hupd_eq]
                    exact (update_mem_simplex_iff i (fun ℓ _ => hx2.1 ℓ) t).mpr (by rwa [hfib_x'])
                  have hev_eq : |(extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
                        extSimplex Gi (Function.update x i t)| = eV (P_word i V) (Function.update x i t) := by
                    simp only [eV, hm1, hm2, and_self, ↓reduceDIte]
                    rw [hupd_eq, extSimplex_of_mem Fi hm2, extSimplex_of_mem Fi hm1, extSimplex_of_mem Gi hm1]
                  rw [hev_eq]
                  exact hE_ge (P_word i V) (Function.update x i t)
          have hb2 : |(∫ t in (fiberUpper i x - h)..(fiberUpper i x),
                (Fi (bMap i xs) - extSimplex Fi (Function.update x i t))) / h| ≤ LF * h := by
            rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos, ← Real.norm_eq_abs]
            have hbd_F : ∀ t ∈ uIoc (fiberUpper i x - h) (fiberUpper i x),
                ‖Fi (bMap i xs) - extSimplex Fi (Function.update x i t)‖ ≤ LF * h := by
              intro t ht
              rw [uIoc_of_le hfib_le] at ht
              have hm1 : Function.update x i t ∈ simplex (n + 2) :=
                (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨le_trans hfib_nn (le_of_lt ht.1), ht.2⟩
              rw [extSimplex_of_mem Fi hm1, Real.norm_eq_abs]
              have hl1 : l1Dist (bMap i xs).1 (Function.update x i t) = fiberUpper i x - t := by
                unfold l1Dist
                rw [Finset.sum_eq_single i]
                · simp [bMap, bMapRaw, xs, Function.update_self, abs_of_nonneg (sub_nonneg.mpr ht.2)]
                · intro ℓ _ hℓi; simp [bMap, bMapRaw, xs, Function.update_of_ne hℓi]
                · intro hi'; exact absurd (Finset.mem_univ i) hi'
              calc |Fi (bMap i xs) - Fi ⟨Function.update x i t, hm1⟩|
                  ≤ LF * l1Dist (bMap i xs).1 (Function.update x i t) := hLF_lip _ _ _
                _ = LF * (fiberUpper i x - t) := by rw [hl1]
                _ ≤ LF * h := mul_le_mul_of_nonneg_left (by linarith [ht.1]) hLF_nn
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_F
            have hlen : |fiberUpper i x - (fiberUpper i x - h)| = h := by
              rw [sub_sub_cancel, abs_of_pos hh_pos]
            rwa [hlen] at h1
          have hb3 : |∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Gi (Function.update x i t)| ≤
              ‖F2‖ * h := by
            rw [← Real.norm_eq_abs]
            have hbd_G : ∀ t ∈ uIoc (fiberUpper i x - h) (fiberUpper i x),
                ‖extSimplex Gi (Function.update x i t)‖ ≤ ‖F2‖ := by
              intro t ht
              rw [uIoc_of_le hfib_le] at ht
              have hm1 : Function.update x i t ∈ simplex (n + 2) :=
                (update_mem_simplex_iff i (fun ℓ _ => hx1.1 ℓ) t).mpr ⟨le_trans hfib_nn (le_of_lt ht.1), ht.2⟩
              rw [extSimplex_of_mem Gi hm1]
              exact le_trans (BoundedContinuousFunction.norm_coe_le_norm Gi _) (norm_le_pi_norm F2 _)
            have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hbd_G
            have hlen : |fiberUpper i x - (fiberUpper i x - h)| = h := by
              rw [sub_sub_cancel, abs_of_pos hh_pos]
            rwa [hlen] at h1
          set term1 : ℝ := ∫ t in (0 : ℝ)..(fiberUpper i x - h),
            ((extSimplex Fi (Function.update x'.1 i t) - extSimplex Fi (Function.update x i t)) / h -
              extSimplex Gi (Function.update x i t))
          set term2 : ℝ := (∫ t in (fiberUpper i x - h)..(fiberUpper i x),
            (Fi (bMap i xs) - extSimplex Fi (Function.update x i t))) / h
          set term3 : ℝ := ∫ t in (fiberUpper i x - h)..(fiberUpper i x), extSimplex Gi (Function.update x i t)
          calc |term1 + term2 - term3| ≤ |term1 + term2| + |term3| := abs_sub _ _
            _ ≤ (|term1| + |term2|) + |term3| := add_le_add (abs_add_le _ _) le_rfl
            _ ≤ (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + LF * h + ‖F2‖ * h :=
                add_le_add (add_le_add hb1 hb2) hb3
            _ = (∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (LF + ‖F2‖) * h := by ring
        -- Combine across `i ≠ j` and add `hq_err`!
        have heV_eq : M_var u * eV V x = |M_var u * ((F1 V x' - F1 V xs) / h - F2 (Fin.snoc V (eDir j)) xs)| := by
          simp only [eV, hx1, hx2, and_self, ↓reduceDIte, abs_mul, abs_of_pos hlam_pos, x', xs]
        rw [heV_eq, hres_id]
        have hsum_er : |∑ i ∈ Finset.univ.erase j,
              u i * ((A_C_op i (F1 (P_word i V)) x' - A_C_op i (F1 (P_word i V)) xs) / h -
                A_C_op i (F2 (Fin.snoc (P_word i V) (eDir j))) xs + F1 (P_word i V) (bMap i xs))| ≤
            (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
              K_int * h := by
          calc |∑ i ∈ Finset.univ.erase j, _|
              ≤ ∑ i ∈ Finset.univ.erase j,
                  u i * ((∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) + (LF + ‖F2‖) * h) := by
                refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i hi => ?_)
                rw [abs_mul, abs_of_pos (hu i)]
                exact mul_le_mul_of_nonneg_left (hterm_bd i hi) (le_of_lt (hu i))
            _ = (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
                (∑ i ∈ Finset.univ.erase j, u i) * ((LF + ‖F2‖) * h) := by
                simp_rw [mul_add]; rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            _ ≤ (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
                K_int * h := by
                have hsum_le : ∑ i ∈ Finset.univ.erase j, u i ≤ U :=
                  Finset.sum_le_univ_sum_of_nonneg fun i => hu_nn i
                have hrew : K_int * h = U * ((LF + ‖F2‖) * h) := by unfold K_int; ring
                rw [hrew]
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hsum_le (mul_nonneg (add_nonneg hLF_nn (norm_nonneg F2)) (le_of_lt hh_pos)))
        calc |(_ + _)| ≤ |_| + |_| := abs_add_le _ _
          _ ≤ ((∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
                K_int * h) + ε / (2 * Cj) := add_le_add hsum_er hq_err
          _ = (∑ i ∈ Finset.univ.erase j, u i * ∫ t in (0 : ℝ)..(fiberUpper i x - h), E (Function.update x i t)) +
                (K_int * h + ε / (2 * Cj)) := by ring
      -- Conclude via `weighted_sup_contraction`!
      intro V x hx'
      have hδ_nn : 0 ≤ K_int * h + ε / (2 * Cj) :=
        add_nonneg (mul_nonneg hK_int_nn (le_of_lt hh_pos)) (div_nonneg (le_of_lt hε) (mul_nonneg (by norm_num) (le_of_lt hCj_pos)))
      have hbd := hCj_bd hh_pos hδ_nn (add_nonneg hLF_nn (norm_nonneg F2)) E hE_bd hE_int hE_rec x.1 x.2 hx'
      have hleE : |(F1 V ⟨coordStep x.1 j h, hx'⟩ - F1 V x) / h - F2 (Fin.snoc V (eDir j)) x| ≤ E x.1 := by
        have h1 := hE_ge V x.1
        simpa only [eV, x.2, hx', and_self, ↓reduceDIte] using h1
      have hh_lt2 : h < ε / (2 * Cj * (K_int + 1)) := lt_of_lt_of_le hh.2 (min_le_right _ _)
      have hpart1 : Cj * (K_int * h) < ε / 2 := by
        calc Cj * (K_int * h) ≤ Cj * ((K_int + 1) * h) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCj_pos); nlinarith
          _ < Cj * ((K_int + 1) * (ε / (2 * Cj * (K_int + 1)))) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hh_lt2 (by linarith)) hCj_pos
          _ = ε / 2 := by field_simp [ne_of_gt hCj_pos, ne_of_gt (by linarith : 0 < K_int + 1)]
      have hpart2 : Cj * (ε / (2 * Cj)) = ε / 2 := by field_simp [ne_of_gt hCj_pos]
      linarith
    intro V
    exact hasSimplexGrad_of_unif_finDiff (by omega) (F1 V) (fun j => F2 (Fin.snoc V (eDir j)))
      fun j ε hε => by
        obtain ⟨δ, hδ, hbd⟩ := hunif_all j ε hε
        exact ⟨δ, hδ, fun h hh x hx' => hbd h hh V x hx'⟩

open scoped ContDiff in
/-- **Paper I Theorem 1.1(a), Step 5 (`C^∞` Regularity on `Δ_k^\circ`):**
For every `n : ℕ` (dimension `k = n + 1 ≥ 1`) and strictly positive `u ∈ (0, ∞)^{n+1}`, the
continuous positive maximizer `gC` is infinitely differentiable (`ContDiffOn ℝ ∞`) on the open
simplex `interior (simplex (n + 1))`, with all partial derivatives extending continuously to closed
`simplex (n + 1)`. -/
theorem maximizer_contDiffOn_interior {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 < u i)
    {gC : CSimplex (n + 1)} (hg_pos : ∀ x : simplex (n + 1), 0 < gC x)
    (hg_eig : A_u_C u gC = M_var u • gC)
    (hg_lip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x x' : simplex (n + 1), |gC x - gC x'| ≤ L * l1Dist x.1 x'.1) :
    ContDiffOn ℝ ∞ (extSimplex gC) (interior (simplex (n + 1))) := by
  cases n with
  | zero =>
    -- Dimension 1: `gC` is constant on `[0, 1]`, hence `C^∞` on `interior (simplex 1)`!
    have hconst : EqOn (extSimplex gC) (fun _ => gC ⟨0, by simp [simplex]⟩) (interior (simplex 1)) := by
      intro x hx
      rw [extSimplex_of_mem gC (interior_subset hx)]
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
      rw [heq_y ⟨x, interior_subset hx⟩, heq_y ⟨0, by simp [simplex]⟩]
    exact contDiffOn_const.congr hconst
  | succ n =>
    obtain ⟨N, hN1, hR_lt, _⟩ := exists_contraction_power hu
    have hgrad := iterDir_hasSimplexGrad hu hN1 hR_lt hg_pos hg_eig hg_lip
    -- Prove by induction on `r : ℕ` that `∀ m V, ContDiffOn ℝ r (extSimplex (iterDir u N gC m V)) (interior (simplex (n + 2)))`
    have hcd : ∀ (r : ℕ) (m : ℕ) (V : Fin m → DirIdx (n + 2)),
        ContDiffOn ℝ (r : WithTop ℕ∞) (extSimplex (iterDir u N gC m V)) (interior (simplex (n + 2))) := by
      intro r
      induction r with
      | zero =>
        intro m V
        rw [Nat.cast_zero, contDiffOn_zero]
        exact (continuousOn_extSimplex (iterDir u N gC m V)).mono interior_subset
      | succ r ih =>
        intro m V
        rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_interior]
        refine ⟨?_, ?_, ?_⟩
        · intro x hx
          exact ((hgrad m V).hasFDerivAt_interior hx).differentiableAt.differentiableWithinAt
        · intro hω; exact absurd hω (by simp)
        · have hfderiv_eq : EqOn (fderiv ℝ (extSimplex (iterDir u N gC m V)))
              (fun x : Fin (n + 2) → ℝ =>
                ∑ j : Fin (n + 2),
                  (extSimplex (iterDir u N gC (m + 1) (Fin.snoc V (eDir j))) x) •
                    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 2) => ℝ) j)
              (interior (simplex (n + 2))) := by
            intro x hx
            rw [((hgrad m V).hasFDerivAt_interior hx).fderiv]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [extSimplex_of_mem _ (interior_subset hx)]
          refine ContDiffOn.congr ?_ hfderiv_eq
          exact ContDiffOn.sum fun j _ =>
            (ih (m + 1) (Fin.snoc V (eDir j))).smul_const _
    rw [contDiffOn_infty]
    intro r
    exact hcd r 0 Fin.elim0

end MaynardTaoAnalytic

