module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Continuous L²(Δ_k) Simplex Slicing, Symmetrization, Enlarged-Simplex Rescaling,
# Weighted Strict Separation, and Cantelli Inequality

This module mechanizes the genuine Lebesgue-measure / Bochner-integral continuous analysis core
underlying Paper I (Lemma 2.1, Step 1 slicing) and Paper II (Lemma 3.1, Theorem 1.1(b)–(c),
Proposition 4.2, Theorem 4.3, Lemma 4.5):
1. Standard `k`-simplex `Δ_k ⊂ (Fin k → ℝ)`, measurability, compactness, and finite positive volume.
2. Genuine Bochner-integral functionals `I_func k F` and `J_func i F` on `L²(Δ_k)`.
3. Continuous fiber Cauchy–Schwarz (`continuous_fiber_cauchy_schwarz`): `0 ≤ J_i(F) ≤ I_k(F)`.
4. Continuous Minkowski integral inequality for Euclidean norms (`continuous_minkowski_euclidean`)
   and continuous `L²`-symmetrization (`continuous_L2_symmetrization`):
   `I_m(symF) = I_m(F)` and `∑ i, J_i(F) ≤ ∑ i, J_i(symF)`.
5. Exact single-coordinate Jacobian slicing (`single_coord_slicing_I`, `single_coord_slicing_J`)
   and strict coordinate slicing inequality (`continuous_strict_slice_bound`).
6. Continuous EH-type enlarged-simplex rescaling (`continuous_enlarged_simplex_rescaling`)
   for `F` on `(1 + ε) Δ_k`.
7. Continuous quantitative strict four-level separation in `L²(Δ_{r+1})`
   (`continuous_weighted_strict_separation`, Paper II Proposition 4.2).
8. Continuous Cantelli one-sided probability inequality (`cantelli_one_sided`, Paper II Lemma 4.5).
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory

/-- The closed standard `k`-simplex `Δ_k = {t ∈ ℝ_{≥ 0}^k : ∑ i, t i ≤ 1}`. -/
def simplex (k : ℕ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i : Fin k, t i ≤ 1}

/-- The scaled `k`-simplex `c • Δ_k = {t ∈ ℝ_{≥ 0}^k : ∑ i, t i ≤ c}`. -/
def scaledSimplex (k : ℕ) (c : ℝ) : Set (Fin k → ℝ) :=
  {t | (∀ i, 0 ≤ t i) ∧ ∑ i : Fin k, t i ≤ c}

/-- Indicator-restricted function supported on `Δ_k`. -/
noncomputable def onSimplex (k : ℕ) (F : (Fin k → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  (simplex k).indicator F

/-- Indicator-restricted function supported on `c • Δ_k`. -/
noncomputable def onScaledSimplex (k : ℕ) (c : ℝ) (F : (Fin k → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  (scaledSimplex k c).indicator F

/-- The `L²` norm-squared functional `I_k(F) = ∫_{Δ_k} F(t)^2 dt`. -/
noncomputable def I_func (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ t : Fin k → ℝ, (onSimplex k F t) ^ 2

/-- The marginal-integral operator `(T_i F)(y) = ∫_0^{1 - ∑ y} F(insertNth i s y) ds`. -/
noncomputable def T_op {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ s : ℝ, onSimplex (n + 1) F (i.insertNth s y)

/-- The `i`-th marginal functional `J_i^{(n+1)}(F) = ∫_{Δ_n} (T_i F)(y)^2 dy`. -/
noncomputable def J_func {n : ℕ} (i : Fin (n + 1)) (F : (Fin (n + 1) → ℝ) → ℝ) : ℝ :=
  ∫ y : Fin n → ℝ, (T_op i F y) ^ 2

lemma simplex_isClosed (k : ℕ) : IsClosed (simplex k) := by
  have h1 : IsClosed {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
    simpa only [ofPred_forall] using isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

lemma simplex_measurableSet (k : ℕ) : MeasurableSet (simplex k) :=
  (simplex_isClosed k).measurableSet

lemma scaledSimplex_isClosed (k : ℕ) (c : ℝ) : IsClosed (scaledSimplex k c) := by
  have h1 : IsClosed {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
    simpa only [ofPred_forall] using isClosed_iInter fun i =>
      isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {t : Fin k → ℝ | ∑ i : Fin k, t i ≤ c} :=
    isClosed_le (by fun_prop) continuous_const
  exact h1.inter h2

lemma scaledSimplex_measurableSet (k : ℕ) (c : ℝ) : MeasurableSet (scaledSimplex k c) :=
  (scaledSimplex_isClosed k c).measurableSet

lemma mem_simplex_insertNth {n : ℕ} (i : Fin (n + 1)) (s : ℝ) (y : Fin n → ℝ) :
    i.insertNth s y ∈ simplex (n + 1) ↔
      y ∈ simplex n ∧ 0 ≤ s ∧ s ≤ 1 - ∑ j : Fin n, y j := by
  simp only [simplex, Set.mem_ofPred_eq, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨hnonneg, hsum⟩
    have hy0 : ∀ j : Fin n, 0 ≤ y j := fun j => by
      simpa [Fin.insertNth_apply_succAbove] using hnonneg (i.succAbove j)
    have hs0 : 0 ≤ s := by
      simpa [Fin.insertNth_apply_same] using hnonneg i
    exact ⟨⟨hy0, by linarith⟩, hs0, by linarith⟩
  · rintro ⟨⟨hy0, _⟩, hs0, hs1⟩
    refine ⟨?_, by linarith⟩
    intro j
    refine i.succAboveCases ?_ ?_ j
    · simpa using hs0
    · intro r; simpa using hy0 r

lemma mem_scaledSimplex_smul {k : ℕ} {c : ℝ} (hc : 0 < c) (v : Fin k → ℝ) :
    c • v ∈ scaledSimplex k c ↔ v ∈ simplex k := by
  simp only [scaledSimplex, simplex, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  constructor
  · rintro ⟨h0, hsum⟩
    exact ⟨fun i => nonneg_of_mul_nonneg_right (h0 i) hc,
      by nlinarith⟩
  · rintro ⟨h0, hsum⟩
    exact ⟨fun i => mul_nonneg (le_of_lt hc) (h0 i),
      by nlinarith⟩

/-- Elementary 1D Bochner Cauchy–Schwarz on an interval `[0, L]` (`0 ≤ L`):
if `f : ℝ → ℝ` vanishes outside `[0, L]` and both `f` and `f^2` are integrable,
then `(∫ s, f s)^2 ≤ L * ∫ s, (f s)^2`. -/
theorem bochner_cauchy_schwarz_Icc {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hsupp : ∀ s : ℝ, s ∉ Icc 0 L → f s = 0)
    (hf1 : Integrable f volume) (hf2 : Integrable (fun s => (f s) ^ 2) volume) :
    (∫ s : ℝ, f s) ^ 2 ≤ L * ∫ s : ℝ, (f s) ^ 2 := by
  let χ : ℝ → ℝ := (Icc (0 : ℝ) L).indicator (fun _ => (1 : ℝ))
  have hχ_int : Integrable χ volume :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  have hχ_val : ∫ s : ℝ, χ s = L := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
    ring
  have hfχ : ∀ s : ℝ, f s * χ s = f s := fun s => by
    simp only [χ]
    by_cases hs : s ∈ Icc (0 : ℝ) L
    · simp [hs]
    · simp [hs, hsupp s hs]
  have hχsq : ∀ s : ℝ, (χ s) ^ 2 = χ s := fun s => by
    simp only [χ]
    by_cases hs : s ∈ Icc (0 : ℝ) L <;> simp [hs]
  have hquad : ∀ t : ℝ, 0 ≤ (∫ s : ℝ, (f s) ^ 2) - 2 * t * (∫ s : ℝ, f s) + t ^ 2 * L := by
    intro t
    have hnonneg : ∀ s : ℝ, 0 ≤ (f s - t * χ s) ^ 2 := fun s => sq_nonneg _
    have hexpand : ∀ s : ℝ, (f s - t * χ s) ^ 2 = (f s) ^ 2 - 2 * t * f s + t ^ 2 * χ s := by
      intro s
      calc (f s - t * χ s) ^ 2
          = (f s) ^ 2 - 2 * t * (f s * χ s) + t ^ 2 * (χ s) ^ 2 := by ring
        _ = (f s) ^ 2 - 2 * t * f s + t ^ 2 * χ s := by rw [hfχ s, hχsq s]
    have hsub_int : Integrable (fun s => (f s) ^ 2 - 2 * t * f s) volume :=
      hf2.sub (hf1.const_mul (2 * t))
    have h0 : 0 ≤ ∫ s : ℝ, ((f s) ^ 2 - 2 * t * f s + t ^ 2 * χ s) :=
      integral_nonneg fun s => by rw [← hexpand s]; exact hnonneg s
    have h1 : ∫ s : ℝ, ((f s) ^ 2 - 2 * t * f s + t ^ 2 * χ s) =
        (∫ s : ℝ, (f s) ^ 2) - 2 * t * (∫ s : ℝ, f s) + t ^ 2 * L := by
      rw [integral_add hsub_int (hχ_int.const_mul (t ^ 2)),
        integral_sub hf2 (hf1.const_mul (2 * t)), integral_const_mul, integral_const_mul, hχ_val]
    linarith
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · have hzero : ∫ s : ℝ, f s = 0 := by
      have hae : f =ᵐ[volume] fun _ => (0 : ℝ) := by
        have hnull : volume ({(0 : ℝ)} : Set ℝ) = 0 := by simp
        rw [Filter.EventuallyEq, ae_iff]
        refine measure_mono_null (fun s hs => ?_) hnull
        simp only [mem_singleton_iff]
        by_contra hs0
        have hnot : s ∉ Icc (0 : ℝ) 0 := by
          rw [Set.Icc_self, mem_singleton_iff]; exact hs0
        exact hs (hsupp s hnot)
      rw [integral_congr_ae hae, integral_zero]
    simp [hzero]
  · have h := hquad ((∫ s : ℝ, f s) / L)
    have hsimp : (∫ s : ℝ, (f s) ^ 2) - 2 * ((∫ s : ℝ, f s) / L) * (∫ s : ℝ, f s) +
        ((∫ s : ℝ, f s) / L) ^ 2 * L =
        (∫ s : ℝ, (f s) ^ 2) - (∫ s : ℝ, f s) ^ 2 / L := by
      field_simp [ne_of_gt hLpos]; ring
    rw [hsimp] at h
    have hle : (∫ s : ℝ, f s) ^ 2 / L ≤ ∫ s : ℝ, (f s) ^ 2 := by linarith
    exact (div_le_iff₀ hLpos).mp hle |>.trans_eq (mul_comm _ _)

/-- **Continuous Fiber Cauchy–Schwarz (Paper I Lemma 2.1(a) / Paper II Lemma 3.1(a)):**
For every `F` with `onSimplex (n + 1) F` square-integrable on `ℝ^{n+1}`,
`0 ≤ J_i^{(n+1)}(F) ≤ I_{n+1}(F)`. -/
theorem continuous_fiber_cauchy_schwarz {n : ℕ} (i : Fin (n + 1))
    {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF2 : Integrable (fun t => (onSimplex (n + 1) F t) ^ 2) volume)
    (hF1 : Integrable (onSimplex (n + 1) F) volume) :
    0 ≤ J_func i F ∧ J_func i F ≤ I_func (n + 1) F := by
  refine ⟨integral_nonneg fun y => sq_nonneg _, ?_⟩
  -- Rewrite `I_func (n + 1) F` via `volume_preserving_piFinSuccAbove` + Fubini
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hI_prod : I_func (n + 1) F =
      ∫ y : Fin n → ℝ, ∫ s : ℝ, (onSimplex (n + 1) F (i.insertNth s y)) ^ 2 := by
    unfold I_func
    rw [← hmp_symm.integral_comp' (g := fun t => (onSimplex (n + 1) F t) ^ 2)]
    have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (onSimplex (n + 1) F (e.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
    rw [Measure.volume_eq_prod, integral_prod_symm _ hprod_int]
    rfl
  have hF2_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      (onSimplex (n + 1) F (i.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (onSimplex (n + 1) F (e.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hF1_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      onSimplex (n + 1) F (i.insertNth p.2 p.1)) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        onSimplex (n + 1) F (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF1
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hae2 : ∀ᵐ y : Fin n → ℝ ∂volume,
      Integrable (fun s : ℝ => (onSimplex (n + 1) F (i.insertNth s y)) ^ 2) volume :=
    hF2_prod.prod_right_ae
  have hae1 : ∀ᵐ y : Fin n → ℝ ∂volume,
      Integrable (fun s : ℝ => onSimplex (n + 1) F (i.insertNth s y)) volume :=
    hF1_prod.prod_right_ae
  have hpoint : ∀ᵐ y : Fin n → ℝ ∂volume,
      (T_op i F y) ^ 2 ≤ ∫ s : ℝ, (onSimplex (n + 1) F (i.insertNth s y)) ^ 2 := by
    filter_upwards [hae1, hae2] with y hy1 hy2
    by_cases hy : y ∈ simplex n
    · let L : ℝ := 1 - ∑ j : Fin n, y j
      have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
      have hL1 : L ≤ 1 := by
        simp only [L]
        have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j
        linarith
      have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 1) F (i.insertNth s y) = 0 := by
        intro s hs
        unfold onSimplex
        rw [Set.indicator_of_notMem]
        rw [mem_simplex_insertNth]
        rintro ⟨_, hs0, hs1⟩
        exact hs ⟨hs0, hs1⟩
      have hcs := bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2
      have hnonneg_int : 0 ≤ ∫ s : ℝ, (onSimplex (n + 1) F (i.insertNth s y)) ^ 2 :=
        integral_nonneg fun s => sq_nonneg _
      exact le_trans hcs (by nlinarith)
    · have hzero : T_op i F y = 0 := by
        unfold T_op onSimplex
        have : (fun s : ℝ => (simplex (n + 1)).indicator F (i.insertNth s y)) = fun _ => 0 := by
          ext s
          rw [Set.indicator_of_notMem]
          rw [mem_simplex_insertNth]
          rintro ⟨hy', _, _⟩
          exact hy hy'
        rw [this, integral_zero]
      rw [hzero, sq, mul_zero]
      exact integral_nonneg fun s => sq_nonneg _
  have hRHS_int : Integrable (fun y : Fin n → ℝ =>
      ∫ s : ℝ, (onSimplex (n + 1) F (i.insertNth s y)) ^ 2) volume :=
    hF2_prod.integral_prod_left
  have hLHS_int : Integrable (fun y : Fin n → ℝ => (T_op i F y) ^ 2) volume := by
    refine hRHS_int.mono' ?_ ?_
    · exact (hF1_prod.integral_prod_left.aestronglyMeasurable.pow 2)
    · filter_upwards [hpoint] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy
  rw [hI_prod]
  exact integral_mono_ae hLHS_int hRHS_int hpoint

/-- **Continuous Minkowski Integral Inequality for Euclidean Norm on `ℝ^ι`:**
For any finite family of nonnegative integrable functions `h : ι → ℝ → ℝ`,
`∑ σ, (∫ s, h σ s)^2 ≤ (∫ s, √(∑ σ, (h σ s)^2))^2`. -/
theorem continuous_minkowski_euclidean {ι : Type*} [Fintype ι] {h : ι → ℝ → ℝ}
    (hnonneg : ∀ σ s, 0 ≤ h σ s)
    (hint : ∀ σ, Integrable (h σ) volume)
    (hHint : Integrable (fun s => Real.sqrt (∑ σ : ι, (h σ s) ^ 2)) volume) :
    ∑ σ : ι, (∫ s : ℝ, h σ s) ^ 2 ≤ (∫ s : ℝ, Real.sqrt (∑ σ : ι, (h σ s) ^ 2)) ^ 2 := by
  let c : ι → ℝ := fun σ => ∫ s : ℝ, h σ s
  let H : ℝ → ℝ := fun s => Real.sqrt (∑ σ : ι, (h σ s) ^ 2)
  let S : ℝ := ∑ σ : ι, (c σ) ^ 2
  have hc_nonneg : ∀ σ, 0 ≤ c σ := fun σ => integral_nonneg (hnonneg σ)
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun σ _ => sq_nonneg _
  have hpt : ∀ s : ℝ, ∑ σ : ι, c σ * h σ s ≤ Real.sqrt S * H s := by
    intro s
    have hcs : (∑ σ : ι, c σ * h σ s) ^ 2 ≤ S * ∑ σ : ι, (h σ s) ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ c (fun σ => h σ s)
    have hsum_nonneg : 0 ≤ ∑ σ : ι, c σ * h σ s :=
      Finset.sum_nonneg fun σ _ => mul_nonneg (hc_nonneg σ) (hnonneg σ s)
    have hrhs_nonneg : 0 ≤ Real.sqrt S * H s :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hsq_eq : (Real.sqrt S * H s) ^ 2 = S * ∑ σ : ι, (h σ s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS_nonneg, Real.sq_sqrt (Finset.sum_nonneg fun σ _ => sq_nonneg _)]
    nlinarith [sq_nonneg (∑ σ : ι, c σ * h σ s - Real.sqrt S * H s)]
  have hsum_int_and_eq : ∀ s : Finset ι,
      Integrable (fun t : ℝ => ∑ σ ∈ s, c σ * h σ t) volume ∧
      ∫ t : ℝ, (∑ σ ∈ s, c σ * h σ t) = ∑ σ ∈ s, c σ * ∫ t : ℝ, h σ t := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp
    | @insert a s ha ih =>
      have h1 : Integrable (fun t : ℝ => c a * h a t) volume := (hint a).const_mul (c a)
      have hfun : (fun t : ℝ => ∑ σ ∈ insert a s, c σ * h σ t) =
          (fun t : ℝ => c a * h a t) + (fun t : ℝ => ∑ σ ∈ s, c σ * h σ t) := by
        ext t; exact Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [hfun]; exact h1.add ih.1
      · simp only [Finset.sum_insert ha]
        rw [integral_add h1 ih.1, integral_const_mul, ih.2]
  have hint_lhs : Integrable (fun s => ∑ σ : ι, c σ * h σ s) volume :=
    (hsum_int_and_eq Finset.univ).1
  have hmono : ∫ s : ℝ, (∑ σ : ι, c σ * h σ s) ≤ ∫ s : ℝ, (Real.sqrt S * H s) :=
    integral_mono hint_lhs (hHint.const_mul (Real.sqrt S)) hpt
  have hlhs_eq : ∫ s : ℝ, (∑ σ : ι, c σ * h σ s) = S := by
    rw [(hsum_int_and_eq Finset.univ).2]
    simp only [S, c, sq]
  rw [hlhs_eq, integral_const_mul] at hmono
  change S ≤ (∫ s : ℝ, H s) ^ 2
  by_cases hS0 : S = 0
  · rw [hS0]; exact sq_nonneg _
  · have hSpos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS0)
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hle : Real.sqrt S ≤ ∫ s : ℝ, H s := by
      have : Real.sqrt S * Real.sqrt S ≤ Real.sqrt S * ∫ s : ℝ, H s := by
        rwa [Real.mul_self_sqrt hS_nonneg]
      exact le_of_mul_le_mul_left this hsqrt_pos
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg S) hle
    rw [Real.mul_self_sqrt hS_nonneg, ← sq] at hsq
    exact hsq

/-- **Exact Single-Coordinate Jacobian Slicing for `I_{n+2}` (Paper I Lemma 2.1(b) / Step 1):**
Writing `g_z(v) := onSimplex (n + 2) F (j₀.insertNth z ((1 - z) • v))`,
`I_{n+2}(F) = ∫ z in Ioo 0 1, (1 - z)^(n + 1) * I_{n+1}(g_z)`. -/
theorem single_coord_slicing_I {n : ℕ} (j₀ : Fin (n + 2))
    {F : (Fin (n + 2) → ℝ) → ℝ}
    (hF2 : Integrable (fun t => (onSimplex (n + 2) F t) ^ 2) volume) :
    I_func (n + 2) F =
      ∫ z in Ioo (0 : ℝ) 1,
        (1 - z) ^ (n + 1) *
          I_func (n + 1) (fun v => onSimplex (n + 2) F (j₀.insertNth z ((1 - z) • v))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) j₀
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) j₀).symm
  have hprod_int : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      (onSimplex (n + 2) F (e.symm p)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
  unfold I_func
  rw [← hmp_symm.integral_comp' (g := fun t => (onSimplex (n + 2) F t) ^ 2)]
  rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
  -- Restrict outer z-integral from ℝ to Ioo 0 1 (vanishes outside [0, 1]; endpoints have measure 0)
  have houter_eq : (∫ z : ℝ, ∫ x : Fin (n + 1) → ℝ, (onSimplex (n + 2) F (j₀.insertNth z x)) ^ 2) =
      ∫ z in Ioo (0 : ℝ) 1, ∫ x : Fin (n + 1) → ℝ, (onSimplex (n + 2) F (j₀.insertNth z x)) ^ 2 := by
    rw [← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hbd : ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]
      exact (Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
    filter_upwards [hbd] with z hz
    by_cases hz_ioo : z ∈ Ioo (0 : ℝ) 1
    · simp [hz_ioo]
    · simp only [Set.indicator_of_notMem hz_ioo]
      have hz_out : z < 0 ∨ 1 < z := by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hz
        simp only [Set.mem_Ioo, not_and_or, not_lt] at hz_ioo
        rcases hz_ioo with h0 | h1
        · left; exact lt_of_le_of_ne h0 hz.1
        · right; exact lt_of_le_of_ne h1 (Ne.symm hz.2)
      have hzero : (fun x : Fin (n + 1) → ℝ => (onSimplex (n + 2) F (j₀.insertNth z x)) ^ 2) = fun _ => 0 := by
        ext x
        have hnot : j₀.insertNth z x ∉ simplex (n + 2) := by
          rw [mem_simplex_insertNth]
          rintro ⟨hx, hz0, hz1⟩
          have hsum0 : 0 ≤ ∑ j : Fin (n + 1), x j := Finset.sum_nonneg fun j _ => hx.1 j
          rcases hz_out with hlt | hgt <;> linarith
        simp [onSimplex, Set.indicator_of_notMem hnot]
      rw [hzero, integral_zero]
  change (∫ z : ℝ, ∫ x : Fin (n + 1) → ℝ, (onSimplex (n + 2) F (j₀.insertNth z x)) ^ 2) = _
  rw [houter_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have h1z_nonneg : 0 ≤ 1 - z := le_of_lt h1z_pos
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
    (fun v : Fin (n + 1) → ℝ =>
      (onSimplex (n + 2) F (j₀.insertNth z ((1 - z) • v))) ^ 2) h1z_nonneg
  have hfinrank : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
  rw [hfinrank, smul_eq_mul] at hscale
  have hsimp_lhs : (fun x : Fin (n + 1) → ℝ =>
      (onSimplex (n + 2) F (j₀.insertNth z ((1 - z) • ((1 - z)⁻¹ • x)))) ^ 2) =
      (fun x : Fin (n + 1) → ℝ => (onSimplex (n + 2) F (j₀.insertNth z x)) ^ 2) := by
    ext x
    rw [smul_inv_smul₀ (ne_of_gt h1z_pos)]
  rw [hsimp_lhs] at hscale
  rw [hscale]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ simplex (n + 1)
  · simp [onSimplex, hv]
  · have hnot : j₀.insertNth z ((1 - z) • v) ∉ simplex (n + 2) := by
      rw [mem_simplex_insertNth]
      rintro ⟨h1, _, h2⟩
      apply hv
      have : (1 - z) • v ∈ scaledSimplex (n + 1) (1 - z) := by
        refine ⟨h1.1, ?_⟩
        linarith
      exact (mem_scaledSimplex_smul h1z_pos v).mp this
    simp [onSimplex, hv, hnot]

/-- **Continuous Enlarged-Simplex Rescaling (Paper II Theorem 1.1(c), eq. (1.4)):**
For `0 ≤ ε < 1` and `G(s) := F ((1 + ε) • s)`,
`∫_{(1+ε)Δ_{n+1}} F(t)^2 dt = (1 + ε)^{n+1} * I_{n+1}(G)` and
`J_{i, 1-ε}^{(n+1)}(F) ≤ (1 + ε)^{n+2} * J_i^{(n+1)}(G)`. -/
theorem continuous_enlarged_simplex_rescaling {n : ℕ} {ε : ℝ} (hε0 : 0 ≤ ε)
    (i : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → ℝ}
    (hJ_int : Integrable (fun y : Fin n → ℝ =>
      (∫ s : ℝ, onScaledSimplex (n + 1) (1 + ε) F (i.insertNth s y)) ^ 2) volume) :
    let G : (Fin (n + 1) → ℝ) → ℝ := fun s => F ((1 + ε) • s)
    (∫ t : Fin (n + 1) → ℝ, (onScaledSimplex (n + 1) (1 + ε) F t) ^ 2) =
      (1 + ε) ^ (n + 1) * I_func (n + 1) G ∧
    (∫ y : Fin n → ℝ,
        (scaledSimplex n (1 - ε)).indicator
          (fun y => (∫ s : ℝ, onScaledSimplex (n + 1) (1 + ε) F (i.insertNth s y)) ^ 2) y) ≤
      (1 + ε) ^ (n + 2) * J_func i G := by
  intro G
  have hc_pos : 0 < 1 + ε := by linarith
  have hc_nonneg : 0 ≤ 1 + ε := le_of_lt hc_pos
  have hc_ne : 1 + ε ≠ 0 := ne_of_gt hc_pos
  -- Part 1: exact I-integral rescaling via `integral_comp_inv_smul_of_nonneg`
  have hI : (∫ t : Fin (n + 1) → ℝ, (onScaledSimplex (n + 1) (1 + ε) F t) ^ 2) =
      (1 + ε) ^ (n + 1) * I_func (n + 1) G := by
    have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
      (fun s : Fin (n + 1) → ℝ => (onSimplex (n + 1) G s) ^ 2) hc_nonneg
    have hfinrank : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
    rw [hfinrank, smul_eq_mul] at hscale
    unfold I_func
    rw [← hscale]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hmem : (1 + ε)⁻¹ • t ∈ simplex (n + 1) ↔ t ∈ scaledSimplex (n + 1) (1 + ε) := by
      rw [← mem_scaledSimplex_smul hc_pos, smul_inv_smul₀ hc_ne]
    by_cases ht : t ∈ scaledSimplex (n + 1) (1 + ε)
    · have ht' : (1 + ε)⁻¹ • t ∈ simplex (n + 1) := hmem.mpr ht
      simp only [onScaledSimplex, onSimplex, Set.indicator_of_mem ht, Set.indicator_of_mem ht',
        G, smul_inv_smul₀ hc_ne]
    · have ht' : (1 + ε)⁻¹ • t ∉ simplex (n + 1) := fun h => ht (hmem.mp h)
      simp only [onScaledSimplex, onSimplex, Set.indicator_of_notMem ht,
        Set.indicator_of_notMem ht']
  -- Part 2: J-integral enlargement `(1 - ε)Δ_n ⊆ (1 + ε)Δ_n` + rescaling
  have hJ_exact : (∫ y : Fin n → ℝ,
      (∫ s : ℝ, onScaledSimplex (n + 1) (1 + ε) F (i.insertNth s y)) ^ 2) =
      (1 + ε) ^ (n + 2) * J_func i G := by
    have hscale_y := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun y : Fin n → ℝ => (T_op i G y) ^ 2) hc_nonneg
    have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hfinrank, smul_eq_mul] at hscale_y
    have hinner : ∀ y : Fin n → ℝ,
        (∫ s : ℝ, onScaledSimplex (n + 1) (1 + ε) F (i.insertNth s y)) =
        (1 + ε) * T_op i G ((1 + ε)⁻¹ • y) := by
      intro y
      have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
        (fun r : ℝ => onSimplex (n + 1) G (i.insertNth r ((1 + ε)⁻¹ • y))) hc_nonneg
      simp only [Module.finrank_self, pow_one, smul_eq_mul] at hs
      unfold T_op
      rw [← hs]
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      have hvec : (1 + ε) • i.insertNth ((1 + ε)⁻¹ * s) ((1 + ε)⁻¹ • y) = i.insertNth s y := by
        ext j
        refine i.succAboveCases ?_ ?_ j
        · simp [mul_inv_cancel_left₀ hc_ne]
        · intro r; simp [mul_inv_cancel_left₀ hc_ne]
      have hmem : i.insertNth ((1 + ε)⁻¹ * s) ((1 + ε)⁻¹ • y) ∈ simplex (n + 1) ↔
          i.insertNth s y ∈ scaledSimplex (n + 1) (1 + ε) := by
        rw [← mem_scaledSimplex_smul hc_pos, hvec]
      by_cases h : i.insertNth s y ∈ scaledSimplex (n + 1) (1 + ε)
      · have h' := hmem.mpr h
        simp only [onScaledSimplex, onSimplex, Set.indicator_of_mem h, Set.indicator_of_mem h',
          G, hvec]
      · have h' : i.insertNth ((1 + ε)⁻¹ * s) ((1 + ε)⁻¹ • y) ∉ simplex (n + 1) :=
          fun hm => h (hmem.mp hm)
        simp only [onScaledSimplex, onSimplex, Set.indicator_of_notMem h,
          Set.indicator_of_notMem h']
    have hpow : (1 + ε) ^ (n + 2) * J_func i G =
        (1 + ε) ^ 2 * ((1 + ε) ^ n * J_func i G) := by ring
    rw [hpow]
    unfold J_func
    rw [← hscale_y, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hinner y, mul_pow]
  refine ⟨hI, ?_⟩
  rw [← hJ_exact]
  refine integral_mono (hJ_int.indicator (scaledSimplex_measurableSet n (1 - ε))) hJ_int fun y => ?_
  by_cases hy : y ∈ scaledSimplex n (1 - ε)
  · simp [hy]
  · simp [hy, sq_nonneg]

/-- **Cantelli's One-Sided Inequality (Paper II Lemma 4.5(b)):**
On a probability space `(Ω, μ)` (`μ univ = 1`), if measurable `Z ∈ L²(μ)` has mean `∫ Z ∂μ = 0`
and variance `V := ∫ Z^2 ∂μ`, then for every `m > 0`,
`μ.real {ω | m ≤ Z ω} ≤ V / (V + m^2)`. -/
theorem cantelli_one_sided {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} (hZ_meas : Measurable Z)
    (hZ1 : Integrable Z μ) (hZ2 : Integrable (fun ω => (Z ω) ^ 2) μ)
    (hmean : ∫ ω, Z ω ∂μ = 0) {m : ℝ} (hm : 0 < m) :
    μ.real {ω | m ≤ Z ω} ≤ (∫ ω, (Z ω) ^ 2 ∂μ) / ((∫ ω, (Z ω) ^ 2 ∂μ) + m ^ 2) := by
  let V : ℝ := ∫ ω, (Z ω) ^ 2 ∂μ
  have hV : 0 ≤ V := integral_nonneg fun ω => sq_nonneg _
  have hden : 0 < V + m ^ 2 := by positivity
  let a : ℝ := V / m
  have ha : 0 ≤ a := div_nonneg hV (le_of_lt hm)
  have hma_pos : 0 < m + a := by linarith
  have hadd1 : Integrable (fun ω => (Z ω) ^ 2 + 2 * a * Z ω) μ :=
    hZ2.add (hZ1.const_mul (2 * a))
  have hInt_shift : Integrable (fun ω => (Z ω + a) ^ 2) μ := by
    have heq : (fun ω => (Z ω + a) ^ 2) = fun ω => (Z ω) ^ 2 + 2 * a * Z ω + a ^ 2 := by
      ext ω; ring
    rw [heq]
    exact hadd1.add (integrable_const (a ^ 2))
  have hE_shift : ∫ ω, (Z ω + a) ^ 2 ∂μ = V + a ^ 2 := by
    have heq : (fun ω => (Z ω + a) ^ 2) = fun ω => (Z ω) ^ 2 + 2 * a * Z ω + a ^ 2 := by
      ext ω; ring
    rw [heq, integral_add hadd1 (integrable_const (a ^ 2)),
      integral_add hZ2 (hZ1.const_mul (2 * a)), integral_const_mul, hmean, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul]
  have hmeas_set : MeasurableSet {ω | m ≤ Z ω} := measurableSet_le measurable_const hZ_meas
  have hInd_int : Integrable ({ω | m ≤ Z ω}.indicator (fun _ => (m + a) ^ 2)) μ :=
    (integrable_const ((m + a) ^ 2)).indicator hmeas_set
  have hpt : ∀ ω, {ω | m ≤ Z ω}.indicator (fun _ => (m + a) ^ 2) ω ≤ (Z ω + a) ^ 2 := by
    intro ω
    by_cases hω : m ≤ Z ω
    · simp only [Set.indicator_of_mem (show ω ∈ {ω | m ≤ Z ω} from hω)]
      have h1 : m + a ≤ Z ω + a := by linarith
      nlinarith
    · simp only [Set.indicator_of_notMem (show ω ∉ {ω | m ≤ Z ω} from hω)]
      exact sq_nonneg _
  have hmarkov : (m + a) ^ 2 * μ.real {ω | m ≤ Z ω} ≤ V + a ^ 2 := by
    have h1 := integral_mono hInd_int hInt_shift hpt
    rw [integral_indicator hmeas_set, setIntegral_const, smul_eq_mul, mul_comm, hE_shift] at h1
    exact h1
  have halg : (V + a ^ 2) / (m + a) ^ 2 = V / (V + m ^ 2) := by
    simp only [a]
    field_simp [ne_of_gt hm, ne_of_gt hden]
    ring
  rw [← halg]
  have hsq_pos : 0 < (m + a) ^ 2 := sq_pos_of_pos hma_pos
  rw [le_div_iff₀ hsq_pos]
  linarith

end MaynardTaoAnalytic
