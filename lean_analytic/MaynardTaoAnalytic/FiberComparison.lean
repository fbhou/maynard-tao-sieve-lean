module

public import MaynardTaoAnalytic.BlockCompressionMain

@[expose] public section

/-! A fiber Cauchy--Schwarz comparison for non-affine weights. Only
continuity on the open-length fibers is needed. -/
namespace MaynardTaoAnalytic.Deficit
open Set MeasureTheory
open scoped Classical
noncomputable section

lemma sq_integrable {k : ℕ} (f : L2Simplex k) :
    IntegrableOn (fun x => (f x)^2) (simplex k) volume := by
  rw [← integrable_indicator_iff (simplex_measurableSet _)]
  convert L2Simplex.integrable_sq_onSimplex f using 1
  ext x; by_cases hx : x ∈ simplex k <;> simp [onSimplex,hx]

lemma weighted_integrable {k : ℕ} (f : L2Simplex k) {W : (Fin k → ℝ) → ℝ}
    (hW_meas : Measurable W) (hW_bounds : ∀ x ∈ simplex k, 0 ≤ W x ∧ W x ≤ 2) :
    IntegrableOn (fun x => W x * (f x)^2) (simplex k) volume := by
  have hf := sq_integrable f
  refine (hf.const_mul 2).mono' (hW_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet k)] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_bounds x hx).1, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hW_bounds x hx).2 (sq_nonneg _)

theorem general_fiber_bound {n : ℕ} (i : Fin (n+1)) {W : (Fin (n+1) → ℝ) → ℝ}
    {c : ℝ} (hW_meas : Measurable W) (hW_bounds : ∀ x ∈ simplex (n+1), 0 ≤ W x ∧ W x ≤ 2)
    (hprof : ∀ y ∈ simplex n, let L := 1-∑ j, y j
      0 < L → let w := fun t => W (i.insertNth t y)
      ContinuousOn w (Icc 0 L) ∧ (∀ t ∈ Icc 0 L, 0 < w t) ∧
      (∫ t in Icc 0 L, (w t)⁻¹) ≤ c)
    (f : L2Simplex (n+1)) :
    J_func i f ≤ c * ∫ x in simplex (n+1), W x * (f x)^2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hf2_int : Integrable (fun x => (simplex (n + 1)).indicator (fun x => (f x) ^ 2) x) volume := by
    convert L2Simplex.integrable_sq_onSimplex f using 1
    ext x
    by_cases hx : x ∈ simplex (n + 1) <;> simp [onSimplex, hx]
  have hWf2_int := (weighted_integrable f hW_meas hW_bounds).integrable_indicator
    (simplex_measurableSet _)
  have hprod_Wf2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hWf2_int
  have hprod_f2 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (simplex (n + 1)).indicator (fun x => (f x) ^ 2) (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hf2_int
  have hprod_f : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      onSimplex (n + 1) f (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex f)
  have hrhs_eq : ∫ x in simplex (n + 1), W x * (f x) ^ 2 =
      ∫ y : Fin n → ℝ, ∫ t : ℝ,
        (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) (i.insertNth t y) := by
    rw [← integral_indicator (simplex_measurableSet (n + 1)),
      ← hmp_symm.integral_comp' (g := (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2)),
      Measure.volume_eq_prod, integral_prod_symm _ hprod_Wf2]
    rfl
  rw [hrhs_eq, ← integral_const_mul]
  unfold J_func
  have hT2_int := T_op_sq_integrable i f
  refine integral_mono_ae hT2_int (hprod_Wf2.integral_prod_right.const_mul c) ?_
  have hf_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
      Integrable (fun t : ℝ => onSimplex (n + 1) f (i.insertNth t y)) volume := by
    have hsw := (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod_f
    exact hsw.prod_right_ae
  have hf2_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
      Integrable (fun t : ℝ =>
        (simplex (n + 1)).indicator (fun x => (f x) ^ 2) (i.insertNth t y)) volume := by
    have hsw := (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod_f2
    exact hsw.prod_right_ae
  filter_upwards [hf_ae, hf2_ae] with y hyf hyf2
  by_cases hy : y ∈ simplex n
  · set L : ℝ := 1 - ∑ j : Fin n, y j
    have hL_nn : 0 ≤ L := by simp only [L]; linarith [hy.2]
    have hT_eq : T_op i f y = ∫ t in Icc (0 : ℝ) L, f (i.insertNth t y) := by
      unfold T_op
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Icc (0 : ℝ) L
      · have hm : i.insertNth t y ∈ simplex (n + 1) :=
          (mem_simplex_insertNth i t y).mpr ⟨hy, ht.1, ht.2⟩
        simp [onSimplex, hm, ht]
      · have hm : i.insertNth t y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩
        simp [onSimplex, hm, ht]
    have hR_eq : ∫ t : ℝ, (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) (i.insertNth t y) =
        ∫ t in Icc (0 : ℝ) L, W (i.insertNth t y) * (f (i.insertNth t y)) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Icc (0 : ℝ) L
      · have hm : i.insertNth t y ∈ simplex (n + 1) :=
          (mem_simplex_insertNth i t y).mpr ⟨hy, ht.1, ht.2⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
      · have hm : i.insertNth t y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩
        simp [hm, ht]
    rw [hT_eq, hR_eq]
    by_cases hL0 : L = 0
    · rw [hL0]; simp
    · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
      have hgf_int : IntegrableOn (fun t => f (i.insertNth t y)) (Icc (0 : ℝ) L) volume := by
        rw [← integrable_indicator_iff measurableSet_Icc]
        convert hyf using 1; ext t
        by_cases ht : t ∈ Icc (0 : ℝ) L
        · have hm : i.insertNth t y ∈ simplex (n + 1) :=
            (mem_simplex_insertNth i t y).mpr ⟨hy, ht.1, ht.2⟩
          simp [onSimplex, hm, ht]
        · have hm : i.insertNth t y ∉ simplex (n + 1) := by
            rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩
          simp [onSimplex, hm, ht]
      have hgf2_int : IntegrableOn (fun t => (f (i.insertNth t y)) ^ 2) (Icc (0 : ℝ) L) volume := by
        rw [← integrable_indicator_iff measurableSet_Icc]
        convert hyf2 using 1; ext t
        by_cases ht : t ∈ Icc (0 : ℝ) L
        · have hm : i.insertNth t y ∈ simplex (n + 1) :=
            (mem_simplex_insertNth i t y).mpr ⟨hy, ht.1, ht.2⟩
          simp [hm, ht]
        · have hm : i.insertNth t y ∉ simplex (n + 1) := by
            rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩
          simp [hm, ht]
      obtain ⟨hc,hp,hc'⟩ := hprof y hy hL_pos
      refine (weighted_cauchy_schwarz_Icc hL_pos hp hc hgf_int hgf2_int).trans ?_
      exact mul_le_mul_of_nonneg_right hc' (setIntegral_nonneg measurableSet_Icc
        fun t ht => mul_nonneg (hp t ht).le (sq_nonneg _))
  · have hT0 : T_op i f y = 0 := by
      unfold T_op
      have hz : (fun t : ℝ => onSimplex (n + 1) f (i.insertNth t y)) = fun _ => 0 := by
        ext t
        have hm : i.insertNth t y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy'
        simp [onSimplex, hm]
      rw [hz, integral_zero]
    have hR0 : ∫ t : ℝ,
        (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) (i.insertNth t y) = 0 := by
      have hz : (fun t : ℝ =>
          (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) (i.insertNth t y)) = fun _ => 0 := by
        ext t
        have hm : i.insertNth t y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy'
        simp [hm]
      rw [hz, integral_zero]
    rw [hT0, hR0]; simp

end
end MaynardTaoAnalytic.Deficit
