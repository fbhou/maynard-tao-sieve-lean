module

public import MaynardTaoAnalytic.TopLevelBridges

@[expose] public section

/-!
# Fiber Block-Norm Criterion, Polymath 8b Upper Bound, and Radius-Integration Lower Bounds

This module formalizes the foundational variational inequalities of Paper III:
1. `fiber_weighted_cs_bound`: weighted fiber Cauchy–Schwarz on `Δ_{n+1}`:
   `J_i(f) ≤ (log (1 / s) / (1 - s)) * ∫_{Δ_{n+1}} (s * (1 - ∑ x_j) + x_i) * f(x)^2`.
2. `fiber_block_norm_le`: sufficient condition for a block `u ≥ 0` to satisfy `M(u) ≤ L`
   whenever `0 < s_i < 1`, `∑_{u_i > 0} s_i ≤ 1`, and `u_i * log(1/s_i)/(1 - s_i) ≤ L`.
3. `Mk_le_k_log_k_div`: Polymath 8b upper bound `M_k ≤ k * log k / (k - 1)` for all `k ≥ 2`.
4. `integral_simplex_slack_pow` & `Mk_ge_two_k_div`: exact simplex slack-power integral
   `∫_{Δ_k} (1 - ∑ x_j)^m = m! / (k + m)!` and constant-trial lower bound `M_k ≥ 2k / (k + 1)`.
5. `M4_ge_384_div_217`: elementary linear-slack trial `F(x) = 1 + 2(1 - ∑ x_i)` on `Δ_4`
   certifying `M_4 ≥ 384 / 217 > 7 / 4` (used in clique collapse at `ω = 4`).
6. `Mk_ge_radius_E` and `Mk_ge_log_sub_one`: radius-integration lower bound
   `M_k ≥ ∫_{0}^∞ e^{-x} / (1/k + x) dx ≥ log(k + 1) - 1` for all `k ≥ 1`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Weighted Fiber Cauchy–Schwarz and Block-Norm Criterion -/

/-- Exact 1D logarithmic weight integral: for `L > 0` and `0 < s < 1`,
`∫ t in Icc 0 L, (L + (1/s - 1) * t)⁻¹ = s * log(1 / s) / (1 - s)`. -/
lemma integral_inv_affine_fiber {L s : ℝ} (hL : 0 < L) (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ t in Icc (0 : ℝ) L, (L + (1 / s - 1) * t)⁻¹ = s * Real.log (1 / s) / (1 - s) := by
  set a : ℝ := 1 / s - 1
  have ha_pos : 0 < a := by
    have : 1 < 1 / s := (one_lt_div hs0).mpr hs1
    linarith
  have h1a : 1 + a = 1 / s := by simp [a]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hL)]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) L,
      HasDerivAt (fun x => Real.log (L + a * x) / a) (L + a * t)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le (le_of_lt hL)] at ht
    have hpos : 0 < L + a * t := by nlinarith [ht.1]
    have hlin : HasDerivAt (fun x => L + a * x) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).const_add L
    have hlog : HasDerivAt (fun x => Real.log (L + a * x)) (a / (L + a * t)) t := by
      simpa [div_eq_mul_inv, mul_comm] using hlin.log (ne_of_gt hpos)
    convert hlog.div_const a using 1
    field_simp [ne_of_gt ha_pos, ne_of_gt hpos]
  have hcont : ContinuousOn (fun t => (L + a * t)⁻¹) (uIcc (0 : ℝ) L) := by
    rw [Set.uIcc_of_le (le_of_lt hL)]
    refine ContinuousOn.inv₀ (by fun_prop) fun t ht => ?_
    have : 0 < L + a * t := by nlinarith [ht.1]
    exact ne_of_gt this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hL_ne : L ≠ 0 := ne_of_gt hL
  have hLa : L + a * L = L * (1 / s) := by
    have : L + a * L = L * (1 + a) := by ring
    rw [this, h1a]
  have hlog_diff : Real.log (L + a * L) - Real.log (L + a * 0) = Real.log (1 / s) := by
    rw [mul_zero, add_zero, hLa, Real.log_mul hL_ne (ne_of_gt (one_div_pos.mpr hs0))]
    ring
  rw [← sub_div, hlog_diff]
  have h1s_ne : 1 - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs1)
  have hs_ne : s ≠ 0 := ne_of_gt hs0
  have ha_eq : a = (1 - s) / s := by simp [a]; field_simp [hs_ne]
  rw [ha_eq]
  field_simp [h1s_ne, hs_ne]

/-- 1D weighted Cauchy–Schwarz on `[0, L]`: for positive continuous weight `w` on `[0, L]`,
`(∫ t in Icc 0 L, g t)² ≤ (∫ t in Icc 0 L, (w t)⁻¹) * (∫ t in Icc 0 L, w t * (g t)²)`. -/
lemma weighted_cauchy_schwarz_Icc {L : ℝ} (hL : 0 < L) {w g : ℝ → ℝ}
    (hw_pos : ∀ t ∈ Icc (0 : ℝ) L, 0 < w t)
    (hw_cont : ContinuousOn w (Icc (0 : ℝ) L))
    (hg_int : IntegrableOn g (Icc (0 : ℝ) L) volume)
    (hg2_int : IntegrableOn (fun t => (g t) ^ 2) (Icc (0 : ℝ) L) volume) :
    (∫ t in Icc (0 : ℝ) L, g t) ^ 2 ≤
      (∫ t in Icc (0 : ℝ) L, (w t)⁻¹) * (∫ t in Icc (0 : ℝ) L, w t * (g t) ^ 2) := by
  set I1 : ℝ := ∫ t in Icc (0 : ℝ) L, (w t)⁻¹
  set I2 : ℝ := ∫ t in Icc (0 : ℝ) L, w t * (g t) ^ 2
  set J : ℝ := ∫ t in Icc (0 : ℝ) L, g t
  have hw_inv_cont : ContinuousOn (fun t => (w t)⁻¹) (Icc (0 : ℝ) L) :=
    hw_cont.inv₀ fun t ht => ne_of_gt (hw_pos t ht)
  have hI1_int : IntegrableOn (fun t => (w t)⁻¹) (Icc (0 : ℝ) L) volume :=
    hw_inv_cont.integrableOn_Icc
  have hI2_int : IntegrableOn (fun t => w t * (g t) ^ 2) (Icc (0 : ℝ) L) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    refine (hg2_int.const_mul (max M 0)).mono' ?_ ?_
    · exact (hw_cont.aestronglyMeasurable measurableSet_Icc).mul hg2_int.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hw_pos t ht), abs_of_nonneg (sq_nonneg _)]
      have hwt : w t ≤ max M 0 := le_trans
        (by simpa [Real.norm_eq_abs, abs_of_pos (hw_pos t ht)] using hM t ht) (le_max_left M 0)
      exact mul_le_mul_of_nonneg_right hwt (sq_nonneg _)
  have hI1_pos : 0 < I1 := by
    obtain ⟨m, hm_mem, hm_min⟩ :=
      isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (le_of_lt hL)) hw_inv_cont
    have hm_pos : 0 < (w m)⁻¹ := inv_pos.mpr (hw_pos m hm_mem)
    calc 0 < (w m)⁻¹ * L := mul_pos hm_pos hL
      _ = ∫ _t in Icc (0 : ℝ) L, (w m)⁻¹ := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (le_of_lt hL), mul_comm]
      _ ≤ I1 := setIntegral_mono_on (integrableOn_const (by simp)) hI1_int measurableSet_Icc
          fun t ht => hm_min ht
  have hquad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * I1 - 2 * lam * J + I2 := by
    intro lam
    have hnonneg : ∀ t ∈ Icc (0 : ℝ) L,
        0 ≤ lam ^ 2 * (w t)⁻¹ - 2 * lam * g t + w t * (g t) ^ 2 := by
      intro t ht
      have hwt : 0 < w t := hw_pos t ht
      have hsq : 0 ≤ (lam - w t * g t) ^ 2 / w t := div_nonneg (sq_nonneg _) (le_of_lt hwt)
      have heq : (lam - w t * g t) ^ 2 / w t =
          lam ^ 2 * (w t)⁻¹ - 2 * lam * g t + w t * (g t) ^ 2 := by
        field_simp [ne_of_gt hwt]; ring
      linarith
    have hint1 : IntegrableOn (fun t => lam ^ 2 * (w t)⁻¹ - 2 * lam * g t)
        (Icc (0 : ℝ) L) volume :=
      (hI1_int.const_mul (lam ^ 2)).sub (hg_int.const_mul (2 * lam))
    have h0 : 0 ≤ ∫ t in Icc (0 : ℝ) L, (lam ^ 2 * (w t)⁻¹ - 2 * lam * g t + w t * (g t) ^ 2) :=
      setIntegral_nonneg measurableSet_Icc hnonneg
    rw [integral_add hint1 hI2_int, integral_sub (hI1_int.const_mul _) (hg_int.const_mul _),
      integral_const_mul, integral_const_mul] at h0
    exact h0
  have hopt := hquad (J / I1)
  have hI1_ne : I1 ≠ 0 := ne_of_gt hI1_pos
  have hsimp : (J / I1) ^ 2 * I1 - 2 * (J / I1) * J + I2 = I2 - J ^ 2 / I1 := by
    field_simp [hI1_ne]; ring
  rw [hsimp] at hopt
  have hdiv : J ^ 2 / I1 ≤ I2 := by linarith
  rwa [div_le_iff₀ hI1_pos, mul_comm] at hdiv

/-- **Weighted Fiber Cauchy–Schwarz on `Δ_{n+1}`:**
For any `f ∈ L²(Δ_{n+1})`, coordinate `i`, and fiber parameter `0 < s < 1`,
`J_i(f) ≤ (log(1/s) / (1 - s)) * ∫_{Δ_{n+1}} (s * (1 - ∑_j x_j) + x_i) * f(x)² dx`. -/
theorem fiber_weighted_cs_bound {n : ℕ} (i : Fin (n + 1)) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (f : L2Simplex (n + 1)) :
    J_func i f ≤ (Real.log (1 / s) / (1 - s)) *
      ∫ x in simplex (n + 1), (s * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  let c : ℝ := Real.log (1 / s) / (1 - s)
  have hc_nn : 0 ≤ c :=
    div_nonneg (Real.log_nonneg ((one_le_div hs0).mpr (le_of_lt hs1))) (by linarith)
  let W : (Fin (n + 1) → ℝ) → ℝ := fun x => s * (1 - ∑ j : Fin (n + 1), x j) + x i
  have hW_meas : Measurable W := by unfold W; fun_prop
  have hW_bounds : ∀ x ∈ simplex (n + 1), 0 ≤ W x ∧ W x ≤ 1 := by
    intro x hx
    have hsum1 : ∑ j : Fin (n + 1), x j ≤ 1 := hx.2
    have hxi0 : 0 ≤ x i := hx.1 i
    have hxi_le : x i ≤ ∑ j : Fin (n + 1), x j :=
      Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    exact ⟨by unfold W; nlinarith, by unfold W; nlinarith⟩
  have hf2_int : Integrable (fun x => (simplex (n + 1)).indicator (fun x => (f x) ^ 2) x) volume := by
    convert L2Simplex.integrable_sq_onSimplex f using 1
    ext x
    by_cases hx : x ∈ simplex (n + 1) <;> simp [onSimplex, hx]
  have hWf2_int :
      Integrable (fun x => (simplex (n + 1)).indicator (fun x => W x * (f x) ^ 2) x) volume := by
    rw [integrable_indicator_iff (simplex_measurableSet (n + 1))]
    have hf2_on : IntegrableOn (fun x => (f x) ^ 2) (simplex (n + 1)) volume :=
      (integrable_indicator_iff (simplex_measurableSet (n + 1))).mp hf2_int
    refine hf2_on.mono' (hW_meas.aestronglyMeasurable.mul hf2_on.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet (n + 1))] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_bounds x hx).1, abs_of_nonneg (sq_nonneg (f x))]
    exact mul_le_of_le_one_left (sq_nonneg (f x)) (hW_bounds x hx).2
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
  have hT2_int : Integrable (fun y : Fin n → ℝ => (T_op i f y) ^ 2) volume := by
    have hF1_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        onSimplex (n + 1) f (i.insertNth p.2 p.1)) (volume.prod volume) :=
      (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod_f
    have hF2_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
        (onSimplex (n + 1) f (i.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          (onSimplex (n + 1) f (e.symm p)) ^ 2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
          (L2Simplex.integrable_sq_onSimplex f)
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    refine hF2_prod.integral_prod_left.mono' (hF1_prod.integral_prod_left.aestronglyMeasurable.pow 2) ?_
    filter_upwards [hF1_prod.prod_right_ae, hF2_prod.prod_right_ae] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ simplex n
    · let Ly : ℝ := 1 - ∑ j : Fin n, y j
      have hLy0 : 0 ≤ Ly := by simp only [Ly]; linarith [hy.2]
      have hLy1 : Ly ≤ 1 := by
        simp only [Ly]
        have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j
        linarith
      have hsupp : ∀ t : ℝ, t ∉ Icc 0 Ly → onSimplex (n + 1) f (i.insertNth t y) = 0 := fun t ht =>
        Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩) f
      have hcs := bochner_cauchy_schwarz_Icc hLy0 hsupp hy1 hy2
      exact le_trans hcs (mul_le_of_le_one_left
        (integral_nonneg fun _ => sq_nonneg _) hLy1)
    · have hT0 : T_op i f y = 0 := by
        unfold T_op onSimplex
        have : (fun t : ℝ => (simplex (n + 1)).indicator f (i.insertNth t y)) = fun _ => 0 := by
          ext t
          exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') f
        rw [this, integral_zero]
      rw [hT0, zero_pow two_ne_zero]
      exact integral_nonneg fun _ => sq_nonneg _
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
        ∫ t in Icc (0 : ℝ) L, (s * (L - t) + t) * (f (i.insertNth t y)) ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ∈ Icc (0 : ℝ) L
      · have hm : i.insertNth t y ∈ simplex (n + 1) :=
          (mem_simplex_insertNth i t y).mpr ⟨hy, ht.1, ht.2⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem ht, W]
        have hsum : ∑ j : Fin (n + 1), (i.insertNth (α := fun _ => ℝ) t y) j =
            t + ∑ j : Fin n, y j :=
          (Fin.sum_univ_succAbove (fun j => (i.insertNth (α := fun _ => ℝ) t y) j) i).trans (by
            simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove])
        have hval : (i.insertNth (α := fun _ => ℝ) t y) i = t := Fin.insertNth_apply_same (α := fun _ => ℝ) i t y
        rw [hsum, hval]; simp only [L]; ring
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
      set a : ℝ := 1 / s - 1
      have ha_pos : 0 < a := by
        have : 1 < 1 / s := (one_lt_div hs0).mpr hs1
        linarith
      have hw_pos : ∀ t ∈ Icc (0 : ℝ) L, 0 < L + a * t := fun t ht => by nlinarith [ht.1]
      have hcs := weighted_cauchy_schwarz_Icc hL_pos hw_pos (by fun_prop) hgf_int hgf2_int
      rw [integral_inv_affine_fiber hL_pos hs0 hs1] at hcs
      have hrewrite : (fun t => (L + a * t) * (f (i.insertNth t y)) ^ 2) =
          fun t => s⁻¹ * ((s * (L - t) + t) * (f (i.insertNth t y)) ^ 2) := by
        ext t
        have hs_ne : s ≠ 0 := ne_of_gt hs0
        simp only [a]; field_simp [hs_ne]; ring
      rw [hrewrite, integral_const_mul] at hcs
      calc (∫ t in Icc (0 : ℝ) L, f (i.insertNth t y)) ^ 2
          ≤ s * Real.log (1 / s) / (1 - s) *
              (s⁻¹ * ∫ t in Icc (0 : ℝ) L, (s * (L - t) + t) * (f (i.insertNth t y)) ^ 2) := hcs
        _ = c * ∫ t in Icc (0 : ℝ) L, (s * (L - t) + t) * (f (i.insertNth t y)) ^ 2 := by
            simp only [c]; field_simp [ne_of_gt hs0, sub_ne_zero.mpr (ne_of_gt hs1)]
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

/-- **Block-Norm Criterion (Paper III Lemma):**
If `u ≥ 0`, `L ≥ 0`, and the positive coordinates of `u` admit numbers `0 < s_i < 1` with
`∑_{u_i > 0} s_i ≤ 1` and `u_i * log(1 / s_i) / (1 - s_i) ≤ L`, then `M_var u ≤ L`. -/
theorem fiber_block_norm_le {n : ℕ} {u s : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {L : ℝ} (hL : 0 ≤ L)
    (hs_range : ∀ i, 0 < u i → 0 < s i ∧ s i < 1)
    (hs_sum : ∑ i ∈ Finset.univ.filter (fun i => 0 < u i), s i ≤ 1)
    (hcoeff : ∀ i, 0 < u i → u i * (Real.log (1 / s i) / (1 - s i)) ≤ L) :
    M_var u ≤ L := by
  refine M_var_le_of_bound hu hL fun f => ?_
  rw [inner_A_u_self, ← L2Simplex.I_func_eq_norm_sq]
  set P : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => 0 < u i)
  have hsum_P : ∑ i : Fin (n + 1), u i * J_func i f = ∑ i ∈ P, u i * J_func i f := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
    have hle : u i ≤ 0 := not_lt.mp (by simpa [P] using hi)
    have h0 : u i = 0 := le_antisymm hle (hu i)
    simp [h0]
  rw [hsum_P]
  have hf2_int : IntegrableOn (fun x => (f x) ^ 2) (simplex (n + 1)) volume := by
    rw [← integrable_indicator_iff (simplex_measurableSet (n + 1))]
    convert L2Simplex.integrable_sq_onSimplex f using 1
    ext x; by_cases hx : x ∈ simplex (n + 1) <;> simp [onSimplex, hx]
  have hterm_int : ∀ i ∈ P, IntegrableOn
      (fun x => (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2) (simplex (n + 1)) volume := by
    intro i hi
    have hsi := hs_range i (Finset.mem_filter.mp hi).2
    refine hf2_int.mono' ?_ ?_
    · exact ((by fun_prop : Measurable fun x : Fin (n + 1) → ℝ =>
        s i * (1 - ∑ j : Fin (n + 1), x j) + x i).aestronglyMeasurable.mul hf2_int.aestronglyMeasurable)
    · filter_upwards [ae_restrict_mem (simplex_measurableSet (n + 1))] with x hx
      have hxi_le : x i ≤ ∑ j : Fin (n + 1), x j :=
        Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
      have hw0 : 0 ≤ s i * (1 - ∑ j : Fin (n + 1), x j) + x i := by nlinarith [hx.1 i, hx.2, hsi.1]
      have hw1 : s i * (1 - ∑ j : Fin (n + 1), x j) + x i ≤ 1 := by nlinarith [hx.1 i, hx.2, hsi.2]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_of_le_one_left (sq_nonneg _) hw1
  have hsum_int_and_eq : ∀ S : Finset (Fin (n + 1)), S ⊆ P →
      IntegrableOn (fun x => ∑ i ∈ S, (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2)
        (simplex (n + 1)) volume ∧
      (∫ x in simplex (n + 1), ∑ i ∈ S, (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2) =
      ∑ i ∈ S, ∫ x in simplex (n + 1), (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2 := by
    intro S hSP
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrableOn_zero, integral_zero _ _⟩
    | @insert a S ha ih =>
      have haP : a ∈ P := hSP (Finset.mem_insert_self a S)
      have hSP' : S ⊆ P := Finset.Subset.trans (Finset.subset_insert a S) hSP
      obtain ⟨hS_int, hS_eq⟩ := ih hSP'
      have hterm_a := hterm_int a haP
      refine ⟨?_, ?_⟩
      · simp_rw [Finset.sum_insert ha]
        exact hterm_a.add hS_int
      · simp_rw [Finset.sum_insert ha]
        rw [integral_add hterm_a hS_int, hS_eq]
  obtain ⟨hP_int, hP_eq⟩ := hsum_int_and_eq P (Finset.Subset.refl P)
  calc ∑ i ∈ P, u i * J_func i f
      ≤ ∑ i ∈ P, u i * ((Real.log (1 / s i) / (1 - s i)) *
          ∫ x in simplex (n + 1), (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hpos : 0 < u i := (Finset.mem_filter.mp hi).2
        have hsi := hs_range i hpos
        exact mul_le_mul_of_nonneg_left (fiber_weighted_cs_bound i hsi.1 hsi.2 f) (le_of_lt hpos)
    _ ≤ ∑ i ∈ P, L * ∫ x in simplex (n + 1),
          (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) * (f x) ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hpos : 0 < u i := (Finset.mem_filter.mp hi).2
        have hsi := hs_range i hpos
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (hcoeff i hpos) ?_
        refine setIntegral_nonneg (simplex_measurableSet (n + 1)) fun x hx => ?_
        exact mul_nonneg (by nlinarith [hx.1 i, hx.2, hsi.1]) (sq_nonneg _)
    _ = L * ∫ x in simplex (n + 1),
          (∑ i ∈ P, (s i * (1 - ∑ j : Fin (n + 1), x j) + x i)) * (f x) ^ 2 := by
        rw [← Finset.mul_sum, ← hP_eq]
        congr 1
        refine setIntegral_congr_fun (simplex_measurableSet (n + 1)) fun x _ => ?_
        rw [Finset.sum_mul]
    _ ≤ L * ∫ x in simplex (n + 1), (f x) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hL
        refine setIntegral_mono_on ?_ hf2_int (simplex_measurableSet (n + 1)) fun x hx => ?_
        · convert hP_int using 1; ext x; rw [Finset.sum_mul]
        · have hsum_le : ∑ i ∈ P, (s i * (1 - ∑ j : Fin (n + 1), x j) + x i) ≤ 1 := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul]
            have hS0 : 0 ≤ 1 - ∑ j : Fin (n + 1), x j := by linarith [hx.2]
            have h1 : (∑ i ∈ P, s i) * (1 - ∑ j : Fin (n + 1), x j) ≤ 1 - ∑ j : Fin (n + 1), x j :=
              mul_le_of_le_one_left hS0 hs_sum
            have h2 : ∑ i ∈ P, x i ≤ ∑ j : Fin (n + 1), x j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ => hx.1 j
            linarith
          exact mul_le_of_le_one_left (sq_nonneg _) hsum_le
    _ = L * I_func (n + 1) f := by
        congr 1
        unfold I_func
        rw [← integral_indicator (simplex_measurableSet (n + 1))]
        congr 1; ext x
        by_cases hx : x ∈ simplex (n + 1) <;> simp [onSimplex, hx]

/-- **Polymath 8b Upper Bound:** For every `k = n + 2 ≥ 2`,
`M_k ≤ k * log k / (k - 1)`. -/
theorem Mk_le_k_log_k_div (n : ℕ) :
    M_var (fun _ : Fin (n + 2) => (1 : ℝ)) ≤
      ((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) / (n + 1 : ℝ) := by
  have hk_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  have hk_gt1 : (1 : ℝ) < (n + 2 : ℝ) := by norm_cast; omega
  have hlog_nn : 0 ≤ Real.log (n + 2 : ℝ) := Real.log_nonneg (le_of_lt hk_gt1)
  have hL_nn : 0 ≤ ((n + 2 : ℝ) * Real.log (n + 2 : ℝ)) / (n + 1 : ℝ) := by positivity
  refine fiber_block_norm_le (s := fun _ => (1 : ℝ) / (n + 2 : ℝ))
    (fun _ => zero_le_one) hL_nn ?_ ?_ ?_
  · intro _ _
    exact ⟨one_div_pos.mpr hk_pos, (div_lt_one hk_pos).mpr hk_gt1⟩
  · have hfilt : (Finset.univ.filter fun _ : Fin (n + 2) => (0 : ℝ) < 1) = Finset.univ := by
      ext i; simp
    rw [hfilt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (n + 2 : ℝ) * (1 / (n + 2 : ℝ)) = 1 := by field_simp [ne_of_gt hk_pos]
    push_cast; linarith
  · intro _ _
    rw [one_mul, one_div_one_div]
    have hdenom : 1 - (1 : ℝ) / (n + 2 : ℝ) = (n + 1 : ℝ) / (n + 2 : ℝ) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [hdenom, div_div_eq_mul_div, mul_comm]

/-! ### Section 2: Exact Simplex Slack-Power Integrals, Constant Trial, and `M_4 ≥ 384/217` -/

/-- Exact 1D power integral `∫ t in Ioo 0 1, (1 - t)^p = 1 / (p + 1)`. -/
lemma integral_one_sub_pow_Ioo (p : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ p = 1 / ((p : ℝ) + 1) := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => -((1 - x) ^ (p + 1) / ((p : ℝ) + 1))) ((1 - t) ^ p) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (p + 1))
        (((p + 1 : ℕ) : ℝ) * (1 - t) ^ p * (-1)) t := h1.pow (p + 1)
    have h3 : HasDerivAt (fun x : ℝ => -((1 - x) ^ (p + 1) / ((p : ℝ) + 1)))
        (-((((p + 1 : ℕ) : ℝ) * (1 - t) ^ p * (-1)) / ((p : ℝ) + 1))) t :=
      (h2.div_const ((p : ℝ) + 1)).neg
    convert h3 using 1
    push_cast
    have hp : (p : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ => (1 - t) ^ p).intervalIntegrable 0 1)]
  simp [zero_pow (Nat.succ_ne_zero p)]

/-- Exact simplex slack-power integral: `∫_{Δ_k} (1 - ∑ x_j)^m = m! / (k + m)!`. -/
theorem integral_simplex_slack_pow :
    ∀ (k m : ℕ), ∫ x in simplex k, (1 - ∑ j : Fin k, x j) ^ m =
      (Nat.factorial m : ℝ) / (Nat.factorial (k + m) : ℝ)
  | 0, m => by
    have hsub : simplex 0 = Set.univ := by ext x; simp [simplex]
    rw [hsub, setIntegral_univ]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, one_pow, integral_const,
      smul_eq_mul, mul_one, zero_add]
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      have hpu : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
      rw [hpu, Measure.pi_pi]; simp
    have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [Measure.real, hvol, div_self hm_ne]
  | k + 1, m => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) 0
    have hmp : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) 0).symm
    have hcont : ContinuousOn (fun x : Fin (k + 1) → ℝ => (1 - ∑ j : Fin (k + 1), x j) ^ m)
        (simplex (k + 1)) := by fun_prop
    have hint_s : Integrable (fun x => (simplex (k + 1)).indicator
        (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) x) volume := by
      rw [integrable_indicator_iff (simplex_measurableSet (k + 1))]
      exact hcont.integrableOn_compact (simplex_isCompact (k + 1))
    have hprod : Integrable (fun p : ℝ × (Fin k → ℝ) =>
        (simplex (k + 1)).indicator (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm p))
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_s
    rw [← integral_indicator (simplex_measurableSet (k + 1)),
      ← hmp.integral_comp' (g := (simplex (k + 1)).indicator
        (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m)),
      Measure.volume_eq_prod, integral_prod _ hprod]
    -- Restrict outer t-integral to Ioo 0 1
    have houter : (∫ t : ℝ, ∫ y : Fin k → ℝ, (simplex (k + 1)).indicator
          (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, y))) =
        ∫ t in Ioo (0 : ℝ) 1, (1 - t) ^ (k + m) *
          ((Nat.factorial m : ℝ) / (Nat.factorial (k + m) : ℝ)) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae ?_
      have hbd : ({(0 : ℝ), (1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := by
        rw [mem_ae_iff, compl_compl]
        exact (Set.toFinite ({(0 : ℝ), (1 : ℝ)} : Set ℝ)).measure_zero volume
      filter_upwards [hbd] with t ht_ne
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp only [Set.indicator_of_mem ht]
        have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
        have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
          (fun v : Fin k → ℝ => (simplex (k + 1)).indicator
            (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, (1 - t) • v)))
          (le_of_lt h1t_pos)
        have hfinrank : Module.finrank ℝ (Fin k → ℝ) = k := by simp
        rw [hfinrank, smul_eq_mul] at hscale
        have hsimp : (fun y : Fin k → ℝ => (simplex (k + 1)).indicator
            (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, (1 - t) • ((1 - t)⁻¹ • y)))) =
            fun y => (simplex (k + 1)).indicator
              (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, y)) := by
          ext y; rw [smul_inv_smul₀ (ne_of_gt h1t_pos)]
        rw [hsimp] at hscale
        rw [hscale]
        have heq_v : (fun v : Fin k → ℝ => (simplex (k + 1)).indicator
            (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, (1 - t) • v))) =
            fun v => (1 - t) ^ m * (simplex k).indicator
              (fun v => (1 - ∑ j : Fin k, v j) ^ m) v := by
          ext v
          have hiff : e.symm (t, (1 - t) • v) ∈ simplex (k + 1) ↔ v ∈ simplex k := by
            change (0 : Fin (k + 1)).insertNth t ((1 - t) • v) ∈ simplex (k + 1) ↔ v ∈ simplex k
            rw [mem_simplex_insertNth]
            constructor
            · rintro ⟨h1, _, h2⟩
              have hmem : (1 - t) • v ∈ scaledSimplex k (1 - t) := ⟨h1.1, by linarith⟩
              exact (mem_scaledSimplex_smul h1t_pos v).mp hmem
            · intro hv
              have hmem : (1 - t) • v ∈ scaledSimplex k (1 - t) :=
                (mem_scaledSimplex_smul h1t_pos v).mpr hv
              exact ⟨⟨hmem.1, le_trans hmem.2 (by linarith [ht.1])⟩, le_of_lt ht.1, by linarith [hmem.2]⟩
          by_cases hv : v ∈ simplex k
          · simp only [Set.indicator_of_mem (hiff.mpr hv), Set.indicator_of_mem hv]
            have hsum : ∑ j : Fin (k + 1), (e.symm (t, (1 - t) • v)) j =
                t + (1 - t) * ∑ j : Fin k, v j := by
              change ∑ j : Fin (k + 1), ((0 : Fin (k + 1)).insertNth (α := fun _ => ℝ) t ((1 - t) • v)) j = _
              rw [Fin.sum_univ_succAbove _ 0]
              simp [Fin.insertNth_apply_same, Finset.mul_sum]
            rw [hsum]
            have : 1 - (t + (1 - t) * ∑ j : Fin k, v j) = (1 - t) * (1 - ∑ j : Fin k, v j) := by ring
            rw [this, mul_pow]
          · simp [Set.indicator_of_notMem (mt hiff.mp hv), Set.indicator_of_notMem hv]
        rw [heq_v, integral_const_mul, integral_indicator (simplex_measurableSet k),
          integral_simplex_slack_pow k m]
        rw [← mul_assoc, ← pow_add]
      · simp only [Set.indicator_of_notMem ht]
        have hz_out : t < 0 ∨ 1 < t := by
          simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at ht_ne
          simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
          rcases ht with h0 | h1
          · left; exact lt_of_le_of_ne h0 ht_ne.1
          · right; exact lt_of_le_of_ne h1 (Ne.symm ht_ne.2)
        have hzero : (fun y : Fin k → ℝ => (simplex (k + 1)).indicator
            (fun x => (1 - ∑ j : Fin (k + 1), x j) ^ m) (e.symm (t, y))) = fun _ => 0 := by
          ext y
          have hnot : e.symm (t, y) ∉ simplex (k + 1) := by
            change (0 : Fin (k + 1)).insertNth t y ∉ simplex (k + 1)
            rw [mem_simplex_insertNth]
            rintro ⟨hy, ht0, ht1⟩
            have hsum0 : 0 ≤ ∑ j : Fin k, y j := Finset.sum_nonneg fun j _ => hy.1 j
            rcases hz_out with hlt | hgt <;> linarith
          simp [hnot]
        rw [hzero, integral_zero]
    rw [houter, integral_mul_const, integral_one_sub_pow_Ioo (k + m)]
    have hfac : (Nat.factorial (k + 1 + m) : ℝ) = ((k + m : ℝ) + 1) * (Nat.factorial (k + m) : ℝ) := by
      have : k + 1 + m = (k + m) + 1 := by omega
      rw [this, Nat.factorial_succ]
      push_cast; ring
    rw [hfac]
    have h1 : (k + m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (Nat.factorial (k + m) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp [h1, h2]

/-- Exact volume of the standard simplex `Δ_k` equals `1 / k!`. -/
lemma integral_one_simplex (k : ℕ) :
    ∫ _x in simplex k, (1 : ℝ) = 1 / (Nat.factorial k : ℝ) := by
  simpa using integral_simplex_slack_pow k 0

/-- Helper: `L2Simplex` element for a polynomial in the slack `1 - ∑ x_j`. -/
noncomputable def slackPolyL2 (k : ℕ) (a b : ℝ) : L2Simplex k :=
  (MemLp.of_bound
    ((by fun_prop : Continuous fun x : Fin k → ℝ => a + b * (1 - ∑ j : Fin k, x j)).aestronglyMeasurable)
    (|a| + |b|)
    (by
      filter_upwards [ae_restrict_mem (simplex_measurableSet k)] with x hx
      have hS0 : 0 ≤ 1 - ∑ j : Fin k, x j := by linarith [hx.2]
      have hS1 : 1 - ∑ j : Fin k, x j ≤ 1 := by
        have : 0 ≤ ∑ j : Fin k, x j := Finset.sum_nonneg fun j _ => hx.1 j
        linarith
      rw [Real.norm_eq_abs]
      calc |a + b * (1 - ∑ j : Fin k, x j)|
          ≤ |a| + |b * (1 - ∑ j : Fin k, x j)| := abs_add_le _ _
        _ = |a| + |b| * (1 - ∑ j : Fin k, x j) := by rw [abs_mul, abs_of_nonneg hS0]
        _ ≤ |a| + |b| * 1 := by gcongr
        _ = |a| + |b| := by ring)).toLp _

/-- Exact `I_k` for `F(x) = a + b*(1 - ∑ x_j)` on `Δ_k`. -/
lemma I_func_slackPolyL2 (k : ℕ) (a b : ℝ) :
    I_func k (slackPolyL2 k a b) =
      a ^ 2 / (Nat.factorial k : ℝ) +
      2 * a * b / (Nat.factorial (k + 1) : ℝ) +
      2 * b ^ 2 / (Nat.factorial (k + 2) : ℝ) := by
  have hcoe : (slackPolyL2 k a b : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k]
      fun x => a + b * (1 - ∑ j : Fin k, x j) := MemLp.coeFn_toLp _
  have hsq : (fun x => ((slackPolyL2 k a b : (Fin k → ℝ) → ℝ) x) ^ 2) =ᵐ[μSimplex k]
      fun x => a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0 +
               (2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1 +
               b ^ 2 * (1 - ∑ j : Fin k, x j) ^ 2 := by
    filter_upwards [hcoe] with x hx
    rw [hx]; ring
  have hIeq : I_func k (slackPolyL2 k a b) =
      ∫ x in simplex k, ((slackPolyL2 k a b : (Fin k → ℝ) → ℝ) x) ^ 2 := by
    unfold I_func
    rw [← integral_indicator (simplex_measurableSet k)]
    congr 1; ext x; by_cases hx : x ∈ simplex k <;> simp [onSimplex, hx]
  rw [hIeq, integral_congr_ae hsq]
  have hint : ∀ m : ℕ, IntegrableOn (fun x : Fin k → ℝ => (1 - ∑ j : Fin k, x j) ^ m)
      (simplex k) volume := fun m =>
    (by fun_prop : Continuous fun x : Fin k → ℝ => (1 - ∑ j : Fin k, x j) ^ m).continuousOn.integrableOn_compact
      (simplex_isCompact k)
  have hadd1 : ∫ x in simplex k,
      (a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0 + (2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1 +
        b ^ 2 * (1 - ∑ j : Fin k, x j) ^ 2) =
      (∫ x in simplex k, (a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0 + (2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1)) +
      ∫ x in simplex k, (b ^ 2 * (1 - ∑ j : Fin k, x j) ^ 2) :=
    integral_add (((hint 0).const_mul _).add ((hint 1).const_mul _)) ((hint 2).const_mul _)
  have hadd2 : ∫ x in simplex k,
      (a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0 + (2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1) =
      (∫ x in simplex k, (a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0)) +
      ∫ x in simplex k, ((2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1) :=
    integral_add ((hint 0).const_mul _) ((hint 1).const_mul _)
  change ∫ x in simplex k,
      (a ^ 2 * (1 - ∑ j : Fin k, x j) ^ 0 + (2 * a * b) * (1 - ∑ j : Fin k, x j) ^ 1 +
        b ^ 2 * (1 - ∑ j : Fin k, x j) ^ 2) = _
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_simplex_slack_pow k 0, integral_simplex_slack_pow k 1, integral_simplex_slack_pow k 2]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    add_zero]
  ring

/-- Exact `J_i` for `F(x) = a + b*(1 - ∑ x_j)` on `Δ_{n+1}`. -/
lemma J_func_slackPolyL2 {n : ℕ} (i : Fin (n + 1)) (a b : ℝ) :
    J_func i (slackPolyL2 (n + 1) a b) =
      2 * a ^ 2 / (Nat.factorial (n + 2) : ℝ) +
      6 * a * b / (Nat.factorial (n + 3) : ℝ) +
      6 * b ^ 2 / (Nat.factorial (n + 4) : ℝ) := by
  have hcoe : (slackPolyL2 (n + 1) a b : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)]
      fun x => a + b * (1 - ∑ j : Fin (n + 1), x j) := MemLp.coeFn_toLp _
  -- Compute T_op i f y = a * L + (b / 2) * L^2 a.e. on Δ_n, 0 outside
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hcoe_vol : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume,
      onSimplex (n + 1) (slackPolyL2 (n + 1) a b) x =
      (simplex (n + 1)).indicator (fun x => a + b * (1 - ∑ j : Fin (n + 1), x j)) x := by
    have hcoe' := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hcoe
    filter_upwards [hcoe'] with x hx
    by_cases hm : x ∈ simplex (n + 1)
    · simp [onSimplex, hm, hx hm]
    · simp [onSimplex, hm]
  have hprod_ae : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
      onSimplex (n + 1) (slackPolyL2 (n + 1) a b) (i.insertNth p.2 p.1) =
      (simplex (n + 1)).indicator (fun x => a + b * (1 - ∑ j : Fin (n + 1), x j)) (i.insertNth p.2 p.1) := by
    have h1 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume,
        onSimplex (n + 1) (slackPolyL2 (n + 1) a b) (e.symm p) =
        (simplex (n + 1)).indicator (fun x => a + b * (1 - ∑ j : Fin (n + 1), x j)) (e.symm p) :=
      hmp_symm.quasiMeasurePreserving.ae hcoe_vol
    rw [Measure.volume_eq_prod] at h1
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
  have hT_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
      (T_op i (slackPolyL2 (n + 1) a b) y) ^ 2 =
      (simplex n).indicator (fun y =>
        (a * (1 - ∑ j : Fin n, y j) + (b / 2) * (1 - ∑ j : Fin n, y j) ^ 2) ^ 2) y := by
    filter_upwards [Measure.ae_ae_of_ae_prod hprod_ae] with y hy
    unfold T_op
    rw [integral_congr_ae hy]
    by_cases hym : y ∈ simplex n
    · simp only [Set.indicator_of_mem hym]
      set L : ℝ := 1 - ∑ j : Fin n, y j
      have hL0 : 0 ≤ L := by simp only [L]; linarith [hym.2]
      have hrew : (fun t : ℝ => (simplex (n + 1)).indicator
          (fun x => a + b * (1 - ∑ j : Fin (n + 1), x j)) (i.insertNth t y)) =
          (Icc (0 : ℝ) L).indicator (fun t => a + b * (L - t)) := by
        ext t
        by_cases ht : t ∈ Icc (0 : ℝ) L
        · have hm : i.insertNth t y ∈ simplex (n + 1) :=
            (mem_simplex_insertNth i t y).mpr ⟨hym, ht.1, ht.2⟩
          simp only [Set.indicator_of_mem hm, Set.indicator_of_mem ht]
          have hsum : ∑ j : Fin (n + 1), (i.insertNth (α := fun _ => ℝ) t y) j =
              t + ∑ j : Fin n, y j :=
            (Fin.sum_univ_succAbove (fun j => (i.insertNth (α := fun _ => ℝ) t y) j) i).trans (by
              simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove])
          rw [hsum]; simp only [L]; ring
        · have hm : i.insertNth t y ∉ simplex (n + 1) := by
            rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact ht ⟨h1, h2⟩
          simp [hm, ht]
      rw [hrew, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hL0]
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) L,
          HasDerivAt (fun x => a * x - (b / 2) * (L - x) ^ 2) (a + b * (L - t)) t := by
        intro t _
        have h1 : HasDerivAt (fun x : ℝ => a * x) a t := by simpa using (hasDerivAt_id t).const_mul a
        have h2 : HasDerivAt (fun x : ℝ => L - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub L
        have h3 : HasDerivAt (fun x : ℝ => (L - x) ^ 2) (((2 : ℕ) : ℝ) * (L - t) ^ (2 - 1) * (-1)) t :=
          h2.pow 2
        convert h1.sub (h3.const_mul (b / 2)) using 1; norm_num; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t => a + b * (L - t)).intervalIntegrable 0 L)]
      have hval : a * L - b / 2 * (L - L) ^ 2 - (a * 0 - b / 2 * (L - 0) ^ 2) =
          a * L + b / 2 * L ^ 2 := by ring
      rw [hval]
    · simp only [Set.indicator_of_notMem hym]
      have hz : (fun t : ℝ => (simplex (n + 1)).indicator
          (fun x => a + b * (1 - ∑ j : Fin (n + 1), x j)) (i.insertNth t y)) = fun _ => 0 := by
        ext t
        have hm : i.insertNth t y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hym hy'
        simp [hm]
      rw [hz, integral_zero, zero_pow two_ne_zero]
  unfold J_func
  rw [integral_congr_ae hT_ae, integral_indicator (simplex_measurableSet n)]
  have hexp : ∀ y : Fin n → ℝ,
      (a * (1 - ∑ j : Fin n, y j) + (b / 2) * (1 - ∑ j : Fin n, y j) ^ 2) ^ 2 =
      a ^ 2 * (1 - ∑ j : Fin n, y j) ^ 2 +
      (a * b) * (1 - ∑ j : Fin n, y j) ^ 3 +
      (b ^ 2 / 4) * (1 - ∑ j : Fin n, y j) ^ 4 := fun y => by ring
  simp_rw [hexp]
  have hint : ∀ m : ℕ, IntegrableOn (fun y : Fin n → ℝ => (1 - ∑ j : Fin n, y j) ^ m)
      (simplex n) volume := fun m =>
    (by fun_prop : Continuous fun y : Fin n → ℝ => (1 - ∑ j : Fin n, y j) ^ m).continuousOn.integrableOn_compact
      (simplex_isCompact n)
  have hadd1 : ∫ x in simplex n,
      (a ^ 2 * (1 - ∑ j : Fin n, x j) ^ 2 + a * b * (1 - ∑ j : Fin n, x j) ^ 3 +
        b ^ 2 / 4 * (1 - ∑ j : Fin n, x j) ^ 4) =
      (∫ x in simplex n, (a ^ 2 * (1 - ∑ j : Fin n, x j) ^ 2 + a * b * (1 - ∑ j : Fin n, x j) ^ 3)) +
      ∫ x in simplex n, (b ^ 2 / 4 * (1 - ∑ j : Fin n, x j) ^ 4) :=
    integral_add (((hint 2).const_mul _).add ((hint 3).const_mul _)) ((hint 4).const_mul _)
  have hadd2 : ∫ x in simplex n,
      (a ^ 2 * (1 - ∑ j : Fin n, x j) ^ 2 + a * b * (1 - ∑ j : Fin n, x j) ^ 3) =
      (∫ x in simplex n, (a ^ 2 * (1 - ∑ j : Fin n, x j) ^ 2)) +
      ∫ x in simplex n, (a * b * (1 - ∑ j : Fin n, x j) ^ 3) :=
    integral_add ((hint 2).const_mul _) ((hint 3).const_mul _)
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_simplex_slack_pow n 2, integral_simplex_slack_pow n 3, integral_simplex_slack_pow n 4]
  have h2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  have h4 : (Nat.factorial 4 : ℝ) = 24 := by norm_num
  rw [h2, h3, h4]
  ring

/-- **Constant-Trial Lower Bound:** For every `k = n + 1 ≥ 1`, `M_k ≥ 2k / (k + 1)`. -/
theorem Mk_ge_two_k_div (n : ℕ) :
    2 * (n + 1 : ℝ) / (n + 2 : ℝ) ≤ M_var (fun _ : Fin (n + 1) => (1 : ℝ)) := by
  let f : L2Simplex (n + 1) := slackPolyL2 (n + 1) 1 0
  have hI : I_func (n + 1) f = 1 / (Nat.factorial (n + 1) : ℝ) := by
    simpa [f] using I_func_slackPolyL2 (n + 1) 1 0
  have hI_pos : 0 < I_func (n + 1) f := by
    rw [hI]; exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _))
  have hJ : ∀ i : Fin (n + 1), J_func i f = 2 / (Nat.factorial (n + 2) : ℝ) := fun i => by
    simpa [f] using J_func_slackPolyL2 i 1 0
  have hle := sum_J_le_M_var_I (fun _ : Fin (n + 1) => (1 : ℝ)) f
  simp only [one_mul, hJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hI] at hle
  have hfac : (Nat.factorial (n + 2) : ℝ) = (n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hfac] at hle
  have hfn_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdiv : 2 * (n + 1 : ℝ) / (n + 2 : ℝ) * (1 / (Nat.factorial (n + 1) : ℝ)) ≤
      M_var (fun _ : Fin (n + 1) => (1 : ℝ)) * (1 / (Nat.factorial (n + 1) : ℝ)) := by
    have heq : (↑(n + 1) : ℝ) * (2 / ((n + 2 : ℝ) * (Nat.factorial (n + 1) : ℝ))) =
        2 * (n + 1 : ℝ) / (n + 2 : ℝ) * (1 / (Nat.factorial (n + 1) : ℝ)) := by
      push_cast; field_simp [ne_of_gt hfn_pos]
    linarith [hle]
  exact le_of_mul_le_mul_right hdiv (one_div_pos.mpr hfn_pos)

/-- **Elementary Linear-Slack Trial on `Δ_4` (Clique Collapse at `ω = 4`):**
Taking `F(x) = 1 + 2(1 - ∑ x_i)` on `Δ_4` gives `M_4 ≥ 384 / 217 > 7 / 4`. -/
theorem M4_ge_384_div_217 :
    (384 : ℝ) / 217 ≤ M_var (fun _ : Fin 4 => (1 : ℝ)) := by
  let f : L2Simplex 4 := slackPolyL2 4 1 2
  have hI : I_func 4 f = 31 / 360 := by
    have h := I_func_slackPolyL2 4 1 2
    norm_num [Nat.factorial] at h
    exact h
  have hJ : ∀ i : Fin 4, J_func i f = 4 / 105 := fun i => by
    have h := J_func_slackPolyL2 i 1 2
    norm_num [Nat.factorial] at h
    exact h
  have hle := sum_J_le_M_var_I (fun _ : Fin 4 => (1 : ℝ)) f
  simp only [one_mul, hJ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hI] at hle
  norm_num at hle
  linarith

/-- Strict consequence `7 / 4 < M_4`. -/
theorem M4_gt_seven_fourths :
    (7 : ℝ) / 4 < M_var (fun _ : Fin 4 => (1 : ℝ)) := by
  linarith [M4_ge_384_div_217]

/-! ### Section 3: Radius-Integration Lower Bound `M_n ≥ E(1/n) ≥ log(n + 1) - 1` -/

/-- The exponential-integral quantity `E(a) = ∫_{0}^∞ e^{-x} / (a + x) dx` for `a > 0`. -/
noncomputable def radiusE (a : ℝ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), Real.exp (-x) / (a + x)

lemma integrableOn_exp_neg_Ioi :
    IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi (0 : ℝ)) volume := by
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) x := (hasDerivAt_id x).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-x) * (-1)) x := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-x) * (-1))) x := h2.neg
    simpa using h3
  have htend : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).neg
  exact integrableOn_Ioi_deriv_of_nonneg
    ((by fun_prop : Continuous fun t : ℝ => -Real.exp (-t)).continuousWithinAt)
    hderiv
    (fun x _ => (Real.exp_pos _).le) htend

lemma integrableOn_exp_div_add {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) / (a + x)) (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_Ioi.const_mul a⁻¹).mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      ne_of_gt (by linarith [Set.mem_Ioi.mp hx])).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hax : 0 < a + x := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le hax.le)]
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (inv_anti₀ ha (by linarith [Set.mem_Ioi.mp hx] : a ≤ a + x))
        (Real.exp_pos (-x)).le

lemma integrableOn_exp_div_add_sq {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) / (a + x) ^ 2) (Ioi (0 : ℝ)) volume := by
  refine (integrableOn_exp_neg_Ioi.const_mul (a ^ 2)⁻¹).mono' ?_ ?_
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx =>
      ne_of_gt (sq_pos_of_pos (by linarith [Set.mem_Ioi.mp hx]))).aestronglyMeasurable measurableSet_Ioi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hax : a ≤ a + x := by linarith [Set.mem_Ioi.mp hx]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    have hsq : a ^ 2 ≤ (a + x) ^ 2 := sq_le_sq' (by linarith) hax
    simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos ha) hsq) (Real.exp_pos (-x)).le

lemma radiusE_ge_log_sub_one {n : ℕ} :
    Real.log ((n + 1 : ℝ) + 1) - 1 ≤ radiusE (1 / (n + 1 : ℝ)) := by
  set a : ℝ := 1 / (n + 1 : ℝ)
  have ha : 0 < a := by positivity
  have hint := integrableOn_exp_div_add ha
  have hmono : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) ≤ radiusE a := by
    unfold radiusE
    refine setIntegral_mono_set hint ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      exact div_nonneg (Real.exp_pos _).le (by linarith [Set.mem_Ioi.mp hx])
    · exact Eventually.of_forall fun x hx => Set.mem_Ioi.mpr hx.1
  have h1mx : ∫ x in Ioo (0 : ℝ) 1, ((1 - x) / (a + x)) ≤
      ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) := by
    have hc1 : ContinuousOn (fun x : ℝ => (1 - x) / (a + x)) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1])
    have hc2 : ContinuousOn (fun x : ℝ => Real.exp (-x) / (a + x)) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1])
    refine setIntegral_mono_on (hc1.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hc2.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun x hx => ?_
    have hax : 0 < a + x := by linarith [hx.1]
    have hexp : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    exact div_le_div_of_nonneg_right hexp (le_of_lt hax)
  have hsplit : ∫ x in Ioo (0 : ℝ) 1, ((1 : ℝ) / (a + x) - 1) ≤
      ∫ x in Ioo (0 : ℝ) 1, ((1 - x) / (a + x)) := by
    have hc0 : ContinuousOn (fun x : ℝ => (1 : ℝ) / (a + x) - 1) (Icc 0 1) :=
      (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx =>
        ne_of_gt (by linarith [hx.1])).sub continuousOn_const
    have hc1 : ContinuousOn (fun x : ℝ => (1 - x) / (a + x)) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ne_of_gt (by linarith [hx.1])
    refine setIntegral_mono_on (hc0.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hc1.integrableOn_Icc.mono_set Ioo_subset_Icc_self) measurableSet_Ioo fun x hx => ?_
    have hax : 0 < a + x := by linarith [hx.1]
    have hx_le : x / (a + x) ≤ 1 := (div_le_one hax).mpr (by linarith [ha])
    have heq : (1 : ℝ) / (a + x) - (1 - x) / (a + x) = x / (a + x) := by ring
    linarith
  have heval : ∫ x in Ioo (0 : ℝ) 1, ((1 : ℝ) / (a + x) - 1) = Real.log ((n + 1 : ℝ) + 1) - 1 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t => Real.log (a + t) - t) (1 / (a + x) - 1) x := by
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hpos : 0 < a + x := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => a + t) 1 x := by
        simpa using (hasDerivAt_id x).const_add a
      have h2 : HasDerivAt (fun t : ℝ => Real.log (a + t)) (1 / (a + x)) x := by
        simpa [one_div] using h1.log (ne_of_gt hpos)
      exact h2.sub (hasDerivAt_id x)
    have hcont : ContinuousOn (fun x : ℝ => (1 : ℝ) / (a + x) - 1) (uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (ContinuousOn.div continuousOn_const (by fun_prop) fun x hx =>
        ne_of_gt (by linarith [hx.1])).sub continuousOn_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
    have harg : (a + 1) / a = (n + 1 : ℝ) + 1 := by
      simp only [a]; field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]; ring
    have hlog_sub : Real.log (a + 1) - Real.log (a + 0) = Real.log ((n + 1 : ℝ) + 1) := by
      rw [add_zero, ← Real.log_div (by linarith) (ne_of_gt ha), harg]
    linarith
  linarith

end MaynardTaoAnalytic
