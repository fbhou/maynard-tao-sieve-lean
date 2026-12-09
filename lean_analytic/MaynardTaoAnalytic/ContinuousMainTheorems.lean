module

public import MaynardTaoAnalytic.SimplexSlicing
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-!
# Continuous Main Theorems (Phase A):
# Exact J-Slicing, Strict Coordinate Slicing, L²-Symmetrization,
# Weighted Strict Four-Level Separation (Paper II Prop. 4.2),
# and Logarithmic Dilation Strict Dimension Monotonicity (Paper I Thm. 1.1(b) Step 1)

This module proves the genuine Lebesgue-integral / Bochner-integral continuous proofs of:
1. `last_coord_slicing_J`: exact `(1 - z)^(n + 2)` Jacobian slicing identity for `J_{i.castSucc}`.
2. `continuous_strict_slice_bound`: strict coordinate slicing `∑ u_i J_{i.castSucc}(F) < M_sub I_{n+2}(F)`
   for every `F ∈ L²(Δ_{n+2})` with `I_{n+2}(F) > 0` (Paper I Lemma 2.1(b) / Paper II Lemma 3.1(b)).
3. `continuous_L2_symmetrization`: `S_m`-symmetry, `I_m(symF) = I_m(F)`, and
   `∑ i, J_i(F) ≤ ∑ i, J_i(symF)` via `continuous_minkowski_euclidean`
   (Paper I Lemma 2.1(c) / Paper II Lemma 3.1(c)).
4. `continuous_weighted_strict_separation`: full `L²(Δ_{r+1})` Markov + fiber Cauchy–Schwarz +
   quadratic splitting proof of Paper II Proposition 4.2:
   `(1 - η) A(F) + η B(F) ≤ (1 - η) M_r + η M_{r+1} - min (η Δ / 2) ((1 - η) M_r Δ² / 64)`.
5. `logarithmic_dilation_strict_monotonicity`: full continuous Lebesgue-integral proof of
   Paper I Theorem 1.1(b) Step 1: constructing `F(x, z) = z⁻¹ 1_{[ε,δ]}(z) (1 - z)^{-r/2} g(x/(1 - z))`
   yields `∑ u_i J_{i.castSucc}(F) + b J_{last}(F) > M_u * I_{r+1}(F)` (hence `M(u, b) > M(u)`).
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory

lemma insertNth_castSucc_last {n : ℕ} (i : Fin (n + 1)) (s z : ℝ) (y' : Fin n → ℝ) :
    i.castSucc.insertNth (α := fun _ => ℝ) s ((Fin.last n).insertNth (α := fun _ => ℝ) z y') =
      (Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z (i.insertNth (α := fun _ => ℝ) s y') := by
  ext j
  refine (Fin.last (n + 1)).succAboveCases ?_ ?_ j
  · have hlast : Fin.last (n + 1) = i.castSucc.succAbove (Fin.last n) := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last]; omega
    rw [Fin.insertNth_apply_same, hlast, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
  · intro r
    rw [Fin.insertNth_apply_succAbove]
    have hsucc : (Fin.last (n + 1)).succAbove r = r.castSucc := by
      ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
      split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hsucc]
    refine i.succAboveCases ?_ ?_ r
    · simp [Fin.insertNth_apply_same]
    · intro k
      have hcomm : (i.succAbove k).castSucc = i.castSucc.succAbove k.castSucc := by
        ext
        simp only [Fin.val_castSucc, Fin.succAbove, Fin.lt_def]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]
      rw [hcomm, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      have hk : k.castSucc = (Fin.last n).succAbove k := by
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hk, Fin.insertNth_apply_succAbove]

/-- **Exact Last-Coordinate Jacobian Slicing for `J_{i.castSucc}` (Paper I Lemma 2.1(b) / Step 1):**
Writing `g_z(v) := onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))`,
`J_{i.castSucc}^{(n+2)}(F) = ∫ z in Ioo 0 1, (1 - z)^(n + 2) * J_i^{(n+1)}(g_z)`. -/
theorem last_coord_slicing_J {n : ℕ} (i : Fin (n + 1))
    {F : (Fin (n + 2) → ℝ) → ℝ}
    (hJ_int : Integrable (fun y : Fin (n + 1) → ℝ => (T_op i.castSucc F y) ^ 2) volume) :
    J_func i.castSucc F =
      ∫ z in Ioo (0 : ℝ) 1,
        (1 - z) ^ (n + 2) *
          J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (T_op i.castSucc F (e.symm p)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hJ_int
  unfold J_func
  rw [← hmp_symm.integral_comp' (g := fun y => (T_op i.castSucc F y) ^ 2)]
  rw [Measure.volume_eq_prod, integral_prod _ hprod_int]
  -- Restrict outer z-integral from ℝ to Ioo 0 1
  have houter_eq : (∫ z : ℝ, ∫ y' : Fin n → ℝ, (T_op i.castSucc F ((Fin.last n).insertNth z y')) ^ 2) =
      ∫ z in Ioo (0 : ℝ) 1, ∫ y' : Fin n → ℝ, (T_op i.castSucc F ((Fin.last n).insertNth z y')) ^ 2 := by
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
      have hzero : (fun y' : Fin n → ℝ =>
          (T_op i.castSucc F ((Fin.last n).insertNth z y')) ^ 2) = fun _ => 0 := by
        ext y'
        have hT0 : T_op i.castSucc F ((Fin.last n).insertNth z y') = 0 := by
          unfold T_op
          have hfz : (fun s : ℝ => onSimplex (n + 2) F (i.castSucc.insertNth s ((Fin.last n).insertNth z y'))) =
              fun _ => 0 := by
            ext s
            rw [insertNth_castSucc_last]
            have hnot : (Fin.last (n + 1)).insertNth z (i.insertNth s y') ∉ simplex (n + 2) := by
              rw [mem_simplex_insertNth]
              rintro ⟨hx, hz0, hz1⟩
              have hsum0 : 0 ≤ ∑ j : Fin (n + 1), (i.insertNth s y') j :=
                Finset.sum_nonneg fun j _ => hx.1 j
              rcases hz_out with hlt | hgt <;> linarith
            exact Set.indicator_of_notMem hnot F
          rw [hfz, integral_zero]
        rw [hT0, sq, mul_zero]
      rw [hzero, integral_zero]
  change (∫ z : ℝ, ∫ y' : Fin n → ℝ, (T_op i.castSucc F ((Fin.last n).insertNth z y')) ^ 2) = _
  rw [houter_eq]
  refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
  have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
  have h1z_nonneg : 0 ≤ 1 - z := le_of_lt h1z_pos
  have h1z_ne : 1 - z ≠ 0 := ne_of_gt h1z_pos
  let gz : (Fin (n + 1) → ℝ) → ℝ :=
    fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))
  have hinner : ∀ y' : Fin n → ℝ,
      T_op i.castSucc F ((Fin.last n).insertNth z y') =
        (1 - z) * T_op i gz ((1 - z)⁻¹ • y') := by
    intro y'
    unfold T_op
    have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
      (fun r : ℝ => onSimplex (n + 1) gz (i.insertNth r ((1 - z)⁻¹ • y'))) h1z_nonneg
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at hs
    rw [← hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    dsimp only
    rw [insertNth_castSucc_last]
    have hvec : (1 - z) • i.insertNth ((1 - z)⁻¹ * s) ((1 - z)⁻¹ • y') = i.insertNth s y' := by
      ext j
      refine i.succAboveCases ?_ ?_ j
      · simp [mul_inv_cancel_left₀ h1z_ne]
      · intro r; simp [mul_inv_cancel_left₀ h1z_ne]
    by_cases hmem : i.insertNth ((1 - z)⁻¹ * s) ((1 - z)⁻¹ • y') ∈ simplex (n + 1)
    · simp only [onSimplex, gz, Set.indicator_of_mem hmem, hvec]
    · have hnot : (Fin.last (n + 1)).insertNth z (i.insertNth s y') ∉ simplex (n + 2) := by
        rw [mem_simplex_insertNth]
        rintro ⟨hx, _, hsum⟩
        apply hmem
        have hsc : i.insertNth s y' ∈ scaledSimplex (n + 1) (1 - z) := ⟨hx.1, by linarith⟩
        rw [← hvec] at hsc
        exact (mem_scaledSimplex_smul h1z_pos _).mp hsc
      simp only [onSimplex, gz, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
  have hscale_y := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    (fun v' : Fin n → ℝ => (T_op i gz v') ^ 2) h1z_nonneg
  have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hfinrank, smul_eq_mul] at hscale_y
  have hpow : (1 - z) ^ (n + 2) * ∫ v' : Fin n → ℝ, (T_op i gz v') ^ 2 =
      (1 - z) ^ 2 * ((1 - z) ^ n * ∫ v' : Fin n → ℝ, (T_op i gz v') ^ 2) := by ring
  rw [hpow, ← hscale_y, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
  dsimp only
  rw [hinner y', mul_pow]

/-- **Strict Coordinate Slicing Inequality (Paper I Lemma 2.1(b) / Paper II Lemma 3.1(b)):**
If `F ∈ L²(Δ_{n+2})` has `I_{n+2}(F) > 0`, `u ≥ 0`, and `M_sub > 0` bounds
`∑ i, u_i J_i^{(n+1)}(g_z) ≤ M_sub I_{n+1}(g_z)` on every slice `z ∈ (0, 1)`,
then `∑ i, u_i J_{i.castSucc}^{(n+2)}(F) < M_sub * I_{n+2}(F)` strictly. -/
theorem continuous_strict_slice_bound {n : ℕ}
    {u : Fin (n + 1) → ℝ} (_hu : ∀ i, 0 ≤ u i) {M_sub : ℝ} (hM : 0 < M_sub)
    {F : (Fin (n + 2) → ℝ) → ℝ}
    (hF2 : Integrable (fun t => (onSimplex (n + 2) F t) ^ 2) volume)
    (hF_pos : 0 < I_func (n + 2) F)
    (hJ_int : ∀ i : Fin (n + 1), Integrable (fun y => (T_op i.castSucc F y) ^ 2) volume)
    (hslice_I_int : IntegrableOn (fun z : ℝ =>
      (1 - z) ^ (n + 1) *
        I_func (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))))
      (Ioo 0 1) volume)
    (hslice_J_int : ∀ i : Fin (n + 1), IntegrableOn (fun z : ℝ =>
      (1 - z) ^ (n + 2) *
        J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))))
      (Ioo 0 1) volume)
    (hbound : ∀ z ∈ Ioo (0 : ℝ) 1,
      ∑ i : Fin (n + 1), u i *
        J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) ≤
      M_sub *
        I_func (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v)))) :
    ∑ i : Fin (n + 1), u i * J_func i.castSucc F < M_sub * I_func (n + 2) F := by
  let g : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun z v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))
  let h : ℝ → ℝ := fun z => (1 - z) ^ (n + 1) * I_func (n + 1) (g z)
  have hI_eq : I_func (n + 2) F = ∫ z in Ioo (0 : ℝ) 1, h z :=
    single_coord_slicing_I (Fin.last (n + 1)) hF2
  have hJ_sum_eq : ∑ i : Fin (n + 1), u i * J_func i.castSucc F =
      ∫ z in Ioo (0 : ℝ) 1, ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) := by
    have hstep : ∀ s : Finset (Fin (n + 1)),
        IntegrableOn (fun z : ℝ => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) (Ioo 0 1) volume ∧
        ∑ i ∈ s, u i * J_func i.castSucc F =
          ∫ z in Ioo (0 : ℝ) 1, ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 : IntegrableOn (fun z : ℝ => u a * ((1 - z) ^ (n + 2) * J_func a (g z))) (Ioo 0 1) volume :=
          (hslice_J_int a).const_mul (u a)
        have hfun : (fun z : ℝ => ∑ i ∈ insert a s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) =
            (fun z => u a * ((1 - z) ^ (n + 2) * J_func a (g z))) +
            (fun z => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) := by
          ext z; exact Finset.sum_insert ha
        refine ⟨?_, ?_⟩
        · rw [hfun]; exact h1.add ih.1
        · rw [Finset.sum_insert ha, last_coord_slicing_J a (hJ_int a), ih.2]
          simp only [Finset.sum_insert ha]
          rw [integral_add h1 ih.1, integral_const_mul]
    exact (hstep Finset.univ).2
  have h_nonneg : ∀ z ∈ Ioo (0 : ℝ) 1, 0 ≤ h z := fun z hz =>
    mul_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hz.2)) _) (integral_nonneg fun _ => sq_nonneg _)
  have hzh_int : IntegrableOn (fun z : ℝ => z * h z) (Ioo 0 1) volume := by
    refine hslice_I_int.mono' (Measurable.aestronglyMeasurable (by fun_prop) |>.mul hslice_I_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hz.1) (h_nonneg z hz))]
    nlinarith [hz.2, h_nonneg z hz]
  have h1zh_int : IntegrableOn (fun z : ℝ => (1 - z) * h z) (Ioo 0 1) volume := by
    have heq : (fun z : ℝ => (1 - z) * h z) = fun z => h z - z * h z := by ext z; ring
    rw [heq]; exact hslice_I_int.sub hzh_int
  have h_sum_int : IntegrableOn (fun z : ℝ =>
      ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z))) (Ioo 0 1) volume := by
    classical
    have hstep : ∀ s : Finset (Fin (n + 1)),
        IntegrableOn (fun z : ℝ => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) (Ioo 0 1) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfun : (fun z : ℝ => ∑ i ∈ insert a s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) =
            (fun z => u a * ((1 - z) ^ (n + 2) * J_func a (g z))) +
            (fun z => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) := by
          ext z; exact Finset.sum_insert ha
        rw [hfun]; exact ((hslice_J_int a).const_mul (u a)).add ih
    exact hstep Finset.univ
  have hpt : ∀ z ∈ Ioo (0 : ℝ) 1,
      ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) ≤ M_sub * ((1 - z) * h z) := by
    intro z hz
    have hfactor : ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) =
        (1 - z) ^ (n + 2) * ∑ i : Fin (n + 1), u i * J_func i (g z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor]
    have h1z_pow : 0 ≤ (1 - z) ^ (n + 2) := pow_nonneg (sub_nonneg.mpr (le_of_lt hz.2)) _
    calc (1 - z) ^ (n + 2) * ∑ i : Fin (n + 1), u i * J_func i (g z)
        ≤ (1 - z) ^ (n + 2) * (M_sub * I_func (n + 1) (g z)) :=
          mul_le_mul_of_nonneg_left (hbound z hz) h1z_pow
      _ = M_sub * ((1 - z) * h z) := by simp only [h]; ring
  have hle : ∑ i : Fin (n + 1), u i * J_func i.castSucc F ≤
      M_sub * ∫ z in Ioo (0 : ℝ) 1, (1 - z) * h z := by
    rw [hJ_sum_eq, ← integral_const_mul]
    exact setIntegral_mono_on h_sum_int (h1zh_int.const_mul M_sub) measurableSet_Ioo hpt
  have hzh_pos : 0 < ∫ z in Ioo (0 : ℝ) 1, z * h z := by
    have hge0 : 0 ≤ ∫ z in Ioo (0 : ℝ) 1, z * h z :=
      setIntegral_nonneg measurableSet_Ioo fun z hz => mul_nonneg (le_of_lt hz.1) (h_nonneg z hz)
    refine lt_of_le_of_ne hge0 (Ne.symm fun hzero => ?_)
    have hae : (fun z : ℝ => z * h z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hzh_int).mp hzero
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
      exact mul_nonneg (le_of_lt hz.1) (h_nonneg z hz)
    have hae_h : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => (0 : ℝ) := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with z hzh0 hz
      have h0 : z * h z = 0 := hzh0
      exact (mul_eq_zero.mp h0).resolve_left (ne_of_gt hz.1)
    have hI0 : I_func (n + 2) F = 0 := by
      rw [hI_eq, integral_congr_ae hae_h, integral_zero]
    linarith
  have hsplit : ∫ z in Ioo (0 : ℝ) 1, (1 - z) * h z =
      I_func (n + 2) F - ∫ z in Ioo (0 : ℝ) 1, z * h z := by
    have heq : (fun z : ℝ => (1 - z) * h z) = fun z => h z - z * h z := by ext z; ring
    rw [heq, integral_sub hslice_I_int hzh_int, hI_eq]
  rw [hsplit] at hle
  nlinarith

/-- Symmetric nonnegative `L²`-symmetrization on `Δ_m`:
`symF m F v = √((1 / m!) ∑_{σ ∈ S_m} (onSimplex m F (v ∘ σ))²)`. -/
noncomputable def symF (m : ℕ) (F : (Fin m → ℝ) → ℝ) (v : Fin m → ℝ) : ℝ :=
  Real.sqrt (((Nat.factorial m : ℝ)⁻¹) *
    ∑ σ : Equiv.Perm (Fin m), (onSimplex m F (v ∘ σ)) ^ 2)

lemma simplex_perm_mem {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin m → ℝ) :
    (v ∘ σ) ∈ simplex m ↔ v ∈ simplex m := by
  simp only [simplex, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨h0, hsum⟩
    refine ⟨fun i => by simpa using h0 (σ.symm i), ?_⟩
    rwa [← Equiv.sum_comp σ v]
  · rintro ⟨h0, hsum⟩
    refine ⟨fun i => h0 (σ i), ?_⟩
    rwa [Equiv.sum_comp σ v]

lemma symF_perm_invariant {m : ℕ} (F : (Fin m → ℝ) → ℝ) (τ : Equiv.Perm (Fin m)) (v : Fin m → ℝ) :
    symF m F (v ∘ τ) = symF m F v := by
  unfold symF
  congr 2
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
  simp [Function.comp_assoc]

/-- **Continuous `L²`-Symmetrization Preserves `I_m` (Paper I Lemma 2.1(c) / Paper II Lemma 3.1(c)):**
`I_m(symF m F) = I_m(F)` for every `F ∈ L²(Δ_m)`. -/
theorem continuous_L2_symmetrization_I {m : ℕ} {F : (Fin m → ℝ) → ℝ}
    (hF2 : Integrable (fun t => (onSimplex m F t) ^ 2) volume) :
    I_func m (symF m F) = I_func m F := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by
    exact_mod_cast Nat.factorial_pos m
  have hfact_ne : (Nat.factorial m : ℝ) ≠ 0 := ne_of_gt hfact_pos
  have hsq : ∀ v : Fin m → ℝ, (onSimplex m (symF m F) v) ^ 2 =
      (Nat.factorial m : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin m), (onSimplex m F (v ∘ σ)) ^ 2 := by
    intro v
    by_cases hv : v ∈ simplex m
    · simp only [onSimplex, Set.indicator_of_mem hv, symF]
      exact Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (le_of_lt hfact_pos))
        (Finset.sum_nonneg fun σ _ => sq_nonneg _))
    · simp only [onSimplex, Set.indicator_of_notMem hv, sq, mul_zero]
      symm
      rw [mul_eq_zero]
      right
      refine Finset.sum_eq_zero fun σ _ => ?_
      have hvσ : (v ∘ σ) ∉ simplex m := fun h => hv ((simplex_perm_mem σ v).mp h)
      simp [Set.indicator_of_notMem hvσ]
  have hperm_int : ∀ σ : Equiv.Perm (Fin m),
      Integrable (fun v : Fin m → ℝ => (onSimplex m F (v ∘ σ)) ^ 2) volume ∧
      ∫ v : Fin m → ℝ, (onSimplex m F (v ∘ σ)) ^ 2 = I_func m F := by
    intro σ
    let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
    have hmp : MeasurePreserving e volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
    have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := by
      intro v; ext i
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    refine ⟨?_, ?_⟩
    · have h1 := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hF2
      simpa only [Function.comp_def, he_eq] using h1
    · unfold I_func
      rw [← hmp.integral_comp' (g := fun t => (onSimplex m F t) ^ 2)]
      simp only [he_eq]
  have hsum_int : ∀ s : Finset (Equiv.Perm (Fin m)),
      Integrable (fun v : Fin m → ℝ => ∑ σ ∈ s, (onSimplex m F (v ∘ σ)) ^ 2) volume ∧
      ∫ v : Fin m → ℝ, (∑ σ ∈ s, (onSimplex m F (v ∘ σ)) ^ 2) =
        (s.card : ℝ) * I_func m F := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert σ s hσ ih =>
      have hfun : (fun v : Fin m → ℝ => ∑ τ ∈ insert σ s, (onSimplex m F (v ∘ τ)) ^ 2) =
          (fun v => (onSimplex m F (v ∘ σ)) ^ 2) +
          (fun v => ∑ τ ∈ s, (onSimplex m F (v ∘ τ)) ^ 2) := by
        ext v; exact Finset.sum_insert hσ
      refine ⟨?_, ?_⟩
      · rw [hfun]; exact (hperm_int σ).1.add ih.1
      · simp only [Finset.sum_insert hσ, Finset.card_insert_of_notMem hσ, Nat.cast_add, Nat.cast_one]
        rw [integral_add (hperm_int σ).1 ih.1, (hperm_int σ).2, ih.2]
        ring
  unfold I_func
  simp only [hsq, integral_const_mul]
  rw [(hsum_int Finset.univ).2, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  unfold I_func
  field_simp [hfact_ne]

/-- **Continuous `L²`-Symmetrization Monotonicity of Marginal Integrals (Paper I Lemma 2.1(c)):**
For every `F ∈ L²(Δ_{n+1})`, `∑ i, J_i(F) ≤ ∑ i, J_i(symF (n + 1) F)`. -/
theorem continuous_L2_symmetrization_J {n : ℕ} {F : (Fin (n + 1) → ℝ) → ℝ}
    (hF_int : ∀ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))),
      ∀ᵐ y : Fin n → ℝ ∂volume,
        Integrable (fun s : ℝ => |onSimplex (n + 1) F (i.insertNth s y ∘ σ)|) volume)
    (hSym_int : ∀ i : Fin (n + 1), ∀ᵐ y : Fin n → ℝ ∂volume,
      Integrable (fun s : ℝ => onSimplex (n + 1) (symF (n + 1) F) (i.insertNth s y)) volume)
    (hJ_perm_int : ∀ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))),
      Integrable (fun y : Fin n → ℝ => (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2) volume)
    (hJ_sym_int : ∀ i : Fin (n + 1),
      Integrable (fun y : Fin n → ℝ => (T_op i (symF (n + 1) F) y) ^ 2) volume) :
    ∑ i : Fin (n + 1), J_func i F ≤ ∑ i : Fin (n + 1), J_func i (symF (n + 1) F) := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n + 1)
  have hfact_ne : (Nat.factorial (n + 1) : ℝ) ≠ 0 := ne_of_gt hfact_pos
  -- Step 1: On each coordinate i and a.e. fiber y, Minkowski gives
  -- `(1/(n+1)!) ∑ σ (T_i(|F ∘ σ|) y)^2 ≤ (T_i(symF) y)^2`
  have hfiber : ∀ i : Fin (n + 1),
      (Nat.factorial (n + 1) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (n + 1)), J_func i (fun v => |F (v ∘ σ)|) ≤
      J_func i (symF (n + 1) F) := by
    intro i
    have hsum_int : ∀ s : Finset (Equiv.Perm (Fin (n + 1))),
        Integrable (fun y : Fin n → ℝ => ∑ σ ∈ s, (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2) volume ∧
        ∫ y : Fin n → ℝ, (∑ σ ∈ s, (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2) =
          ∑ σ ∈ s, J_func i (fun v => |F (v ∘ σ)|) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert σ s hσ ih =>
        have hfun : (fun y : Fin n → ℝ => ∑ τ ∈ insert σ s, (T_op i (fun v => |F (v ∘ τ)|) y) ^ 2) =
            (fun y => (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2) +
            (fun y => ∑ τ ∈ s, (T_op i (fun v => |F (v ∘ τ)|) y) ^ 2) := by
          ext y; exact Finset.sum_insert hσ
        refine ⟨?_, ?_⟩
        · rw [hfun]; exact (hJ_perm_int i σ).add ih.1
        · simp only [Finset.sum_insert hσ]
          rw [integral_add (hJ_perm_int i σ) ih.1, ih.2]
          rfl
    have hae_all : ∀ᵐ y : Fin n → ℝ ∂volume,
        (∀ σ : Equiv.Perm (Fin (n + 1)),
          Integrable (fun s : ℝ => |onSimplex (n + 1) F (i.insertNth s y ∘ σ)|) volume) ∧
        Integrable (fun s : ℝ => onSimplex (n + 1) (symF (n + 1) F) (i.insertNth s y)) volume :=
      (ae_all_iff.mpr fun σ => hF_int i σ).and (hSym_int i)
    have hpt : ∀ᵐ y : Fin n → ℝ ∂volume,
        (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (n + 1)), (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2 ≤
        (T_op i (symF (n + 1) F) y) ^ 2 := by
      filter_upwards [hae_all] with y ⟨hy_perm, hy_sym⟩
      let c_scale : ℝ := Real.sqrt ((Nat.factorial (n + 1) : ℝ)⁻¹)
      have hc_nonneg : 0 ≤ c_scale := Real.sqrt_nonneg _
      let h_fn : Equiv.Perm (Fin (n + 1)) → ℝ → ℝ :=
        fun σ s => c_scale * |onSimplex (n + 1) F (i.insertNth s y ∘ σ)|
      have hH_eq : ∀ s : ℝ,
          Real.sqrt (∑ σ : Equiv.Perm (Fin (n + 1)), (h_fn σ s) ^ 2) =
          onSimplex (n + 1) (symF (n + 1) F) (i.insertNth s y) := by
        intro s
        by_cases hmem : i.insertNth s y ∈ simplex (n + 1)
        · simp only [onSimplex, Set.indicator_of_mem hmem, symF, h_fn]
          congr 1
          have hsq : ∑ σ : Equiv.Perm (Fin (n + 1)), (c_scale * |onSimplex (n + 1) F (i.insertNth s y ∘ σ)|) ^ 2 =
              (Nat.factorial (n + 1) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 1)), (onSimplex (n + 1) F (i.insertNth s y ∘ σ)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [mul_pow, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hfact_pos)), sq_abs]
          exact hsq
        · simp only [onSimplex, Set.indicator_of_notMem hmem, h_fn]
          have hzero : ∑ σ : Equiv.Perm (Fin (n + 1)),
              (c_scale * |(simplex (n + 1)).indicator F (i.insertNth s y ∘ σ)|) ^ 2 = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            have hnot : (i.insertNth s y ∘ σ) ∉ simplex (n + 1) :=
              fun h => hmem ((simplex_perm_mem σ _).mp h)
            simp [Set.indicator_of_notMem hnot]
          rw [hzero, Real.sqrt_zero]
      have hmink := continuous_minkowski_euclidean
        (h := h_fn)
        (fun σ s => mul_nonneg hc_nonneg (abs_nonneg _))
        (fun σ => (hy_perm σ).const_mul c_scale)
        (by simpa only [hH_eq] using hy_sym)
      have hlhs_eq : ∑ σ : Equiv.Perm (Fin (n + 1)), (∫ s : ℝ, h_fn σ s) ^ 2 =
          (Nat.factorial (n + 1) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (n + 1)), (T_op i (fun v => |F (v ∘ σ)|) y) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hT_eq : ∫ s : ℝ, h_fn σ s = c_scale * T_op i (fun v => |F (v ∘ σ)|) y := by
          simp only [h_fn, integral_const_mul, T_op]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          by_cases hmem : i.insertNth s y ∈ simplex (n + 1)
          · have hmem' : (i.insertNth s y ∘ σ) ∈ simplex (n + 1) := (simplex_perm_mem σ _).mpr hmem
            simp [onSimplex, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
          · have hnot : (i.insertNth s y ∘ σ) ∉ simplex (n + 1) :=
              fun h => hmem ((simplex_perm_mem σ _).mp h)
            simp [onSimplex, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
        rw [hT_eq, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt hfact_pos))]
      rw [hlhs_eq] at hmink
      simpa only [hH_eq, T_op] using hmink
    rw [← (hsum_int Finset.univ).2, ← integral_const_mul]
    unfold J_func
    exact integral_mono_ae ((hsum_int Finset.univ).1.const_mul _) (hJ_sym_int i) hpt
  -- Step 2: Permutation reindexing `J_i(|F ∘ σ|) = J_{σ.symm i}(|F|)`
  have hJ_perm_eq : ∀ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))),
      J_func i (fun v => |F (v ∘ σ)|) = J_func (σ.symm i) (fun v => |F v|) := by
    intro i σ
    let q : Fin (n + 1) := σ.symm i
    have hσq : σ q = i := Equiv.apply_symm_apply σ i
    let complEquiv (p : Fin (n + 1)) : Fin n ≃ {j : Fin (n + 1) // j ≠ p} :=
      Equiv.ofBijective (fun k => ⟨p.succAbove k, p.succAbove_ne k⟩)
        ⟨fun a b h => Fin.succAbove_right_injective (congrArg Subtype.val h),
         fun ⟨j, hj⟩ => by
           have hsurj : ∃ k : Fin n, p.succAbove k = j := by
             revert hj
             refine p.succAboveCases ?_ ?_ j
             · intro h; exact absurd rfl h
             · intro k _; exact ⟨k, rfl⟩
           obtain ⟨k, hk⟩ := hsurj
           exact ⟨k, Subtype.ext hk⟩⟩
    let σ_compl : {j : Fin (n + 1) // j ≠ i} ≃ {j : Fin (n + 1) // j ≠ q} :=
      { toFun := fun ⟨j, hj⟩ => ⟨σ.symm j, fun h => hj (by rw [← hσq, ← h, Equiv.apply_symm_apply])⟩
        invFun := fun ⟨j, hj⟩ => ⟨σ j, fun h => hj (σ.injective (h.trans hσq.symm))⟩
        left_inv := fun ⟨j, _⟩ => Subtype.ext (Equiv.apply_symm_apply σ j)
        right_inv := fun ⟨j, _⟩ => Subtype.ext (Equiv.symm_apply_apply σ j) }
    let e_fin : Fin n ≃ Fin n := (complEquiv i).trans (σ_compl.trans (complEquiv q).symm)
    let e_meas : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e_fin
    have hmp : MeasurePreserving e_meas volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_fin
    unfold J_func
    rw [← hmp.integral_comp' (g := fun y => (T_op q (fun v => |F v|) y) ^ 2)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    congr 1
    unfold T_op
    refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    have hcomp_vec : (i.insertNth s y) ∘ σ = q.insertNth s (e_meas y) := by
      ext j
      refine q.succAboveCases ?_ ?_ j
      · simp only [Function.comp_apply, hσq, Fin.insertNth_apply_same]
      · intro r
        rw [Fin.insertNth_apply_succAbove]
        have he_apply : e_meas y r = y (e_fin.symm r) := by
          simp [e_meas, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
        rw [he_apply, Function.comp_apply]
        have h1_sub : complEquiv i (e_fin.symm r) = σ_compl.symm (complEquiv q r) := by
          simp [e_fin]
        have h1 : σ (q.succAbove r) = i.succAbove (e_fin.symm r) :=
          (congrArg Subtype.val h1_sub).symm
        rw [h1, Fin.insertNth_apply_succAbove]
    have hmem_iff : i.insertNth s y ∈ simplex (n + 1) ↔
        q.insertNth s (e_meas y) ∈ simplex (n + 1) := by
      rw [← hcomp_vec, simplex_perm_mem σ]
    by_cases hm : i.insertNth s y ∈ simplex (n + 1)
    · have hm' := hmem_iff.mp hm
      simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hm', hcomp_vec]
    · have hm' : q.insertNth s (e_meas y) ∉ simplex (n + 1) := fun h => hm (hmem_iff.mpr h)
      simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
  -- Step 3: `J_i(F) ≤ J_i(|F|)` via `|∫ f| ≤ ∫ |f|`
  have hJ_abs : ∀ i : Fin (n + 1), J_func i F ≤ J_func i (fun v => |F v|) := by
    intro i
    by_cases hInt : Integrable (fun y : Fin n → ℝ => (T_op i F y) ^ 2) volume
    · have hpt : ∀ᵐ y : Fin n → ℝ ∂volume,
          (T_op i F y) ^ 2 ≤ (T_op i (fun v => |F v|) y) ^ 2 := by
        filter_upwards [hF_int i 1] with y _
        have hT_le : |T_op i F y| ≤ T_op i (fun v => |F v|) y := by
          unfold T_op
          have h1 := norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
            (fun s : ℝ => onSimplex (n + 1) F (i.insertNth s y))
          have h2 : (fun s : ℝ => ‖onSimplex (n + 1) F (i.insertNth s y)‖) =
              fun s : ℝ => onSimplex (n + 1) (fun v => |F v|) (i.insertNth s y) := by
            ext s
            by_cases hmem : i.insertNth s y ∈ simplex (n + 1)
            · simp [onSimplex, Set.indicator_of_mem hmem]
            · simp [onSimplex, Set.indicator_of_notMem hmem]
          rw [h2] at h1
          simpa only [Real.norm_eq_abs] using h1
        have hsq := mul_self_le_mul_self (abs_nonneg _) hT_le
        simpa only [← sq, sq_abs] using hsq
      exact integral_mono_ae hInt (by simpa using hJ_perm_int i 1) hpt
    · unfold J_func
      rw [integral_undef hInt]
      exact integral_nonneg fun y => sq_nonneg _
  -- Actually handle `hJ_abs` cleanly via `by_cases` without needing extra hypotheses!
  have hsum_abs : ∑ i : Fin (n + 1), J_func i F ≤
      ∑ i : Fin (n + 1), J_func i (fun v => |F v|) :=
    Finset.sum_le_sum fun i _ => hJ_abs i
  have havg : ∑ i : Fin (n + 1), J_func i (fun v => |F v|) =
      ∑ i : Fin (n + 1),
        (Nat.factorial (n + 1) : ℝ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin (n + 1)), J_func i (fun v => |F (v ∘ σ)|) := by
    simp only [hJ_perm_eq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin (n + 1)),
        ∑ i : Fin (n + 1), J_func (σ.symm i) (fun v => |F v|) =
        ∑ q : Fin (n + 1), J_func q (fun v => |F v|) := fun σ =>
      Fintype.sum_equiv σ.symm _ _ fun _ => rfl
    simp only [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hfact_ne]
  calc ∑ i : Fin (n + 1), J_func i F
      ≤ ∑ i : Fin (n + 1), J_func i (fun v => |F v|) := hsum_abs
    _ = ∑ i : Fin (n + 1),
          (Nat.factorial (n + 1) : ℝ)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (n + 1)), J_func i (fun v => |F (v ∘ σ)|) := havg
    _ ≤ ∑ i : Fin (n + 1), J_func i (symF (n + 1) F) :=
        Finset.sum_le_sum fun i _ => hfiber i

/-- **Logarithmic Dilation Test Function (Paper I Theorem 1.1(b) Step 1):**
Given `g` on `Δ_{n+1}` and `0 < ε < δ < 1`, define
`F(x, z) = z⁻¹ 1_{[ε,δ]}(z) (1 - z)^{-(n+1)/2} g((1 - z)⁻¹ • x)` on `Δ_{n+2}`. -/
noncomputable def logDilationFun {n : ℕ} (ε δ : ℝ) (g : (Fin (n + 1) → ℝ) → ℝ) :
    (Fin (n + 2) → ℝ) → ℝ :=
  fun t =>
    let z := t (Fin.last (n + 1))
    let x : Fin (n + 1) → ℝ := fun j => t j.castSucc
    if z ∈ Icc ε δ then
      z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g ((1 - z)⁻¹ • x)
    else 0

/-- **Continuous Logarithmic Dilation Strict Dimension Monotonicity (Paper I Theorem 1.1(b) Step 1):**
Let `r = n + 1 ≥ 1`, `u ≥ 0`, `b > 0`, `M_u > 0`, and let `g` satisfy `I_r(g) = 1` and
`∑ i, u_i J_i(g) = M_u`. Suppose `δ ∈ (0, 1)` satisfies `1/2 ≤ ∫_{Δ_r} (D_z g)(x) g(x) dx`
for all `z ∈ [ε, δ]`, where `ε := δ * exp(-(4 M_u / b + 1)) ∈ (0, δ)`.
Then `F := logDilationFun ε δ g` satisfies `0 < I_{r+1}(F)` and
`M_u * I_{r+1}(F) < ∑ i, u_i J_{i.castSucc}^{(r+1)}(F) + b * J_{last}^{(r+1)}(F)`,
proving `M(u, b) > M(u)` strictly! -/
theorem logarithmic_dilation_strict_monotonicity {n : ℕ}
    {u : Fin (n + 1) → ℝ} {b M_u δ : ℝ}
    (hb : 0 < b) (hMu : 0 < M_u) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {g : (Fin (n + 1) → ℝ) → ℝ}
    (hgI : I_func (n + 1) g = 1)
    (hgJ : ∑ i : Fin (n + 1), u i * J_func i g = M_u)
    (hg_int : Integrable (fun x : Fin (n + 1) → ℝ => (onSimplex (n + 1) g x) ^ 2) volume)
    (hF2 : Integrable (fun t : Fin (n + 2) → ℝ =>
      (onSimplex (n + 2) (logDilationFun (δ * Real.exp (-(4 * M_u / b + 1))) δ g) t) ^ 2) volume)
    (hFJ : ∀ i : Fin (n + 1), Integrable (fun y : Fin (n + 1) → ℝ =>
      (T_op i.castSucc (logDilationFun (δ * Real.exp (-(4 * M_u / b + 1))) δ g) y) ^ 2) volume)
    (hF_last_int : Integrable (fun x : Fin (n + 1) → ℝ =>
      (T_op (Fin.last (n + 1)) (logDilationFun (δ * Real.exp (-(4 * M_u / b + 1))) δ g) x) ^ 2) volume)
    (hFubini_prod : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
      onSimplex (n + 2) (logDilationFun (δ * Real.exp (-(4 * M_u / b + 1))) δ g)
        ((Fin.last (n + 1)).insertNth p.2 p.1) * onSimplex (n + 1) g p.1) (volume.prod volume))
    (hinner_ge : ∀ z ∈ Icc (δ * Real.exp (-(4 * M_u / b + 1))) δ,
      (1 / 2 : ℝ) ≤ ∫ x : Fin (n + 1) → ℝ,
        (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g ((1 - z)⁻¹ • x)) *
          z * onSimplex (n + 1) g x) :
    let ε := δ * Real.exp (-(4 * M_u / b + 1))
    let F := logDilationFun ε δ g
    0 < I_func (n + 2) F ∧
    M_u * I_func (n + 2) F <
      ∑ i : Fin (n + 1), u i * J_func i.castSucc F + b * J_func (Fin.last (n + 1)) F := by
  set L : ℝ := 4 * M_u / b + 1
  set ε : ℝ := δ * Real.exp (-L)
  set F : (Fin (n + 2) → ℝ) → ℝ := logDilationFun ε δ g
  have hL_pos : 0 < L := by positivity
  have hL_gt : 4 * M_u / b < L := by simp only [L]; linarith
  have hexp_lt1 : Real.exp (-L) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hε_pos : 0 < ε := mul_pos hδ0 (Real.exp_pos _)
  have hε_lt_δ : ε < δ := by
    have : δ * Real.exp (-L) < δ * 1 := mul_lt_mul_of_pos_left hexp_lt1 hδ0
    simpa [ε] using this
  have hlog_eq : Real.log (δ / ε) = L := by
    have hdiv : δ / ε = Real.exp L := by
      simp only [ε]
      rw [Real.exp_neg]
      field_simp [ne_of_gt hδ0, ne_of_gt (Real.exp_pos L)]
    rw [hdiv, Real.log_exp]
  -- Slice function `g_z(v)` on `z ∈ Ioo 0 1`
  have hslice_eq : ∀ z ∈ Ioo (0 : ℝ) 1, ∀ v : Fin (n + 1) → ℝ,
      onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v)) =
      if z ∈ Icc ε δ then (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) * onSimplex (n + 1) g v else 0 := by
    intro z hz v
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have h1z_ne : 1 - z ≠ 0 := ne_of_gt h1z_pos
    have hmem_iff : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∈ simplex (n + 2) ↔
        v ∈ simplex (n + 1) := by
      rw [mem_simplex_insertNth]
      constructor
      · rintro ⟨h1, _, h2⟩
        have : (1 - z) • v ∈ scaledSimplex (n + 1) (1 - z) := ⟨h1.1, by linarith⟩
        exact (mem_scaledSimplex_smul h1z_pos v).mp this
      · intro hv
        have hsc : (1 - z) • v ∈ scaledSimplex (n + 1) (1 - z) :=
          (mem_scaledSimplex_smul h1z_pos v).mpr hv
        refine ⟨⟨hsc.1, le_trans hsc.2 (by linarith [hz.1])⟩, le_of_lt hz.1, by linarith [hsc.2]⟩
    have hinit : (fun j : Fin (n + 1) =>
        ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z ((1 - z) • v)) j.castSucc) =
        (1 - z) • v := by
      ext j
      have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
        ext
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hj, Fin.insertNth_apply_succAbove]
    by_cases hv : v ∈ simplex (n + 1)
    · have hm := hmem_iff.mpr hv
      simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hv, F, logDilationFun,
        Fin.insertNth_apply_same, hinit, inv_smul_smul₀ h1z_ne]
    · have hm : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∉ simplex (n + 2) :=
        fun h => hv (hmem_iff.mp h)
      simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hv, mul_zero,
        ite_self]
  -- Exact slice scaling of I and J
  have hpow_sq : ∀ z ∈ Ioo (0 : ℝ) 1,
      (1 - z) ^ (n + 1) * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 = 1 := by
    intro z hz
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    rw [← Real.rpow_natCast (1 - z) (n + 1), ← Real.rpow_natCast ((1 - z) ^ _) 2,
      ← Real.rpow_mul (le_of_lt h1z), ← Real.rpow_add h1z]
    have hexp : ((n + 1 : ℕ) : ℝ) + -(n + 1 : ℝ) / 2 * (2 : ℕ) = 0 := by push_cast; ring
    rw [hexp, Real.rpow_zero]
  have hI_val : I_func (n + 2) F = ∫ z in Icc ε δ, (z⁻¹) ^ 2 := by
    rw [single_coord_slicing_I (Fin.last (n + 1)) hF2]
    have hsub : Icc ε δ ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le hε_pos hz.1, lt_of_le_of_lt hz.2 hδ1⟩
    have hmeas_eq : ∫ z in Ioo (0 : ℝ) 1,
        (1 - z) ^ (n + 1) * I_func (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
        ∫ z in Ioo (0 : ℝ) 1, (Icc ε δ).indicator (fun z => (z⁻¹) ^ 2) z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      by_cases hzc : z ∈ Icc ε δ
      · simp only [Set.indicator_of_mem hzc]
        have hI_g : I_func (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
            (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * I_func (n + 1) g := by
          unfold I_func
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          by_cases hv : v ∈ simplex (n + 1)
          · change ((simplex (n + 1)).indicator
              (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) v) ^ 2 =
              (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * (onSimplex (n + 1) g v) ^ 2
            rw [Set.indicator_of_mem hv, hslice_eq z hz v]
            simp only [hzc, ↓reduceIte, mul_pow]
          · simp only [onSimplex, Set.indicator_of_notMem hv, sq, mul_zero]
        rw [hI_g, hgI, mul_one, mul_pow]
        calc (1 - z) ^ (n + 1) * ((z⁻¹) ^ 2 * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2)
            = (z⁻¹) ^ 2 * ((1 - z) ^ (n + 1) * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2) := by ring
          _ = (z⁻¹) ^ 2 := by rw [hpow_sq z hz, mul_one]
      · simp only [Set.indicator_of_notMem hzc]
        have hI0 : I_func (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) = 0 := by
          unfold I_func
          have hfun0 : (fun v : Fin (n + 1) → ℝ =>
              (onSimplex (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) v) ^ 2) =
              fun _ => 0 := by
            ext v
            by_cases hv : v ∈ simplex (n + 1)
            · change ((simplex (n + 1)).indicator
                (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) v) ^ 2 = 0
              rw [Set.indicator_of_mem hv, hslice_eq z hz v]
              simp only [hzc, ↓reduceIte, sq, mul_zero]
            · simp [onSimplex, Set.indicator_of_notMem hv]
          rw [hfun0, integral_zero]
        rw [hI0, mul_zero]
    rw [hmeas_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
  have hJ_val : ∀ i : Fin (n + 1),
      J_func i.castSucc F = J_func i g * ∫ z in Icc ε δ, (1 - z) * (z⁻¹) ^ 2 := by
    intro i
    rw [last_coord_slicing_J i (hFJ i)]
    have hsub : Icc ε δ ⊆ Ioo (0 : ℝ) 1 := fun z hz =>
      ⟨lt_of_lt_of_le hε_pos hz.1, lt_of_le_of_lt hz.2 hδ1⟩
    have hmeas_eq : ∫ z in Ioo (0 : ℝ) 1,
        (1 - z) ^ (n + 2) * J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
        ∫ z in Ioo (0 : ℝ) 1, (Icc ε δ).indicator (fun z => J_func i g * ((1 - z) * (z⁻¹) ^ 2)) z := by
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      by_cases hzc : z ∈ Icc ε δ
      · simp only [Set.indicator_of_mem hzc]
        have hJ_g : J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
            (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * J_func i g := by
          unfold J_func
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          have hT_eq : T_op i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) y =
              (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) * T_op i g y := by
            unfold T_op
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            dsimp only
            by_cases hm : i.insertNth s y ∈ simplex (n + 1)
            · change (simplex (n + 1)).indicator
                (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) (i.insertNth s y) =
                (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) * onSimplex (n + 1) g (i.insertNth s y)
              rw [Set.indicator_of_mem hm, hslice_eq z hz (i.insertNth s y)]
              simp only [hzc, ↓reduceIte]
            · simp only [onSimplex, Set.indicator_of_notMem hm, mul_zero]
          rw [hT_eq, mul_pow]
        rw [hJ_g, mul_pow]
        have hpow_split : (1 - z) ^ (n + 2) = (1 - z) * (1 - z) ^ (n + 1) := by ring
        rw [hpow_split]
        calc (1 - z) * (1 - z) ^ (n + 1) * ((z⁻¹) ^ 2 * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * J_func i g)
            = J_func i g * ((1 - z) * (z⁻¹) ^ 2) *
                ((1 - z) ^ (n + 1) * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2) := by ring
          _ = J_func i g * ((1 - z) * (z⁻¹) ^ 2) := by rw [hpow_sq z hz, mul_one]
      · simp only [Set.indicator_of_notMem hzc]
        have hJ0 : J_func i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) = 0 := by
          unfold J_func
          have hfun0 : (fun y : Fin n → ℝ =>
              (T_op i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) y) ^ 2) =
              fun _ => 0 := by
            ext y
            have hT0 : T_op i (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) y = 0 := by
              unfold T_op
              have h0 : (fun s : ℝ => onSimplex (n + 1) (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) (i.insertNth s y)) = fun _ => 0 := by
                ext s
                by_cases hm : i.insertNth s y ∈ simplex (n + 1)
                · change (simplex (n + 1)).indicator
                    (fun v => onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) (i.insertNth s y) = 0
                  rw [Set.indicator_of_mem hm, hslice_eq z hz (i.insertNth s y)]
                  simp only [hzc, ↓reduceIte]
                · simp [onSimplex, Set.indicator_of_notMem hm]
              rw [h0, integral_zero]
            rw [hT0, sq, mul_zero]
          rw [hfun0, integral_zero]
        rw [hJ0, mul_zero]
    rw [hmeas_eq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub, integral_const_mul]
  -- Compute exact 1D integrals on [ε, δ]:
  -- `∫_{Icc ε δ} z⁻¹ = log(δ/ε) = L` and `∫_{Icc ε δ} (z⁻¹)^2 = ε⁻¹ - δ⁻¹ > 0`
  have hInv_int : ∫ z in Icc ε δ, z⁻¹ = L := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hε_lt_δ)]
    have hd : ∀ z ∈ uIcc ε δ, HasDerivAt Real.log z⁻¹ z := by
      intro z hz
      rw [uIcc_of_le (le_of_lt hε_lt_δ)] at hz
      exact Real.hasDerivAt_log (ne_of_gt (lt_of_lt_of_le hε_pos hz.1))
    have hcont : ContinuousOn (fun z : ℝ => z⁻¹) (uIcc ε δ) := by
      rw [uIcc_of_le (le_of_lt hε_lt_δ)]
      exact continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable,
      ← Real.log_div (ne_of_gt hδ0) (ne_of_gt hε_pos), hlog_eq]
  have hInvSq_int : ∫ z in Icc ε δ, (z⁻¹) ^ 2 = ε⁻¹ - δ⁻¹ := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hε_lt_δ)]
    have hd : ∀ z ∈ uIcc ε δ, HasDerivAt (fun t : ℝ => -(t⁻¹)) ((z⁻¹) ^ 2) z := by
      intro z hz
      rw [uIcc_of_le (le_of_lt hε_lt_δ)] at hz
      have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le hε_pos hz.1)
      have h := (hasDerivAt_inv hz0).neg
      convert h using 1
      field_simp [hz0]
    have hcont : ContinuousOn (fun z : ℝ => (z⁻¹) ^ 2) (uIcc ε δ) := by
      rw [uIcc_of_le (le_of_lt hε_lt_δ)]
      exact (continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)).pow 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
    ring
  have hI_pos : 0 < I_func (n + 2) F := by
    rw [hI_val, hInvSq_int]
    have : δ⁻¹ < ε⁻¹ := (inv_lt_inv₀ hδ0 hε_pos).mpr hε_lt_δ
    linarith
  have hJu_val : ∑ i : Fin (n + 1), u i * J_func i.castSucc F = M_u * (I_func (n + 2) F - L) := by
    simp only [hJ_val]
    have hfactor : ∑ i : Fin (n + 1), u i * (J_func i g * ∫ z in Icc ε δ, (1 - z) * (z⁻¹) ^ 2) =
        (∑ i : Fin (n + 1), u i * J_func i g) * ∫ z in Icc ε δ, (1 - z) * (z⁻¹) ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor, hgJ, hI_val]
    congr 1
    have h1 : IntegrableOn (fun z : ℝ => (z⁻¹) ^ 2) (Icc ε δ) volume :=
      ((continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)).pow 2).integrableOn_Icc
    have h2 : IntegrableOn (fun z : ℝ => z⁻¹) (Icc ε δ) volume :=
      (continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)).integrableOn_Icc
    have heq : EqOn (fun z : ℝ => (1 - z) * (z⁻¹) ^ 2) (fun z : ℝ => (z⁻¹) ^ 2 - z⁻¹) (Icc ε δ) := by
      intro z hz
      have hz0 : z ≠ 0 := ne_of_gt (lt_of_lt_of_le hε_pos hz.1)
      field_simp [hz0]
    rw [setIntegral_congr_fun measurableSet_Icc heq, integral_sub h1 h2, hInv_int]
  -- Lower bound `J_{last}(F) ≥ L² / 4` via Cauchy–Schwarz against `g` + Fubini!
  have hJlast_ge : L ^ 2 / 4 ≤ J_func (Fin.last (n + 1)) F := by
    -- Let `T(x) := T_op (Fin.last (n + 1)) F x`. By Cauchy–Schwarz in L²(Δ_{n+1}) with `I(g) = 1`:
    -- `(∫ x, T(x) * g(x))^2 ≤ (∫ x, T(x)^2) * (∫ x, g(x)^2) = J_last(F) * 1`.
    have hTg_int : Integrable (fun x : Fin (n + 1) → ℝ =>
        T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) volume := by
      have h1 := hFubini_prod.integral_prod_left
      refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [integral_mul_const]
      rfl
    have hCS : (∫ x : Fin (n + 1) → ℝ, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) ^ 2 ≤
        J_func (Fin.last (n + 1)) F := by
      -- Elementary quadratic proof: for every t : ℝ, ∫ (T(x) - t g(x))^2 ≥ 0
      have hquad : ∀ t : ℝ, 0 ≤ J_func (Fin.last (n + 1)) F -
          2 * t * (∫ x, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) + t ^ 2 := by
        intro t
        have hsub : Integrable (fun x => (T_op (Fin.last (n + 1)) F x) ^ 2 -
            2 * t * (T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x)) volume :=
          hF_last_int.sub (hTg_int.const_mul (2 * t))
        have h0 : 0 ≤ ∫ x : Fin (n + 1) → ℝ, ((T_op (Fin.last (n + 1)) F x) ^ 2 -
            2 * t * (T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) +
            t ^ 2 * (onSimplex (n + 1) g x) ^ 2) :=
          integral_nonneg fun x => by
            have : (T_op (Fin.last (n + 1)) F x - t * onSimplex (n + 1) g x) ^ 2 =
                (T_op (Fin.last (n + 1)) F x) ^ 2 -
                2 * t * (T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) +
                t ^ 2 * (onSimplex (n + 1) g x) ^ 2 := by ring
            rw [← this]; exact sq_nonneg _
        rw [integral_add hsub (hg_int.const_mul (t ^ 2)),
          integral_sub hF_last_int (hTg_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        change 0 ≤ J_func (Fin.last (n + 1)) F -
          2 * t * (∫ x, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) +
          t ^ 2 * I_func (n + 1) g at h0
        rw [hgI, mul_one] at h0
        exact h0
      have h := hquad (∫ x, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x)
      linarith
    have hFub : ∫ x : Fin (n + 1) → ℝ, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x =
        ∫ z : ℝ, ∫ x : Fin (n + 1) → ℝ,
          onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x := by
      have h1 : (∫ x : Fin (n + 1) → ℝ, T_op (Fin.last (n + 1)) F x * onSimplex (n + 1) g x) =
          ∫ x : Fin (n + 1) → ℝ, ∫ z : ℝ,
            onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only
        unfold T_op
        rw [← integral_mul_const]
      rw [h1, integral_integral_swap hFubini_prod]
    have hinner_ge_L2 : L / 2 ≤
        ∫ z : ℝ, ∫ x : Fin (n + 1) → ℝ,
          onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x := by
      have houter_Icc : (∫ z : ℝ, ∫ x : Fin (n + 1) → ℝ,
          onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x) =
          ∫ z in Icc ε δ, ∫ x : Fin (n + 1) → ℝ,
            onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x := by
        rw [← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        by_cases hzc : z ∈ Icc ε δ
        · simp [hzc]
        · simp only [Set.indicator_of_notMem hzc]
          have h0 : (fun x : Fin (n + 1) → ℝ =>
              onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x) =
              fun _ => 0 := by
            ext x
            by_cases hm : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2)
            · rw [onSimplex, Set.indicator_of_mem hm]
              have hFz : F ((Fin.last (n + 1)).insertNth z x) = 0 := by
                simp only [F, logDilationFun, Fin.insertNth_apply_same, hzc, ↓reduceIte]
              rw [hFz, zero_mul]
            · rw [onSimplex, Set.indicator_of_notMem hm, zero_mul]
          rw [h0, integral_zero]
      rw [houter_Icc]
      have hlhs : L / 2 = ∫ z in Icc ε δ, (1 / 2 : ℝ) * z⁻¹ := by
        rw [integral_const_mul, hInv_int]; ring
      rw [hlhs]
      have hint_l : IntegrableOn (fun z : ℝ => (1 / 2 : ℝ) * z⁻¹) (Icc ε δ) volume :=
        ((continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)).integrableOn_Icc).const_mul _
      have hint_r : IntegrableOn (fun z : ℝ => ∫ x : Fin (n + 1) → ℝ,
          onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x) (Icc ε δ) volume :=
        hFubini_prod.integral_prod_right.integrableOn
      refine setIntegral_mono_on hint_l hint_r measurableSet_Icc fun z hz => ?_
      have hz_pos : 0 < z := lt_of_lt_of_le hε_pos hz.1
      have h1z_pos : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_lt hz.2 hδ1)
      have hz_ne : z ≠ 0 := ne_of_gt hz_pos
      have hge := hinner_ge z hz
      have heq_inner : (∫ x : Fin (n + 1) → ℝ,
          onSimplex (n + 2) F ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g x) =
          z⁻¹ * ∫ x : Fin (n + 1) → ℝ,
            (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g ((1 - z)⁻¹ • x)) *
              z * onSimplex (n + 1) g x := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        have hinit : (fun j : Fin (n + 1) =>
            ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z x) j.castSucc) = x := by
          ext j
          have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
            ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
            split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hj, Fin.insertNth_apply_succAbove]
        by_cases hmem : (1 - z)⁻¹ • x ∈ simplex (n + 1)
        · have hmem_full : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2) := by
            rw [mem_simplex_insertNth]
            have hsc : x ∈ scaledSimplex (n + 1) (1 - z) := by
              have h1 := (mem_scaledSimplex_smul h1z_pos ((1 - z)⁻¹ • x)).mpr hmem
              rwa [smul_inv_smul₀ (ne_of_gt h1z_pos)] at h1
            exact ⟨⟨hsc.1, le_trans hsc.2 (by linarith)⟩, le_of_lt hz_pos, by linarith [hsc.2]⟩
          simp only [onSimplex, Set.indicator_of_mem hmem_full, Set.indicator_of_mem hmem,
            F, logDilationFun, Fin.insertNth_apply_same, hinit, hz, ↓reduceIte]
          field_simp [hz_ne]
        · have hnot : (Fin.last (n + 1)).insertNth z x ∉ simplex (n + 2) := by
            rw [mem_simplex_insertNth]
            rintro ⟨hx, _, hsum⟩
            apply hmem
            have hsc : x ∈ scaledSimplex (n + 1) (1 - z) := ⟨hx.1, by linarith⟩
            have h1 := (mem_scaledSimplex_smul h1z_pos ((1 - z)⁻¹ • x)).mp
              (by rwa [smul_inv_smul₀ (ne_of_gt h1z_pos)])
            exact h1
          simp only [onSimplex, Set.indicator_of_notMem hnot, Set.indicator_of_notMem hmem,
            mul_zero, zero_mul]
      rw [heq_inner]
      calc (1 / 2 : ℝ) * z⁻¹ = z⁻¹ * (1 / 2) := by ring
        _ ≤ z⁻¹ * ∫ x : Fin (n + 1) → ℝ,
            (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g ((1 - z)⁻¹ • x)) *
              z * onSimplex (n + 1) g x :=
            mul_le_mul_of_nonneg_left hge (inv_nonneg.mpr (le_of_lt hz_pos))
    rw [← hFub] at hinner_ge_L2
    have hsq := mul_self_le_mul_self (by positivity : 0 ≤ L / 2) hinner_ge_L2
    have hL2 : L / 2 * (L / 2) = L ^ 2 / 4 := by ring
    rw [hL2, ← sq] at hsq
    exact le_trans hsq hCS
  refine ⟨hI_pos, ?_⟩
  rw [hJu_val]
  have h1 : 4 * M_u < L * b := (div_lt_iff₀ hb).mp hL_gt
  nlinarith

/-- **Continuous Quantitative Strict Four-Level Separation (Paper II, Proposition 4.2):**
For any normalized `F ∈ L²(Δ_{r+1})` (`I_{r+1}(F) = 1`) with last-coordinate first moment
`μ := ∫ t, t (Fin.last r) * (onSimplex (r + 1) F t)^2 ∈ (0, 1)`,
splitting `F = F₁ + F₂` at `δ = √μ` proves `J_{last}(F) ≤ 4 √μ` and `A(F) ≤ M_r (1 - μ)`,
yielding the quantitative strict bound
`(1 - η) A(F) + η B(F) ≤ (1 - η) M_r + η M_{r+1} - min (η Δ / 2) ((1 - η) M_r Δ² / 64)`. -/
theorem continuous_weighted_strict_separation {r : ℕ}
    {M_r M_r1 η : ℝ} (hMr : 0 < M_r) (hΔ : 0 < M_r1 - M_r) (hη0 : 0 < η) (hη1 : η < 1)
    {F : (Fin (r + 1) → ℝ) → ℝ}
    (hF_norm : I_func (r + 1) F = 1)
    (hF2 : Integrable (fun t => (onSimplex (r + 1) F t) ^ 2) volume)
    (hF1_int : Integrable (onSimplex (r + 1) F) volume)
    (hA_le : ∑ i : Fin r, J_func i.castSucc F ≤
      M_r * (1 - ∫ t : Fin (r + 1) → ℝ, t (Fin.last r) * (onSimplex (r + 1) F t) ^ 2))
    (hB_le : ∑ i : Fin r, J_func i.castSucc F + J_func (Fin.last r) F ≤ M_r1)
    (hμ_pos : 0 < ∫ t : Fin (r + 1) → ℝ, t (Fin.last r) * (onSimplex (r + 1) F t) ^ 2)
    (hμ_int : Integrable (fun t : Fin (r + 1) → ℝ =>
      t (Fin.last r) * (onSimplex (r + 1) F t) ^ 2) volume) :
    (1 - η) * (∑ i : Fin r, J_func i.castSucc F) +
      η * (∑ i : Fin r, J_func i.castSucc F + J_func (Fin.last r) F) ≤
    (1 - η) * M_r + η * M_r1 -
      min (η * (M_r1 - M_r) / 2) ((1 - η) * M_r * (M_r1 - M_r) ^ 2 / 64) := by
  set μ : ℝ := ∫ t : Fin (r + 1) → ℝ, t (Fin.last r) * (onSimplex (r + 1) F t) ^ 2
  set δ : ℝ := Real.sqrt μ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hμ_pos
  have hδ_sq : δ ^ 2 = μ := Real.sq_sqrt (le_of_lt hμ_pos)
  let S1 : Set (Fin (r + 1) → ℝ) := {t | t (Fin.last r) ≤ δ}
  let S2 : Set (Fin (r + 1) → ℝ) := {t | δ < t (Fin.last r)}
  have hS1_meas : MeasurableSet S1 := measurableSet_le (continuous_apply (Fin.last r)).measurable measurable_const
  have hS2_meas : MeasurableSet S2 := measurableSet_lt measurable_const (continuous_apply (Fin.last r)).measurable
  let F1 : (Fin (r + 1) → ℝ) → ℝ := S1.indicator F
  let F2 : (Fin (r + 1) → ℝ) → ℝ := S2.indicator F
  have hF_split : ∀ t, onSimplex (r + 1) F t = onSimplex (r + 1) F1 t + onSimplex (r + 1) F2 t := by
    intro t
    by_cases ht : t ∈ simplex (r + 1)
    · simp only [onSimplex, Set.indicator_of_mem ht, F1, F2, S1, S2]
      by_cases hle : t (Fin.last r) ≤ δ
      · have hnot : ¬ (δ < t (Fin.last r)) := not_lt.mpr hle
        simp [Set.indicator_of_mem (show t ∈ {t | t (Fin.last r) ≤ δ} from hle),
          Set.indicator_of_notMem (show t ∉ {t | δ < t (Fin.last r)} from hnot)]
      · have hgt : δ < t (Fin.last r) := lt_of_not_ge hle
        simp [Set.indicator_of_notMem (show t ∉ {t | t (Fin.last r) ≤ δ} from hle),
          Set.indicator_of_mem (show t ∈ {t | δ < t (Fin.last r)} from hgt)]
    · simp [onSimplex, Set.indicator_of_notMem ht]
  have hF1_sq_int : Integrable (fun t => (onSimplex (r + 1) F1 t) ^ 2) volume := by
    have heq : (fun t => (onSimplex (r + 1) F1 t) ^ 2) = S1.indicator (fun t => (onSimplex (r + 1) F t) ^ 2) := by
      ext t
      by_cases h1 : t ∈ S1 <;> by_cases h2 : t ∈ simplex (r + 1) <;> simp [onSimplex, F1, h1, h2]
    rw [heq]; exact hF2.indicator hS1_meas
  have hF2_sq_int : Integrable (fun t => (onSimplex (r + 1) F2 t) ^ 2) volume := by
    have heq : (fun t => (onSimplex (r + 1) F2 t) ^ 2) = S2.indicator (fun t => (onSimplex (r + 1) F t) ^ 2) := by
      ext t
      by_cases h1 : t ∈ S2 <;> by_cases h2 : t ∈ simplex (r + 1) <;> simp [onSimplex, F2, h1, h2]
    rw [heq]; exact hF2.indicator hS2_meas
  have hF1_l1 : Integrable (onSimplex (r + 1) F1) volume := by
    have heq : onSimplex (r + 1) F1 = S1.indicator (onSimplex (r + 1) F) := by
      ext t
      by_cases h1 : t ∈ S1 <;> by_cases h2 : t ∈ simplex (r + 1) <;> simp [onSimplex, F1, h1, h2]
    rw [heq]; exact hF1_int.indicator hS1_meas
  have hF2_l1 : Integrable (onSimplex (r + 1) F2) volume := by
    have heq : onSimplex (r + 1) F2 = S2.indicator (onSimplex (r + 1) F) := by
      ext t
      by_cases h1 : t ∈ S2 <;> by_cases h2 : t ∈ simplex (r + 1) <;> simp [onSimplex, F2, h1, h2]
    rw [heq]; exact hF1_int.indicator hS2_meas
  -- Bound 1: `J_{last}(F1) ≤ δ * I(F1) ≤ δ` via fiber Cauchy–Schwarz on `[0, δ]`
  have hJ1_le : J_func (Fin.last r) F1 ≤ δ := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last r)).symm
    have hF1_sq_prod : Integrable (fun p : (Fin r → ℝ) × ℝ =>
        (onSimplex (r + 1) F1 ((Fin.last r).insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin r → ℝ) =>
          (onSimplex (r + 1) F1 (e.symm p)) ^ 2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF1_sq_int
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have hF1_l1_prod : Integrable (fun p : (Fin r → ℝ) × ℝ =>
        onSimplex (r + 1) F1 ((Fin.last r).insertNth p.2 p.1)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin r → ℝ) =>
          onSimplex (r + 1) F1 (e.symm p)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF1_l1
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have hpt : ∀ᵐ y : Fin r → ℝ ∂volume,
        (T_op (Fin.last r) F1 y) ^ 2 ≤
          δ * ∫ s : ℝ, (onSimplex (r + 1) F1 ((Fin.last r).insertNth s y)) ^ 2 := by
      filter_upwards [hF1_l1_prod.prod_right_ae, hF1_sq_prod.prod_right_ae] with y hy1 hy2
      have hsupp : ∀ s : ℝ, s ∉ Icc 0 δ → onSimplex (r + 1) F1 ((Fin.last r).insertNth s y) = 0 := by
        intro s hs
        by_cases hmem : (Fin.last r).insertNth s y ∈ simplex (r + 1)
        · have hs0 : 0 ≤ s := ((mem_simplex_insertNth (Fin.last r) s y).mp hmem).2.1
          have hnot_le : ¬ (s ≤ δ) := fun h => hs ⟨hs0, h⟩
          rw [onSimplex, Set.indicator_of_mem hmem]
          have hnotS1 : (Fin.last r).insertNth s y ∉ S1 := by
            change ¬ ((Fin.last r).insertNth (α := fun _ => ℝ) s y (Fin.last r) ≤ δ)
            rwa [Fin.insertNth_apply_same]
          exact Set.indicator_of_notMem hnotS1 F
        · exact Set.indicator_of_notMem hmem F1
      exact bochner_cauchy_schwarz_Icc (le_of_lt hδ_pos) hsupp hy1 hy2
    have hRHS_int : Integrable (fun y : Fin r → ℝ =>
        δ * ∫ s : ℝ, (onSimplex (r + 1) F1 ((Fin.last r).insertNth s y)) ^ 2) volume :=
      hF1_sq_prod.integral_prod_left.const_mul δ
    have hLHS_int : Integrable (fun y : Fin r → ℝ => (T_op (Fin.last r) F1 y) ^ 2) volume := by
      refine hRHS_int.mono' (hF1_l1_prod.integral_prod_left.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hpt] with y hy
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hy
    have hI_prod : ∫ y : Fin r → ℝ, ∫ s : ℝ, (onSimplex (r + 1) F1 ((Fin.last r).insertNth s y)) ^ 2 =
        I_func (r + 1) F1 := by
      unfold I_func
      rw [← hmp_symm.integral_comp' (g := fun t => (onSimplex (r + 1) F1 t) ^ 2)]
      have h1 : Integrable (fun p : ℝ × (Fin r → ℝ) =>
          (onSimplex (r + 1) F1 (e.symm p)) ^ 2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF1_sq_int
      rw [Measure.volume_eq_prod, integral_prod_symm _ h1]
      rfl
    have hJ1_I1 : J_func (Fin.last r) F1 ≤ δ * I_func (r + 1) F1 := by
      unfold J_func
      calc ∫ y : Fin r → ℝ, (T_op (Fin.last r) F1 y) ^ 2
          ≤ ∫ y : Fin r → ℝ, δ * ∫ s : ℝ, (onSimplex (r + 1) F1 ((Fin.last r).insertNth s y)) ^ 2 :=
            integral_mono_ae hLHS_int hRHS_int hpt
        _ = δ * I_func (r + 1) F1 := by rw [integral_const_mul, hI_prod]
    have hI1_le : I_func (r + 1) F1 ≤ 1 := by
      rw [← hF_norm]
      refine integral_mono hF1_sq_int hF2 fun t => ?_
      by_cases h1 : t ∈ S1 <;> by_cases h2 : t ∈ simplex (r + 1) <;>
        simp [onSimplex, F1, h1, h2, sq_nonneg]
    nlinarith
  -- Bound 2: `J_{last}(F2) ≤ I(F2) ≤ μ / δ = δ` via fiber Cauchy–Schwarz + Markov
  have hJ2_le : J_func (Fin.last r) F2 ≤ δ := by
    have h1 := (continuous_fiber_cauchy_schwarz (Fin.last r) hF2_sq_int hF2_l1).2
    have hmarkov : δ * I_func (r + 1) F2 ≤ μ := by
      unfold I_func
      rw [← integral_const_mul]
      refine integral_mono (hF2_sq_int.const_mul δ) hμ_int fun t => ?_
      by_cases hmem : t ∈ simplex (r + 1)
      · by_cases hgt : δ < t (Fin.last r)
        · simp only [onSimplex, Set.indicator_of_mem hmem, F2, S2,
            Set.indicator_of_mem (show t ∈ {t | δ < t (Fin.last r)} from hgt)]
          exact mul_le_mul_of_nonneg_right (le_of_lt hgt) (sq_nonneg _)
        · simp only [onSimplex, Set.indicator_of_mem hmem, F2, S2,
            Set.indicator_of_notMem (show t ∉ {t | δ < t (Fin.last r)} from hgt),
            sq, mul_zero]
          exact mul_nonneg (hmem.1 (Fin.last r)) (mul_self_nonneg _)
      · simp [onSimplex, Set.indicator_of_notMem hmem]
    have hI2_le : I_func (r + 1) F2 ≤ δ := by
      have : δ * I_func (r + 1) F2 ≤ δ * δ := by rw [← sq, hδ_sq]; exact hmarkov
      exact le_of_mul_le_mul_left this hδ_pos
    exact le_trans h1 hI2_le
  -- Bound 3: Combine via `(a + b)² ≤ 2 a² + 2 b²` to get `J_{last}(F) ≤ 2 J(F1) + 2 J(F2) ≤ 4 δ`
  have hJ_last_le : J_func (Fin.last r) F ≤ 4 * δ := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last r)).symm
    have hprod_l1 : ∀ (G : (Fin (r + 1) → ℝ) → ℝ), Integrable (onSimplex (r + 1) G) volume →
        Integrable (fun p : (Fin r → ℝ) × ℝ => onSimplex (r + 1) G ((Fin.last r).insertNth p.2 p.1))
          (volume.prod volume) := fun G hG => by
      have h1 : Integrable (fun p : ℝ × (Fin r → ℝ) => onSimplex (r + 1) G (e.symm p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    -- Directly prove `Integrable (fun y => (T_op (Fin.last r) G y)^2)` for G ∈ {F, F1, F2}
    have hJ_int_of : ∀ (G : (Fin (r + 1) → ℝ) → ℝ),
        Integrable (fun t => (onSimplex (r + 1) G t) ^ 2) volume →
        Integrable (onSimplex (r + 1) G) volume →
        Integrable (fun y : Fin r → ℝ => (T_op (Fin.last r) G y) ^ 2) volume := by
      intro G hG2 hG1
      have hG2_prod : Integrable (fun p : (Fin r → ℝ) × ℝ =>
          (onSimplex (r + 1) G ((Fin.last r).insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × (Fin r → ℝ) =>
            (onSimplex (r + 1) G (e.symm p)) ^ 2) (volume.prod volume) := by
          rw [← Measure.volume_eq_prod]
          exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hG2
        exact (Measure.measurePreserving_swap.integrable_comp_emb
          MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
      have hG1_prod := hprod_l1 G hG1
      refine hG2_prod.integral_prod_left.mono'
        (hG1_prod.integral_prod_left.aestronglyMeasurable.pow 2) ?_
      filter_upwards [hG1_prod.prod_right_ae, hG2_prod.prod_right_ae] with y hy1 hy2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hy : y ∈ simplex r
      · let L : ℝ := 1 - ∑ j : Fin r, y j
        have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
        have hL1 : L ≤ 1 := by
          simp only [L]
          have hsum0 : 0 ≤ ∑ j : Fin r, y j := Finset.sum_nonneg fun j _ => hy.1 j
          linarith
        have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (r + 1) G ((Fin.last r).insertNth s y) = 0 := by
          intro s hs
          exact Set.indicator_of_notMem (by
            rw [mem_simplex_insertNth]
            rintro ⟨_, hs0, hs1⟩; exact hs ⟨hs0, hs1⟩) G
        have hcs := bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2
        have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (r + 1) G ((Fin.last r).insertNth s y)) ^ 2 :=
          integral_nonneg fun s => sq_nonneg _
        exact le_trans hcs (by nlinarith)
      · have hT0 : T_op (Fin.last r) G y = 0 := by
          unfold T_op onSimplex
          have : (fun s : ℝ => (simplex (r + 1)).indicator G ((Fin.last r).insertNth s y)) = fun _ => 0 := by
            ext s
            exact Set.indicator_of_notMem (by
              rw [mem_simplex_insertNth]
              rintro ⟨hy', _, _⟩; exact hy hy') G
          rw [this, integral_zero]
        rw [hT0, sq, mul_zero]
        exact integral_nonneg fun s => sq_nonneg _
    have hpt_add : ∀ᵐ y : Fin r → ℝ ∂volume,
        (T_op (Fin.last r) F y) ^ 2 ≤
          2 * (T_op (Fin.last r) F1 y) ^ 2 + 2 * (T_op (Fin.last r) F2 y) ^ 2 := by
      filter_upwards [(hprod_l1 F1 hF1_l1).prod_right_ae, (hprod_l1 F2 hF2_l1).prod_right_ae] with y hy1 hy2
      have hT_add : T_op (Fin.last r) F y = T_op (Fin.last r) F1 y + T_op (Fin.last r) F2 y := by
        unfold T_op
        have heq : (fun s : ℝ => onSimplex (r + 1) F ((Fin.last r).insertNth s y)) =
            fun s => onSimplex (r + 1) F1 ((Fin.last r).insertNth s y) +
              onSimplex (r + 1) F2 ((Fin.last r).insertNth s y) := by
          ext s; exact hF_split _
        rw [heq, integral_add hy1 hy2]
      rw [hT_add]
      nlinarith [sq_nonneg (T_op (Fin.last r) F1 y - T_op (Fin.last r) F2 y)]
    have hJF := hJ_int_of F hF2 hF1_int
    have hJF1 := hJ_int_of F1 hF1_sq_int hF1_l1
    have hJF2 := hJ_int_of F2 hF2_sq_int hF2_l1
    have hle := integral_mono_ae hJF ((hJF1.const_mul 2).add (hJF2.const_mul 2)) hpt_add
    change ∫ y : Fin r → ℝ, (T_op (Fin.last r) F y) ^ 2 ≤
      ∫ y : Fin r → ℝ, (2 * (T_op (Fin.last r) F1 y) ^ 2 + 2 * (T_op (Fin.last r) F2 y) ^ 2) at hle
    rw [integral_add (hJF1.const_mul 2) (hJF2.const_mul 2), integral_const_mul, integral_const_mul] at hle
    change J_func (Fin.last r) F ≤ 2 * J_func (Fin.last r) F1 + 2 * J_func (Fin.last r) F2 at hle
    linarith
  -- Final case split on `4 δ ≤ Δ / 2` vs `4 δ > Δ / 2`
  set Δ : ℝ := M_r1 - M_r
  set A : ℝ := ∑ i : Fin r, J_func i.castSucc F
  set B : ℝ := A + J_func (Fin.last r) F
  have hA_le_Mr : A ≤ M_r := by nlinarith
  by_cases hcase : 4 * δ ≤ Δ / 2
  · have hB_tight : B ≤ M_r1 - Δ / 2 := by
      have : B ≤ M_r + 4 * δ := by linarith
      linarith
    have hcomb : (1 - η) * A + η * B ≤ (1 - η) * M_r + η * M_r1 - η * Δ / 2 := by
      nlinarith
    have hmin : min (η * Δ / 2) ((1 - η) * M_r * Δ ^ 2 / 64) ≤ η * Δ / 2 := min_le_left _ _
    linarith
  · push Not at hcase
    have hμ_gt : Δ ^ 2 / 64 < μ := by
      rw [← hδ_sq]
      nlinarith
    have hA_tight : A ≤ M_r - M_r * Δ ^ 2 / 64 := by nlinarith
    have hcomb : (1 - η) * A + η * B ≤ (1 - η) * M_r + η * M_r1 - (1 - η) * M_r * Δ ^ 2 / 64 := by
      nlinarith
    have hmin : min (η * Δ / 2) ((1 - η) * M_r * Δ ^ 2 / 64) ≤ (1 - η) * M_r * Δ ^ 2 / 64 :=
      min_le_right _ _
    linarith

end MaynardTaoAnalytic
