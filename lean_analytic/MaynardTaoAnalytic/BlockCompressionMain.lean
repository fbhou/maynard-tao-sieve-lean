module

public import MaynardTaoAnalytic.BlockCompressionAndSymmetry
public import MaynardTaoAnalytic.WeightedDeletion
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Block Compression Lemma and Transposition Antisymmetry on `L²(Δ_k)`

This module completes the Hilbert-space block compression and symmetry theory of Paper III:
1. `exists_symm_sqrt_of_pos_le_one`: symmetric operator square root `W` of any symmetric operator
   `P : E →L[ℝ] E` satisfying `0 ≤ ⟪x, P x⟫ ≤ ‖x‖²`.
2. `cutoffL2`: orthogonal projection onto `{∑ x_i ≤ r}` in `L²(Δ_{d+1})`, with exact dilation
   scaling (`inner_A_u_cutoffL2_le`) and the elementary 2D odd-subspace projection bound
   (`inner_A_u_odd2D_cutoffL2_le`).
3. `block_compression_subspace_le`: Paper III's restricted Block Compression Lemma for any
   closed cutoff-invariant subspace `V ⊆ L²(Δ_{d+1})` with dilated block bound `c`.
4. `block_compression_le`: Paper III's Block Compression Lemma `M(v, b) ≤ M(v, M(b))` (and
   equivalently `M(b, v) ≤ M(M(b), v)`).
5. `transposition_antisymmetric_norm_le` & `eigenspace_above_Mk_prev_symmetric`: Paper III's
   Transposition Antisymmetry Proposition, showing `‖A_k|_{odd}‖ ≤ M_{k-1}` and that every
   eigenfunction of `A_k` with eigenvalue `λ > M_{k-1}` is fully symmetric under all permutations.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction

/-! ### Section 1: Symmetric Square Root of `0 ≤ P ≤ I` -/

/-- For a symmetric bounded operator `T : E →L[ℝ] E` on a real Hilbert space, if
`|⟪x, T x⟫| ≤ C * ‖x‖²` for all `x` (`C ≥ 0`), then `‖T‖ ≤ C`. -/
lemma opNorm_le_of_symm_inner_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x : E, |⟪x, T x⟫| ≤ C * ‖x‖ ^ 2) :
    ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound T hC fun x => ?_
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]; exact mul_nonneg hC (norm_nonneg x)
  · have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    by_cases hx : x = 0
    · subst hx; simp
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let y : E := (‖x‖ / ‖T x‖) • T x
      have hy_norm : ‖y‖ = ‖x‖ := by
        dsimp only [y]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hx_pos.le hTx_pos.le),
          div_mul_cancel₀ _ (ne_of_gt hTx_pos)]
      have hpol : 4 * ⟪x, T y⟫ = ⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫ := by
        rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
          inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_comm (T x) y, hT x y]
        ring
      have hxy : ⟪x, T y⟫ = (‖x‖ / ‖T x‖) * ‖T x‖ ^ 2 := by
        dsimp only [y]
        rw [map_smul, real_inner_smul_right, ← hT x (T x), real_inner_self_eq_norm_sq]
      have h1 : ⟪x + y, T (x + y)⟫ ≤ C * ‖x + y‖ ^ 2 :=
        le_trans (le_abs_self _) (hbound (x + y))
      have h2 : -⟪x - y, T (x - y)⟫ ≤ C * ‖x - y‖ ^ 2 :=
        le_trans (neg_le_abs _) (hbound (x - y))
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        rw [norm_add_sq_real, norm_sub_sq_real]; ring
      have h4 : 4 * ⟪x, T y⟫ ≤ 4 * C * ‖x‖ ^ 2 := by
        calc 4 * ⟪x, T y⟫ = ⟪x + y, T (x + y)⟫ - ⟪x - y, T (x - y)⟫ := hpol
          _ ≤ C * ‖x + y‖ ^ 2 + C * ‖x - y‖ ^ 2 := by linarith
          _ = C * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
          _ = C * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by rw [hpar]
          _ = 4 * C * ‖x‖ ^ 2 := by rw [hy_norm]; ring
      rw [hxy] at h4
      have hsimp : (‖x‖ / ‖T x‖) * ‖T x‖ ^ 2 = ‖x‖ * ‖T x‖ := by
        field_simp [ne_of_gt hTx_pos]
      rw [hsimp] at h4
      nlinarith

/-- Symmetric operator square root `W` of a symmetric operator `P : E →L[ℝ] E` satisfying
`0 ≤ ⟪x, P x⟫ ≤ ‖x‖²` for all `x`, obtained from `exists_symm_sqrt_one_sub` applied to `I - P`. -/
lemma exists_symm_sqrt_of_pos_le_one {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : E →L[ℝ] E} (hP_symm : ∀ x y : E, ⟪P x, y⟫ = ⟪x, P y⟫)
    (hP_nn : ∀ x : E, 0 ≤ ⟪x, P x⟫) (hP_le : ∀ x : E, ⟪x, P x⟫ ≤ ‖x‖ ^ 2) :
    ∃ W : E →L[ℝ] E,
      (∀ x y : E, ⟪W x, y⟫ = ⟪x, W y⟫) ∧
      (∀ x : E, ‖W x‖ ^ 2 = ⟪x, P x⟫) := by
  let T : E →L[ℝ] E := 1 - P
  have hT_symm : ∀ x y : E, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => by
    change ⟪x - P x, y⟫ = ⟪x, y - P y⟫
    rw [inner_sub_left, inner_sub_right, hP_symm x y]
  have hT_norm : ‖T‖ ≤ 1 := by
    refine opNorm_le_of_symm_inner_le hT_symm zero_le_one fun x => ?_
    rw [one_mul]
    have hTx : ⟪x, T x⟫ = ‖x‖ ^ 2 - ⟪x, P x⟫ := by
      change ⟪x, x - P x⟫ = ‖x‖ ^ 2 - ⟪x, P x⟫
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    rw [hTx, abs_le]
    constructor <;> linarith [hP_nn x, hP_le x]
  obtain ⟨W, hW_symm, _, hW_sq⟩ := exists_symm_sqrt_one_sub hT_symm hT_norm
  refine ⟨W, hW_symm, fun x => ?_⟩
  have hTx : ⟪x, T x⟫ = ‖x‖ ^ 2 - ⟪x, P x⟫ := by
    change ⟪x, x - P x⟫ = ‖x‖ ^ 2 - ⟪x, P x⟫
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [hW_sq x, hTx]

/-! ### Section 2: Simplex Cutoffs `cutoffL2`, Scaling, and 2D Odd Subspace Bound -/

/-- Helper: `(T_op i f)^2` is Lebesgue-integrable on `ℝ^n` for any `f ∈ L²(Δ_{n+1})`. -/
lemma T_op_sq_integrable {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    Integrable (fun y : Fin n → ℝ => (T_op i f y) ^ 2) volume := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hF2 := L2Simplex.integrable_sq_onSimplex f
  have hF1 := L2Simplex.integrable_onSimplex f
  have hF1_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      onSimplex (n + 1) f (i.insertNth p.2 p.1)) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF1
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hF2_prod : Integrable (fun p : (Fin n → ℝ) × ℝ =>
      (onSimplex (n + 1) f (i.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => (onSimplex (n + 1) f (e.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
  have hT_meas : AEStronglyMeasurable (T_op i f) volume :=
    hF1_prod.integral_prod_left.aestronglyMeasurable
  refine hF2_prod.integral_prod_left.mono' (hT_meas.pow 2) ?_
  filter_upwards [hF1_prod.prod_right_ae, hF2_prod.prod_right_ae] with y hy1 hy2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hy : y ∈ simplex n
  · let L : ℝ := 1 - ∑ j : Fin n, y j
    have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
    have hL1 : L ≤ 1 := by
      simp only [L]
      have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j
      linarith
    have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 1) f (i.insertNth s y) = 0 := fun s hs =>
      Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) f
    have hcs := bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2
    have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 1) f (i.insertNth s y)) ^ 2 :=
      integral_nonneg fun s => sq_nonneg _
    exact le_trans hcs (by nlinarith)
  · have hT0 : T_op i f y = 0 := by
      unfold T_op onSimplex
      have : (fun s : ℝ => (simplex (n + 1)).indicator f (i.insertNth s y)) = fun _ => 0 := by
        ext s
        exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') f
      rw [this, integral_zero]
    rw [hT0, sq, mul_zero]
    exact integral_nonneg fun s => sq_nonneg _

/-- Helper: `v ↦ v ∘ σ` preserves `μSimplex m`. -/
lemma permL2_measurePreserving {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    MeasurePreserving (fun v : Fin m → ℝ => v ∘ σ) (μSimplex m) (μSimplex m) := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : (e : (Fin m → ℝ) → (Fin m → ℝ)) = fun v => v ∘ σ := by
    ext v i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' simplex m = simplex m := by
    ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
  have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet m)
  rw [hpre] at h
  simpa only [he_eq] using h

lemma permL2_neg {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : L2Simplex m) :
    permL2 σ (-f) = -permL2 σ f := by
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ (-f), (permL2_measurePreserving σ).quasiMeasurePreserving.ae (Lp.coeFn_neg f),
    Lp.coeFn_neg (permL2 σ f), permL2_ae_eq σ f] with x h1 h2 h3 h4
  rw [h1, h2, Pi.neg_apply, h3, Pi.neg_apply, h4]

lemma permL2_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) : permL2 σ (0 : L2Simplex m) = 0 := by
  have h := permL2_smul σ 0 (0 : L2Simplex m); simpa using h

lemma permL2_one {m : ℕ} (f : L2Simplex m) : permL2 (1 : Equiv.Perm (Fin m)) f = f := by
  apply Lp.ext; exact permL2_ae_eq 1 f

lemma permL2_mul {m : ℕ} (ρ₁ ρ₂ : Equiv.Perm (Fin m)) (f : L2Simplex m) :
    permL2 ρ₁ (permL2 ρ₂ f) = permL2 (ρ₁ * ρ₂) f := by
  apply Lp.ext
  filter_upwards [permL2_ae_eq ρ₁ (permL2 ρ₂ f),
    (permL2_measurePreserving ρ₁).quasiMeasurePreserving.ae (permL2_ae_eq ρ₂ f),
    permL2_ae_eq (ρ₁ * ρ₂) f] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

lemma permL2_continuous {m : ℕ} (σ : Equiv.Perm (Fin m)) : Continuous (permL2 σ) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ⟨ε, hε, fun g hfg => ?_⟩
  rw [dist_eq_norm, ← permL2_sub, permL2_norm]
  rwa [dist_eq_norm] at hfg

/-- Finite-dimensional Parseval without subtype/finrank diamond: for any finite family
`f : ι → E` in a real inner product space `E`, there exist `D : ℕ` and `e : Fin D → E`
such that `∑ p : Fin D, ⟪e p, x⟫ ^ 2 = ‖x‖ ^ 2` for every `x ∈ Submodule.span ℝ (Set.range f)`. -/
lemma exists_fin_orthonormal_span {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : ι → E) :
    ∃ (D : ℕ) (e : Fin D → E),
      ∀ x ∈ Submodule.span ℝ (Set.range f),
        ∑ p : Fin D, ⟪e p, x⟫ ^ 2 = ‖x‖ ^ 2 := by
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ S
  refine ⟨Module.finrank ℝ S, fun p => (b p : E), fun x hx => ?_⟩
  let xs : S := ⟨x, hx⟩
  have hrepr : ∑ p : Fin (Module.finrank ℝ S), ⟪b p, xs⟫ • b p = xs := b.sum_repr' xs
  have hnorm_sq : ‖xs‖ ^ 2 = ∑ p : Fin (Module.finrank ℝ S), ⟪b p, xs⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [← hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, sq]
  exact hnorm_sq.symm

/-- Simplex radial cutoff set `{x | ∑ x_i ≤ r}` in `ℝ^{d+1}`. -/
def cutoffSet (d : ℕ) (r : ℝ) : Set (Fin (d + 1) → ℝ) :=
  {x | ∑ i : Fin (d + 1), x i ≤ r}

lemma cutoffSet_measurableSet (d : ℕ) (r : ℝ) : MeasurableSet (cutoffSet d r) := by
  have hm : Measurable (fun x : Fin (d + 1) → ℝ => ∑ i : Fin (d + 1), x i) :=
    Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
  exact measurableSet_le hm measurable_const

/-- Orthogonal projection `cutoffL2 d r : L²(Δ_{d+1}) →L[ℝ] L²(Δ_{d+1})` multiplying by
`1_{∑ x_i ≤ r}`. -/
noncomputable def cutoffL2 (d : ℕ) (r : ℝ) : L2Simplex (d + 1) →L[ℝ] L2Simplex (d + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)).toLp
          ((cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ))
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp (f + g))),
          MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)),
          MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp g)),
          Lp.coeFn_add f g,
          Lp.coeFn_add
            ((MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)).toLp
              ((cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ)))
            ((MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp g)).toLp
              ((cutoffSet d r).indicator (g : (Fin (d + 1) → ℝ) → ℝ)))] with x h1 h2 h3 h4 h5
        rw [h1, h5, Pi.add_apply, h2, h3]
        by_cases hx : x ∈ cutoffSet d r
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, Set.indicator_of_mem hx, h4, Pi.add_apply]
        · simp [hx]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp (c • f))),
          MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)),
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c
            ((MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)).toLp
              ((cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ)))] with x h1 h2 h3 h4
        rw [h1, RingHom.id_apply, h4, Pi.smul_apply, h2]
        by_cases hx : x ∈ cutoffSet d r
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h3, Pi.smul_apply]
        · simp [hx] }
    1
    (fun f => by
      rw [one_mul]
      have hsq : ‖(MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)).toLp
          ((cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ))‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
        unfold I_func
        have h1 : ∫ x : Fin (d + 1) → ℝ,
            (onSimplex (d + 1) ((MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)).toLp
              ((cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ))) x) ^ 2 =
            ∫ x : Fin (d + 1) → ℝ,
              ((cutoffSet d r).indicator (onSimplex (d + 1) (f : (Fin (d + 1) → ℝ) → ℝ)) x) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(ae_restrict_iff' (simplex_measurableSet (d + 1))).mp
            (MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f)))] with x hx
          by_cases hxm : x ∈ simplex (d + 1)
          · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm, onSimplex]
            by_cases hxc : x ∈ cutoffSet d r
            · simp [hxc, hxm]
            · simp [hxc]
          · rw [onSimplex, Set.indicator_of_notMem hxm, onSimplex]
            by_cases hxc : x ∈ cutoffSet d r <;> simp [hxc, hxm]
        rw [h1]
        have hint_f : Integrable (fun x : Fin (d + 1) → ℝ => (onSimplex (d + 1) (f : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) volume :=
          L2Simplex.integrable_sq_onSimplex f
        have hint_ind : Integrable (fun x : Fin (d + 1) → ℝ =>
            ((cutoffSet d r).indicator (onSimplex (d + 1) (f : (Fin (d + 1) → ℝ) → ℝ)) x) ^ 2) volume := by
          have heq : (fun x : Fin (d + 1) → ℝ =>
              ((cutoffSet d r).indicator (onSimplex (d + 1) (f : (Fin (d + 1) → ℝ) → ℝ)) x) ^ 2) =
              (cutoffSet d r).indicator (fun x => (onSimplex (d + 1) (f : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) := by
            ext x; by_cases hx : x ∈ cutoffSet d r <;> simp [hx]
          rw [heq]; exact hint_f.indicator (cutoffSet_measurableSet d r)
        refine integral_mono hint_ind hint_f fun x => ?_
        by_cases hx : x ∈ cutoffSet d r
        · simp [hx]
        · simp [hx, sq_nonneg]
      exact le_of_sq_le_sq hsq (norm_nonneg f))

lemma cutoffL2_ae_eq (d : ℕ) (r : ℝ) (f : L2Simplex (d + 1)) :
    (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) =ᵐ[μSimplex (d + 1)]
      (cutoffSet d r).indicator (f : (Fin (d + 1) → ℝ) → ℝ) :=
  MemLp.coeFn_toLp (MemLp.indicator (cutoffSet_measurableSet d r).nullMeasurableSet (Lp.memLp f))

lemma cutoffL2_zero (d : ℕ) : cutoffL2 d 0 = 0 := by
  apply ContinuousLinearMap.ext; intro f
  apply Lp.ext
  have hzero_ae : ∀ᵐ x ∂μSimplex (d + 1), x ∉ cutoffSet d 0 := by
    rw [ae_iff, μSimplex, Measure.restrict_apply']
    · have hsub : {x : Fin (d + 1) → ℝ | ¬ x ∉ cutoffSet d 0} ∩ simplex (d + 1) ⊆ {0} := by
        intro x ⟨hx1, hx2⟩
        simp only [mem_ofPred_eq, not_not, cutoffSet] at hx1
        ext i
        have hsum0 : ∑ j : Fin (d + 1), x j = 0 :=
          le_antisymm hx1 (Finset.sum_nonneg fun j _ => hx2.1 j)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hx2.1 j).mp hsum0 i (Finset.mem_univ i)
      exact measure_mono_null hsub (measure_singleton (0 : Fin (d + 1) → ℝ))
    · exact simplex_measurableSet (d + 1)
  filter_upwards [cutoffL2_ae_eq d 0 f, Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μSimplex (d + 1)),
    hzero_ae] with x h1 h2 h3
  change (cutoffL2 d 0 f : (Fin (d + 1) → ℝ) → ℝ) x = (0 : L2Simplex (d + 1)) x
  rw [h1, h2, Pi.zero_apply, Set.indicator_of_notMem h3]

lemma cutoffL2_one (d : ℕ) : cutoffL2 d 1 = 1 := by
  apply ContinuousLinearMap.ext; intro f
  apply Lp.ext
  filter_upwards [cutoffL2_ae_eq d 1 f, ae_restrict_mem (simplex_measurableSet (d + 1))] with x h1 hx
  change (cutoffL2 d 1 f : (Fin (d + 1) → ℝ) → ℝ) x = f x
  rw [h1, Set.indicator_of_mem (show x ∈ cutoffSet d 1 from hx.2)]

lemma cutoffL2_symm (d : ℕ) (r : ℝ) (f g : L2Simplex (d + 1)) :
    ⟪cutoffL2 d r f, g⟫ = ⟪f, cutoffL2 d r g⟫ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cutoffL2_ae_eq d r f, cutoffL2_ae_eq d r g] with x hf hg
  rw [hf, hg, RCLike.inner_apply, RCLike.inner_apply]
  by_cases hx : x ∈ cutoffSet d r <;> simp [hx, mul_comm]

lemma cutoffL2_mul (d : ℕ) {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    cutoffL2 d r₁ * cutoffL2 d r₂ = cutoffL2 d r₁ := by
  apply ContinuousLinearMap.ext; intro f
  apply Lp.ext
  change ((cutoffL2 d r₁ (cutoffL2 d r₂ f) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) =ᵐ[μSimplex (d + 1)]
    ((cutoffL2 d r₁ f : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ)
  filter_upwards [cutoffL2_ae_eq d r₁ (cutoffL2 d r₂ f), cutoffL2_ae_eq d r₂ f,
    cutoffL2_ae_eq d r₁ f] with x h1 h2 h3
  rw [h1, h3]
  by_cases hx1 : x ∈ cutoffSet d r₁
  · have hx2 : x ∈ cutoffSet d r₂ := le_trans hx1 h
    rw [Set.indicator_of_mem hx1, h2, Set.indicator_of_mem hx2, Set.indicator_of_mem hx1]
  · rw [Set.indicator_of_notMem hx1, Set.indicator_of_notMem hx1]

/-- Exact radial dilation bound on `Δ_{d+1}`: for `b ≥ 0`, `r ∈ [0, 1]`, and any `f ∈ L²(Δ_{d+1})`,
`⟪cutoffL2 d r f, A_u b (cutoffL2 d r f)⟫ ≤ M_var b * r * ‖cutoffL2 d r f‖²`. -/
lemma inner_A_u_cutoffL2_le {d : ℕ} {b : Fin (d + 1) → ℝ} (_hb : ∀ i, 0 ≤ b i)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (f : L2Simplex (d + 1)) :
    ⟪cutoffL2 d r f, A_u b (cutoffL2 d r f)⟫ ≤ M_var b * r * ‖cutoffL2 d r f‖ ^ 2 := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [cutoffL2_zero]; simp
  · let g_raw : (Fin (d + 1) → ℝ) → ℝ := fun x =>
      onSimplex (d + 1) (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) (r • x)
    have hfc_zero : ∀ᵐ x : Fin (d + 1) → ℝ ∂volume,
        x ∉ cutoffSet d r → onSimplex (d + 1) (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) x = 0 := by
      filter_upwards [(ae_restrict_iff' (simplex_measurableSet (d + 1))).mp (cutoffL2_ae_eq d r f)] with x hx hnot
      by_cases hxm : x ∈ simplex (d + 1)
      · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm, Set.indicator_of_notMem hnot]
      · rw [onSimplex, Set.indicator_of_notMem hxm]
    have hg_memLp : MemLp g_raw 2 (μSimplex (d + 1)) := by
      have hm_fc : AEStronglyMeasurable (onSimplex (d + 1) (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ)) volume :=
        (L2Simplex.integrable_onSimplex (cutoffL2 d r f)).aestronglyMeasurable
      have hm_g : AEStronglyMeasurable g_raw volume :=
        hm_fc.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_real (ne_of_gt hr_pos))
      rw [MeasureTheory.memLp_two_iff_integrable_sq hm_g.restrict]
      have hint_fc : Integrable (fun x : Fin (d + 1) → ℝ =>
          (onSimplex (d + 1) (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) volume :=
        L2Simplex.integrable_sq_onSimplex (cutoffL2 d r f)
      have hint_g : Integrable (fun x : Fin (d + 1) → ℝ => g_raw x ^ 2) volume :=
        hint_fc.comp_smul (ne_of_gt hr_pos)
      exact hint_g.integrableOn
    let gL2 : L2Simplex (d + 1) := hg_memLp.toLp g_raw
    -- Relate `‖cutoffL2 d r f‖² = r^(d+1) * ‖gL2‖²`
    have hI_rel : ‖cutoffL2 d r f‖ ^ 2 = r ^ (d + 1) * ‖gL2‖ ^ 2 := by
      rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
      unfold I_func
      have hg_on : ∀ᵐ x : Fin (d + 1) → ℝ ∂volume, onSimplex (d + 1) gL2 x = g_raw x := by
        filter_upwards [(ae_restrict_iff' (simplex_measurableSet (d + 1))).mp (MemLp.coeFn_toLp hg_memLp),
          (quasiMeasurePreserving_smul_real (ne_of_gt hr_pos)).ae hfc_zero] with x hx hz
        by_cases hxm : x ∈ simplex (d + 1)
        · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
        · rw [onSimplex, Set.indicator_of_notMem hxm]
          dsimp only [g_raw]
          by_cases hrx : r • x ∈ simplex (d + 1)
          · have hnotc : r • x ∉ cutoffSet d r := by
              intro hc; apply hxm
              refine ⟨fun i => nonneg_of_mul_nonneg_right (hrx.1 i) hr_pos, ?_⟩
              simp only [cutoffSet, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hc
              exact le_of_mul_le_mul_left (by linarith) hr_pos
            exact (hz hnotc).symm
          · rw [onSimplex, Set.indicator_of_notMem hrx]
      have hcongr : ∫ x : Fin (d + 1) → ℝ, (onSimplex (d + 1) gL2 x) ^ 2 =
          ∫ x : Fin (d + 1) → ℝ, g_raw x ^ 2 :=
        integral_congr_ae (hg_on.mono fun x hx => by dsimp only; rw [hx])
      rw [hcongr]
      have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (d + 1) → ℝ)))
        (fun x : Fin (d + 1) → ℝ => g_raw x ^ 2) hr_pos.le
      have hfr : Module.finrank ℝ (Fin (d + 1) → ℝ) = d + 1 := by simp
      rw [hfr, smul_eq_mul] at hsc
      rw [← hsc]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [g_raw]
      rw [smul_inv_smul₀ (ne_of_gt hr_pos)]
    -- Relate `J_func i (cutoffL2 d r f) = r^(d+2) * J_func i gL2`
    have hJ_rel : ∀ i : Fin (d + 1), J_func i (cutoffL2 d r f) = r ^ (d + 2) * J_func i gL2 := fun i => by
      unfold J_func
      have hg_on : ∀ᵐ x : Fin (d + 1) → ℝ ∂volume, onSimplex (d + 1) gL2 x = g_raw x := by
        filter_upwards [(ae_restrict_iff' (simplex_measurableSet (d + 1))).mp (MemLp.coeFn_toLp hg_memLp),
          (quasiMeasurePreserving_smul_real (ne_of_gt hr_pos)).ae hfc_zero] with x hx hz
        by_cases hxm : x ∈ simplex (d + 1)
        · rw [onSimplex, Set.indicator_of_mem hxm, hx hxm]
        · rw [onSimplex, Set.indicator_of_notMem hxm]
          dsimp only [g_raw]
          by_cases hrx : r • x ∈ simplex (d + 1)
          · have hnotc : r • x ∉ cutoffSet d r := by
              intro hc; apply hxm
              refine ⟨fun j => nonneg_of_mul_nonneg_right (hrx.1 j) hr_pos, ?_⟩
              simp only [cutoffSet, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hc
              exact le_of_mul_le_mul_left (by linarith) hr_pos
            exact (hz hnotc).symm
          · rw [onSimplex, Set.indicator_of_notMem hrx]
      let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
      have hmp : MeasurePreserving el.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
      have hT_ae : ∀ᵐ y : Fin d → ℝ ∂volume, T_op i gL2 y = T_op i g_raw y := by
        have hpr : ∀ᵐ p : (Fin d → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (d + 1) gL2 (i.insertNth (α := fun _ => ℝ) p.2 p.1) =
            onSimplex (d + 1) g_raw (i.insertNth (α := fun _ => ℝ) p.2 p.1) := by
          have h1 := hmp.quasiMeasurePreserving.ae hg_on
          rw [Measure.volume_eq_prod] at h1
          filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
          have hel_p : el.symm p.swap = i.insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
          rw [hel_p] at hp
          have h2 : onSimplex (d + 1) g_raw (i.insertNth (α := fun _ => ℝ) p.2 p.1) =
              g_raw (i.insertNth (α := fun _ => ℝ) p.2 p.1) := by
            by_cases hm : i.insertNth (α := fun _ => ℝ) p.2 p.1 ∈ simplex (d + 1)
            · rw [onSimplex, Set.indicator_of_mem hm]
            · rw [onSimplex, Set.indicator_of_notMem hm]
              rw [← hp, onSimplex, Set.indicator_of_notMem hm]
          rw [hp, h2]
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with y hy
        unfold T_op; exact integral_congr_ae hy
      have hTg_eq : ∀ᵐ y : Fin d → ℝ ∂volume,
          T_op i (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) y = r * T_op i gL2 (r⁻¹ • y) := by
        have hpr : ∀ᵐ y : Fin d → ℝ ∂volume, T_op i gL2 (r⁻¹ • y) = T_op i g_raw (r⁻¹ • y) :=
          (quasiMeasurePreserving_smul_real (inv_ne_zero (ne_of_gt hr_pos))).ae hT_ae
        have hpr2 : ∀ᵐ p : (Fin d → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex (d + 1) g_raw (i.insertNth (α := fun _ => ℝ) p.2 p.1) =
            g_raw (i.insertNth (α := fun _ => ℝ) p.2 p.1) := by
          have h1 := hmp.quasiMeasurePreserving.ae hg_on
          rw [Measure.volume_eq_prod] at h1
          filter_upwards [Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1] with p hp
          have hel_p : el.symm p.swap = i.insertNth (α := fun _ => ℝ) p.2 p.1 := rfl
          rw [hel_p] at hp
          by_cases hm : i.insertNth (α := fun _ => ℝ) p.2 p.1 ∈ simplex (d + 1)
          · rw [onSimplex, Set.indicator_of_mem hm]
          · rw [onSimplex, Set.indicator_of_notMem hm, ← hp, onSimplex, Set.indicator_of_notMem hm]
        have hpr2' := (quasiMeasurePreserving_smul_real (inv_ne_zero (ne_of_gt hr_pos))).ae
          (Measure.ae_ae_of_ae_prod hpr2)
        filter_upwards [hpr, hpr2'] with y hy1 hy2
        rw [hy1]; unfold T_op
        rw [integral_congr_ae hy2]
        have hsc1 := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
          (fun t : ℝ => g_raw (i.insertNth (α := fun _ => ℝ) t (r⁻¹ • y))) hr_pos.le
        simp only [Module.finrank_self, pow_one, smul_eq_mul] at hsc1
        rw [← hsc1]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only [g_raw]
        congr 1; ext j
        by_cases hji : j = i
        · subst hji; simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_same]
          field_simp [ne_of_gt hr_pos]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hji
          simp only [Pi.smul_apply, smul_eq_mul, Fin.insertNth_apply_succAbove]
          field_simp [ne_of_gt hr_pos]
      have hcongr_J : ∫ y : Fin d → ℝ, (T_op i (cutoffL2 d r f : (Fin (d + 1) → ℝ) → ℝ) y) ^ 2 =
          ∫ y : Fin d → ℝ, (r * T_op i gL2 (r⁻¹ • y)) ^ 2 :=
        integral_congr_ae (hTg_eq.mono fun y hy => by dsimp only; rw [hy])
      rw [hcongr_J]
      simp_rw [mul_pow, integral_const_mul]
      have hsc_d := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin d → ℝ)))
        (fun y : Fin d → ℝ => (T_op i gL2 y) ^ 2) hr_pos.le
      have hfr : Module.finrank ℝ (Fin d → ℝ) = d := by simp
      rw [hfr, smul_eq_mul] at hsc_d
      rw [hsc_d, ← mul_assoc]
      congr 1; rw [← pow_add]; congr 1; omega
    -- Combine via `inner_A_u_le_M_var b gL2`
    rw [inner_A_u_self]
    simp_rw [hJ_rel, ← mul_assoc, mul_comm _ (r ^ (d + 2)), mul_assoc, ← Finset.mul_sum]
    rw [← inner_A_u_self]
    have hle := inner_A_u_le_M_var b gL2
    calc r ^ (d + 2) * ⟪gL2, A_u b gL2⟫
        ≤ r ^ (d + 2) * (M_var b * ‖gL2‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hr_pos.le _)
      _ = M_var b * r * (r ^ (d + 1) * ‖gL2‖ ^ 2) := by rw [pow_succ]; ring
      _ = M_var b * (r * ‖cutoffL2 d r f‖ ^ 2) := by rw [hI_rel]; ring

/-- Transposition-antisymmetric closed subspace of `L²(Δ_2)`:
`{f ∈ L²(Δ_2) | f(x_1, x_0) = -f(x_0, x_1)}`. -/
def odd2DSubspace : Submodule ℝ (L2Simplex 2) where
  carrier := {f : L2Simplex 2 | permL2 (Equiv.swap (0 : Fin 2) 1) f = -f}
  add_mem' := fun {f g} hf hg => by
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [permL2_add, hf, hg, neg_add]
  zero_mem' := by simp [permL2_zero]
  smul_mem' := fun c f hf => by
    simp only [mem_ofPred_eq] at hf ⊢
    rw [permL2_smul, hf, smul_neg]

lemma odd2DSubspace_isClosed : IsClosed (odd2DSubspace : Set (L2Simplex 2)) := by
  have h1 : (odd2DSubspace : Set (L2Simplex 2)) =
      {f : L2Simplex 2 | permL2 (Equiv.swap (0 : Fin 2) 1) f + f = 0} := by
    ext f; simp [odd2DSubspace, add_eq_zero_iff_eq_neg]
  rw [h1]
  exact isClosed_eq ((permL2_continuous (Equiv.swap (0 : Fin 2) 1)).add continuous_id) continuous_const

lemma odd2DSubspace_cutoff_inv (r : ℝ) {f : L2Simplex 2} (hf : f ∈ odd2DSubspace) :
    cutoffL2 1 r f ∈ odd2DSubspace := by
  simp only [odd2DSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    mem_ofPred_eq] at hf ⊢
  apply Lp.ext
  let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hmp : MeasurePreserving (fun x : Fin 2 → ℝ => x ∘ τ) (μSimplex 2) (μSimplex 2) :=
    permL2_measurePreserving τ
  have hf_swap : ∀ᵐ x ∂μSimplex 2, (f : (Fin 2 → ℝ) → ℝ) (x ∘ τ) = -(f : (Fin 2 → ℝ) → ℝ) x := by
    have h1 := permL2_ae_eq τ f
    have h2 : (permL2 τ f : (Fin 2 → ℝ) → ℝ) =ᵐ[μSimplex 2] fun x => -(f : (Fin 2 → ℝ) → ℝ) x := by
      rw [hf]; exact Lp.coeFn_neg f
    filter_upwards [h1, h2] with x hx1 hx2
    linarith
  have hcut_swap : ∀ᵐ x ∂μSimplex 2,
      (cutoffL2 1 r f : (Fin 2 → ℝ) → ℝ) (x ∘ τ) =
      (cutoffSet 1 r).indicator (f : (Fin 2 → ℝ) → ℝ) (x ∘ τ) :=
    hmp.quasiMeasurePreserving.ae (cutoffL2_ae_eq 1 r f)
  filter_upwards [permL2_ae_eq τ (cutoffL2 1 r f), hcut_swap, cutoffL2_ae_eq 1 r f,
    Lp.coeFn_neg (cutoffL2 1 r f), hf_swap] with x h1 h2 h3 h4 h5
  rw [h1, h2, h4, Pi.neg_apply, h3]
  have hmem : x ∘ τ ∈ cutoffSet 1 r ↔ x ∈ cutoffSet 1 r := by
    change ∑ i : Fin 2, x (τ i) ≤ r ↔ ∑ i : Fin 2, x i ≤ r
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [τ, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  by_cases hx : x ∈ cutoffSet 1 r
  · rw [Set.indicator_of_mem (hmem.mpr hx), Set.indicator_of_mem hx, h5]
  · rw [Set.indicator_of_notMem (fun hm => hx (hmem.mp hm)), Set.indicator_of_notMem hx, neg_zero]

/-- **2D Odd-Subspace Projection Bound (Paper III, Transposition Antisymmetry core):**
For any `f ∈ odd2DSubspace` and `r ∈ [0, 1]`,
`⟪cutoffL2 1 r f, A_u (fun _ => 1) (cutoffL2 1 r f)⟫ ≤ r * ‖cutoffL2 1 r f‖²`. -/
lemma inner_A_u_odd2D_cutoffL2_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {f : L2Simplex 2} (hf : f ∈ odd2DSubspace) :
    ⟪cutoffL2 1 r f, A_u (fun _ => 1) (cutoffL2 1 r f)⟫ ≤ 1 * r * ‖cutoffL2 1 r f‖ ^ 2 := by
  rw [one_mul]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · rw [cutoffL2_zero]; simp
  · let g := cutoffL2 1 r f
    have hg_odd : g ∈ odd2DSubspace := odd2DSubspace_cutoff_inv r hf
    -- Define `h(x, y) = onSimplex 2 g (e2 (x, y))` on `ℝ × ℝ`, supported on `[0, r] × [0, r]`
    let e2 : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)).symm
    have he2_apply : ∀ p : ℝ × ℝ, e2 p = ![p.1, p.2] := fun ⟨x, y⟩ => by
      ext j; fin_cases j <;>
        simp [e2, MeasurableEquiv.prodCongr, MeasurableEquiv.funUnique, MeasurableEquiv.piFinSuccAbove]
    have hpair_mp : MeasurePreserving e2 (volume.prod volume) volume := by
      have h1 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)).symm
          (volume.prod volume) volume := by
        rw [← Measure.volume_eq_prod]
        exact (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)).symm
      have h2 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have h3 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm)
          (volume.prod volume) (volume.prod volume) :=
        MeasurePreserving.prod (MeasurePreserving.id volume) h2
      exact h1.comp h3
    let h : ℝ × ℝ → ℝ := fun p => onSimplex 2 (g : (Fin 2 → ℝ) → ℝ) (e2 p)
    have hh_supp : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume),
        p ∉ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r → h p = 0 := by
      have hg_cut : ∀ᵐ x : Fin 2 → ℝ ∂volume,
          x ∉ cutoffSet 1 r → onSimplex 2 (g : (Fin 2 → ℝ) → ℝ) x = 0 := by
        filter_upwards [(ae_restrict_iff' (simplex_measurableSet 2)).mp (cutoffL2_ae_eq 1 r f)] with x hx hnot
        by_cases hm : x ∈ simplex 2
        · rw [onSimplex, Set.indicator_of_mem hm, hx hm, Set.indicator_of_notMem hnot]
        · rw [onSimplex, Set.indicator_of_notMem hm]
      filter_upwards [hpair_mp.quasiMeasurePreserving.ae hg_cut] with p hp hnot
      dsimp only [h]
      by_cases hm : e2 p ∈ simplex 2
      · have hnotc : e2 p ∉ cutoffSet 1 r := by
          intro hc; apply hnot
          have h0 : 0 ≤ p.1 := by simpa [he2_apply] using hm.1 0
          have h1 : 0 ≤ p.2 := by simpa [he2_apply] using hm.1 1
          have hs : p.1 + p.2 ≤ r := by simpa [cutoffSet, he2_apply, Fin.sum_univ_two] using hc
          exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
        exact hp hnotc
      · rw [onSimplex, Set.indicator_of_notMem hm]
    -- Symmetry `h (y, x) = -h (x, y)` a.e.
    have hh_odd : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), h p.swap = -h p := by
      let τ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hg_swap : ∀ᵐ x : Fin 2 → ℝ ∂volume,
          onSimplex 2 (g : (Fin 2 → ℝ) → ℝ) (x ∘ τ) = -onSimplex 2 (g : (Fin 2 → ℝ) → ℝ) x := by
        have h1 : (permL2 τ g : (Fin 2 → ℝ) → ℝ) =ᵐ[μSimplex 2] fun x => -(g : (Fin 2 → ℝ) → ℝ) x := by
          rw [show permL2 τ g = -g from hg_odd]; exact Lp.coeFn_neg g
        have h2 := (ae_restrict_iff' (simplex_measurableSet 2)).mp (permL2_ae_eq τ g)
        have h3 := (ae_restrict_iff' (simplex_measurableSet 2)).mp h1
        filter_upwards [h2, h3] with x hx2 hx3
        by_cases hm : x ∈ simplex 2
        · have hm' : x ∘ τ ∈ simplex 2 := (simplex_perm_mem τ x).mpr hm
          unfold onSimplex
          rw [Set.indicator_of_mem hm', Set.indicator_of_mem hm]
          have := hx2 hm; have := hx3 hm; linarith
        · have hm' : x ∘ τ ∉ simplex 2 := fun h => hm ((simplex_perm_mem τ x).mp h)
          unfold onSimplex
          rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, neg_zero]
      filter_upwards [hpair_mp.quasiMeasurePreserving.ae hg_swap] with p hp
      dsimp only [h]
      have hsw : e2 p.swap = e2 p ∘ τ := by
        rw [he2_apply, he2_apply]; ext j; fin_cases j <;> simp [τ]
      rw [hsw, hp]
    -- Integrability of `h` and `h^2` on `ℝ × ℝ`
    have hh_sq_int : Integrable (fun p : ℝ × ℝ => h p ^ 2) (volume.prod volume) :=
      (hpair_mp.integrable_comp_emb e2.measurableEmbedding).mpr (L2Simplex.integrable_sq_onSimplex g)
    have hh_memLp2 : MemLp h 2 (volume.prod volume) := by
      have hm_h : AEStronglyMeasurable h (volume.prod volume) :=
        (L2Simplex.integrable_onSimplex g).aestronglyMeasurable.comp_quasiMeasurePreserving
          hpair_mp.quasiMeasurePreserving
      exact (MeasureTheory.memLp_two_iff_integrable_sq hm_h).mpr hh_sq_int
    have hh_int : Integrable h (volume.prod volume) := by
      have hbox_fin : (volume.prod volume) (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r) < ⊤ := by
        rw [Measure.prod_prod]; exact ENNReal.mul_lt_top (by simp) (by simp)
      have hfin_inst : IsFiniteMeasure ((volume.prod volume).restrict (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hbox_fin⟩
      have h1 : IntegrableOn h (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r) (volume.prod volume) :=
        (hh_memLp2.restrict (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r)).integrable (by norm_num)
      have h2 := h1.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
      refine h2.congr ?_
      filter_upwards [hh_supp] with p hp
      by_cases hm : p ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r
      · rw [Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hm, hp hm]
    -- Integral of `h` vanishes by oddness!
    have hh_int_zero : ∫ p : ℝ × ℝ, h p ∂(volume.prod volume) = 0 := by
      have hsw : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ))
          (volume.prod volume) (volume.prod volume) := Measure.measurePreserving_swap
      have h1 : ∫ p : ℝ × ℝ, h p.swap ∂(volume.prod volume) = ∫ p : ℝ × ℝ, h p ∂(volume.prod volume) :=
        hsw.integral_comp' h
      have h2 : ∫ p : ℝ × ℝ, h p.swap ∂(volume.prod volume) = -∫ p : ℝ × ℝ, h p ∂(volume.prod volume) := by
        rw [← integral_neg]; exact integral_congr_ae hh_odd
      linarith
    -- Define marginals `t0 y = ∫ x, h (x, y)` and `t1 x = ∫ y, h (x, y)`
    let t0 : ℝ → ℝ := fun y => ∫ x : ℝ, h (x, y)
    let t1 : ℝ → ℝ := fun x => ∫ y : ℝ, h (x, y)
    -- Show `I(g) = ∫ p, h p ^ 2`, `J_0(g) = ∫ y, t0 y ^ 2`, `J_1(g) = ∫ x, t1 x ^ 2`
    have hI_eq : ‖g‖ ^ 2 = ∫ p : ℝ × ℝ, h p ^ 2 ∂(volume.prod volume) := by
      rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
      exact (hpair_mp.integral_comp' (fun x => (onSimplex 2 (g : (Fin 2 → ℝ) → ℝ) x) ^ 2)).symm
    have hJ0_eq : J_func (0 : Fin 2) g = ∫ y : ℝ, t0 y ^ 2 := by
      unfold J_func
      have hmp1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      exact (hmp1.integral_comp' (g := fun z : Fin 1 → ℝ => (T_op (0 : Fin 2) (g : (Fin 2 → ℝ) → ℝ) z) ^ 2)).symm
    have hJ1_eq : J_func (1 : Fin 2) g = ∫ x : ℝ, t1 x ^ 2 := by
      unfold J_func
      have hmp1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have hcomp := hmp1.integral_comp' (g := fun z : Fin 1 → ℝ => (T_op (1 : Fin 2) (g : (Fin 2 → ℝ) → ℝ) z) ^ 2)
      refine hcomp.symm.trans (integral_congr_ae (Eventually.of_forall fun x => ?_))
      dsimp only [t1, T_op, h]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; congr 1; rw [he2_apply]; ext j; fin_cases j
      · change (1 : Fin 2).insertNth (α := fun _ => ℝ) y (uniqueElim x) ((1 : Fin 2).succAbove 0) = x
        rw [Fin.insertNth_apply_succAbove]; rfl
      · change (1 : Fin 2).insertNth (α := fun _ => ℝ) y (uniqueElim x) 1 = y
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 2) y (uniqueElim x)
    -- `t0` and `t1` are supported on `[0, r]` and square-integrable
    have ht0_supp : ∀ᵐ y : ℝ ∂volume, y ∉ Icc (0 : ℝ) r → t0 y = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hh_supp)] with y hy hnot
      dsimp only [t0]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hy] with x hx
      exact hx (fun hm => hnot hm.2)
    have ht1_supp : ∀ᵐ x : ℝ ∂volume, x ∉ Icc (0 : ℝ) r → t1 x = 0 := by
      filter_upwards [Measure.ae_ae_of_ae_prod hh_supp] with x hx hnot
      dsimp only [t1]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hx] with y hy
      exact hy (fun hm => hnot hm.1)
    have ht0_sq_int : Integrable (fun y : ℝ => t0 y ^ 2) volume := by
      have hJfin : Integrable (fun z : Fin 1 → ℝ => (T_op (0 : Fin 2) g z) ^ 2) volume :=
        T_op_sq_integrable (0 : Fin 2) g
      have hmp1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      exact (hmp1.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hJfin
    have ht1_sq_int : Integrable (fun x : ℝ => t1 x ^ 2) volume := by
      have hJfin : Integrable (fun z : Fin 1 → ℝ => (T_op (1 : Fin 2) g z) ^ 2) volume :=
        T_op_sq_integrable (1 : Fin 2) g
      have hmp1 := (volume_preserving_funUnique (Fin 1) ℝ).symm
      have h1 := (hmp1.integrable_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hJfin
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only [Function.comp_apply, t1, T_op, h]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only; congr 1; rw [he2_apply]; ext j; fin_cases j
      · change (1 : Fin 2).insertNth (α := fun _ => ℝ) y (uniqueElim x) ((1 : Fin 2).succAbove 0) = x
        rw [Fin.insertNth_apply_succAbove]; rfl
      · change (1 : Fin 2).insertNth (α := fun _ => ℝ) y (uniqueElim x) 1 = y
        exact Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 2) y (uniqueElim x)
    -- Expand `0 ≤ ∫_{p ∈ [0,r]^2} (h(p) - r⁻¹ t0(p.2) - r⁻¹ t1(p.1))^2`
    let Bbox : Set (ℝ × ℝ) := Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r
    have hB_meas : MeasurableSet Bbox := measurableSet_Icc.prod measurableSet_Icc
    let u0 : ℝ × ℝ → ℝ := fun p => Bbox.indicator (fun p => r⁻¹ * t0 p.2) p
    let u1 : ℝ × ℝ → ℝ := fun p => Bbox.indicator (fun p => r⁻¹ * t1 p.1) p
    have hu0_mem : MemLp u0 2 (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => r⁻¹ * t0 p.2) (volume.prod volume) :=
        aestronglyMeasurable_const.mul (hh_int.integral_prod_right.aestronglyMeasurable.comp_snd)
      rw [MeasureTheory.memLp_two_iff_integrable_sq (hm.indicator hB_meas)]
      have heq : (fun p : ℝ × ℝ => u0 p ^ 2) =
          fun p => (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) p.1 *
            ((Icc (0 : ℝ) r).indicator (fun y => t0 y ^ 2) p.2) := by
        ext ⟨x, y⟩; dsimp only [u0, Bbox]
        by_cases hx : x ∈ Icc (0 : ℝ) r
        · by_cases hy : y ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_pow]
          · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hy hm.2),
              Set.indicator_of_notMem hy, zero_pow two_ne_zero, mul_zero]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hx hm.1),
            Set.indicator_of_notMem hx, zero_pow two_ne_zero, zero_mul]
      rw [heq]
      exact ((integrableOn_const (s := Icc (0 : ℝ) r) (C := (r⁻¹) ^ 2) (by simp)).integrable_indicator measurableSet_Icc).mul_prod
        (ht0_sq_int.indicator measurableSet_Icc)
    have hu1_mem : MemLp u1 2 (volume.prod volume) := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => r⁻¹ * t1 p.1) (volume.prod volume) :=
        aestronglyMeasurable_const.mul (hh_int.integral_prod_left.aestronglyMeasurable.comp_fst)
      rw [MeasureTheory.memLp_two_iff_integrable_sq (hm.indicator hB_meas)]
      have heq : (fun p : ℝ × ℝ => u1 p ^ 2) =
          fun p => ((Icc (0 : ℝ) r).indicator (fun x => t1 x ^ 2) p.1) *
            (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) p.2 := by
        ext ⟨x, y⟩; dsimp only [u1, Bbox]
        by_cases hx : x ∈ Icc (0 : ℝ) r
        · by_cases hy : y ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_pow, mul_comm]
          · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hy hm.2),
              Set.indicator_of_notMem hy, zero_pow two_ne_zero, mul_zero]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hx hm.1),
            Set.indicator_of_notMem hx, zero_pow two_ne_zero, zero_mul]
      rw [heq]
      exact (ht1_sq_int.indicator measurableSet_Icc).mul_prod
        ((integrableOn_const (s := Icc (0 : ℝ) r) (C := (r⁻¹) ^ 2) (by simp)).integrable_indicator measurableSet_Icc)
    have hdiff_nn : 0 ≤ ∫ p : ℝ × ℝ, (h p - u0 p - u1 p) ^ 2 ∂(volume.prod volume) :=
      integral_nonneg fun _ => sq_nonneg _
    have hsq_u0 : ∫ p : ℝ × ℝ, u0 p ^ 2 ∂(volume.prod volume) = r⁻¹ * ∫ y : ℝ, t0 y ^ 2 := by
      have heq : (fun p : ℝ × ℝ => u0 p ^ 2) =
          fun p => (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) p.1 *
            ((Icc (0 : ℝ) r).indicator (fun y => t0 y ^ 2) p.2) := by
        ext ⟨x, y⟩; dsimp only [u0, Bbox]
        by_cases hx : x ∈ Icc (0 : ℝ) r
        · by_cases hy : y ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_pow]
          · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hy hm.2),
              Set.indicator_of_notMem hy, zero_pow two_ne_zero, mul_zero]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hx hm.1),
            Set.indicator_of_notMem hx, zero_pow two_ne_zero, zero_mul]
      rw [heq, integral_prod_mul]
      have h1 : ∫ x : ℝ, (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) x = r⁻¹ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr_pos.le]
        field_simp [ne_of_gt hr_pos]
      have h2 : ∫ y : ℝ, (Icc (0 : ℝ) r).indicator (fun y => t0 y ^ 2) y = ∫ y : ℝ, t0 y ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ht0_supp] with y hy
        by_cases hm : y ∈ Icc (0 : ℝ) r
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hy hm, zero_pow two_ne_zero]
      rw [h1, h2]
    have hsq_u1 : ∫ p : ℝ × ℝ, u1 p ^ 2 ∂(volume.prod volume) = r⁻¹ * ∫ x : ℝ, t1 x ^ 2 := by
      have heq : (fun p : ℝ × ℝ => u1 p ^ 2) =
          fun p => ((Icc (0 : ℝ) r).indicator (fun x => t1 x ^ 2) p.1) *
            (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) p.2 := by
        ext ⟨x, y⟩; dsimp only [u1, Bbox]
        by_cases hx : x ∈ Icc (0 : ℝ) r
        · by_cases hy : y ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_pow, mul_comm]
          · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hy hm.2),
              Set.indicator_of_notMem hy, zero_pow two_ne_zero, mul_zero]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hx hm.1),
            Set.indicator_of_notMem hx, zero_pow two_ne_zero, zero_mul]
      rw [heq, integral_prod_mul]
      have h1 : ∫ y : ℝ, (Icc (0 : ℝ) r).indicator (fun _ => (r⁻¹) ^ 2) y = r⁻¹ := by
        rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
          Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hr_pos.le]
        field_simp [ne_of_gt hr_pos]
      have h2 : ∫ x : ℝ, (Icc (0 : ℝ) r).indicator (fun x => t1 x ^ 2) x = ∫ x : ℝ, t1 x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ht1_supp] with x hx
        by_cases hm : x ∈ Icc (0 : ℝ) r
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hx hm, zero_pow two_ne_zero]
      rw [h1, h2, mul_comm]
    have hcross_hu0 : ∫ p : ℝ × ℝ, h p * u0 p ∂(volume.prod volume) = r⁻¹ * ∫ y : ℝ, t0 y ^ 2 := by
      have hint_hu0 : Integrable (fun p : ℝ × ℝ => h p * u0 p) (volume.prod volume) :=
        hh_memLp2.integrable_mul hu0_mem
      have hcongr : ∫ p : ℝ × ℝ, h p * u0 p ∂(volume.prod volume) =
          ∫ p : ℝ × ℝ, h p * (r⁻¹ * t0 p.2) ∂(volume.prod volume) := by
        refine integral_congr_ae ?_
        filter_upwards [hh_supp] with p hp
        dsimp only [u0]
        by_cases hm : p ∈ Bbox
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hp hm, zero_mul, zero_mul]
      have hint2 : Integrable (fun p : ℝ × ℝ => h p * (r⁻¹ * t0 p.2)) (volume.prod volume) := by
        refine hint_hu0.congr ?_
        filter_upwards [hh_supp] with p hp
        dsimp only [u0]
        by_cases hm : p ∈ Bbox
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hp hm, zero_mul, zero_mul]
      rw [hcongr, integral_prod_symm _ hint2]
      simp_rw [integral_mul_const]
      have hrew : (fun y : ℝ => t0 y * (r⁻¹ * t0 y)) = fun y => r⁻¹ * t0 y ^ 2 := by
        ext y; ring
      change ∫ y : ℝ, t0 y * (r⁻¹ * t0 y) = _
      rw [hrew, integral_const_mul]
    have hcross_hu1 : ∫ p : ℝ × ℝ, h p * u1 p ∂(volume.prod volume) = r⁻¹ * ∫ x : ℝ, t1 x ^ 2 := by
      have hint_hu1 : Integrable (fun p : ℝ × ℝ => h p * u1 p) (volume.prod volume) :=
        hh_memLp2.integrable_mul hu1_mem
      have hcongr : ∫ p : ℝ × ℝ, h p * u1 p ∂(volume.prod volume) =
          ∫ p : ℝ × ℝ, h p * (r⁻¹ * t1 p.1) ∂(volume.prod volume) := by
        refine integral_congr_ae ?_
        filter_upwards [hh_supp] with p hp
        dsimp only [u1]
        by_cases hm : p ∈ Bbox
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hp hm, zero_mul, zero_mul]
      have hint2 : Integrable (fun p : ℝ × ℝ => h p * (r⁻¹ * t1 p.1)) (volume.prod volume) := by
        refine hint_hu1.congr ?_
        filter_upwards [hh_supp] with p hp
        dsimp only [u1]
        by_cases hm : p ∈ Bbox
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm, hp hm, zero_mul, zero_mul]
      rw [hcongr, integral_prod _ hint2]
      simp_rw [integral_mul_const]
      have hrew : (fun x : ℝ => t1 x * (r⁻¹ * t1 x)) = fun x => r⁻¹ * t1 x ^ 2 := by
        ext x; ring
      change ∫ x : ℝ, t1 x * (r⁻¹ * t1 x) = _
      rw [hrew, integral_const_mul]
    have hcross_u01 : ∫ p : ℝ × ℝ, u0 p * u1 p ∂(volume.prod volume) = 0 := by
      have heq : (fun p : ℝ × ℝ => u0 p * u1 p) =
          fun p => ((Icc (0 : ℝ) r).indicator (fun x => r⁻¹ * t1 x) p.1) *
            ((Icc (0 : ℝ) r).indicator (fun y => r⁻¹ * t0 y) p.2) := by
        ext ⟨x, y⟩; dsimp only [u0, u1, Bbox]
        by_cases hx : x ∈ Icc (0 : ℝ) r
        · by_cases hy : y ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem (Set.mk_mem_prod hx hy), Set.indicator_of_mem (Set.mk_mem_prod hx hy),
              Set.indicator_of_mem hx, Set.indicator_of_mem hy, mul_comm]
          · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hy hm.2),
              Set.indicator_of_notMem hy, zero_mul, mul_zero]
        · rw [Set.indicator_of_notMem (fun hm : (x, y) ∈ Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) r => hx hm.1),
            Set.indicator_of_notMem hx, zero_mul, zero_mul]
      rw [heq, integral_prod_mul]
      have ht1_int0 : ∫ x : ℝ, (Icc (0 : ℝ) r).indicator (fun x => r⁻¹ * t1 x) x = 0 := by
        have hcongr : ∫ x : ℝ, (Icc (0 : ℝ) r).indicator (fun x => r⁻¹ * t1 x) x =
            r⁻¹ * ∫ x : ℝ, t1 x := by
          rw [← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [ht1_supp] with x hx
          by_cases hm : x ∈ Icc (0 : ℝ) r
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm, hx hm, mul_zero]
        rw [hcongr, ← integral_prod _ hh_int, hh_int_zero, mul_zero]
      rw [ht1_int0, zero_mul]
    -- Expand `∫ (h - u0 - u1)^2 = I(g) - r⁻¹ J_0(g) - r⁻¹ J_1(g)`
    have hexp : ∫ p : ℝ × ℝ, (h p - u0 p - u1 p) ^ 2 ∂(volume.prod volume) =
        (∫ p : ℝ × ℝ, h p ^ 2 ∂(volume.prod volume)) - r⁻¹ * (∫ y : ℝ, t0 y ^ 2) - r⁻¹ * (∫ x : ℝ, t1 x ^ 2) := by
      have hi1 : Integrable (fun p : ℝ × ℝ => h p ^ 2) (volume.prod volume) := hh_sq_int
      have hi2 : Integrable (fun p : ℝ × ℝ => u0 p ^ 2) (volume.prod volume) :=
        (MeasureTheory.memLp_two_iff_integrable_sq hu0_mem.aestronglyMeasurable).mp hu0_mem
      have hi3 : Integrable (fun p : ℝ × ℝ => u1 p ^ 2) (volume.prod volume) :=
        (MeasureTheory.memLp_two_iff_integrable_sq hu1_mem.aestronglyMeasurable).mp hu1_mem
      have hi4 : Integrable (fun p : ℝ × ℝ => h p * u0 p) (volume.prod volume) :=
        hh_memLp2.integrable_mul hu0_mem
      have hi5 : Integrable (fun p : ℝ × ℝ => h p * u1 p) (volume.prod volume) :=
        hh_memLp2.integrable_mul hu1_mem
      have hi6 : Integrable (fun p : ℝ × ℝ => u0 p * u1 p) (volume.prod volume) :=
        hu0_mem.integrable_mul hu1_mem
      have halg : (fun p : ℝ × ℝ => (h p - u0 p - u1 p) ^ 2) =
          fun p => ((((h p ^ 2 + u0 p ^ 2) + u1 p ^ 2) - 2 * (h p * u0 p)) - 2 * (h p * u1 p)) +
            2 * (u0 p * u1 p) := by
        ext p; ring
      have h12 : Integrable (fun p : ℝ × ℝ => h p ^ 2 + u0 p ^ 2) (volume.prod volume) := hi1.add hi2
      have h123 : Integrable (fun p : ℝ × ℝ => h p ^ 2 + u0 p ^ 2 + u1 p ^ 2) (volume.prod volume) := h12.add hi3
      have h1234 : Integrable (fun p : ℝ × ℝ => h p ^ 2 + u0 p ^ 2 + u1 p ^ 2 - 2 * (h p * u0 p)) (volume.prod volume) :=
        h123.sub (hi4.const_mul 2)
      have h12345 : Integrable (fun p : ℝ × ℝ => h p ^ 2 + u0 p ^ 2 + u1 p ^ 2 - 2 * (h p * u0 p) - 2 * (h p * u1 p))
          (volume.prod volume) := h1234.sub (hi5.const_mul 2)
      rw [halg, integral_add h12345 (hi6.const_mul 2), integral_sub h1234 (hi5.const_mul 2),
        integral_sub h123 (hi4.const_mul 2), integral_add h12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul,
        hsq_u0, hsq_u1, hcross_hu0, hcross_hu1, hcross_u01]
      ring
    rw [inner_A_u_self, Fin.sum_univ_two, one_mul, one_mul, hJ0_eq, hJ1_eq, hI_eq]
    have hsub_nn : 0 ≤ (∫ p : ℝ × ℝ, h p ^ 2 ∂(volume.prod volume)) - r⁻¹ * (∫ y : ℝ, t0 y ^ 2) - r⁻¹ * (∫ x : ℝ, t1 x ^ 2) := by
      linarith
    have hmul := mul_nonneg hr_pos.le hsub_nn
    have hcancel : r * ((∫ p : ℝ × ℝ, h p ^ 2 ∂(volume.prod volume)) - r⁻¹ * (∫ y : ℝ, t0 y ^ 2) - r⁻¹ * (∫ x : ℝ, t1 x ^ 2)) =
        r * (∫ p : ℝ × ℝ, h p ^ 2 ∂(volume.prod volume)) - ((∫ y : ℝ, t0 y ^ 2) + (∫ x : ℝ, t1 x ^ 2)) := by
      field_simp [ne_of_gt hr_pos]; ring
    linarith

/-! ### Section 3: Coordinate Splitting, Dyadic Cubes, and Finite-Step Block Compression -/

/-- Measurable equivalence splitting `Fin (m + k) → ℝ` into `(Fin m → ℝ) × (Fin k → ℝ)`. -/
def splitMeasEquiv (m k : ℕ) : (Fin (m + k) → ℝ) ≃ᵐ (Fin m → ℝ) × (Fin k → ℝ) where
  toFun y := (fun j => y (Fin.castAdd k j), fun i => y (Fin.natAdd m i))
  invFun p := Fin.append p.1 p.2
  left_inv y := by
    ext l
    refine Fin.addCases (fun j => ?_) (fun i => ?_) l
    · exact Fin.append_left _ _ j
    · exact Fin.append_right _ _ i
  right_inv p := by
    ext j
    · exact Fin.append_left p.1 p.2 j
    · exact Fin.append_right p.1 p.2 j
  measurable_toFun :=
    (measurable_pi_iff.mpr fun j => measurable_pi_apply _).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  measurable_invFun := by
    refine measurable_pi_iff.mpr fun l => ?_
    refine Fin.addCases (fun j => ?_) (fun i => ?_) l
    · change Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 (Fin.castAdd k j)
      have h1 : (fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 (Fin.castAdd k j)) =
          fun p => p.1 j := by ext p; exact Fin.append_left p.1 p.2 j
      rw [h1]; exact (measurable_pi_apply j).comp measurable_fst
    · change Measurable fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 (Fin.natAdd m i)
      have h1 : (fun p : (Fin m → ℝ) × (Fin k → ℝ) => Fin.append p.1 p.2 (Fin.natAdd m i)) =
          fun p => p.2 i := by ext p; exact Fin.append_right p.1 p.2 i
      rw [h1]; exact (measurable_pi_apply i).comp measurable_snd

lemma splitMeasEquiv_symm_measurePreserving (m k : ℕ) :
    MeasurePreserving (splitMeasEquiv m k).symm (volume.prod volume) volume := by
  refine ⟨(splitMeasEquiv m k).symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (splitMeasEquiv m k).symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : (splitMeasEquiv m k).symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun j : Fin m => s (Fin.castAdd k j)) ×ˢ
      (Set.univ.pi fun i : Fin k => s (Fin.natAdd m i)) := by
    ext ⟨z, x⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, fun i => ?_⟩
      · simpa [splitMeasEquiv, Fin.append_left] using h (Fin.castAdd k j)
      · simpa [splitMeasEquiv, Fin.append_right] using h (Fin.natAdd m i)
    · rintro ⟨hz, hx⟩ l
      refine Fin.addCases (fun j => ?_) (fun i => ?_) l
      · simpa [splitMeasEquiv, Fin.append_left] using hz j
      · simpa [splitMeasEquiv, Fin.append_right] using hx i
  rw [hpre, Measure.prod_prod, MeasureTheory.volume_pi_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_add]

/-- Dyadic grid cube `∏_{j : Fin m} [q_j / N, (q_j + 1) / N)` in `ℝ^m`. -/
noncomputable def gridCube (m N : ℕ) (q : Fin m → Fin N) : Set (Fin m → ℝ) :=
  Set.univ.pi fun j => Ico ((q j : ℝ) / (N : ℝ)) (((q j : ℕ) + 1 : ℝ) / (N : ℝ))

lemma gridCube_measurableSet (m N : ℕ) (q : Fin m → Fin N) :
    MeasurableSet (gridCube m N q) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma gridCube_disjoint {m N : ℕ} {q₁ q₂ : Fin m → Fin N} (hne : q₁ ≠ q₂) :
    Disjoint (gridCube m N q₁) (gridCube m N q₂) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  apply hne; ext j
  have h1 := hz1 j (Set.mem_univ j)
  have h2 := hz2 j (Set.mem_univ j)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (q₁ j).isLt)
  have hlt1 : ((q₁ j).val : ℝ) < ((q₂ j).val : ℝ) + 1 := by
    have := lt_of_le_of_lt h1.1 h2.2
    exact (div_lt_div_iff_of_pos_right hN_pos).mp this
  have hlt2 : ((q₂ j).val : ℝ) < ((q₁ j).val : ℝ) + 1 := by
    have := lt_of_le_of_lt h2.1 h1.2
    exact (div_lt_div_iff_of_pos_right hN_pos).mp this
  have hnat1 : (q₁ j).val < (q₂ j).val + 1 := by exact_mod_cast hlt1
  have hnat2 : (q₂ j).val < (q₁ j).val + 1 := by exact_mod_cast hlt2
  omega

lemma gridCube_volume (m N : ℕ) (hN : 0 < N) (q : Fin m → Fin N) :
    volume (gridCube m N q) = ENNReal.ofReal (((N : ℝ)⁻¹) ^ m) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gridCube, MeasureTheory.volume_pi_pi]
  have hlen : ∀ j : Fin m, volume (Ico ((q j : ℝ) / (N : ℝ)) (((q j : ℕ) + 1 : ℝ) / (N : ℝ))) =
      ENNReal.ofReal ((N : ℝ)⁻¹) := fun j => by
    rw [Real.volume_Ico]
    congr 1; field_simp [ne_of_gt hN_pos]; ring
  simp_rw [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (inv_nonneg.mpr hN_pos.le)]

/-- Exact grid cutoff level `k_q = N - ∑_{j : Fin m} (q_j + 1) ≤ N` (saturating at `0`).
Whenever `r < k_q` and `t ∈ [r/N, (r+1)/N)`, `z ∈ gridCube m N q`, we have
`t + ∑ z_j ≤ (r+1)/N + ∑ (q_j+1)/N ≤ k_q/N + (N - k_q)/N = 1`! -/
def gridLevel (m N : ℕ) (q : Fin m → Fin N) : Fin (N + 1) :=
  ⟨N - ∑ j : Fin m, ((q j).val + 1), Nat.lt_succ_of_le (Nat.sub_le N _)⟩

/-- Parseval identity in a finite-dimensional subspace `S ⊆ E` via `stdOrthonormalBasis ℝ S`. -/
lemma sum_sq_inner_stdOrthonormalBasis {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Submodule ℝ E) [FiniteDimensional ℝ S] (x : S) :
    ∑ p : Fin (Module.finrank ℝ S), ⟪((stdOrthonormalBasis ℝ S p : S) : E), (x : E)⟫ ^ 2 =
      ‖(x : E)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ S
  have hrepr : ∑ p : Fin (Module.finrank ℝ S), ⟪b p, x⟫ • b p = x := b.sum_repr' x
  have hnorm_sq : ‖x‖ ^ 2 = ∑ p : Fin (Module.finrank ℝ S), ⟪b p, x⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rw 1 [← hrepr]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, sq]
  exact hnorm_sq.symm

set_option maxHeartbeats 800000 in
/-- **Finite-Step Restricted Block Compression Inequality:**
Given a closed cutoff-invariant subspace `V ⊆ L²(Δ_{d+1})` with dilated block bound
`⟪cutoffL2 r h, A_u b (cutoffL2 r h)⟫ ≤ c * r * ‖cutoffL2 r h‖²` (`c > 0`),
for any `N > 0` and any finite family `h : (Fin m → Fin N) → V` with `cutoffL2 (gridLevel q / N) (h q) = h q`,
the step function `F_step(z, x) = ∑_q 1_{gridCube q}(z) * h_q(x)` satisfies
`⟪F_step, A_u (Fin.append v b) F_step⟫ ≤ M_var (Fin.snoc v c) * ‖F_step‖²` **exactly** (zero rescaling!). -/
theorem block_compression_step_le {d m : ℕ}
    {b : Fin (d + 1) → ℝ} (hb : ∀ i, 0 ≤ b i)
    {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j)
    {c : ℝ} (hc : 0 < c)
    (V : Submodule ℝ (L2Simplex (d + 1))) [CompleteSpace V]
    (hV_cut : ∀ (r : ℝ) (x : V), cutoffL2 d r (x : L2Simplex (d + 1)) ∈ V)
    (hV_bd : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ x : V,
      ⟪cutoffL2 d r (x : L2Simplex (d + 1)), A_u b (cutoffL2 d r (x : L2Simplex (d + 1)))⟫ ≤
        c * r * ‖cutoffL2 d r (x : L2Simplex (d + 1))‖ ^ 2)
    (N : ℕ) (hN : 0 < N)
    (h : (Fin m → Fin N) → V)
    (hh_cut : ∀ q : Fin m → Fin N,
      cutoffL2 d (((gridLevel m N q).val : ℝ) / (N : ℝ)) (h q : L2Simplex (d + 1)) = (h q : L2Simplex (d + 1)))
    (F_step : L2Simplex (m + (d + 1)))
    (hF_eq : ∀ᵐ p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) ∂(volume.prod volume),
      onSimplex (m + (d + 1)) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) ((splitMeasEquiv m (d + 1)).symm p) =
      ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
        onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) p.1) :
    ⟪F_step, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) F_step⟫ ≤
      M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖F_step‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  -- Step 1: Build the filtration `E_j : V →L[ℝ] V` and square root `W : V →L[ℝ] V` of `c⁻¹ P_V A_b P_V`
  let E : Fin (N + 1) → (V →L[ℝ] V) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => ⟨cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1)), hV_cut _ x⟩
        map_add' := fun x y => Subtype.ext (by simp)
        map_smul' := fun a x => Subtype.ext (by simp) }
      1
      (fun x => by
        rw [one_mul]
        change ‖cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))‖ ≤ ‖(x : L2Simplex (d + 1))‖
        have hsq : ‖cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))‖ ^ 2 ≤
            ‖(x : L2Simplex (d + 1))‖ ^ 2 := by
          have hid := cutoffL2_mul d (le_refl ((j.val : ℝ) / (N : ℝ)))
          have hidem : cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))) =
              cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1)) :=
            congrArg (fun T => T (x : L2Simplex (d + 1))) hid
          have hsub : 0 ≤ ‖(x : L2Simplex (d + 1)) - cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))‖ ^ 2 :=
            sq_nonneg _
          have hinner : ⟪(x : L2Simplex (d + 1)), cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))⟫ =
              ‖cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))‖ ^ 2 := by
            rw [← hidem, ← cutoffL2_symm, hidem, real_inner_self_eq_norm_sq]
          rw [norm_sub_sq_real, hinner] at hsub
          linarith
        exact le_of_sq_le_sq hsq (norm_nonneg _))
  have hE0 : E 0 = 0 := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change cutoffL2 d (((0 : Fin (N + 1)).val : ℝ) / (N : ℝ)) _ = 0
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, cutoffL2_zero]; rfl
  have hEn : E (Fin.last N) = 1 := by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change cutoffL2 d ((N : ℝ) / (N : ℝ)) _ = _
    rw [div_self (ne_of_gt hN_pos), cutoffL2_one]; rfl
  have hE_symm : ∀ j (x y : V), ⟪E j x, y⟫ = ⟪x, E j y⟫ := fun j x y =>
    cutoffL2_symm d _ x y
  have hE_nested : ∀ i j : Fin (N + 1), i ≤ j → E i * E j = E i := fun i j hij => by
    apply ContinuousLinearMap.ext; intro x; apply Subtype.ext
    change cutoffL2 d _ (cutoffL2 d _ (x : L2Simplex (d + 1))) = cutoffL2 d _ (x : L2Simplex (d + 1))
    have hle : ((i.val : ℝ) / (N : ℝ)) ≤ ((j.val : ℝ) / (N : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hij) hN_pos.le
    exact congrArg (fun T => T (x : L2Simplex (d + 1))) (cutoffL2_mul d hle)
  -- Symmetric operator `P = c⁻¹ * proj_V ∘ A_u b ∘ subtype_V` on `V`
  let P : V →L[ℝ] V := c⁻¹ • (V.orthogonalProjectionOnto.comp ((A_u b).comp V.subtypeL))
  have hP_inner : ∀ x y : V, ⟪x, P y⟫ = c⁻¹ * ⟪(x : L2Simplex (d + 1)), A_u b (y : L2Simplex (d + 1))⟫ := fun x y => by
    change ⟪(x : L2Simplex (d + 1)), c⁻¹ • (V.orthogonalProjectionOnto (A_u b (y : L2Simplex (d + 1))) : L2Simplex (d + 1))⟫ = _
    rw [inner_smul_right]
    congr 1
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left x (A_u b (y : L2Simplex (d + 1)))
  have hP_symm : ∀ x y : V, ⟪P x, y⟫ = ⟪x, P y⟫ := fun x y => by
    rw [real_inner_comm y (P x), hP_inner y x, hP_inner x y]
    have hsym : ⟪A_u b (y : L2Simplex (d + 1)), (x : L2Simplex (d + 1))⟫ =
        ⟪(y : L2Simplex (d + 1)), A_u b (x : L2Simplex (d + 1))⟫ :=
      A_u_isSymmetric b (y : L2Simplex (d + 1)) (x : L2Simplex (d + 1))
    rw [real_inner_comm (x : L2Simplex (d + 1))] at hsym
    rw [hsym]
  have hP_nn : ∀ x : V, 0 ≤ ⟪x, P x⟫ := fun x => by
    rw [hP_inner x x]
    exact mul_nonneg (inv_nonneg.mpr hc.le) (inner_A_u_nonneg hb x)
  have hP_le : ∀ x : V, ⟪x, P x⟫ ≤ ‖x‖ ^ 2 := fun x => by
    rw [hP_inner x x]
    have h1 := hV_bd 1 zero_le_one le_rfl x
    rw [cutoffL2_one] at h1
    change ⟪(x : L2Simplex (d + 1)), A_u b (x : L2Simplex (d + 1))⟫ ≤
      c * 1 * ‖(x : L2Simplex (d + 1))‖ ^ 2 at h1
    rw [mul_one] at h1
    exact (inv_mul_le_iff₀ hc).mpr h1
  obtain ⟨W, _, hW_sq⟩ := exists_symm_sqrt_of_pos_le_one hP_symm hP_nn hP_le
  have hW_E : ∀ (j : Fin (N + 1)) (x : V), ‖W (E j x)‖ ^ 2 ≤ ((j.val : ℝ) / (N : ℝ)) * ‖E j x‖ ^ 2 := by
    intro j x
    rw [hW_sq (E j x), hP_inner (E j x) (E j x)]
    have hj0 : 0 ≤ (j.val : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have hj1 : (j.val : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
    have h1 := hV_bd _ hj0 hj1 x
    refine (inv_mul_le_iff₀ hc).mpr ?_
    change ⟪cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1)),
      A_u b (cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1)))⟫ ≤
      c * (((j.val : ℝ) / (N : ℝ)) * ‖cutoffL2 d ((j.val : ℝ) / (N : ℝ)) (x : L2Simplex (d + 1))‖ ^ 2)
    linarith
  -- Step 2: Obtain the finite-grid Hilbert-space compression isometry `U : V →L[ℝ] GridTarget N V V`
  obtain ⟨U, hU_iso, hU_supp, hU_int⟩ :=
    exists_grid_compression_isometry N hN E hE0 hEn hE_symm hE_nested W hW_E
  -- Step 3: Finite-dimensional spans `S_K ⊆ V` and `S_R ⊆ PiLp 2 (Fin N → V)` via `exists_fin_orthonormal_span`
  let famK : (Fin m → Fin N) × Fin N → V := fun qr => (WithLp.ofLp ((U (h qr.1)) qr.2)).1
  let famR : (Fin m → Fin N) × Fin N → PiLp 2 (fun _ : Fin N => V) := fun qr => (WithLp.ofLp ((U (h qr.1)) qr.2)).2
  let S_K : Submodule ℝ V := Submodule.span ℝ (Set.range famK)
  let S_R : Submodule ℝ (PiLp 2 (fun _ : Fin N => V)) := Submodule.span ℝ (Set.range famR)
  obtain ⟨DK, eK, heK_parseval⟩ := exists_fin_orthonormal_span famK
  obtain ⟨DR, eR, heR_parseval⟩ := exists_fin_orthonormal_span famR
  have hmemK : ∀ q r, (WithLp.ofLp ((U (h q)) r)).1 ∈ S_K := fun q r =>
    Submodule.subset_span ⟨(q, r), rfl⟩
  have hmemR : ∀ q r, (WithLp.ofLp ((U (h q)) r)).2 ∈ S_R := fun q r =>
    Submodule.subset_span ⟨(q, r), rfl⟩
  -- Step 4: Construct the finite family of scalar step functions `G_p` on `Δ_{m+1}` (indexed by `Sum`)
  let I_idx := Fin DK ⊕ Fin DR
  let coeff : I_idx → (Fin m → Fin N) → Fin N → ℝ := fun p q r =>
    match p with
    | Sum.inl pK => ⟪eK pK, (WithLp.ofLp ((U (h q)) r)).1⟫
    | Sum.inr pR => ⟪eR pR, (WithLp.ofLp ((U (h q)) r)).2⟫
  have hcoeff_zero : ∀ p q r, (gridLevel m N q).val ≤ r.val → coeff p q r = 0 := by
    intro p q r hr
    have hEq : E (gridLevel m N q) (h q) = h q := Subtype.ext (hh_cut q)
    have hU0 : (U (h q)) r = 0 := by
      rw [← hEq]; exact hU_supp (gridLevel m N q) (h q) r hr
    cases p with
    | inl pK => dsimp only [coeff]; rw [hU0]; simp
    | inr pR => dsimp only [coeff]; rw [hU0]; simp
  let tSlot : Fin N → Set ℝ := fun r => Ico ((r.val : ℝ) / (N : ℝ)) (((r.val : ℕ) + 1 : ℝ) / (N : ℝ))
  let G_raw : I_idx → (Fin (m + 1) → ℝ) → ℝ := fun p y =>
    let z : Fin m → ℝ := fun j => y j.castSucc
    let t : ℝ := y (Fin.last m)
    ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
      ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) t) z
  -- Crucial zero-rescaling support lemma: `G_raw p` vanishes outside the UNIT simplex `Δ_{m+1}`!
  have hG_supp : ∀ p y, y ∉ simplex (m + 1) → G_raw p y = 0 := by
    intro p y hy
    dsimp only [G_raw]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hzq : (fun j : Fin m => y j.castSucc) ∈ gridCube m N q
    · rw [Set.indicator_of_mem hzq]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases htr : y (Fin.last m) ∈ tSlot r
      · rw [Set.indicator_of_mem htr]
        by_cases hrl : r.val < (gridLevel m N q).val
        · exfalso; apply hy
          refine ⟨fun l => Fin.lastCases (le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) htr.1)
            (fun j => le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) (hzq j (Set.mem_univ j)).1) l, ?_⟩
          rw [Fin.sum_univ_castSucc]
          have hsum_z : ∑ j : Fin m, y j.castSucc ≤
              (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) / (N : ℝ) := by
            rw [Finset.sum_div]
            exact Finset.sum_le_sum fun j _ => le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using (hzq j (Set.mem_univ j)).2)
          have ht_le : y (Fin.last m) ≤ (((r.val + 1 : ℕ) : ℝ)) / (N : ℝ) :=
            le_of_lt (by simpa [tSlot, Nat.cast_add, Nat.cast_one] using htr.2)
          have hnat_sum : (∑ j : Fin m, ((q j).val + 1)) + (r.val + 1) ≤ N := by
            have hgl : (gridLevel m N q).val = N - ∑ j : Fin m, ((q j).val + 1) := rfl
            omega
          have hreal_sum : (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) + ((r.val + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast hnat_sum
          calc (∑ j : Fin m, y j.castSucc) + y (Fin.last m)
              ≤ (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) / (N : ℝ) + ((r.val + 1 : ℕ) : ℝ) / (N : ℝ) :=
                add_le_add hsum_z ht_le
            _ = ((∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) + ((r.val + 1 : ℕ) : ℝ)) / (N : ℝ) := (add_div _ _ _).symm
            _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hreal_sum hN_pos.le
            _ = 1 := div_self (ne_of_gt hN_pos)
        · rw [hcoeff_zero p q r (not_lt.mp hrl), mul_zero]
      · rw [Set.indicator_of_notMem htr]
    · rw [Set.indicator_of_notMem hzq]
  have hG_meas : ∀ p, Measurable (G_raw p) := fun p => by
    dsimp only [G_raw]
    refine Finset.measurable_sum Finset.univ fun q _ => ?_
    have hz : Measurable (fun y : Fin (m + 1) → ℝ => fun j : Fin m => y j.castSucc) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have ht : Measurable (fun y : Fin (m + 1) → ℝ => y (Fin.last m)) := measurable_pi_apply _
    have hinner : Measurable (fun y : Fin (m + 1) → ℝ =>
        ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m))) :=
      Finset.measurable_sum Finset.univ fun r _ =>
        (measurable_const.indicator measurableSet_Ico).comp ht
    have hEq : (fun y : Fin (m + 1) → ℝ =>
        (gridCube m N q).indicator (fun _ =>
          ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m)))
          (fun j : Fin m => y j.castSucc)) =
        ((fun y : Fin (m + 1) → ℝ => fun j : Fin m => y j.castSucc) ⁻¹' gridCube m N q).indicator
          (fun y => ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m))) := by
      ext y; by_cases hy : (fun j : Fin m => y j.castSucc) ∈ gridCube m N q <;> simp [hy]
    rw [hEq]; exact hinner.indicator ((gridCube_measurableSet m N q).preimage hz)
  have hG_memLp : ∀ p, MemLp (G_raw p) 2 (μSimplex (m + 1)) := fun p => by
    let B : ℝ := ∑ q : Fin m → Fin N, ∑ r : Fin N, |Real.sqrt (N : ℝ) * coeff p q r|
    refine MemLp.of_bound (hG_meas p).aestronglyMeasurable B (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [G_raw]
    calc |∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
            ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m)))
            (fun j : Fin m => y j.castSucc)|
        ≤ ∑ q : Fin m → Fin N, |(gridCube m N q).indicator (fun _ =>
            ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m)))
            (fun j : Fin m => y j.castSucc)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q : Fin m → Fin N, ∑ r : Fin N, |Real.sqrt (N : ℝ) * coeff p q r| := by
          refine Finset.sum_le_sum fun q _ => ?_
          by_cases hzq : (fun j : Fin m => y j.castSucc) ∈ gridCube m N q
          · rw [Set.indicator_of_mem hzq]
            calc |∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m))|
                ≤ ∑ r : Fin N, |(tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) (y (Fin.last m))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ r : Fin N, |Real.sqrt (N : ℝ) * coeff p q r| := Finset.sum_le_sum fun r _ => by
                  by_cases htr : y (Fin.last m) ∈ tSlot r
                  · rw [Set.indicator_of_mem htr]
                  · rw [Set.indicator_of_notMem htr, abs_zero]; exact abs_nonneg _
          · rw [Set.indicator_of_notMem hzq, abs_zero]
            exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  let GL2 : I_idx → L2Simplex (m + 1) := fun p => (hG_memLp p).toLp (G_raw p)
  have hG_coe : ∀ p, ∀ᵐ y : Fin (m + 1) → ℝ ∂volume, onSimplex (m + 1) (GL2 p) y = G_raw p y := fun p => by
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet (m + 1))).mp (MemLp.coeFn_toLp (hG_memLp p))] with y hy
    by_cases hm : y ∈ simplex (m + 1)
    · rw [onSimplex, Set.indicator_of_mem hm, hy hm]
    · rw [onSimplex, Set.indicator_of_notMem hm, hG_supp p y hm]
  -- Disjointness of `tSlot r`
  have htSlot_disj : ∀ {r₁ r₂ : Fin N}, r₁ ≠ r₂ → Disjoint (tSlot r₁) (tSlot r₂) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]; intro t h1 h2
    apply hne; apply Fin.ext
    have hlt1 : (r₁.val : ℝ) < (r₂.val : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hN_pos).mp (lt_of_le_of_lt h1.1 h2.2)
    have hlt2 : (r₂.val : ℝ) < (r₁.val : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hN_pos).mp (lt_of_le_of_lt h2.1 h1.2)
    have hn1 : r₁.val < r₂.val + 1 := by exact_mod_cast hlt1
    have hn2 : r₂.val < r₁.val + 1 := by exact_mod_cast hlt2
    omega
  -- Step 5: Exact Parseval identity 1 (`I`): `∑_p ‖GL2 p‖² = ‖F_step‖²`
  have hI_F : ‖F_step‖ ^ 2 = ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, ‖h q‖ ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
    rw [← (splitMeasEquiv_symm_measurePreserving m (d + 1)).integral_comp'
      (g := fun y => (onSimplex (m + (d + 1)) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) y) ^ 2)]
    have hcongr : ∫ p : (Fin m → ℝ) × (Fin (d + 1) → ℝ),
        (onSimplex (m + (d + 1)) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) ((splitMeasEquiv m (d + 1)).symm p)) ^ 2 ∂(volume.prod volume) =
        ∫ p : (Fin m → ℝ) × (Fin (d + 1) → ℝ),
          ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
            (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2) p.1 ∂(volume.prod volume) := by
      refine integral_congr_ae (hF_eq.mono fun p hp => ?_)
      dsimp only
      rw [hp]
      by_cases hex : ∃ q₀ : Fin m → Fin N, p.1 ∈ gridCube m N q₀
      · obtain ⟨q₀, hq₀⟩ := hex
        rw [Finset.sum_eq_single q₀, Finset.sum_eq_single q₀]
        · simp [hq₀]
        · intro q _ hne
          rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
        · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · intro q _ hne
          rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
        · intro h'; exact (h' (Finset.mem_univ q₀)).elim
      · push Not at hex
        simp [hex]
    rw [hcongr]
    have hint_q : ∀ q : Fin m → Fin N, Integrable (fun p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) =>
        (gridCube m N q).indicator (fun _ =>
          (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2) p.1)
        (volume.prod volume) := fun q => by
      have heq : (fun p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) =>
          (gridCube m N q).indicator (fun _ =>
            (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2) p.1) =
          fun p => (gridCube m N q).indicator (fun _ => (1 : ℝ)) p.1 *
            (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2 := by
        ext p; by_cases h1 : p.1 ∈ gridCube m N q <;> simp [h1]
      rw [heq]
      have h1 : Integrable (fun z : Fin m → ℝ => (gridCube m N q).indicator (fun _ => (1 : ℝ)) z) volume := by
        refine (integrableOn_const (C := (1 : ℝ)) ?_).integrable_indicator (gridCube_measurableSet m N q)
        rw [gridCube_volume m N hN q]; exact ENNReal.ofReal_ne_top
      have h2 : Integrable (fun x : Fin (d + 1) → ℝ =>
          (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) volume := by
        have hsq := (MeasureTheory.memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (h q : L2Simplex (d + 1)))).mp
          (Lp.memLp (h q : L2Simplex (d + 1)))
        have heq2 : (fun x : Fin (d + 1) → ℝ =>
            (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) =
            (simplex (d + 1)).indicator (fun x => ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x ^ 2) := by
          ext x; by_cases hx : x ∈ simplex (d + 1) <;> simp [onSimplex, hx]
        rw [heq2]; exact (integrable_indicator_iff (simplex_measurableSet (d + 1))).mpr hsq
      exact h1.mul_prod h2
    rw [integral_finsetSum _ (fun q _ => hint_q q), Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have heq : (fun p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) =>
        (gridCube m N q).indicator (fun _ =>
          (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2) p.1) =
        fun p => (gridCube m N q).indicator (fun _ => (1 : ℝ)) p.1 *
          (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2) ^ 2 := by
      ext p; by_cases h1 : p.1 ∈ gridCube m N q <;> simp [h1]
    rw [heq, integral_prod_mul (f := fun z => (gridCube m N q).indicator (fun _ => (1 : ℝ)) z)
      (g := fun x => (onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2),
      integral_indicator (gridCube_measurableSet m N q),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, gridCube_volume m N hN q,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m)]
    congr 1; exact L2Simplex.I_func_eq_norm_sq (h q : L2Simplex (d + 1))
  have hI_G : ∀ p : I_idx, ‖GL2 p‖ ^ 2 =
      ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, ∑ r : Fin N, (coeff p q r) ^ 2 := fun p => by
    rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
    have hrewG : ∫ y : Fin (m + 1) → ℝ, (onSimplex (m + 1) (GL2 p) y) ^ 2 =
        ∫ y : Fin (m + 1) → ℝ, G_raw p y ^ 2 :=
      integral_congr_ae ((hG_coe p).mono fun y hy => by dsimp only; rw [hy])
    rw [hrewG]
    let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    have hmp : MeasurePreserving el.symm (volume.prod volume) volume := by
      rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last m)).symm
    rw [← hmp.integral_comp' (g := fun y => G_raw p y ^ 2)]
    have hel_val : ∀ s : ℝ, ∀ z : Fin m → ℝ,
        G_raw p (el.symm (s, z)) ^ 2 =
        ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
          ∑ r : Fin N, (tSlot r).indicator (fun _ => (N : ℝ) * (coeff p q r) ^ 2) s) z := fun s z => by
      have heq_arg : G_raw p (el.symm (s, z)) =
          ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
            ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p q r) s) z := by
        dsimp only [G_raw]
        have hlast : el.symm (s, z) (Fin.last m) = s :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last m) s z
        have hinit : (fun j : Fin m => el.symm (s, z) j.castSucc) = z := by
          ext j; change (Fin.last m).insertNth (α := fun _ => ℝ) s z j.castSucc = z j
          rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
        rw [hlast, hinit]
      rw [heq_arg]
      by_cases hex : ∃ q₀, z ∈ gridCube m N q₀
      · obtain ⟨q₀, hq₀⟩ := hex
        rw [Finset.sum_eq_single q₀, Finset.sum_eq_single q₀]
        · rw [Set.indicator_of_mem hq₀, Set.indicator_of_mem hq₀]
          by_cases hexr : ∃ r₀, s ∈ tSlot r₀
          · obtain ⟨r₀, hr₀⟩ := hexr
            rw [Finset.sum_eq_single r₀, Finset.sum_eq_single r₀]
            · rw [Set.indicator_of_mem hr₀, Set.indicator_of_mem hr₀, mul_pow, Real.sq_sqrt hN_pos.le]
            · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀)]
            · intro h'; exact (h' (Finset.mem_univ r₀)).elim
            · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀)]
            · intro h'; exact (h' (Finset.mem_univ r₀)).elim
          · push Not at hexr; simp [hexr]
        · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
        · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
        · intro h'; exact (h' (Finset.mem_univ q₀)).elim
      · push Not at hex; simp [hex]
    simp_rw [show ∀ w : ℝ × (Fin m → ℝ), G_raw p (el.symm w) ^ 2 =
        ∑ q : Fin m → Fin N, ∑ r : Fin N,
          ((tSlot r).indicator (fun _ => (N : ℝ) * (coeff p q r) ^ 2) w.1) *
          ((gridCube m N q).indicator (fun _ => (1 : ℝ)) w.2) from fun ⟨s, z⟩ => by
      rw [hel_val s z]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hzq : z ∈ gridCube m N q <;> simp [hzq]]
    have hint_qr : ∀ q r, Integrable (fun w : ℝ × (Fin m → ℝ) =>
        (tSlot r).indicator (fun _ => (N : ℝ) * (coeff p q r) ^ 2) w.1 *
        (gridCube m N q).indicator (fun _ => (1 : ℝ)) w.2) (volume.prod volume) := fun q r => by
      refine ((integrableOn_const (C := (N : ℝ) * (coeff p q r) ^ 2) (by simp)).integrable_indicator
        measurableSet_Ico).mul_prod ?_
      refine (integrableOn_const (C := (1 : ℝ)) ?_).integrable_indicator (gridCube_measurableSet m N q)
      rw [gridCube_volume m N hN q]; exact ENNReal.ofReal_ne_top
    rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun r _ => hint_qr q r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_finsetSum _ fun r _ => hint_qr q r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [integral_prod_mul, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Ico, integral_indicator (gridCube_measurableSet m N q),
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, gridCube_volume m N hN q,
      ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m)]
    have hlen : (((r.val : ℕ) + 1 : ℝ) / (N : ℝ)) - ((r.val : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
      field_simp [ne_of_gt hN_pos]; ring
    rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
    field_simp [ne_of_gt hN_pos]
  have hI_sum : ∑ p : I_idx, ‖GL2 p‖ ^ 2 = ‖F_step‖ ^ 2 := by
    simp_rw [hI_G, ← Finset.mul_sum, hI_F]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_comm, ← hU_iso (h q), PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_sum_type, WithLp.prod_norm_sq_eq_of_L2]
    dsimp only [coeff]
    have h1 := heK_parseval (WithLp.ofLp ((U (h q)) r)).1 (hmemK q r)
    have h2 := heR_parseval (WithLp.ofLp ((U (h q)) r)).2 (hmemR q r)
    exact congrArg₂ (· + ·) h1 h2
  -- Step 6: Block integral inequality (`J_last` on `GL2` dominates `∑_i b_i J_{m+i}(F_step)`)
  have hJ_block_F : ∑ i : Fin (d + 1), b i * J_func (n := m + d) (Fin.natAdd m i) F_step =
      ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, ⟪(h q : L2Simplex (d + 1)), A_u b (h q : L2Simplex (d + 1))⟫ := by
    have hJi : ∀ i : Fin (d + 1), J_func (n := m + d) (Fin.natAdd m i) F_step =
        ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, J_func i (h q : L2Simplex (d + 1)) := fun i => by
      unfold J_func
      let sm := splitMeasEquiv m d
      have hmp := splitMeasEquiv_symm_measurePreserving m d
      rw [← hmp.integral_comp' (g := fun w => (T_op (n := m + d) (Fin.natAdd m i) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) w) ^ 2)]
      -- Compare `T_op (natAdd m i) F_step (append z w')` with `∑_q 1_{Q_q}(z) * T_op i (h q) w'` a.e.
      have hT_ae : ∀ᵐ pw : (Fin m → ℝ) × (Fin d → ℝ) ∂(volume.prod volume),
          T_op (n := m + d) (Fin.natAdd m i) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) (sm.symm pw) =
          ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
            T_op i ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) pw.1 := by
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i
        have hmp_ei : MeasurePreserving ei.symm (volume.prod volume) volume := by
          rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
        have hmp_3 : MeasurePreserving (fun t : ((Fin m → ℝ) × (Fin d → ℝ)) × ℝ =>
            (t.1.1, ei.symm (t.2, t.1.2))) ((volume.prod volume).prod volume) (volume.prod volume) := by
          have h1 : MeasurePreserving (fun t : ((Fin m → ℝ) × (Fin d → ℝ)) × ℝ =>
              (t.1.1, (t.2, t.1.2))) ((volume.prod volume).prod volume) (volume.prod (volume.prod volume)) := by
            have hsw1 := MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin m → ℝ))
              (volume : Measure (Fin d → ℝ)) (volume : Measure ℝ)
            have hsw2 := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure (Fin m → ℝ)))
              (Measure.measurePreserving_swap (μ := (volume : Measure (Fin d → ℝ))) (ν := (volume : Measure ℝ)))
            exact hsw2.comp hsw1
          exact (MeasurePreserving.prod (MeasurePreserving.id volume) hmp_ei).comp h1
        have hpr := hmp_3.quasiMeasurePreserving.ae hF_eq
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with pw hpw
        unfold T_op
        have heq_ins : ∀ r : ℝ, (Fin.natAdd m i : Fin (m + (d + 1))).insertNth (α := fun _ => ℝ) r (sm.symm pw) =
            (splitMeasEquiv m (d + 1)).symm (pw.1, ei.symm (r, pw.2)) := fun r => by
          ext l
          refine Fin.addCases (m := m) (n := d + 1) (fun j => ?_) (fun k => ?_) l
          · have hsub : (Fin.natAdd m i : Fin (m + (d + 1))).succAbove (Fin.castAdd d j) = Fin.castAdd (d + 1) j := by
              ext; dsimp only [Fin.succAbove]
              split_ifs with hlt
              · simp
              · exfalso; apply hlt; exact Fin.lt_def.mpr (by simp; omega)
            conv_lhs => rw [← hsub, Fin.insertNth_apply_succAbove]
            change Fin.append pw.1 pw.2 (Fin.castAdd d j) = Fin.append pw.1 _ (Fin.castAdd (d + 1) j)
            rw [Fin.append_left, Fin.append_left]
          · change (Fin.natAdd m i : Fin (m + (d + 1))).insertNth (α := fun _ => ℝ) r (Fin.append pw.1 pw.2) (Fin.natAdd m k) =
              Fin.append pw.1 (i.insertNth (α := fun _ => ℝ) r pw.2) (Fin.natAdd m k)
            rw [Fin.append_right]
            by_cases hki : k = i
            · subst k; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
            · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hki
              have hsub : (Fin.natAdd m i : Fin (m + (d + 1))).succAbove (Fin.natAdd m l') = Fin.natAdd m (i.succAbove l') := by
                ext; dsimp only [Fin.succAbove]
                split_ifs with h1 h2 h2
                · simp [Fin.val_natAdd, Fin.val_castSucc]
                · exfalso; exact h2 (Fin.lt_def.mpr (by have := Fin.lt_def.mp h1; simp [Fin.val_natAdd, Fin.val_castSucc] at this ⊢; omega))
                · exfalso; exact h1 (Fin.lt_def.mpr (by have := Fin.lt_def.mp h2; simp [Fin.val_natAdd, Fin.val_castSucc] at this ⊢; omega))
                · simp [Fin.val_natAdd, Fin.val_succ]; omega
              rw [← hsub, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove, Fin.append_right]
        have hcongr_r : ∫ r : ℝ, onSimplex (m + d + 1) (F_step : (Fin (m + d + 1) → ℝ) → ℝ)
            ((Fin.natAdd m i : Fin (m + (d + 1))).insertNth (α := fun _ => ℝ) r (sm.symm pw)) =
            ∫ r : ℝ, ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
              onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ)
                (i.insertNth (α := fun _ => ℝ) r pw.2)) pw.1 := by
          refine integral_congr_ae (hpw.mono fun r hr => ?_)
          dsimp only; rw [heq_ins r]; exact hr
        rw [hcongr_r]
        by_cases hex : ∃ q₀, pw.1 ∈ gridCube m N q₀
        · obtain ⟨q₀, hq₀⟩ := hex
          have h1 : (fun r : ℝ => ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
              onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ)
                (i.insertNth (α := fun _ => ℝ) r pw.2)) pw.1) =
              fun r => onSimplex (d + 1) ((h q₀ : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ)
                (i.insertNth (α := fun _ => ℝ) r pw.2) := by
            ext r; rw [Finset.sum_eq_single q₀]
            · rw [Set.indicator_of_mem hq₀]
            · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
            · intro h'; exact (h' (Finset.mem_univ q₀)).elim
          rw [h1, Finset.sum_eq_single q₀]
          · rw [Set.indicator_of_mem hq₀]
          · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · push Not at hex
          simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, integral_zero]
      have hcongr_J : ∫ pw : (Fin m → ℝ) × (Fin d → ℝ),
          (T_op (n := m + d) (Fin.natAdd m i) (F_step : (Fin (m + (d + 1)) → ℝ) → ℝ) (sm.symm pw)) ^ 2 ∂(volume.prod volume) =
          ∫ pw : (Fin m → ℝ) × (Fin d → ℝ),
            ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ => (1 : ℝ)) pw.1 *
              (T_op i ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2 ∂(volume.prod volume) := by
        refine integral_congr_ae (hT_ae.mono fun pw hpw => ?_)
        dsimp only
        rw [hpw]
        by_cases hex : ∃ q₀, pw.1 ∈ gridCube m N q₀
        · obtain ⟨q₀, hq₀⟩ := hex
          rw [Finset.sum_eq_single q₀, Finset.sum_eq_single q₀]
          · simp [hq₀]
          · intro q _ hne; simp [Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
          · intro q _ hne; simp [Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · push Not at hex
          simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, zero_pow two_ne_zero, zero_mul]
      rw [hcongr_J]
      have hint_q : ∀ q : Fin m → Fin N, Integrable (fun pw : (Fin m → ℝ) × (Fin d → ℝ) =>
          (gridCube m N q).indicator (fun _ => (1 : ℝ)) pw.1 *
            (T_op i ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2) (volume.prod volume) := fun q => by
        have h1 : Integrable (fun z : Fin m → ℝ => (gridCube m N q).indicator (fun _ => (1 : ℝ)) z) volume := by
          refine (integrableOn_const (C := (1 : ℝ)) ?_).integrable_indicator (gridCube_measurableSet m N q)
          rw [gridCube_volume m N hN q]; exact ENNReal.ofReal_ne_top
        exact h1.mul_prod (T_op_sq_integrable i (h q : L2Simplex (d + 1)))
      rw [integral_finsetSum _ (fun q _ => hint_q q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_prod_mul (f := fun z => (gridCube m N q).indicator (fun _ => (1 : ℝ)) z)
        (g := fun x => (T_op i ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2),
        integral_indicator (gridCube_measurableSet m N q),
        setIntegral_const, smul_eq_mul, mul_one, Measure.real, gridCube_volume m N hN q,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m)]
    simp_rw [hJi, ← mul_assoc, mul_comm _ (((N : ℝ)⁻¹) ^ m), mul_assoc, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => (inner_A_u_self b (h q : L2Simplex (d + 1))).symm
  have hJ_last_G_ge : ∑ i : Fin (d + 1), b i * J_func (n := m + d) (Fin.natAdd m i) F_step ≤
      c * ∑ p : I_idx, J_func (Fin.last m) (GL2 p) := by
    rw [hJ_block_F, Fintype.sum_sum_type, mul_add]
    have hR_nn : 0 ≤ c * ∑ pR : Fin DR, J_func (Fin.last m) (GL2 (Sum.inr pR)) :=
      mul_nonneg hc.le (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    suffices hK_eq : c * ∑ pK : Fin DK, J_func (Fin.last m) (GL2 (Sum.inl pK)) =
        ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, ⟪(h q : L2Simplex (d + 1)), A_u b (h q : L2Simplex (d + 1))⟫ by
      linarith
    have hJK : ∀ pK : Fin DK, J_func (Fin.last m) (GL2 (Sum.inl pK)) =
        ((N : ℝ)⁻¹) ^ m * ∑ q : Fin m → Fin N, ⟪eK pK, W (h q)⟫ ^ 2 := fun pK => by
      unfold J_func
      have hT_ae : ∀ᵐ z : Fin m → ℝ ∂volume,
          T_op (Fin.last m) (GL2 (Sum.inl pK)) z =
          ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
            ⟪eK pK, W (h q)⟫) z := by
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
        have hmp : MeasurePreserving el.symm (volume.prod volume) volume := by
          rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last m)).symm
        have hpr := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
          (hmp.quasiMeasurePreserving.ae (hG_coe (Sum.inl pK)))
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with z hz
        unfold T_op
        have hcongr_t : ∫ t : ℝ, onSimplex (m + 1) (GL2 (Sum.inl pK)) ((Fin.last m).insertNth (α := fun _ => ℝ) t z) =
            ∫ t : ℝ, G_raw (Sum.inl pK) ((Fin.last m).insertNth (α := fun _ => ℝ) t z) :=
          integral_congr_ae (hz.mono fun t ht => ht)
        rw [hcongr_t]
        have hGeval : ∀ t : ℝ, G_raw (Sum.inl pK) ((Fin.last m).insertNth (α := fun _ => ℝ) t z) =
            ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
              ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff (Sum.inl pK) q r) t) z := fun t => by
          dsimp only [G_raw]
          have hlast : (Fin.last m).insertNth (α := fun _ => ℝ) t z (Fin.last m) = t :=
            Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last m) t z
          have hinit : (fun j : Fin m => (Fin.last m).insertNth (α := fun _ => ℝ) t z j.castSucc) = z := by
            ext j; rw [← congrFun Fin.succAbove_last j, Fin.insertNth_apply_succAbove]
          rw [hlast, hinit]
        simp_rw [hGeval]
        by_cases hex : ∃ q₀, z ∈ gridCube m N q₀
        · obtain ⟨q₀, hq₀⟩ := hex
          have h1 : (fun t : ℝ => ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
              ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff (Sum.inl pK) q r) t) z) =
              fun t => ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff (Sum.inl pK) q₀ r) t := by
            ext t; rw [Finset.sum_eq_single q₀]
            · rw [Set.indicator_of_mem hq₀]
            · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
            · intro h'; exact (h' (Finset.mem_univ q₀)).elim
          rw [h1, Finset.sum_eq_single q₀]
          · rw [Set.indicator_of_mem hq₀]
            rw [integral_finsetSum _ fun r _ =>
              (integrableOn_const (C := Real.sqrt (N : ℝ) * coeff (Sum.inl pK) q₀ r) (by simp)).integrable_indicator
                measurableSet_Ico]
            have hterm : ∀ r : Fin N, ∫ t : ℝ, (tSlot r).indicator
                (fun _ => Real.sqrt (N : ℝ) * coeff (Sum.inl pK) q₀ r) t =
                (Real.sqrt (N : ℝ))⁻¹ * coeff (Sum.inl pK) q₀ r := fun r => by
              rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real,
                Real.volume_Ico]
              have hlen : (((r.val : ℕ) + 1 : ℝ) / (N : ℝ)) - ((r.val : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
                field_simp [ne_of_gt hN_pos]; ring
              rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
              have hmul_inv : (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
                have h1 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
                field_simp [ne_of_gt hN_pos, ne_of_gt hsqrtN_pos]
                linarith
              rw [← mul_assoc, hmul_inv]
            rw [Finset.sum_congr rfl fun r _ => hterm r, ← Finset.mul_sum]
            dsimp only [coeff]
            rw [← inner_sum, ← inner_smul_right]
            have hgt : (Real.sqrt (N : ℝ))⁻¹ • ∑ r : Fin N, (WithLp.ofLp ((U (h q₀)) r)).1 = W (h q₀) :=
              hU_int (h q₀)
            rw [hgt]
          · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · push Not at hex
          simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, integral_zero]
      have hcongr : ∫ z : Fin m → ℝ, (T_op (Fin.last m) (GL2 (Sum.inl pK)) z) ^ 2 =
          ∫ z : Fin m → ℝ, ∑ q : Fin m → Fin N, (gridCube m N q).indicator
            (fun _ => ⟪eK pK, W (h q)⟫ ^ 2) z := by
        refine integral_congr_ae (hT_ae.mono fun z hz => ?_)
        dsimp only
        rw [hz]
        by_cases hex : ∃ q₀, z ∈ gridCube m N q₀
        · obtain ⟨q₀, hq₀⟩ := hex
          rw [Finset.sum_eq_single q₀, Finset.sum_eq_single q₀]
          · simp [hq₀]
          · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
          · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
          · intro h'; exact (h' (Finset.mem_univ q₀)).elim
        · push Not at hex
          simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, zero_pow two_ne_zero]
      rw [hcongr]
      have hint_q : ∀ q, Integrable (fun z : Fin m → ℝ => (gridCube m N q).indicator
          (fun _ => ⟪eK pK, W (h q)⟫ ^ 2) z) volume := fun q => by
        refine (integrableOn_const (C := ⟪eK pK, W (h q)⟫ ^ 2) ?_).integrable_indicator
          (gridCube_measurableSet m N q)
        rw [gridCube_volume m N hN q]; exact ENNReal.ofReal_ne_top
      rw [integral_finsetSum _ (fun q _ => hint_q q), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [integral_indicator (gridCube_measurableSet m N q), setIntegral_const, smul_eq_mul,
        Measure.real, gridCube_volume m N hN q,
        ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m)]
    simp_rw [hJK, ← Finset.mul_sum]
    rw [← mul_assoc, mul_comm c, mul_assoc]
    congr 1
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have hW_mem : W (h q) ∈ S_K := by
      rw [← hU_int (h q)]
      exact Submodule.smul_mem S_K _ (Submodule.sum_mem S_K fun r _ => hmemK q r)
    rw [heK_parseval (W (h q)) hW_mem, hW_sq (h q), hP_inner (h q) (h q)]
    field_simp [ne_of_gt hc]
  -- Step 7: Outside coordinates exact identity: for each `j : Fin m`, `∑_p J_j(GL2 p) = J_j(F_step)`
  have hJ_out : ∀ j : Fin m, ∑ p : I_idx, J_func j.castSucc (GL2 p) = J_func (Fin.castAdd (d + 1) j) F_step := by
    intro j
    cases m with
    | zero => exact j.elim0
    | succ m' =>
      -- Cube on `Fin m'` (all outside coordinates except `j`)
      let gridCube' : (Fin m' → Fin N) → Set (Fin m' → ℝ) := gridCube m' N
      let insQ : Fin N → (Fin m' → Fin N) → (Fin (m' + 1) → Fin N) := fun a q' => j.insertNth a q'
      -- Evaluate `J_func (castAdd (d+1) j) F_step`
      have hJF_j : J_func (Fin.castAdd (d + 1) j) F_step =
          ((N : ℝ)⁻¹) ^ m' * ((N : ℝ)⁻¹) ^ 2 *
            ∑ q' : Fin m' → Fin N, ‖∑ a : Fin N, h (insQ a q')‖ ^ 2 := by
        unfold J_func
        let e_idx : Fin (m' + (d + 1)) ≃ Fin ((m' + 1) + d) := finCongr (by omega)
        let sm' : (Fin ((m' + 1) + d) → ℝ) ≃ᵐ (Fin m' → ℝ) × (Fin (d + 1) → ℝ) :=
          (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx).symm.trans (splitMeasEquiv m' (d + 1))
        have hmp' : MeasurePreserving sm'.symm (volume.prod volume) volume :=
          (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx).comp
            (splitMeasEquiv_symm_measurePreserving m' (d + 1))
        change ∫ w : Fin ((m' + 1) + d) → ℝ,
            (T_op (Fin.castAdd (d + 1) j) (F_step : (Fin ((m' + 1) + (d + 1)) → ℝ) → ℝ) w) ^ 2 = _
        rw [← hmp'.integral_comp' (g := fun w =>
          (T_op (Fin.castAdd (d + 1) j) (F_step : (Fin ((m' + 1) + (d + 1)) → ℝ) → ℝ) w) ^ 2)]
        have hT_ae : ∀ᵐ pw : (Fin m' → ℝ) × (Fin (d + 1) → ℝ) ∂(volume.prod volume),
            T_op (Fin.castAdd (d + 1) j) (F_step : (Fin ((m' + 1) + (d + 1)) → ℝ) → ℝ) (sm'.symm pw) =
            ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
              (N : ℝ)⁻¹ * ∑ a : Fin N,
                onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) pw.1 := by
          let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) j
          have hmp_ej : MeasurePreserving ej.symm (volume.prod volume) volume := by
            rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm
          have hmp_3 : MeasurePreserving (fun t : ((Fin m' → ℝ) × (Fin (d + 1) → ℝ)) × ℝ =>
              (ej.symm (t.2, t.1.1), t.1.2)) ((volume.prod volume).prod volume) (volume.prod volume) := by
            have h1 : MeasurePreserving (fun t : ((Fin m' → ℝ) × (Fin (d + 1) → ℝ)) × ℝ =>
                ((t.2, t.1.1), t.1.2)) ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) := by
              have ha := Measure.measurePreserving_swap (μ := (volume : Measure (Fin m' → ℝ)))
                (ν := (volume : Measure (Fin (d + 1) → ℝ)))
              have hb := MeasureTheory.measurePreserving_prodAssoc (volume : Measure (Fin (d + 1) → ℝ))
                (volume : Measure (Fin m' → ℝ)) (volume : Measure ℝ)
              have hc' := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure (Fin (d + 1) → ℝ)))
                (Measure.measurePreserving_swap (μ := (volume : Measure (Fin m' → ℝ))) (ν := (volume : Measure ℝ)))
              have hd := Measure.measurePreserving_swap (μ := (volume : Measure (Fin (d + 1) → ℝ)))
                (ν := (volume : Measure ℝ).prod (volume : Measure (Fin m' → ℝ)))
              exact hd.comp (hc'.comp (hb.comp (MeasurePreserving.prod ha (MeasurePreserving.id volume))))
            exact (MeasurePreserving.prod hmp_ej (MeasurePreserving.id volume)).comp h1
          have hpr := hmp_3.quasiMeasurePreserving.ae hF_eq
          filter_upwards [Measure.ae_ae_of_ae_prod hpr] with pw hpw
          unfold T_op
          have heq_ins : ∀ r : ℝ, (Fin.castAdd (d + 1) j).insertNth (α := fun _ => ℝ) r (sm'.symm pw) =
              (splitMeasEquiv (m' + 1) (d + 1)).symm (ej.symm (r, pw.1), pw.2) := fun r => by
            ext l
            refine Fin.addCases (m := m' + 1) (n := d + 1) (fun k => ?_) (fun i => ?_) l
            · change (Fin.castAdd (d + 1) j).insertNth (α := fun _ => ℝ) r (sm'.symm pw) (Fin.castAdd (d + 1) k) =
                Fin.append (j.insertNth (α := fun _ => ℝ) r pw.1) pw.2 (Fin.castAdd (d + 1) k)
              rw [Fin.append_left]
              by_cases hkj : k = j
              · subst k; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
              · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hkj
                have hsub : (Fin.castAdd (d + 1) j).succAbove (e_idx (Fin.castAdd (d + 1) l')) =
                    Fin.castAdd (d + 1) (j.succAbove l') := by
                  ext
                  simp only [Fin.succAbove, e_idx, finCongr, Equiv.coe_fn_mk, Fin.val_castAdd]
                  split_ifs with h1 h2 h2
                  · simp [Fin.val_castSucc]
                  · exfalso; exact h2 (Fin.lt_def.mpr (by have := Fin.lt_def.mp h1; simp [Fin.val_castAdd, Fin.val_castSucc] at this ⊢; omega))
                  · exfalso; exact h1 (Fin.lt_def.mpr (by have := Fin.lt_def.mp h2; simp [Fin.val_castAdd, Fin.val_castSucc] at this ⊢; omega))
                  · simp [Fin.val_succ]
                rw [← hsub, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                have hsm : sm'.symm pw (e_idx (Fin.castAdd (d + 1) l')) = pw.1 l' := by
                  simp [sm', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, splitMeasEquiv, Fin.append_left]
                exact hsm
            · have hsub : (Fin.castAdd (d + 1) j).succAbove (e_idx (Fin.natAdd m' i)) = Fin.natAdd (m' + 1) i := by
                ext
                simp only [Fin.succAbove, e_idx, finCongr, Equiv.coe_fn_mk, Fin.val_natAdd]
                split_ifs with hlt
                · exfalso; have := Fin.lt_def.mp hlt; simp [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc] at this; omega
                · simp [Fin.val_natAdd, Fin.val_succ]; omega
              conv_lhs => rw [← hsub, Fin.insertNth_apply_succAbove]
              have hsm : sm'.symm pw (e_idx (Fin.natAdd m' i)) = pw.2 i := by
                simp [sm', MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, splitMeasEquiv, Fin.append_right]
              rw [hsm]
              change pw.2 i = Fin.append _ pw.2 (Fin.natAdd (m' + 1) i)
              rw [Fin.append_right]
          have hcongr_r : ∫ r : ℝ, onSimplex ((m' + 1) + d + 1) (F_step : (Fin ((m' + 1) + d + 1) → ℝ) → ℝ)
              ((Fin.castAdd (d + 1) j).insertNth (α := fun _ => ℝ) r (sm'.symm pw)) =
              ∫ r : ℝ, ∑ q : Fin (m' + 1) → Fin N, (gridCube (m' + 1) N q).indicator (fun _ =>
                onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) (ej.symm (r, pw.1)) :=
            integral_congr_ae (hpw.mono fun r hr => by dsimp only; rw [heq_ins r]; exact hr)
          refine hcongr_r.trans ?_
          -- Reindex `q : Fin (m' + 1) → Fin N` as `(a, q')` via `insQ a q'`
          let eQ : Fin N × (Fin m' → Fin N) ≃ (Fin (m' + 1) → Fin N) :=
            { toFun := fun p => insQ p.1 p.2
              invFun := fun q => (q j, fun l => q (j.succAbove l))
              left_inv := fun ⟨a, q'⟩ => Prod.ext
                (Fin.insertNth_apply_same (α := fun _ => Fin N) j a q')
                (funext fun l => Fin.insertNth_apply_succAbove (α := fun _ => Fin N) j a q' l)
              right_inv := fun q => by
                funext k
                by_cases hkj : k = j
                · subst k; exact Fin.insertNth_apply_same (α := fun _ => Fin N) j (q j) _
                · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                  exact Fin.insertNth_apply_succAbove (α := fun _ => Fin N) j (q j) _ l }
          have hcube_iff : ∀ r a q', ej.symm (r, pw.1) ∈ gridCube (m' + 1) N (insQ a q') ↔
              r ∈ tSlot a ∧ pw.1 ∈ gridCube' q' := fun r a q' => by
            simp only [gridCube, gridCube', tSlot, mem_univ_pi]
            constructor
            · intro H
              refine ⟨by simpa [ej, insQ, Fin.insertNth_apply_same] using H j,
                fun l => by simpa [ej, insQ, Fin.insertNth_apply_succAbove] using H (j.succAbove l)⟩
            · rintro ⟨ha, hq'⟩ k
              by_cases hkj : k = j
              · subst k; simpa [ej, insQ, Fin.insertNth_apply_same] using ha
              · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                simpa [ej, insQ, Fin.insertNth_apply_succAbove] using hq' l
          have hsum_rew : ∀ r : ℝ, ∑ q : Fin (m' + 1) → Fin N, (gridCube (m' + 1) N q).indicator (fun _ =>
              onSimplex (d + 1) ((h q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) (ej.symm (r, pw.1)) =
              ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
                ∑ a : Fin N, (tSlot a).indicator (fun _ =>
                  onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) r) pw.1 := fun r => by
            rw [← eQ.sum_comp, Fintype.sum_prod_type_right]
            simp only [eQ, Equiv.coe_fn_mk]
            refine Finset.sum_congr rfl fun q' _ => ?_
            by_cases hq' : pw.1 ∈ gridCube' q'
            · rw [Set.indicator_of_mem hq']
              refine Finset.sum_congr rfl fun a _ => ?_
              by_cases ha : r ∈ tSlot a
              · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ((hcube_iff r a q').mpr ⟨ha, hq'⟩)]
              · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem (fun hm => ha ((hcube_iff r a q').mp hm).1)]
            · rw [Set.indicator_of_notMem hq']
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [Set.indicator_of_notMem (fun hm => hq' ((hcube_iff r a q').mp hm).2)]
          simp_rw [hsum_rew]
          by_cases hex : ∃ q₀', pw.1 ∈ gridCube' q₀'
          · obtain ⟨q₀', hq₀'⟩ := hex
            have h1 : (fun r : ℝ => ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
                ∑ a : Fin N, (tSlot a).indicator (fun _ =>
                  onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) r) pw.1) =
                fun r => ∑ a : Fin N, (tSlot a).indicator (fun _ =>
                  onSimplex (d + 1) ((h (insQ a q₀') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) r := by
              ext r; rw [Finset.sum_eq_single q₀']
              · rw [Set.indicator_of_mem hq₀']
              · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
              · intro h'; exact (h' (Finset.mem_univ q₀')).elim
            rw [h1, Finset.sum_eq_single q₀']
            · rw [Set.indicator_of_mem hq₀']
              rw [integral_finsetSum _ fun a _ =>
                (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real,
                Real.volume_Ico]
              have hlen : (((a.val : ℕ) + 1 : ℝ) / (N : ℝ)) - ((a.val : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
                field_simp [ne_of_gt hN_pos]; ring
              rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
            · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
            · intro h'; exact (h' (Finset.mem_univ q₀')).elim
          · push Not at hex; simp [hex]
        have hcongr_J : ∫ pw : (Fin m' → ℝ) × (Fin (d + 1) → ℝ),
            (T_op (Fin.castAdd (d + 1) j) (F_step : (Fin ((m' + 1) + (d + 1)) → ℝ) → ℝ) (sm'.symm pw)) ^ 2 ∂(volume.prod volume) =
            ∫ pw : (Fin m' → ℝ) × (Fin (d + 1) → ℝ),
              ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ => ((N : ℝ)⁻¹) ^ 2) pw.1 *
                (onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2 ∂(volume.prod volume) := by
          have hsum_ae : ∀ q' : Fin m' → Fin N, ∀ᵐ x : Fin (d + 1) → ℝ ∂volume,
              (∑ a : Fin N, onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) =
              onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x := by
            intro q'
            have hcoe : ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) =ᵐ[μSimplex (d + 1)]
                fun x => ∑ a : Fin N, ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x := by
              rw [Submodule.coe_sum]
              suffices hfs : ∀ s : Finset (Fin N),
                  ((∑ a ∈ s, (h (insQ a q') : L2Simplex (d + 1)) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) =ᵐ[μSimplex (d + 1)]
                  fun x => ∑ a ∈ s, ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x from hfs Finset.univ
              intro s
              induction s using Finset.induction_on with
              | empty =>
                filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μSimplex (d + 1))] with x hx
                rw [Finset.sum_empty, Finset.sum_empty]; exact hx
              | @insert a s ha ih =>
                rw [Finset.sum_insert ha]
                filter_upwards [Lp.coeFn_add (h (insQ a q') : L2Simplex (d + 1)) (∑ b ∈ s, (h (insQ b q') : L2Simplex (d + 1))), ih] with x hx1 hx2
                simp only [hx1, Pi.add_apply, hx2, Finset.sum_insert ha]
            filter_upwards [(ae_restrict_iff' (simplex_measurableSet (d + 1))).mp hcoe] with x hx
            by_cases hm : x ∈ simplex (d + 1)
            · simp only [onSimplex, Set.indicator_of_mem hm]
              exact (hx hm).symm
            · simp only [onSimplex, Set.indicator_of_notMem hm, Finset.sum_const_zero]
          have hall_ae : ∀ᵐ pw : (Fin m' → ℝ) × (Fin (d + 1) → ℝ) ∂(volume.prod volume),
              ∀ q' : Fin m' → Fin N,
                (∑ a : Fin N, onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) =
                onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2 := by
            rw [ae_all_iff]
            intro q'
            exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin m' → ℝ)))
              (ν := (volume : Measure (Fin (d + 1) → ℝ)))).ae (hsum_ae q')
          refine integral_congr_ae (hT_ae.mp (hall_ae.mono fun pw hall hpw => ?_))
          dsimp only
          rw [hpw]
          by_cases hex : ∃ q₀', pw.1 ∈ gridCube' q₀'
          · obtain ⟨q₀', hq₀'⟩ := hex
            have hsum_lhs : (∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
                (N : ℝ)⁻¹ * ∑ a : Fin N,
                  onSimplex (d + 1) ((h (insQ a q') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) pw.1) =
                (N : ℝ)⁻¹ * ∑ a : Fin N,
                  onSimplex (d + 1) ((h (insQ a q₀') : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2 := by
              rw [Finset.sum_eq_single q₀']
              · rw [Set.indicator_of_mem hq₀']
              · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
              · intro h'; exact (h' (Finset.mem_univ q₀')).elim
            have hsum_rhs : (∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ => ((N : ℝ)⁻¹) ^ 2) pw.1 *
                (onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2) =
                ((N : ℝ)⁻¹) ^ 2 *
                (onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q₀')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2 := by
              rw [Finset.sum_eq_single q₀']
              · rw [Set.indicator_of_mem hq₀']
              · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀'), zero_mul]
              · intro h'; exact (h' (Finset.mem_univ q₀')).elim
            rw [hsum_lhs, hsum_rhs, mul_pow, hall q₀']
          · push Not at hex
            simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, zero_pow two_ne_zero, zero_mul]
        rw [hcongr_J]
        have hint_q' : ∀ q' : Fin m' → Fin N, Integrable (fun pw : (Fin m' → ℝ) × (Fin (d + 1) → ℝ) =>
            (gridCube' q').indicator (fun _ => ((N : ℝ)⁻¹) ^ 2) pw.1 *
              (onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) pw.2) ^ 2)
            (volume.prod volume) := fun q' => by
          have h1 : Integrable (fun z' : Fin m' → ℝ => (gridCube' q').indicator (fun _ => ((N : ℝ)⁻¹) ^ 2) z') volume := by
            refine (integrableOn_const (C := ((N : ℝ)⁻¹) ^ 2) ?_).integrable_indicator (gridCube_measurableSet m' N q')
            rw [gridCube_volume m' N hN q']; exact ENNReal.ofReal_ne_top
          let sL2 : L2Simplex (d + 1) := ((∑ a : Fin N, h (insQ a q')) : V)
          have h2 : Integrable (fun x : Fin (d + 1) → ℝ => (onSimplex (d + 1) (sL2 : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) volume := by
            have hsq := (MeasureTheory.memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable sL2)).mp (Lp.memLp sL2)
            have heq2 : (fun x : Fin (d + 1) → ℝ => (onSimplex (d + 1) (sL2 : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2) =
                (simplex (d + 1)).indicator (fun x => (sL2 : (Fin (d + 1) → ℝ) → ℝ) x ^ 2) := by
              ext x; by_cases hx : x ∈ simplex (d + 1) <;> simp [onSimplex, hx]
            rw [heq2]; exact (integrable_indicator_iff (simplex_measurableSet (d + 1))).mpr hsq
          exact h1.mul_prod h2
        rw [integral_finsetSum _ (fun q' _ => hint_q' q'), Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [integral_prod_mul (f := fun z' => (gridCube' q').indicator (fun _ => ((N : ℝ)⁻¹) ^ 2) z')
          (g := fun x => (onSimplex (d + 1) ((((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x) ^ 2),
          integral_indicator (gridCube_measurableSet m' N q'),
          setIntegral_const, smul_eq_mul, Measure.real, gridCube_volume m' N hN q',
          ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m')]
        congr 1; exact L2Simplex.I_func_eq_norm_sq (((∑ a : Fin N, h (insQ a q')) : V) : L2Simplex (d + 1))
      -- Evaluate `J_func j.castSucc (GL2 p)` for each `p : I_idx`
      have hJG_j : ∀ p : I_idx, J_func j.castSucc (GL2 p) =
          ((N : ℝ)⁻¹) ^ m' * ((N : ℝ)⁻¹) ^ 2 *
            ∑ q' : Fin m' → Fin N, ∑ r : Fin N, (∑ a : Fin N, coeff p (insQ a q') r) ^ 2 := fun p => by
        unfold J_func
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) (Fin.last m')
        have hmp : MeasurePreserving el.symm (volume.prod volume) volume := by
          rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last m')).symm
        rw [← hmp.integral_comp' (g := fun w => (T_op j.castSucc (GL2 p) w) ^ 2)]
        have hT_ae : ∀ᵐ tz : ℝ × (Fin m' → ℝ) ∂(volume.prod volume),
            T_op j.castSucc (GL2 p) (el.symm tz) =
            ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
              ∑ r : Fin N, (tSlot r).indicator (fun _ =>
                (Real.sqrt (N : ℝ))⁻¹ * ∑ a : Fin N, coeff p (insQ a q') r) tz.1) tz.2 := by
          let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin ((m' + 1) + 1) => ℝ) j.castSucc
          have hmp_ej : MeasurePreserving ej.symm (volume.prod volume) volume := by
            rw [← Measure.volume_eq_prod]; exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) j.castSucc).symm
          have hmp_3 : MeasurePreserving (fun u : (ℝ × (Fin m' → ℝ)) × ℝ =>
              ej.symm (u.2, el.symm u.1)) ((volume.prod volume).prod volume) volume := by
            have h1 := Measure.measurePreserving_swap (μ := (volume : Measure ℝ).prod (volume : Measure (Fin m' → ℝ)))
              (ν := (volume : Measure ℝ))
            exact hmp_ej.comp ((MeasurePreserving.prod (MeasurePreserving.id volume) hmp).comp h1)
          have hpr := hmp_3.quasiMeasurePreserving.ae (hG_coe p)
          filter_upwards [Measure.ae_ae_of_ae_prod hpr] with tz htz
          unfold T_op
          have hcongr_s : ∫ s : ℝ, onSimplex (m' + 1 + 1) (GL2 p) (j.castSucc.insertNth (α := fun _ => ℝ) s (el.symm tz)) =
              ∫ s : ℝ, G_raw p (ej.symm (s, el.symm tz)) :=
            integral_congr_ae (htz.mono fun s hs => hs)
          rw [hcongr_s]
          have hGeval : ∀ s : ℝ, G_raw p (ej.symm (s, el.symm tz)) =
              ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
                ∑ r : Fin N, (tSlot r).indicator (fun _ =>
                  ∑ a : Fin N, (tSlot a).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p (insQ a q') r) s) tz.1) tz.2 := fun s => by
            have hlast : ej.symm (s, el.symm tz) (Fin.last (m' + 1)) = tz.1 := by
              have h1 : j.castSucc.succAbove (Fin.last m') = Fin.last (m' + 1) := by
                ext; simp only [Fin.succAbove, Fin.val_last]
                split_ifs with hlt
                · exact absurd hlt (not_lt.mpr (by change j.val ≤ m'; omega))
                · rfl
              change j.castSucc.insertNth (α := fun _ => ℝ) s (el.symm tz) (Fin.last (m' + 1)) = tz.1
              rw [← h1, Fin.insertNth_apply_succAbove]
              exact Fin.insertNth_apply_same (α := fun _ => ℝ) (Fin.last m') tz.1 tz.2
            have hinit : (fun k : Fin (m' + 1) => ej.symm (s, el.symm tz) k.castSucc) =
                j.insertNth (α := fun _ => ℝ) s tz.2 := by
              ext k
              by_cases hkj : k = j
              · subst k
                exact (Fin.insertNth_apply_same (α := fun _ => ℝ) j.castSucc s (el.symm tz)).trans
                  (Fin.insertNth_apply_same (α := fun _ => ℝ) j s tz.2).symm
              · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                have h1 : j.castSucc.succAbove l.castSucc = (j.succAbove l).castSucc := by
                  ext; dsimp only [Fin.succAbove]
                  split_ifs with hA hB hB
                  · simp [Fin.val_castSucc]
                  · exfalso; exact hB (Fin.lt_def.mpr (by have := Fin.lt_def.mp hA; simp [Fin.val_castSucc] at this ⊢; omega))
                  · exfalso; exact hA (Fin.lt_def.mpr (by have := Fin.lt_def.mp hB; simp [Fin.val_castSucc] at this ⊢; omega))
                  · simp [Fin.val_castSucc, Fin.val_succ]
                change j.castSucc.insertNth (α := fun _ => ℝ) s (el.symm tz) (j.succAbove l).castSucc = _
                rw [← h1, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                change (Fin.last m').insertNth (α := fun _ => ℝ) tz.1 tz.2 l.castSucc = tz.2 l
                rw [← congrFun Fin.succAbove_last l, Fin.insertNth_apply_succAbove]
            dsimp only [G_raw]; rw [hlast, hinit]
            let eQ : Fin N × (Fin m' → Fin N) ≃ (Fin (m' + 1) → Fin N) :=
              { toFun := fun p => insQ p.1 p.2
                invFun := fun q => (q j, fun l => q (j.succAbove l))
                left_inv := fun ⟨a, q'⟩ => Prod.ext
                  (Fin.insertNth_apply_same (α := fun _ => Fin N) j a q')
                  (funext fun l => Fin.insertNth_apply_succAbove (α := fun _ => Fin N) j a q' l)
                right_inv := fun q => by
                  funext k
                  by_cases hkj : k = j
                  · subst k; exact Fin.insertNth_apply_same (α := fun _ => Fin N) j (q j) _
                  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                    exact Fin.insertNth_apply_succAbove (α := fun _ => Fin N) j (q j) _ l }
            have hcube_iff : ∀ a q', j.insertNth (α := fun _ => ℝ) s tz.2 ∈ gridCube (m' + 1) N (insQ a q') ↔
                s ∈ tSlot a ∧ tz.2 ∈ gridCube' q' := fun a q' => by
              simp only [gridCube, gridCube', tSlot, mem_univ_pi]
              constructor
              · intro H
                refine ⟨by simpa [insQ, Fin.insertNth_apply_same] using H j,
                  fun l => by simpa [insQ, Fin.insertNth_apply_succAbove] using H (j.succAbove l)⟩
              · rintro ⟨ha, hq'⟩ k
                by_cases hkj : k = j
                · subst k; simpa [insQ, Fin.insertNth_apply_same] using ha
                · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hkj
                  simpa [insQ, Fin.insertNth_apply_succAbove] using hq' l
            rw [← eQ.sum_comp, Fintype.sum_prod_type_right]
            simp only [eQ, Equiv.coe_fn_mk]
            refine Finset.sum_congr rfl fun q' _ => ?_
            by_cases hq' : tz.2 ∈ gridCube' q'
            · rw [Set.indicator_of_mem hq']
              have hswap_r : ∑ a : Fin N, (gridCube (m' + 1) N (insQ a q')).indicator (fun _ =>
                  ∑ r : Fin N, (tSlot r).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p (insQ a q') r) tz.1)
                  (j.insertNth (α := fun _ => ℝ) s tz.2) =
                  ∑ a : Fin N, ∑ r : Fin N, (tSlot r).indicator (fun _ =>
                    (tSlot a).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p (insQ a q') r) s) tz.1 := by
                refine Finset.sum_congr rfl fun a _ => ?_
                by_cases ha : s ∈ tSlot a
                · rw [Set.indicator_of_mem ((hcube_iff a q').mpr ⟨ha, hq'⟩)]
                  refine Finset.sum_congr rfl fun r _ => ?_
                  by_cases hr : tz.1 ∈ tSlot r <;> simp [ha, hr]
                · rw [Set.indicator_of_notMem (fun hm => ha ((hcube_iff a q').mp hm).1)]
                  symm; refine Finset.sum_eq_zero fun r _ => ?_
                  by_cases hr : tz.1 ∈ tSlot r <;> simp [ha, hr]
              rw [hswap_r, Finset.sum_comm]
              refine Finset.sum_congr rfl fun r _ => ?_
              by_cases hr : tz.1 ∈ tSlot r <;> simp [hr]
            · rw [Set.indicator_of_notMem hq']
              refine Finset.sum_eq_zero fun a _ => ?_
              rw [Set.indicator_of_notMem (fun hm => hq' ((hcube_iff a q').mp hm).2)]
          simp_rw [hGeval]
          by_cases hex : ∃ q₀', tz.2 ∈ gridCube' q₀'
          · obtain ⟨q₀', hq₀'⟩ := hex
            by_cases hexr : ∃ r₀, tz.1 ∈ tSlot r₀
            · obtain ⟨r₀, hr₀⟩ := hexr
              have h1 : (fun s : ℝ => ∑ q' : Fin m' → Fin N, (gridCube' q').indicator (fun _ =>
                  ∑ r : Fin N, (tSlot r).indicator (fun _ =>
                    ∑ a : Fin N, (tSlot a).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p (insQ a q') r) s) tz.1) tz.2) =
                  fun s => ∑ a : Fin N, (tSlot a).indicator (fun _ => Real.sqrt (N : ℝ) * coeff p (insQ a q₀') r₀) s := by
                ext s; rw [Finset.sum_eq_single q₀']
                · rw [Set.indicator_of_mem hq₀', Finset.sum_eq_single r₀]
                  · rw [Set.indicator_of_mem hr₀]
                  · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀)]
                  · intro h'; exact (h' (Finset.mem_univ r₀)).elim
                · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
                · intro h'; exact (h' (Finset.mem_univ q₀')).elim
              rw [h1, Finset.sum_eq_single q₀']
              · rw [Set.indicator_of_mem hq₀', Finset.sum_eq_single r₀]
                · rw [Set.indicator_of_mem hr₀, integral_finsetSum _ fun a _ =>
                    (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real,
                    Real.volume_Ico]
                  have hlen : (((a.val : ℕ) + 1 : ℝ) / (N : ℝ)) - ((a.val : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
                    field_simp [ne_of_gt hN_pos]; ring
                  rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]
                  have hmul_inv : (N : ℝ)⁻¹ * Real.sqrt (N : ℝ) = (Real.sqrt (N : ℝ))⁻¹ := by
                    have h1 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
                    field_simp [ne_of_gt hN_pos, ne_of_gt hsqrtN_pos]
                    linarith
                  rw [← mul_assoc, hmul_inv]
                · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀)]
                · intro h'; exact (h' (Finset.mem_univ r₀)).elim
              · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
              · intro h'; exact (h' (Finset.mem_univ q₀')).elim
            · push Not at hexr; simp [hexr]
          · push Not at hex; simp [hex]
        have hcongr_J : ∫ tz : ℝ × (Fin m' → ℝ), (T_op j.castSucc (GL2 p) (el.symm tz)) ^ 2 ∂(volume.prod volume) =
            ∫ tz : ℝ × (Fin m' → ℝ), ∑ q' : Fin m' → Fin N, ∑ r : Fin N,
              ((tSlot r).indicator (fun _ => (N : ℝ)⁻¹ * (∑ a : Fin N, coeff p (insQ a q') r) ^ 2) tz.1) *
              ((gridCube' q').indicator (fun _ => (1 : ℝ)) tz.2) ∂(volume.prod volume) := by
          refine integral_congr_ae (hT_ae.mono fun tz htz => ?_)
          dsimp only
          rw [htz]
          by_cases hex : ∃ q₀', tz.2 ∈ gridCube' q₀'
          · obtain ⟨q₀', hq₀'⟩ := hex
            rw [Finset.sum_eq_single q₀', Finset.sum_eq_single q₀']
            · rw [Set.indicator_of_mem hq₀']
              by_cases hexr : ∃ r₀, tz.1 ∈ tSlot r₀
              · obtain ⟨r₀, hr₀⟩ := hexr
                have hsum_lhs : (∑ r : Fin N, (tSlot r).indicator (fun _ => (Real.sqrt (N : ℝ))⁻¹ * ∑ a : Fin N, coeff p (insQ a q₀') r) tz.1) =
                    (Real.sqrt (N : ℝ))⁻¹ * ∑ a : Fin N, coeff p (insQ a q₀') r₀ := by
                  rw [Finset.sum_eq_single r₀]
                  · rw [Set.indicator_of_mem hr₀]
                  · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀)]
                  · intro h'; exact (h' (Finset.mem_univ r₀)).elim
                have hsum_rhs : (∑ r : Fin N,
                    (tSlot r).indicator (fun _ => (N : ℝ)⁻¹ * (∑ a : Fin N, coeff p (insQ a q₀') r) ^ 2) tz.1 *
                    (gridCube' q₀').indicator (fun _ => (1 : ℝ)) tz.2) =
                    (N : ℝ)⁻¹ * (∑ a : Fin N, coeff p (insQ a q₀') r₀) ^ 2 := by
                  rw [Finset.sum_eq_single r₀]
                  · rw [Set.indicator_of_mem hr₀, Set.indicator_of_mem hq₀', mul_one]
                  · intro r _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (htSlot_disj hne.symm) hr₀), zero_mul]
                  · intro h'; exact (h' (Finset.mem_univ r₀)).elim
                rw [hsum_lhs, hsum_rhs, mul_pow, inv_pow, Real.sq_sqrt hN_pos.le]
              · push Not at hexr
                simp only [hexr, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, zero_pow two_ne_zero, zero_mul]
            · intro q' _ hne
              refine Finset.sum_eq_zero fun r _ => ?_
              rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀'), mul_zero]
            · intro h'; exact (h' (Finset.mem_univ q₀')).elim
            · intro q' _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀')]
            · intro h'; exact (h' (Finset.mem_univ q₀')).elim
          · push Not at hex
            simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, zero_pow two_ne_zero, mul_zero]
        rw [hcongr_J]
        have hint_qr : ∀ q' r, Integrable (fun tz : ℝ × (Fin m' → ℝ) =>
            (tSlot r).indicator (fun _ => (N : ℝ)⁻¹ * (∑ a : Fin N, coeff p (insQ a q') r) ^ 2) tz.1 *
            (gridCube' q').indicator (fun _ => (1 : ℝ)) tz.2) (volume.prod volume) := fun q' r => by
          refine ((integrableOn_const (by simp)).integrable_indicator measurableSet_Ico).mul_prod ?_
          refine (integrableOn_const (C := (1 : ℝ)) ?_).integrable_indicator (gridCube_measurableSet m' N q')
          rw [gridCube_volume m' N hN q']; exact ENNReal.ofReal_ne_top
        rw [integral_finsetSum _ fun q' _ => integrable_finsetSum _ fun r _ => hint_qr q' r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [integral_finsetSum _ fun r _ => hint_qr q' r, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [integral_prod_mul, integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ico, integral_indicator (gridCube_measurableSet m' N q'),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, gridCube_volume m' N hN q',
          ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hN_pos.le) m')]
        have hlen : (((r.val : ℕ) + 1 : ℝ) / (N : ℝ)) - ((r.val : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := by
          field_simp [ne_of_gt hN_pos]; ring
        rw [hlen, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le)]; ring
      -- Sum `hJG_j` over `p : I_idx` via Parseval + linearity + isometry of `U`!
      simp_rw [hJG_j, ← Finset.mul_sum, hJF_j]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q' _ => ?_
      rw [Finset.sum_comm, ← hU_iso (∑ a : Fin N, h (insQ a q')), PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_sum_type, WithLp.prod_norm_sq_eq_of_L2]
      have hlin1 : ∑ a : Fin N, (WithLp.ofLp ((U (h (insQ a q'))) r)).1 =
          (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).1 := by
        rw [map_sum]
        have happly : ∀ (s : Finset (Fin N)) (f : Fin N → GridTarget N V V),
            (WithLp.ofLp ((∑ a ∈ s, f a) r)).1 = ∑ a ∈ s, (WithLp.ofLp ((f a) r)).1 := fun s f => by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, WithLp.ofLp_add, Prod.fst_add, ih]
        exact (happly Finset.univ (fun a => U (h (insQ a q')))).symm
      have hlin2 : ∑ a : Fin N, (WithLp.ofLp ((U (h (insQ a q'))) r)).2 =
          (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).2 := by
        rw [map_sum]
        have happly : ∀ (s : Finset (Fin N)) (f : Fin N → GridTarget N V V),
            (WithLp.ofLp ((∑ a ∈ s, f a) r)).2 = ∑ a ∈ s, (WithLp.ofLp ((f a) r)).2 := fun s f => by
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, WithLp.ofLp_add, Prod.snd_add, ih]
        exact (happly Finset.univ (fun a => U (h (insQ a q')))).symm
      have hmem1 : (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).1 ∈ S_K := by
        rw [← hlin1]; exact Submodule.sum_mem S_K fun a _ => hmemK (insQ a q') r
      have hmem2 : (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).2 ∈ S_R := by
        rw [← hlin2]; exact Submodule.sum_mem S_R fun a _ => hmemR (insQ a q') r
      have hK_sum : ∑ pK : Fin DK, (∑ a : Fin N, coeff (Sum.inl pK) (insQ a q') r) ^ 2 =
          ‖(WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).1‖ ^ 2 := by
        have hinner_eq : ∀ pK : Fin DK,
            ∑ a : Fin N, coeff (Sum.inl pK) (insQ a q') r =
            ⟪eK pK, (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).1⟫ := fun pK => by
          dsimp only [coeff]; rw [← inner_sum, hlin1]
        simp_rw [hinner_eq]
        exact heK_parseval _ hmem1
      have hR_sum : ∑ pR : Fin DR, (∑ a : Fin N, coeff (Sum.inr pR) (insQ a q') r) ^ 2 =
          ‖(WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).2‖ ^ 2 := by
        have hinner_eq : ∀ pR : Fin DR,
            ∑ a : Fin N, coeff (Sum.inr pR) (insQ a q') r =
            ⟪eR pR, (WithLp.ofLp ((U (∑ a : Fin N, h (insQ a q'))) r)).2⟫ := fun pR => by
          dsimp only [coeff]; rw [← inner_sum, hlin2]
        simp_rw [hinner_eq]
        exact heR_parseval _ hmem2
      exact congrArg₂ (· + ·) hK_sum hR_sum
  -- Step 8: Sum `inner_A_u_le_M_var (Fin.snoc v c) (GL2 p)` over `p : I_idx`!
  rw [inner_A_u_self]
  change ∑ l : Fin (m + (d + 1)), Fin.append (m := m) (n := d + 1) v b l * J_func (n := m + d) l F_step ≤ _
  rw [Fin.sum_univ_add (a := m) (b := d + 1)]
  simp_rw [Fin.append_left, Fin.append_right]
  have hbound_each : ∀ p : I_idx,
      (∑ j : Fin m, v j * J_func j.castSucc (GL2 p)) + c * J_func (Fin.last m) (GL2 p) ≤
        M_var (Fin.snoc v c) * ‖GL2 p‖ ^ 2 := fun p => by
    have h1 := inner_A_u_le_M_var (Fin.snoc v c) (GL2 p)
    rw [inner_A_u_self, Fin.sum_univ_castSucc] at h1
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using h1
  calc (∑ j : Fin m, v j * J_func (n := m + d) (Fin.castAdd (d + 1) j) F_step) +
        (∑ i : Fin (d + 1), b i * J_func (n := m + d) (Fin.natAdd m i) F_step)
      ≤ (∑ j : Fin m, v j * ∑ p : I_idx, J_func j.castSucc (GL2 p)) +
        c * ∑ p : I_idx, J_func (Fin.last m) (GL2 p) := by
        refine add_le_add (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [hJ_out j])) hJ_last_G_ge
    _ = ∑ p : I_idx, ((∑ j : Fin m, v j * J_func j.castSucc (GL2 p)) + c * J_func (Fin.last m) (GL2 p)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    _ ≤ ∑ p : I_idx, (M_var (Fin.snoc v c) * ‖GL2 p‖ ^ 2) := Finset.sum_le_sum fun p _ => hbound_each p
    _ = M_var (Fin.snoc v c) * ∑ p : I_idx, ‖GL2 p‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ = M_var (Fin.snoc v c) * ‖F_step‖ ^ 2 := by rw [hI_sum]

/-! ### Section 4: Passage to `L²(Δ_{m+d+1})` via Dominated Convergence -/

/-- The boundary of `simplex k` has Lebesgue measure zero: almost every point in `simplex k`
lies in the open simplex `{y | (∀ l, 0 < y l) ∧ ∑ l, y l < 1}`. -/
lemma simplex_ae_interior (k : ℕ) :
    ∀ᵐ y : Fin k → ℝ ∂μSimplex k, (∀ l : Fin k, 0 < y l) ∧ ∑ l : Fin k, y l < 1 := by
  have h1 : ∀ l : Fin k, ∀ᵐ y : Fin k → ℝ ∂μSimplex k, 0 < y l := fun l => by
    have hzero : volume {y : Fin k → ℝ | y l = 0} = 0 := by
      cases k with
      | zero => exact l.elim0
      | succ k' =>
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) l
        have hmp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) l).symm
        have hpre : el.symm ⁻¹' {y : Fin (k' + 1) → ℝ | y l = 0} = ({0} : Set ℝ) ×ˢ Set.univ := by
          ext ⟨s, z⟩; simp [el, Fin.insertNth_apply_same]
        rw [← hmp.measure_preimage (measurableSet_eq_fun (measurable_pi_apply l) measurable_const).nullMeasurableSet,
          hpre, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    filter_upwards [ae_restrict_mem (simplex_measurableSet k),
      ae_restrict_of_ae (show ∀ᵐ y ∂volume, y l ≠ 0 from by rw [ae_iff]; simpa only [not_not] using hzero)] with y hy hne
    exact lt_of_le_of_ne (hy.1 l) hne.symm
  have h2 : ∀ᵐ y : Fin k → ℝ ∂μSimplex k, ∑ l : Fin k, y l < 1 := by
    cases k with
    | zero =>
      filter_upwards with y; simp
    | succ k' =>
      have hzero : volume {y : Fin (k' + 1) → ℝ | ∑ l : Fin (k' + 1), y l = 1} = 0 := by
        let el := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) => ℝ) (0 : Fin (k' + 1))
        have hmp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (k' + 1))).symm
        have hms : MeasurableSet (el.symm ⁻¹' {y : Fin (k' + 1) → ℝ | ∑ l, y l = 1}) :=
          (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
            measurable_const).preimage el.symm.measurable
        rw [← hmp.measure_preimage (measurableSet_eq_fun (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
          measurable_const).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hms]
        have hsec : ∀ z : Fin k' → ℝ,
            volume ((fun s : ℝ => (s, z)) ⁻¹' (el.symm ⁻¹' {y | ∑ l, y l = 1})) = 0 := fun z => by
          have heq : (fun s : ℝ => (s, z)) ⁻¹' (el.symm ⁻¹' {y | ∑ l, y l = 1}) =
              {1 - ∑ i : Fin k', z i} := by
            ext s
            change ∑ l : Fin (k' + 1), (0 : Fin (k' + 1)).insertNth (α := fun _ => ℝ) s z l = 1 ↔
              s = 1 - ∑ i : Fin k', z i
            rw [Fin.sum_univ_succAbove _ (0 : Fin (k' + 1))]
            simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
            constructor <;> intro h <;> linarith
          rw [heq, measure_singleton]
        have hsec' : ∀ z : Fin k' → ℝ,
            volume {a : ℝ | ∑ l : Fin (k' + 1), el.symm (a, z) l = 1} = 0 := hsec
        simp [hsec']
      filter_upwards [ae_restrict_mem (simplex_measurableSet (k' + 1)),
        ae_restrict_of_ae (show ∀ᵐ y ∂volume, ∑ l : Fin (k' + 1), y l ≠ 1 from by rw [ae_iff]; simpa only [not_not] using hzero)] with y hy hne
      exact lt_of_le_of_ne hy.2 hne
  filter_upwards [ae_all_iff.mpr h1, h2] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- Pointwise approximation of a bounded continuous function `f : (Fin (m + (d + 1)) → ℝ) →ᵇ ℝ`
by finite-step functions `F_step_N` whose `x`-sections lie in `V` (provided `f`'s sections lie in `V`). -/
lemma block_compression_bddCont_le {d m : ℕ}
    {b : Fin (d + 1) → ℝ} (hb : ∀ i, 0 ≤ b i)
    {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j)
    {c : ℝ} (hc : 0 < c)
    (V : Submodule ℝ (L2Simplex (d + 1))) [CompleteSpace V]
    (hV_cut : ∀ (r : ℝ) (x : V), cutoffL2 d r (x : L2Simplex (d + 1)) ∈ V)
    (hV_bd : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ x : V,
      ⟪cutoffL2 d r (x : L2Simplex (d + 1)), A_u b (cutoffL2 d r (x : L2Simplex (d + 1)))⟫ ≤
        c * r * ‖cutoffL2 d r (x : L2Simplex (d + 1))‖ ^ 2)
    (f : (Fin (m + (d + 1)) → ℝ) →ᵇ ℝ)
    (hf_V : ∀ z : Fin m → ℝ,
      (MemLp.of_bound
        (f.continuous.comp (continuous_pi fun l =>
          Fin.addCases (fun j => by
            have h1 : (fun x : Fin (d + 1) → ℝ => (splitMeasEquiv m (d + 1)).symm (z, x) (Fin.castAdd (d + 1) j)) = fun _ => z j := by
              ext x; exact Fin.append_left z x j
            rw [h1]; exact continuous_const)
            (fun i => by
              have h1 : (fun x : Fin (d + 1) → ℝ => (splitMeasEquiv m (d + 1)).symm (z, x) (Fin.natAdd m i)) = fun x => x i := by
                ext x; exact Fin.append_right z x i
              rw [h1]; exact continuous_apply i) l)).measurable.aestronglyMeasurable
        ‖f‖ (Eventually.of_forall fun x => f.norm_coe_le_norm _)).toLp
        (fun x => f ((splitMeasEquiv m (d + 1)).symm (z, x))) ∈ V) :
    let fL2 : L2Simplex (m + (d + 1)) := BoundedContinuousFunction.toLp 2 (μSimplex (m + (d + 1))) ℝ f
    ⟪fL2, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) fL2⟫ ≤
      M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖fL2‖ ^ 2 := by
  intro fL2
  -- Helper: slice of `f` at `z` as an `L2Simplex (d + 1)` element in `V`
  have hslice_cont : ∀ z : Fin m → ℝ, Continuous (fun x : Fin (d + 1) → ℝ =>
      f ((splitMeasEquiv m (d + 1)).symm (z, x))) := fun z =>
    f.continuous.comp (continuous_pi fun l =>
      Fin.addCases (fun j => by
        have h1 : (fun x : Fin (d + 1) → ℝ => (splitMeasEquiv m (d + 1)).symm (z, x) (Fin.castAdd (d + 1) j)) = fun _ => z j := by
          ext x; exact Fin.append_left z x j
        rw [h1]; exact continuous_const)
        (fun i => by
          have h1 : (fun x : Fin (d + 1) → ℝ => (splitMeasEquiv m (d + 1)).symm (z, x) (Fin.natAdd m i)) = fun x => x i := by
            ext x; exact Fin.append_right z x i
          rw [h1]; exact continuous_apply i) l)
  let sliceL2 : (Fin m → ℝ) → V := fun z =>
    ⟨(MemLp.of_bound (hslice_cont z).measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall fun x => f.norm_coe_le_norm _)).toLp
        (fun x => f ((splitMeasEquiv m (d + 1)).symm (z, x))),
      hf_V z⟩
  -- For each `N ≥ 1`, build `h_N q = cutoffL2 (gridLevel q / N) (sliceL2 (q / N))` and `F_step_N`
  let F_seq_raw : ℕ → (Fin (m + (d + 1)) → ℝ) → ℝ := fun n y =>
    let N := n + 1
    let z : Fin m → ℝ := fun j => y (Fin.castAdd (d + 1) j)
    let x : Fin (d + 1) → ℝ := fun i => y (Fin.natAdd m i)
    ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
      (cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))).indicator (fun _ =>
        f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / (N : ℝ), x))) x) z
  have hF_seq_meas : ∀ n, Measurable (F_seq_raw n) := fun n => by
    dsimp only [F_seq_raw]
    refine Finset.measurable_sum Finset.univ fun q _ => ?_
    have hz : Measurable (fun y : Fin (m + (d + 1)) → ℝ => fun j : Fin m => y (Fin.castAdd (d + 1) j)) :=
      measurable_pi_iff.mpr fun j => measurable_pi_apply _
    have hx : Measurable (fun y : Fin (m + (d + 1)) → ℝ => fun i : Fin (d + 1) → ℝ => i) := measurable_const
    have hx' : Measurable (fun y : Fin (m + (d + 1)) → ℝ => fun i : Fin (d + 1) => y (Fin.natAdd m i)) :=
      measurable_pi_iff.mpr fun i => measurable_pi_apply _
    have hf_m : Measurable (fun y : Fin (m + (d + 1)) → ℝ =>
        f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / ((n + 1 : ℕ) : ℝ),
          fun i => y (Fin.natAdd m i)))) :=
      f.continuous.measurable.comp ((splitMeasEquiv m (d + 1)).symm.measurable.comp (measurable_const.prodMk hx'))
    have hEq : (fun y : Fin (m + (d + 1)) → ℝ =>
        (gridCube m (n + 1) q).indicator (fun _ =>
          (cutoffSet d (((gridLevel m (n + 1) q).val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator (fun _ =>
            f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / ((n + 1 : ℕ) : ℝ),
              fun i => y (Fin.natAdd m i)))) (fun i => y (Fin.natAdd m i)))
          (fun j => y (Fin.castAdd (d + 1) j))) =
        ((fun y : Fin (m + (d + 1)) → ℝ => fun j : Fin m => y (Fin.castAdd (d + 1) j)) ⁻¹' gridCube m (n + 1) q).indicator
          (((fun y : Fin (m + (d + 1)) → ℝ => fun i : Fin (d + 1) => y (Fin.natAdd m i)) ⁻¹'
            cutoffSet d (((gridLevel m (n + 1) q).val : ℝ) / ((n + 1 : ℕ) : ℝ))).indicator
            (fun y : Fin (m + (d + 1)) → ℝ => f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / ((n + 1 : ℕ) : ℝ),
              fun i => y (Fin.natAdd m i))))) := by
      ext y
      by_cases h1 : (fun j : Fin m => y (Fin.castAdd (d + 1) j)) ∈ gridCube m (n + 1) q
      · rw [Set.indicator_of_mem h1, Set.indicator_of_mem (show y ∈ _ from h1)]
        by_cases h2 : (fun i : Fin (d + 1) => y (Fin.natAdd m i)) ∈
            cutoffSet d (((gridLevel m (n + 1) q).val : ℝ) / ((n + 1 : ℕ) : ℝ))
        · rw [Set.indicator_of_mem h2, Set.indicator_of_mem (show y ∈ _ from h2)]
        · rw [Set.indicator_of_notMem h2, Set.indicator_of_notMem (show y ∉ _ from h2)]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem (show y ∉ _ from h1)]
    rw [hEq]
    exact (hf_m.indicator ((cutoffSet_measurableSet d _).preimage hx')).indicator
      ((gridCube_measurableSet m (n + 1) q).preimage hz)
  have hF_seq_bd : ∀ n y, |F_seq_raw n y| ≤ ‖f‖ := fun n y => by
    dsimp only [F_seq_raw]
    by_cases hex : ∃ q₀ : Fin m → Fin (n + 1), (fun j => y (Fin.castAdd (d + 1) j)) ∈ gridCube m (n + 1) q₀
    · obtain ⟨q₀, hq₀⟩ := hex
      rw [Finset.sum_eq_single q₀]
      · rw [Set.indicator_of_mem hq₀]
        by_cases hc' : (fun i => y (Fin.natAdd m i)) ∈
            cutoffSet d (((gridLevel m (n + 1) q₀).val : ℝ) / ((n + 1 : ℕ) : ℝ))
        · rw [Set.indicator_of_mem hc']; exact f.norm_coe_le_norm _
        · rw [Set.indicator_of_notMem hc', abs_zero]; exact norm_nonneg f
      · intro q _ hne; rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) hq₀)]
      · intro h'; exact (h' (Finset.mem_univ q₀)).elim
    · push Not at hex
      simp only [hex, not_false_eq_true, Set.indicator_of_notMem, Finset.sum_const_zero, abs_zero, norm_nonneg]
  have hF_seq_memLp : ∀ n, MemLp (F_seq_raw n) 2 (μSimplex (m + (d + 1))) := fun n =>
    MemLp.of_bound (hF_seq_meas n).aestronglyMeasurable ‖f‖ (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs]; exact hF_seq_bd n y)
  let F_seq : ℕ → L2Simplex (m + (d + 1)) := fun n => (hF_seq_memLp n).toLp (F_seq_raw n)
  -- Each `F_seq n` satisfies the block compression bound!
  have hstep_bd : ∀ n : ℕ, ⟪F_seq n, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) (F_seq n)⟫ ≤
      M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖F_seq n‖ ^ 2 := by
    intro n
    let N := n + 1
    let hN : (Fin m → Fin N) → V := fun q =>
      ⟨cutoffL2 d (((gridLevel m N q).val : ℝ) / (N : ℝ)) (sliceL2 (fun j => ((q j).val : ℝ) / (N : ℝ)) : L2Simplex (d + 1)),
        hV_cut _ _⟩
    have hhN_cut : ∀ q, cutoffL2 d (((gridLevel m N q).val : ℝ) / (N : ℝ)) (hN q : L2Simplex (d + 1)) =
        (hN q : L2Simplex (d + 1)) := fun q =>
      congrArg (fun T : L2Simplex (d + 1) →L[ℝ] L2Simplex (d + 1) =>
        T (sliceL2 (fun j => ((q j).val : ℝ) / (N : ℝ)) : L2Simplex (d + 1))) (cutoffL2_mul d (le_refl _))
    refine block_compression_step_le hb hv hc V hV_cut hV_bd N (Nat.succ_pos n) hN hhN_cut (F_seq n) ?_
    have hF_coe : ∀ᵐ y : Fin (m + (d + 1)) → ℝ ∂volume,
        onSimplex (m + (d + 1)) (F_seq n : (Fin (m + (d + 1)) → ℝ) → ℝ) y =
        onSimplex (m + (d + 1)) (F_seq_raw n) y := by
      filter_upwards [(ae_restrict_iff' (simplex_measurableSet (m + (d + 1)))).mp (MemLp.coeFn_toLp (hF_seq_memLp n))] with y hy
      by_cases hm : y ∈ simplex (m + (d + 1))
      · rw [onSimplex, Set.indicator_of_mem hm, hy hm, onSimplex, Set.indicator_of_mem hm]
      · rw [onSimplex, Set.indicator_of_notMem hm, onSimplex, Set.indicator_of_notMem hm]
    have hhN_ae : ∀ q : Fin m → Fin N, ∀ᵐ x : Fin (d + 1) → ℝ ∂volume,
        onSimplex (d + 1) ((hN q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) x =
        (simplex (d + 1)).indicator (fun x =>
          (cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))).indicator (fun _ =>
            f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / (N : ℝ), x))) x) x := fun q => by
      have h1 := (ae_restrict_iff' (simplex_measurableSet (d + 1))).mp
        (cutoffL2_ae_eq d (((gridLevel m N q).val : ℝ) / (N : ℝ)) (sliceL2 (fun j => ((q j).val : ℝ) / (N : ℝ))))
      have hmem_slice : MemLp (fun x : Fin (d + 1) → ℝ =>
          f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / (N : ℝ), x))) 2 (μSimplex (d + 1)) :=
        MemLp.of_bound (hslice_cont (fun j => ((q j).val : ℝ) / (N : ℝ))).measurable.aestronglyMeasurable ‖f‖
          (Eventually.of_forall fun x => f.norm_coe_le_norm _)
      have h2 := (ae_restrict_iff' (simplex_measurableSet (d + 1))).mp (MemLp.coeFn_toLp hmem_slice)
      filter_upwards [h1, h2] with x hx1 hx2
      by_cases hm : x ∈ simplex (d + 1)
      · rw [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hm, hx1 hm]
        by_cases hc' : x ∈ cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))
        · rw [Set.indicator_of_mem hc', Set.indicator_of_mem hc']
          dsimp only [sliceL2]
          exact hx2 hm
        · rw [Set.indicator_of_notMem hc', Set.indicator_of_notMem hc']
      · rw [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
    have hF_pull := (splitMeasEquiv_symm_measurePreserving m (d + 1)).quasiMeasurePreserving.ae hF_coe
    have hhN_pull : ∀ᵐ p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) ∂(volume.prod volume),
        ∀ q : Fin m → Fin N,
          onSimplex (d + 1) ((hN q : L2Simplex (d + 1)) : (Fin (d + 1) → ℝ) → ℝ) p.2 =
          (simplex (d + 1)).indicator (fun x =>
            (cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))).indicator (fun _ =>
              f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / (N : ℝ), x))) x) p.2 := by
      rw [ae_all_iff]; intro q
      exact (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin m → ℝ)))
        (ν := (volume : Measure (Fin (d + 1) → ℝ)))).ae (hhN_ae q)
    have hx_ne0 : ∀ᵐ x : Fin (d + 1) → ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      have hset : {x : Fin (d + 1) → ℝ | ¬ x ≠ 0} = {0} := by ext x; simp
      rw [hset]
      exact measure_singleton (0 : Fin (d + 1) → ℝ)
    have hp2_ne0 : ∀ᵐ p : (Fin m → ℝ) × (Fin (d + 1) → ℝ) ∂(volume.prod volume), p.2 ≠ 0 :=
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure (Fin m → ℝ)))
        (ν := (volume : Measure (Fin (d + 1) → ℝ)))).ae hx_ne0
    filter_upwards [hF_pull, hhN_pull, hp2_ne0] with p hp hq_all hp2_ne
    rw [hp]
    have hrew_raw : F_seq_raw n ((splitMeasEquiv m (d + 1)).symm p) =
        ∑ q : Fin m → Fin N, (gridCube m N q).indicator (fun _ =>
          (cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))).indicator (fun _ =>
            f ((splitMeasEquiv m (d + 1)).symm (fun j => ((q j).val : ℝ) / (N : ℝ), p.2))) p.2) p.1 := by
      dsimp only [F_seq_raw]
      have h1 : (fun j : Fin m => (splitMeasEquiv m (d + 1)).symm p (Fin.castAdd (d + 1) j)) = p.1 := by
        ext j; exact Fin.append_left p.1 p.2 j
      have h2 : (fun i : Fin (d + 1) => (splitMeasEquiv m (d + 1)).symm p (Fin.natAdd m i)) = p.2 := by
        ext i; exact Fin.append_right p.1 p.2 i
      rw [h1, h2]
    by_cases hm : (splitMeasEquiv m (d + 1)).symm p ∈ simplex (m + (d + 1))
    · have hm2 : p.2 ∈ simplex (d + 1) := ⟨fun i => by simpa [splitMeasEquiv, Fin.append_right] using hm.1 (Fin.natAdd m i), by
        have hsum := hm.2
        rw [Fin.sum_univ_add] at hsum
        have h1_nn : 0 ≤ ∑ j : Fin m, (splitMeasEquiv m (d + 1)).symm p (Fin.castAdd (d + 1) j) :=
          Finset.sum_nonneg fun j _ => hm.1 _
        have h2_eq : ∑ i : Fin (d + 1), (splitMeasEquiv m (d + 1)).symm p (Fin.natAdd m i) = ∑ i, p.2 i :=
          Finset.sum_congr rfl fun i _ => Fin.append_right p.1 p.2 i
        linarith⟩
      rw [onSimplex, Set.indicator_of_mem hm, hrew_raw]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [hq_all q, Set.indicator_of_mem hm2]
    · rw [onSimplex, Set.indicator_of_notMem hm]
      symm; refine Finset.sum_eq_zero fun q _ => ?_
      rw [hq_all q]
      by_cases h1 : p.1 ∈ gridCube m N q
      · rw [Set.indicator_of_mem h1]
        by_cases hm2 : p.2 ∈ simplex (d + 1)
        · rw [Set.indicator_of_mem hm2]
          by_cases hc' : p.2 ∈ cutoffSet d (((gridLevel m N q).val : ℝ) / (N : ℝ))
          · exfalso; apply hm
            have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
            refine ⟨fun l => Fin.addCases (fun j => by
              rw [show (splitMeasEquiv m (d + 1)).symm p (Fin.castAdd (d + 1) j) = p.1 j from Fin.append_left _ _ j]
              exact le_trans (div_nonneg (Nat.cast_nonneg _) hN_pos.le) (h1 j (Set.mem_univ j)).1)
              (fun i => by
                rw [show (splitMeasEquiv m (d + 1)).symm p (Fin.natAdd m i) = p.2 i from Fin.append_right _ _ i]
                exact hm2.1 i) l, ?_⟩
            rw [Fin.sum_univ_add]
            have hz_eq : ∑ j : Fin m, (splitMeasEquiv m (d + 1)).symm p (Fin.castAdd (d + 1) j) = ∑ j, p.1 j :=
              Finset.sum_congr rfl fun j _ => Fin.append_left p.1 p.2 j
            have hx_eq : ∑ i : Fin (d + 1), (splitMeasEquiv m (d + 1)).symm p (Fin.natAdd m i) = ∑ i, p.2 i :=
              Finset.sum_congr rfl fun i _ => Fin.append_right p.1 p.2 i
            rw [hz_eq, hx_eq]
            have hsum_z : ∑ j : Fin m, p.1 j ≤ (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) / (N : ℝ) := by
              rw [Finset.sum_div]
              exact Finset.sum_le_sum fun j _ => le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using (h1 j (Set.mem_univ j)).2)
            by_cases hleN : ∑ j : Fin m, ((q j).val + 1) ≤ N
            · have hreal : (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) + ((gridLevel m N q).val : ℝ) = (N : ℝ) := by
                have hnat : (∑ j : Fin m, ((q j).val + 1)) + (N - ∑ j : Fin m, ((q j).val + 1)) = N :=
                  Nat.add_sub_of_le hleN
                exact_mod_cast hnat
              calc (∑ j : Fin m, p.1 j) + (∑ i : Fin (d + 1), p.2 i)
                  ≤ (∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) / (N : ℝ) + ((gridLevel m N q).val : ℝ) / (N : ℝ) :=
                    add_le_add hsum_z hc'
                _ = ((∑ j : Fin m, (((q j).val + 1 : ℕ) : ℝ)) + ((gridLevel m N q).val : ℝ)) / (N : ℝ) := (add_div _ _ _).symm
                _ = (N : ℝ) / (N : ℝ) := by rw [hreal]
                _ = 1 := div_self (ne_of_gt hN_pos)
            · have hgl0 : (gridLevel m N q).val = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hleN)
              have hx0 : ∑ i : Fin (d + 1), p.2 i = 0 := by
                have h1' : ∑ i : Fin (d + 1), p.2 i ≤ 0 := by simpa [cutoffSet, hgl0] using hc'
                exact le_antisymm h1' (Finset.sum_nonneg fun i _ => hm2.1 i)
              have hp20 : p.2 = 0 := by
                ext i
                exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hm2.1 j).mp hx0 i (Finset.mem_univ i)
              exact absurd hp20 hp2_ne
          · rw [Set.indicator_of_notMem hc']
        · rw [Set.indicator_of_notMem hm2]
      · rw [Set.indicator_of_notMem h1]
  -- Step 9: Show `F_seq n → fL2` in `L2Simplex (m + (d + 1))` by Dominated Convergence!
  have hF_tendsto : Tendsto F_seq atTop (nhds fL2) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tendsto : Tendsto (fun n => ‖F_seq n - fL2‖ ^ 2) atTop (nhds 0) := by
      have hrew : ∀ n, ‖F_seq n - fL2‖ ^ 2 = ∫ y, (F_seq_raw n y - f y) ^ 2 ∂μSimplex (m + (d + 1)) := fun n => by
        rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
        rw [← integral_indicator (simplex_measurableSet (m + (d + 1)))]
        refine integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' (simplex_measurableSet (m + (d + 1)))).mp (Lp.coeFn_sub (F_seq n) fL2),
          (ae_restrict_iff' (simplex_measurableSet (m + (d + 1)))).mp (MemLp.coeFn_toLp (hF_seq_memLp n)),
          (ae_restrict_iff' (simplex_measurableSet (m + (d + 1)))).mp
            (BoundedContinuousFunction.coeFn_toLp 2 (μSimplex (m + (d + 1))) ℝ f)] with y h1 h2 h3
        by_cases hm : y ∈ simplex (m + (d + 1))
        · rw [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hm, h1 hm, Pi.sub_apply, h2 hm, h3 hm]
        · rw [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, zero_pow two_ne_zero]
      simp_rw [hrew]
      have hzero_int : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂μSimplex (m + (d + 1)) := by simp
      rw [hzero_int]
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 * ‖f‖) ^ 2)
        (fun n => ((hF_seq_meas n).sub f.continuous.measurable).pow_const 2 |>.aestronglyMeasurable)
        (integrable_const _)
        (fun n => Eventually.of_forall fun y => ?_) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hfy : |f y| ≤ ‖f‖ := Real.norm_eq_abs (f y) ▸ f.norm_coe_le_norm y
        have habs : |F_seq_raw n y - f y| ≤ 2 * ‖f‖ :=
          le_trans (abs_sub _ _) (by linarith [hF_seq_bd n y, hfy])
        nlinarith [sq_abs (F_seq_raw n y - f y), abs_nonneg (F_seq_raw n y - f y), norm_nonneg f]
      · filter_upwards [simplex_ae_interior (m + (d + 1))] with y ⟨hy_pos, hy_sum⟩
        -- On the open simplex, `F_seq_raw n y → f y` by continuity of `f`!
        have hconv : Tendsto (fun n => F_seq_raw n y) atTop (nhds (f y)) := by
          let z : Fin m → ℝ := fun j => y (Fin.castAdd (d + 1) j)
          let x : Fin (d + 1) → ℝ := fun i => y (Fin.natAdd m i)
          have hε : 0 < 1 - ∑ l : Fin (m + (d + 1)), y l := sub_pos.mpr hy_sum
          let qOf : (n : ℕ) → Fin m → Fin (n + 1) := fun n j =>
            ⟨min n ⌊z j * ((n + 1 : ℕ) : ℝ)⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
          have hqOf_mem : ∀ n : ℕ, z ∈ gridCube m (n + 1) (qOf n) := fun n j _ => by
            have hzj_pos : 0 < z j := hy_pos (Fin.castAdd (d + 1) j)
            have hzj_lt1 : z j < 1 := by
              have hle : z j ≤ ∑ l, y l := Finset.single_le_sum (fun l _ => (hy_pos l).le) (Finset.mem_univ _)
              linarith
            have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hfl_lt : ⌊z j * ((n + 1 : ℕ) : ℝ)⌋₊ < n + 1 := by
              rw [Nat.floor_lt (mul_nonneg hzj_pos.le hN_pos.le)]
              nlinarith
            have hmin : (qOf n j).val = ⌊z j * ((n + 1 : ℕ) : ℝ)⌋₊ := Nat.min_eq_right (Nat.le_of_lt_succ hfl_lt)
            dsimp only
            rw [hmin]
            refine ⟨(div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg hzj_pos.le hN_pos.le)),
              (lt_div_iff₀ hN_pos).mpr ?_⟩
            have := Nat.lt_floor_add_one (z j * ((n + 1 : ℕ) : ℝ))
            push_cast at this ⊢; linarith
          have hpt_tendsto : Tendsto (fun n => (splitMeasEquiv m (d + 1)).symm
              (fun j => ((qOf n j).val : ℝ) / ((n + 1 : ℕ) : ℝ), x)) atTop (nhds y) := by
            have hy_eq : (splitMeasEquiv m (d + 1)).symm (z, x) = y := (splitMeasEquiv m (d + 1)).left_inv y
            rw [← hy_eq]
            refine Continuous.tendsto (continuous_pi fun l => Fin.addCases
              (fun j => by simp [splitMeasEquiv, Fin.append_left]; exact (continuous_apply j).comp continuous_fst)
              (fun i => by simp [splitMeasEquiv, Fin.append_right]; exact (continuous_apply i).comp continuous_snd) l)
              (z, x) |>.comp (Tendsto.prodMk_nhds ?_ tendsto_const_nhds)
            rw [tendsto_pi_nhds]; intro j
            refine Metric.tendsto_atTop.mpr fun δ hδ => ?_
            obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
            refine ⟨N₀, fun n hn => ?_⟩
            rw [Real.dist_eq]
            have hmem := hqOf_mem n j (Set.mem_univ j)
            have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hdiff_le : |((qOf n j).val : ℝ) / ((n + 1 : ℕ) : ℝ) - z j| ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
              rw [abs_le]; constructor
              · have : (((qOf n j).val : ℕ) + 1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
                    ((qOf n j).val : ℝ) / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
                  field_simp [ne_of_gt hN_pos]
                linarith [hmem.2]
              · linarith [hmem.1, show (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) by positivity]
            have h1N : 1 / ((n + 1 : ℕ) : ℝ) < δ := by
              rw [div_lt_iff₀ hN_pos]
              have hN₀' : (1 : ℝ) < δ * (N₀ : ℝ) := (div_lt_iff₀ hδ).mp hN₀ |> fun h => by linarith
              have hn' : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 1)
              nlinarith
            linarith
          have hf_tend := (f.continuous.tendsto y).comp hpt_tendsto
          refine hf_tend.congr' ?_
          obtain ⟨N₀, hN₀⟩ := exists_nat_gt (((m : ℝ) + 1) / (1 - ∑ l, y l))
          filter_upwards [eventually_ge_atTop N₀] with n hn
          have hN_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
          have hcut_mem : x ∈ cutoffSet d (((gridLevel m (n + 1) (qOf n)).val : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
            have hsum_q : (∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤
                (∑ j : Fin m, z j) + (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
              rw [Finset.sum_div]
              have hle : ∀ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
                  z j + 1 / ((n + 1 : ℕ) : ℝ) := fun j => by
                have hm := (hqOf_mem n j (Set.mem_univ j)).1
                have heq : (((qOf n j).val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
                    ((qOf n j).val : ℝ) / ((n + 1 : ℕ) : ℝ) + 1 / ((n + 1 : ℕ) : ℝ) := by
                  push_cast; field_simp [ne_of_gt hN_pos]
                linarith
              calc ∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)
                  ≤ ∑ j : Fin m, (z j + 1 / ((n + 1 : ℕ) : ℝ)) := Finset.sum_le_sum fun j _ => hle j
                _ = (∑ j : Fin m, z j) + (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
                    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                    ring
            have hsum_split : (∑ j : Fin m, z j) + (∑ i : Fin (d + 1), x i) = ∑ l : Fin (m + (d + 1)), y l :=
              (Fin.sum_univ_add (a := m) (b := d + 1) (f := y)).symm
            have hm1_lt : ((m : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) < 1 - ∑ l, y l := by
              rw [div_lt_iff₀ hN_pos]
              have h1 := (div_lt_iff₀ hε).mp hN₀
              have hn' : (N₀ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N₀ ≤ n + 1)
              nlinarith
            have hleN_r : (∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) := by
              have h1 : (∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
                have hx_nn : 0 ≤ ∑ i : Fin (d + 1), x i := Finset.sum_nonneg fun i _ => (hy_pos _).le
                have hdiv_le : (m : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
                  div_le_div_of_nonneg_right (by linarith) hN_pos.le
                linarith
              exact (div_le_one hN_pos).mp h1
            have hleN : ∑ j : Fin m, ((qOf n j).val + 1) ≤ n + 1 := by exact_mod_cast hleN_r
            have hsub_r : ((gridLevel m (n + 1) (qOf n)).val : ℝ) =
                ((n + 1 : ℕ) : ℝ) - ∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ) := by
              have hnat : (gridLevel m (n + 1) (qOf n)).val + ∑ j : Fin m, ((qOf n j).val + 1) = n + 1 :=
                Nat.sub_add_cancel hleN
              have hcast : ((gridLevel m (n + 1) (qOf n)).val : ℝ) +
                  ∑ j : Fin m, (((qOf n j).val + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
              linarith
            dsimp only [cutoffSet, mem_ofPred_eq]
            rw [hsub_r, sub_div, div_self (ne_of_gt hN_pos)]
            have hdiv_le : (m : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ ((m : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hN_pos.le
            linarith
          dsimp only [F_seq_raw]
          symm
          rw [Finset.sum_eq_single (qOf n)]
          · rw [Set.indicator_of_mem (hqOf_mem n), Set.indicator_of_mem hcut_mem]; rfl
          · intro q _ hne
            rw [Set.indicator_of_notMem (Set.disjoint_left.mp (gridCube_disjoint hne.symm) (hqOf_mem n))]
          · intro h'; exact (h' (Finset.mem_univ _)).elim
        have hsub0 : Tendsto (fun n => (F_seq_raw n y - f y) ^ 2) atTop (nhds ((f y - f y) ^ 2)) :=
          (hconv.sub tendsto_const_nhds).pow 2
        simpa only [sub_self, zero_pow two_ne_zero] using hsub0
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    dsimp only [Function.comp_apply]
    exact Real.sqrt_sq (norm_nonneg _)
  -- Step 10: Pass `n → ∞` in `⟪F_seq n, A_u (Fin.append v b) (F_seq n)⟫ ≤ M_var (Fin.snoc v c) * ‖F_seq n‖²`!
  have hlhs : Tendsto (fun n => ⟪F_seq n, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) (F_seq n)⟫) atTop
      (nhds ⟪fL2, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) fL2⟫) :=
    hF_tendsto.inner (((A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b)).continuous.tendsto fL2).comp hF_tendsto)
  have hrhs : Tendsto (fun n => M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖F_seq n‖ ^ 2) atTop
      (nhds (M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖fL2‖ ^ 2)) :=
    tendsto_const_nhds.mul ((hF_tendsto.norm).pow 2)
  exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hstep_bd)

/-! ### Section 5: Main Theorems — Block Compression and Transposition Antisymmetry -/

/-- **Block Compression Lemma (Paper III, Lemma "Compression of a block of simplex coordinates"):**
For any nonnegative weight vectors `v : Fin m → ℝ` and `b : Fin (d + 1) → ℝ`,
`M_var (Fin.append v b) ≤ M_var (Fin.snoc v (M_var b))`. -/
theorem block_compression_le {d m : ℕ}
    {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j)
    {b : Fin (d + 1) → ℝ} (hb : ∀ i, 0 ≤ b i) :
    M_var (n := m + d) (Fin.append (m := m) (n := d + 1) v b) ≤ M_var (Fin.snoc (α := fun _ => ℝ) v (M_var b)) := by
  have hvb : ∀ l : Fin (m + (d + 1)), 0 ≤ Fin.append (m := m) (n := d + 1) v b l := fun l =>
    Fin.addCases (fun j => by rw [Fin.append_left]; exact hv j)
      (fun i => by rw [Fin.append_right]; exact hb i) l
  -- Prove for every `c > M_var b` first, then send `c ↓ M_var b` via `abs_M_var_sub_le`
  suffices hpos : ∀ ε : ℝ, 0 < ε →
      M_var (n := m + d) (Fin.append (m := m) (n := d + 1) v b) ≤ M_var (Fin.snoc (α := fun _ => ℝ) v (M_var b + ε)) by
    by_contra hlt; push Not at hlt
    let ε : ℝ := (M_var (n := m + d) (Fin.append (m := m) (n := d + 1) v b) - M_var (Fin.snoc (α := fun _ => ℝ) v (M_var b))) / 2
    have hε : 0 < ε := by dsimp only [ε]; linarith
    have h1 := hpos ε hε
    have hsnoc1 : ∀ j : Fin (m + 1), 0 ≤ Fin.snoc (α := fun _ => ℝ) v (M_var b + ε) j :=
      fun j => Fin.lastCases (by rw [Fin.snoc_last]; linarith [M_var_nonneg b]) (fun i => by simpa using hv i) j
    have hsnoc2 : ∀ j : Fin (m + 1), 0 ≤ Fin.snoc (α := fun _ => ℝ) v (M_var b) j :=
      fun j => Fin.lastCases (by simpa using M_var_nonneg b) (fun i => by simpa using hv i) j
    have hdiff := abs_M_var_sub_le hsnoc1 hsnoc2
    have hsum_diff : ∑ j : Fin (m + 1),
        |Fin.snoc (α := fun _ => ℝ) v (M_var b + ε) j - Fin.snoc (α := fun _ => ℝ) v (M_var b) j| = ε := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, sub_self, abs_zero, Finset.sum_const_zero, zero_add]
      rw [show M_var b + ε - M_var b = ε by ring, abs_of_pos hε]
    rw [hsum_diff] at hdiff
    have := (abs_le.mp hdiff).2
    dsimp only [ε] at this
    linarith
  intro ε hε
  let c : ℝ := M_var b + ε
  have hc : 0 < c := add_pos_of_nonneg_of_pos (M_var_nonneg b) hε
  have hV_bd : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ x : (⊤ : Submodule ℝ (L2Simplex (d + 1))),
      ⟪cutoffL2 d r (x : L2Simplex (d + 1)), A_u b (cutoffL2 d r (x : L2Simplex (d + 1)))⟫ ≤
        c * r * ‖cutoffL2 d r (x : L2Simplex (d + 1))‖ ^ 2 := fun r hr0 hr1 x => by
    have h1 := inner_A_u_cutoffL2_le hb hr0 hr1 x
    have h2 : M_var b * r * ‖cutoffL2 d r (x : L2Simplex (d + 1))‖ ^ 2 ≤
        c * r * ‖cutoffL2 d r (x : L2Simplex (d + 1))‖ ^ 2 := by
      have hmc : M_var b ≤ c := by dsimp only [c]; linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmc hr0) (sq_nonneg _)
    exact le_trans h1 h2
  have _ : CompleteSpace (⊤ : Submodule ℝ (L2Simplex (d + 1))) :=
    isClosed_univ.completeSpace_coe
  refine M_var_le_of_bound hvb (M_var_nonneg _) fun F => ?_
  -- Density of `BoundedContinuousFunction.toLp` in `L2Simplex (m + (d + 1))`
  let S : Set (L2Simplex (m + (d + 1))) :=
    {G | ⟪G, A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b) G⟫ ≤ M_var (Fin.snoc (α := fun _ => ℝ) v c) * ‖G‖ ^ 2}
  have hS_closed : IsClosed S :=
    isClosed_le (continuous_id.inner (A_u (n := m + d) (Fin.append (m := m) (n := d + 1) v b)).continuous)
      (continuous_const.mul (continuous_norm.pow 2))
  have hdense := BoundedContinuousFunction.toLp_denseRange ℝ (μSimplex (m + (d + 1))) ℝ
    (p := 2) ENNReal.ofNat_ne_top
  have hsub : Set.range (BoundedContinuousFunction.toLp (α := Fin (m + (d + 1)) → ℝ) 2
      (μSimplex (m + (d + 1))) ℝ) ⊆ S := by
    rintro _ ⟨f, rfl⟩
    exact block_compression_bddCont_le hb hv hc ⊤ (fun _ _ => trivial) hV_bd f (fun _ => trivial)
  have huniv : S = Set.univ := by
    rw [← Set.univ_subset_iff, ← hdense.closure_eq]
    exact closure_minimal hsub hS_closed
  have hmem : F ∈ S := by rw [huniv]; trivial
  exact hmem

/-- **Transposition Antisymmetry Norm Bound (Paper III, Proposition "The exact norm on a
transposition-antisymmetric subspace"):**
For any `m : ℕ` (dimension `k = m + 2 ≥ 2`), any two distinct coordinates `i ≠ j`, and any
`F ∈ L²(Δ_{m+2})` antisymmetric under exchanging `i` and `j` (`permL2 (Equiv.swap i j) F = -F`),
`⟪F, A_u (fun _ => 1) F⟫ ≤ M_{m+1} * ‖F‖²`. -/
theorem transposition_antisymmetric_norm_le {m : ℕ} {i j : Fin (m + 2)} (hij : i ≠ j)
    {F : L2Simplex (m + 2)} (hF : permL2 (Equiv.swap i j) F = -F) :
    ⟪F, A_u (fun _ : Fin (m + 2) => (1 : ℝ)) F⟫ ≤
      M_var (fun _ : Fin (m + 1) => (1 : ℝ)) * ‖F‖ ^ 2 := by
  -- First prove for the last two coordinates `a := Fin.natAdd m 0`, `b := Fin.natAdd m 1`
  have hlast_case : ∀ G : L2Simplex (m + 2),
      permL2 (Equiv.swap (Fin.natAdd m (0 : Fin 2)) (Fin.natAdd m (1 : Fin 2))) G = -G →
      ⟪G, A_u (fun _ : Fin (m + 2) => (1 : ℝ)) G⟫ ≤
        M_var (fun _ : Fin (m + 1) => (1 : ℝ)) * ‖G‖ ^ 2 := by
    intro G hG
    let τm : Equiv.Perm (Fin (m + 2)) := Equiv.swap (Fin.natAdd m (0 : Fin 2)) (Fin.natAdd m (1 : Fin 2))
    have _ : CompleteSpace odd2DSubspace := odd2DSubspace_isClosed.completeSpace_coe
    have hV_bd : ∀ (r : ℝ), 0 ≤ r → r ≤ 1 → ∀ x : odd2DSubspace,
        ⟪cutoffL2 1 r (x : L2Simplex 2), A_u (fun _ : Fin 2 => (1 : ℝ)) (cutoffL2 1 r (x : L2Simplex 2))⟫ ≤
          1 * r * ‖cutoffL2 1 r (x : L2Simplex 2)‖ ^ 2 :=
      fun r hr0 hr1 x => inner_A_u_odd2D_cutoffL2_le hr0 hr1 x.2
    -- Weight equality `Fin.append (fun _ => 1) (fun _ => 1) = fun _ => 1` and `Fin.snoc (fun _ => 1) 1 = fun _ => 1`
    have happ : Fin.append (fun _ : Fin m => (1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) = fun _ => 1 := by
      ext l; refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) l
    have hsnoc : Fin.snoc (α := fun _ => ℝ) (fun _ : Fin m => (1 : ℝ)) (1 : ℝ) = fun _ => 1 := by
      ext l; refine Fin.lastCases (by simp) (fun _ => by simp) l
    -- Density: approximate `G` by `f ∈ BoundedContinuousFunction`, then antisymmetrize `(f - f ∘ τm) / 2`!
    have hdense := BoundedContinuousFunction.toLp_denseRange ℝ (μSimplex (m + 2)) ℝ
      (p := 2) ENNReal.ofNat_ne_top
    let S : Set (L2Simplex (m + 2)) :=
      {H | ⟪H, A_u (fun _ : Fin (m + 2) => (1 : ℝ)) H⟫ ≤ M_var (fun _ : Fin (m + 1) => (1 : ℝ)) * ‖H‖ ^ 2}
    have hS_closed : IsClosed S :=
      isClosed_le (continuous_id.inner (A_u _).continuous) (continuous_const.mul (continuous_norm.pow 2))
    suffices hG_in_cl : G ∈ closure S by
      change G ∈ S; rwa [← hS_closed.closure_eq]
    rw [Metric.mem_closure_iff]
    intro δ hδ
    obtain ⟨f, hf_dist⟩ := Metric.denseRange_iff.mp hdense G δ hδ
    let f_odd : (Fin (m + 2) → ℝ) →ᵇ ℝ :=
      (1 / 2 : ℝ) • (f - f.compContinuous ⟨fun y => y ∘ τm, continuous_pi fun l => continuous_apply (τm l)⟩)
    let G_odd : L2Simplex (m + 2) := BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f_odd
    have hG_odd_eq : G_odd = (1 / 2 : ℝ) • (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f -
        permL2 τm (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f)) := by
      apply Lp.ext
      filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 (μSimplex (m + 2)) ℝ f_odd,
        Lp.coeFn_smul (1 / 2 : ℝ) (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f -
          permL2 τm (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f)),
        Lp.coeFn_sub (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f)
          (permL2 τm (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f)),
        BoundedContinuousFunction.coeFn_toLp 2 (μSimplex (m + 2)) ℝ f,
        permL2_ae_eq τm (BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f),
        (permL2_measurePreserving τm).quasiMeasurePreserving.ae
          (BoundedContinuousFunction.coeFn_toLp 2 (μSimplex (m + 2)) ℝ f)] with y h1 h2 h3 h4 h5 h6
      rw [h1, h2, Pi.smul_apply, h3, Pi.sub_apply, h4, h5, h6]
      simp [f_odd, smul_eq_mul]
    have hG_odd_in_S : G_odd ∈ S := by
      have h1 := block_compression_bddCont_le (d := 1) (m := m)
        (b := fun _ => 1) (fun _ => zero_le_one) (v := fun _ => 1) (fun _ => zero_le_one)
        (c := 1) zero_lt_one odd2DSubspace (fun r x => odd2DSubspace_cutoff_inv r x.2) hV_bd f_odd ?_
      · rw [happ, hsnoc] at h1; exact h1
      · intro z
        simp only [odd2DSubspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, mem_ofPred_eq]
        apply Lp.ext
        let τ2 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
        have hmem_z : MemLp (fun x : Fin 2 → ℝ => f_odd ((splitMeasEquiv m 2).symm (z, x))) 2 (μSimplex 2) :=
          MemLp.of_bound (f_odd.continuous.comp (continuous_pi fun l =>
            Fin.addCases (fun j => by
              have h1 : (fun x : Fin 2 → ℝ => (splitMeasEquiv m 2).symm (z, x) (Fin.castAdd 2 j)) = fun _ => z j := by
                ext x; exact Fin.append_left z x j
              rw [h1]; exact continuous_const)
              (fun i => by
                have h1 : (fun x : Fin 2 → ℝ => (splitMeasEquiv m 2).symm (z, x) (Fin.natAdd m i)) = fun x => x i := by
                  ext x; exact Fin.append_right z x i
                rw [h1]; exact continuous_apply i) l)).measurable.aestronglyMeasurable
            ‖f_odd‖ (Eventually.of_forall fun x => f_odd.norm_coe_le_norm _)
        filter_upwards [permL2_ae_eq τ2 (hmem_z.toLp _),
          (permL2_measurePreserving τ2).quasiMeasurePreserving.ae (MemLp.coeFn_toLp hmem_z),
          Lp.coeFn_neg (hmem_z.toLp _), MemLp.coeFn_toLp hmem_z] with x h1 h2 h3 h4
        rw [h1, h2, h3, Pi.neg_apply, h4]
        have hcomp_eq : (splitMeasEquiv m 2).symm (z, x ∘ τ2) = (splitMeasEquiv m 2).symm (z, x) ∘ τm := by
          ext l; refine Fin.addCases (fun k => ?_) (fun i => ?_) l
          · have hne0 : Fin.castAdd 2 k ≠ Fin.natAdd m (0 : Fin 2) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne1 : Fin.castAdd 2 k ≠ Fin.natAdd m (1 : Fin 2) := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            change Fin.append z (x ∘ τ2) (Fin.castAdd 2 k) = Fin.append z x (τm (Fin.castAdd 2 k))
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Fin.append_left, Fin.append_left]
          · fin_cases i
            · change Fin.append z (x ∘ τ2) (Fin.natAdd m 0) = Fin.append z x (τm (Fin.natAdd m 0))
              simp [τ2, τm, Fin.append_right]
            · change Fin.append z (x ∘ τ2) (Fin.natAdd m 1) = Fin.append z x (τm (Fin.natAdd m 1))
              simp [τ2, τm, Fin.append_right]
        rw [hcomp_eq]
        have hinv : ((splitMeasEquiv m 2).symm (z, x) ∘ τm) ∘ τm = (splitMeasEquiv m 2).symm (z, x) := by
          ext l; simp [τm]
        simp only [f_odd, smul_apply, sub_apply,
          BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, smul_eq_mul, hinv]
        ring
    refine ⟨G_odd, hG_odd_in_S, ?_⟩
    rw [dist_eq_norm]
    let fL2 := BoundedContinuousFunction.toLp 2 (μSimplex (m + 2)) ℝ f
    have hG_decomp : G = (1 / 2 : ℝ) • (G - permL2 τm G) := by
      rw [hG, sub_neg_eq_add, ← two_smul ℝ G, smul_smul]; norm_num
    have hdiff : G_odd - G = (1 / 2 : ℝ) • ((fL2 - G) - permL2 τm (fL2 - G)) := by
      rw [hG_odd_eq, permL2_sub]
      conv_lhs => rw [hG_decomp]
      rw [← smul_sub]
      congr 1; abel
    rw [norm_sub_rev, hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(fL2 - G) - permL2 τm (fL2 - G)‖
        ≤ (1 / 2 : ℝ) * (‖fL2 - G‖ + ‖permL2 τm (fL2 - G)‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      _ = (1 / 2 : ℝ) * (‖fL2 - G‖ + ‖fL2 - G‖) := by rw [permL2_norm]
      _ = ‖fL2 - G‖ := by ring
      _ < δ := by rwa [dist_eq_norm, norm_sub_rev] at hf_dist
  -- Reduce arbitrary distinct `(i, j)` to `(Fin.natAdd m 0, Fin.natAdd m 1)` via a permutation `σ`!
  let a : Fin (m + 2) := Fin.natAdd m (0 : Fin 2)
  let b' : Fin (m + 2) := Fin.natAdd m (1 : Fin 2)
  have hab : a ≠ b' := by intro h; have := congrArg Fin.val h; simp [a, b'] at this
  -- Build a permutation `σ` sending `a ↦ i` and `b' ↦ j`
  let σ₁ : Equiv.Perm (Fin (m + 2)) := Equiv.swap a i
  let σ₂ : Equiv.Perm (Fin (m + 2)) := Equiv.swap (σ₁ b') j
  let σ : Equiv.Perm (Fin (m + 2)) := σ₂ * σ₁
  have hσa : σ a = i := by
    change σ₂ (σ₁ a) = i
    have h1 : σ₁ a = i := Equiv.swap_apply_left a i
    rw [h1]
    have hne1 : i ≠ σ₁ b' := by
      intro heq; rw [← h1] at heq; exact hab (σ₁.injective heq)
    exact Equiv.swap_apply_of_ne_of_ne hne1 hij
  have hσb : σ b' = j := by
    change σ₂ (σ₁ b') = j
    exact Equiv.swap_apply_left (σ₁ b') j
  have hconj : σ * Equiv.swap a b' * σ⁻¹ = Equiv.swap i j := by
    ext x
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    by_cases hx1 : x = i
    · subst hx1; rw [← hσa, Equiv.symm_apply_apply, Equiv.swap_apply_left, hσb, Equiv.swap_apply_left]
    · by_cases hx2 : x = j
      · subst hx2; rw [← hσb, Equiv.symm_apply_apply, Equiv.swap_apply_right, hσa, Equiv.swap_apply_right]
      · have hne_a : σ.symm x ≠ a := fun h => hx1 (by rw [← hσa, ← h, Equiv.apply_symm_apply])
        have hne_b : σ.symm x ≠ b' := fun h => hx2 (by rw [← hσb, ← h, Equiv.apply_symm_apply])
        rw [Equiv.swap_apply_of_ne_of_ne hne_a hne_b, Equiv.apply_symm_apply,
          Equiv.swap_apply_of_ne_of_ne hx1 hx2]
  -- Let `G := permL2 σ⁻¹ F`; show `permL2 (swap a b') G = -G`
  let G : L2Simplex (m + 2) := permL2 σ⁻¹ F
  have hG_odd : permL2 (Equiv.swap a b') G = -G := by
    dsimp only [G]
    rw [permL2_mul]
    have hcomm : Equiv.swap a b' * σ⁻¹ = σ⁻¹ * Equiv.swap i j := by
      rw [← hconj]; group
    rw [hcomm, ← permL2_mul, hF, permL2_neg]
  have hleG := hlast_case G hG_odd
  -- Compare `⟪G, A_u 1 G⟫ = ⟪F, A_u 1 F⟫` and `‖G‖ = ‖F‖`!
  have hinner_eq : ⟪G, A_u (fun _ : Fin (m + 2) => (1 : ℝ)) G⟫ =
      ⟪F, A_u (fun _ : Fin (m + 2) => (1 : ℝ)) F⟫ := by
    rw [inner_A_u_self, inner_A_u_self]
    simp only [one_mul]
    refine Fintype.sum_equiv (σ⁻¹).symm _ _ fun q => ?_
    exact J_func_permL2 q σ⁻¹ F
  rw [hinner_eq, permL2_norm] at hleG
  exact hleG

/-- **Full Permutation Symmetry Above `M_{k-1}` (Paper III, Transposition Antisymmetry Corollary):**
Every eigenfunction `F ∈ L²(Δ_{m+2})` of the unweighted operator `A_{m+2}` with eigenvalue
`lam > M_{m+1}` is invariant under every coordinate permutation `σ ∈ S_{m+2}`. -/
theorem eigenspace_above_Mk_prev_symmetric {m : ℕ} {lam : ℝ}
    (hlam : M_var (fun _ : Fin (m + 1) => (1 : ℝ)) < lam)
    {F : L2Simplex (m + 2)}
    (hF_eig : A_u (fun _ : Fin (m + 2) => (1 : ℝ)) F = lam • F)
    (σ : Equiv.Perm (Fin (m + 2))) :
    permL2 σ F = F := by
  have hperm_comm_A : ∀ (ρ : Equiv.Perm (Fin (m + 2))) (H : L2Simplex (m + 2)),
      A_u (fun _ : Fin (m + 2) => (1 : ℝ)) (permL2 ρ H) =
      permL2 ρ (A_u (fun _ : Fin (m + 2) => (1 : ℝ)) H) := by
    intro ρ H
    have hquad : ∀ X : L2Simplex (m + 2),
        ⟪permL2 ρ X, A_u (fun _ => 1) (permL2 ρ X)⟫ = ⟪X, A_u (fun _ => 1) X⟫ := fun X => by
      rw [inner_A_u_self, inner_A_u_self]
      simp only [one_mul]
      exact Fintype.sum_equiv ρ.symm _ _ fun q => J_func_permL2 q ρ X
    have hpol : ∀ X Y : L2Simplex (m + 2),
        ⟪permL2 ρ X, A_u (fun _ => 1) (permL2 ρ Y)⟫ = ⟪X, A_u (fun _ => 1) Y⟫ := fun X Y => by
      have hp1 := hquad (X + Y)
      have hp2 := hquad (X - Y)
      rw [permL2_add, map_add, inner_add_left, inner_add_right, inner_add_right,
        map_add, inner_add_left, inner_add_right, inner_add_right] at hp1
      rw [permL2_sub, map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hp2
      have hs1 : ⟪permL2 ρ Y, A_u (fun _ => 1) (permL2 ρ X)⟫ = ⟪permL2 ρ X, A_u (fun _ => 1) (permL2 ρ Y)⟫ :=
        (real_inner_comm (A_u (fun _ => 1) (permL2 ρ X)) (permL2 ρ Y)).trans
          (A_u_isSymmetric (fun _ => 1) (permL2 ρ X) (permL2 ρ Y))
      have hs2 : ⟪Y, A_u (fun _ => 1) X⟫ = ⟪X, A_u (fun _ => 1) Y⟫ :=
        (real_inner_comm (A_u (fun _ => 1) X) Y).trans (A_u_isSymmetric (fun _ => 1) X Y)
      linarith
    have hinner_iso : ∀ X Y : L2Simplex (m + 2), ⟪permL2 ρ X, permL2 ρ Y⟫ = ⟪X, Y⟫ := fun X Y => by
      have hp1 := permL2_norm ρ (X + Y)
      have hp2 := permL2_norm ρ (X - Y)
      have hs1 : ‖permL2 ρ (X + Y)‖ ^ 2 = ‖X + Y‖ ^ 2 := by rw [hp1]
      have hs2 : ‖permL2 ρ (X - Y)‖ ^ 2 = ‖X - Y‖ ^ 2 := by rw [hp2]
      rw [permL2_add, norm_add_sq_real, norm_add_sq_real, permL2_norm, permL2_norm] at hs1
      rw [permL2_sub, norm_sub_sq_real, norm_sub_sq_real, permL2_norm, permL2_norm] at hs2
      linarith
    apply ext_inner_left ℝ; intro Z
    have hZ : Z = permL2 ρ (permL2 ρ.symm Z) := by
      rw [permL2_mul, ← Equiv.Perm.inv_def, mul_inv_cancel, permL2_one]
    conv_lhs => rw [hZ]
    conv_rhs => rw [hZ]
    rw [hpol, hinner_iso]
  -- Prove `permL2 (Equiv.swap i j) F = F` for every transposition
  have hswap_fix : ∀ i j : Fin (m + 2), permL2 (Equiv.swap i j) F = F := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [Equiv.swap_self]
      change permL2 (1 : Equiv.Perm (Fin (m + 2))) F = F
      exact permL2_one F
    · let F_odd : L2Simplex (m + 2) := F - permL2 (Equiv.swap i j) F
      have hodd : permL2 (Equiv.swap i j) F_odd = -F_odd := by
        dsimp only [F_odd]
        rw [permL2_sub, permL2_mul, Equiv.swap_mul_self, permL2_one, neg_sub]
      have heig_odd : A_u (fun _ => 1) F_odd = lam • F_odd := by
        dsimp only [F_odd]
        rw [map_sub, hperm_comm_A, hF_eig, permL2_smul, smul_sub]
      have hle := transposition_antisymmetric_norm_le hij hodd
      rw [heig_odd, real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
      have hnorm0 : ‖F_odd‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖F_odd‖]
      have hF_odd0 : F_odd = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      exact (sub_eq_zero.mp hF_odd0).symm
  -- Induct on `σ` as a product of transpositions!
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact permL2_one F
  | swap_mul f x y hxy ih =>
    rw [← permL2_mul, ih, hswap_fix x y]

end MaynardTaoAnalytic
