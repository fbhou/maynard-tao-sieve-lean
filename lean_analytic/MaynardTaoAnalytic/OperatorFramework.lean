module

public import MaynardTaoAnalytic.ContinuousMainTheorems
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-!
# Hilbert-Space Operator Framework for the Maynard–Tao Sieve (Phase B, Module 1)

This module constructs the genuine Hilbert space `L2Simplex k := Lp ℝ 2 (volume.restrict (simplex k))`,
the bounded positive semidefinite self-adjoint operators `A_op i` and `A_u u`, the variational norm
`M_var u := ‖A_u u‖`, and proves:
1. Compactness and finite positive measure of `simplex k`, and `SeparableSpace (L2Simplex k)`.
2. Sequential weak compactness of closed balls in any separable real Hilbert space
   (`hilbert_weak_seq_compact`) via Banach–Alaoglu (`WeakDual.isSeqCompact_closedBall`)
   and Fréchet–Riesz (`InnerProductSpace.toDual`), plus weak preservation of a.e. nonnegativity.
3. Exact bridge between `L2Simplex k` and the Phase A Bochner functionals `I_func`, `T_op`, `J_func`.
4. Boundedness (`‖A_op i‖ ≤ 1`), symmetry (`(A_op i).IsSymmetric`), positivity preservation,
   and Rayleigh quotient characterization `M_var u = ⨆ f ≠ 0, (∑ u_i J_i(f)) / ‖f‖²`.
5. Basic properties of `M_var`: monotonicity, positive homogeneity, subadditivity, permutation
   invariance, 1D exact value `M_var u = u 0`, and thin-collar support invariance
   `M_var (Fin.snoc u 0) = M_var u` (Paper I Lemma 2.1(d)).
6. Strong continuity of `L²`-isometric dilations `D_z g → g` as `z → 0⁺`, upgrading Phase A's
   logarithmic dilation theorem to the **unconditional Step 1** (`step1_maximizer_implies_strict_dim_mono`):
   existence of a maximizer at dimension `r` strictly implies `M_var (Fin.snoc u b) > M_var u`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace BoundedContinuousFunction Pointwise

/-- The Lebesgue measure restricted to the closed standard `k`-simplex `Δ_k`. -/
noncomputable abbrev μSimplex (k : ℕ) : Measure (Fin k → ℝ) :=
  volume.restrict (simplex k)

/-- The unit cube `[0, 1]^k ⊂ ℝ^k`. -/
def unitCube (k : ℕ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)

lemma simplex_subset_unitCube (k : ℕ) : simplex k ⊆ unitCube k := by
  intro t ht i _
  refine ⟨ht.1 i, ?_⟩
  exact le_trans (Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)) ht.2

lemma unitCube_isCompact (k : ℕ) : IsCompact (unitCube k) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

lemma simplex_isCompact (k : ℕ) : IsCompact (simplex k) :=
  (unitCube_isCompact k).of_isClosed_subset (simplex_isClosed k) (simplex_subset_unitCube k)

lemma volume_unitCube (k : ℕ) : volume (unitCube k) = 1 := by
  change Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
    (Set.pi Set.univ (fun _ => Icc (0 : ℝ) 1)) = 1
  rw [Measure.pi_pi]
  simp

lemma volume_simplex_lt_top (k : ℕ) : volume (simplex k) < ∞ := by
  calc volume (simplex k) ≤ volume (unitCube k) := measure_mono (simplex_subset_unitCube k)
    _ = 1 := volume_unitCube k
    _ < ∞ := ENNReal.one_lt_top

lemma volume_simplex_pos (k : ℕ) : 0 < volume (simplex k) := by
  let c : ℝ := 1 / ((k : ℝ) + 1)
  have hc_pos : 0 < c := by positivity
  have hsub : Set.pi Set.univ (fun _ : Fin k => Icc (0 : ℝ) c) ⊆ simplex k := by
    intro t ht
    refine ⟨fun i => (ht i (Set.mem_univ i)).1, ?_⟩
    calc ∑ i : Fin k, t i ≤ ∑ _i : Fin k, c :=
          Finset.sum_le_sum fun i _ => (ht i (Set.mem_univ i)).2
      _ = (k : ℝ) * c := by simp
      _ ≤ 1 := by
          simp only [c]
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
  have hbox_pos : 0 < volume (Set.pi Set.univ (fun _ : Fin k => Icc (0 : ℝ) c)) := by
    change 0 < Measure.pi (fun _ : Fin k => (volume : Measure ℝ))
      (Set.pi Set.univ (fun _ : Fin k => Icc (0 : ℝ) c))
    rw [Measure.pi_pi]
    simp only [Real.volume_Icc, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr hc_pos) k
  exact lt_of_lt_of_le hbox_pos (measure_mono hsub)

instance isFiniteMeasure_μSimplex (k : ℕ) : IsFiniteMeasure (μSimplex k) :=
  ⟨by simp [μSimplex, volume_simplex_lt_top k]⟩

lemma measurePreserving_restrict_preimage {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {s : Set β} (hs : MeasurableSet s) :
    MeasurePreserving f (μ.restrict (f ⁻¹' s)) (ν.restrict s) := by
  refine ⟨hf.measurable, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply hf.measurable ht, Measure.restrict_apply (ht.preimage hf.measurable),
    Measure.restrict_apply ht, ← Set.preimage_inter, ← hf.measure_preimage (ht.inter hs).nullMeasurableSet]

lemma quasiMeasurePreserving_smul_real {r : ℕ} {c : ℝ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun v : Fin r → ℝ => c • v) volume volume := by
  refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  rw [Measure.map_apply (by fun_prop) hs]
  have hpre : (fun v : Fin r → ℝ => c • v) ⁻¹' s = c⁻¹ • s := by
    ext v; rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc), inv_inv]
  rw [hpre, Measure.addHaar_smul, h0, mul_zero]

/-- The real Hilbert space `L²(Δ_k)`. -/
noncomputable abbrev L2Simplex (k : ℕ) := Lp ℝ 2 (μSimplex k)

/-- Coordinatewise clamping map `ℝ^k → [0, 1]^k`, which is the identity on `Δ_k`. -/
def clampToCube (k : ℕ) (x : Fin k → ℝ) : unitCube k :=
  ⟨fun i => max 0 (min 1 (x i)), fun _i _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

lemma clampToCube_continuous (k : ℕ) : Continuous (clampToCube k) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  exact continuous_const.max (continuous_const.min (continuous_apply i))

lemma clampToCube_eq_self {k : ℕ} {x : Fin k → ℝ} (hx : x ∈ simplex k) :
    (clampToCube k x).1 = x := by
  ext i
  have hcube := simplex_subset_unitCube k hx i (Set.mem_univ i)
  simp only [clampToCube, min_eq_right hcube.2, max_eq_right hcube.1]

/-- `L²(Δ_k)` is separable, proved via the dense continuous image of `C([0,1]^k, ℝ)`. -/
instance separableSpace_L2Simplex (k : ℕ) : SeparableSpace (L2Simplex k) := by
  have : CompactSpace (unitCube k) := isCompact_iff_compactSpace.mp (unitCube_isCompact k)
  let compMap : C(unitCube k, ℝ) → ((Fin k → ℝ) →ᵇ ℝ) := fun φ =>
    BoundedContinuousFunction.mkOfBound
      (φ.comp ⟨clampToCube k, clampToCube_continuous k⟩)
      (2 * ‖φ‖)
      (fun x y => by
        calc dist (φ (clampToCube k x)) (φ (clampToCube k y))
            ≤ dist (φ (clampToCube k x)) 0 + dist (φ (clampToCube k y)) 0 := dist_triangle_right _ _ _
          _ = ‖φ (clampToCube k x)‖ + ‖φ (clampToCube k y)‖ := by simp [dist_zero_right]
          _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (ContinuousMap.norm_coe_le_norm φ _) (ContinuousMap.norm_coe_le_norm φ _)
          _ = 2 * ‖φ‖ := by ring)
  have hcomp_cont : Continuous compMap := by
    rw [Metric.continuous_iff]
    intro φ ε hε
    refine ⟨ε, hε, fun ψ hψ => ?_⟩
    exact lt_of_le_of_lt ((BoundedContinuousFunction.dist_le dist_nonneg).mpr fun x =>
      ContinuousMap.dist_apply_le_dist (clampToCube k x)) hψ
  let ι : C(unitCube k, ℝ) → L2Simplex k :=
    (BoundedContinuousFunction.toLp 2 (μSimplex k) ℝ) ∘ compMap
  have hι_cont : Continuous ι :=
    (BoundedContinuousFunction.toLp 2 (μSimplex k) ℝ).continuous.comp hcomp_cont
  have hι_dense : DenseRange ι := by
    have hdense := BoundedContinuousFunction.toLp_denseRange ℝ (μSimplex k) ℝ (p := 2) ENNReal.ofNat_ne_top
    refine hdense.mono ?_
    rintro _ ⟨g, rfl⟩
    let φ : C(unitCube k, ℝ) := ⟨fun y => g y.1, g.continuous.comp continuous_subtype_val⟩
    refine ⟨φ, ?_⟩
    change BoundedContinuousFunction.toLp 2 (μSimplex k) ℝ (compMap φ) =
      BoundedContinuousFunction.toLp 2 (μSimplex k) ℝ g
    apply Lp.ext
    filter_upwards [BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μSimplex k) (𝕜 := ℝ) (compMap φ),
      BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μSimplex k) (𝕜 := ℝ) g,
      ae_restrict_mem (simplex_measurableSet k)] with x hx1 hx2 hxs
    rw [hx1, hx2]
    change g (clampToCube k x).1 = g x
    rw [clampToCube_eq_self hxs]
  exact hι_dense.separableSpace hι_cont

/-! ### Sequential Weak Compactness in Separable Real Hilbert Spaces -/

/-- **Sequential Weak Compactness of Closed Balls in Separable Real Hilbert Spaces:**
Every bounded sequence in a separable real Hilbert space has a weakly convergent subsequence
whose weak limit satisfies the same norm bound. -/
theorem hilbert_weak_seq_compact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SeparableSpace E] {f : ℕ → E} {C : ℝ} (hC : ∀ n, ‖f n‖ ≤ C) :
    ∃ (g : E) (φ : ℕ → ℕ), StrictMono φ ∧ ‖g‖ ≤ C ∧
      ∀ ψ : E, Tendsto (fun n => ⟪f (φ n), ψ⟫) atTop (𝓝 ⟪g, ψ⟫) := by
  let S : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ E) C
  have hseq : IsSeqCompact S := WeakDual.isSeqCompact_closedBall (𝕜 := ℝ) (E := E) 0 C
  let u : ℕ → WeakDual ℝ E := fun n => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ E (f n))
  have huS : ∀ n, u n ∈ S := fun n => by
    simp only [S, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, u]
    change ‖InnerProductSpace.toDual ℝ E (f n)‖ ≤ C
    rw [LinearIsometryEquiv.norm_map]
    exact hC n
  obtain ⟨L, hLS, φ, hφ_mono, hφ_lim⟩ := hseq huS
  let g : E := (InnerProductSpace.toDual ℝ E).symm (WeakDual.toStrongDual L)
  have hg_norm : ‖g‖ ≤ C := by
    have hL : ‖WeakDual.toStrongDual L‖ ≤ C := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hLS
    simpa [g, LinearIsometryEquiv.norm_map] using hL
  refine ⟨g, φ, hφ_mono, hg_norm, fun ψ => ?_⟩
  have heval := (WeakDual.eval_continuous (𝕜 := ℝ) (E := E) ψ).continuousAt.tendsto.comp hφ_lim
  have hLg : L ψ = ⟪g, ψ⟫ := by
    simp [g]
  simpa only [Function.comp_def, u, hLg, StrongDual.toWeakDual_apply,
    InnerProductSpace.toDual_apply_apply] using heval

/-- Constant `1` function in `L²(Δ_k)`. -/
noncomputable def oneL2 (k : ℕ) : L2Simplex k :=
  indicatorConstLp 2 (simplex_measurableSet k) (by simp [μSimplex, ne_of_lt (volume_simplex_lt_top k)]) (1 : ℝ)

lemma oneL2_ae_eq (k : ℕ) : (oneL2 k : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] fun _ => (1 : ℝ) := by
  have hcoe : (oneL2 k : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] (simplex k).indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  filter_upwards [hcoe, ae_restrict_mem (simplex_measurableSet k)] with x hx hxs
  rw [hx, Set.indicator_of_mem hxs]

lemma oneL2_ne_zero (k : ℕ) : oneL2 k ≠ 0 := by
  intro h0
  have hnorm : ‖oneL2 k‖ ^ 2 = 0 := by rw [h0]; simp
  have hpos : 0 < ‖oneL2 k‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have heq : (fun a : Fin k → ℝ => ⟪(oneL2 k : (Fin k → ℝ) → ℝ) a, (oneL2 k : (Fin k → ℝ) → ℝ) a⟫) =ᵐ[μSimplex k]
        fun _ => (1 : ℝ) := by
      filter_upwards [oneL2_ae_eq k] with a ha
      simp [ha]
    rw [integral_congr_ae heq, integral_const, smul_eq_mul, mul_one]
    simp only [Measure.real, μSimplex, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos (ne_of_gt (volume_simplex_pos k)) (ne_of_lt (volume_simplex_lt_top k))
  linarith

/-! ### Bridging `L2Simplex k` with Phase A Integrals (`I_func`, `T_op`, `J_func`) -/

lemma L2Simplex.integrable_onSimplex {k : ℕ} (f : L2Simplex k) :
    Integrable (onSimplex k f) volume := by
  have h1 : Integrable (f : (Fin k → ℝ) → ℝ) (μSimplex k) :=
    (Lp.memLp f).integrable one_le_two
  exact (integrable_indicator_iff (simplex_measurableSet k)).mpr h1

lemma L2Simplex.integrable_sq_onSimplex {k : ℕ} (f : L2Simplex k) :
    Integrable (fun t => (onSimplex k f t) ^ 2) volume := by
  have h1 : Integrable (fun t => (f t) ^ 2) (μSimplex k) := by
    have := (MeasureTheory.memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    exact this
  have heq : (fun t => (onSimplex k f t) ^ 2) = (simplex k).indicator (fun t => (f t) ^ 2) := by
    ext t
    by_cases ht : t ∈ simplex k <;> simp [onSimplex, ht]
  rw [heq]
  exact (integrable_indicator_iff (simplex_measurableSet k)).mpr h1

lemma L2Simplex.inner_eq_integral_onSimplex {k : ℕ} (f g : L2Simplex k) :
    ⟪f, g⟫ = ∫ t : Fin k → ℝ, onSimplex k f t * onSimplex k g t := by
  rw [MeasureTheory.L2.inner_def]
  have heq : (fun t => onSimplex k f t * onSimplex k g t) =
      (simplex k).indicator (fun t => f t * g t) := by
    ext t
    by_cases ht : t ∈ simplex k <;> simp [onSimplex, ht]
  rw [heq, integral_indicator (simplex_measurableSet k)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp [mul_comm]

lemma L2Simplex.I_func_eq_norm_sq {k : ℕ} (f : L2Simplex k) :
    I_func k f = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2Simplex.inner_eq_integral_onSimplex]
  unfold I_func
  simp only [sq]

lemma L2Simplex.inner_oneL2 {k : ℕ} (f : L2Simplex k) :
    ⟪f, oneL2 k⟫ = ∫ t : Fin k → ℝ, onSimplex k f t := by
  rw [MeasureTheory.L2.inner_def]
  have heq : (fun t => ⟪(f : (Fin k → ℝ) → ℝ) t, (oneL2 k : (Fin k → ℝ) → ℝ) t⟫) =ᵐ[μSimplex k]
      fun t => f t := by
    filter_upwards [oneL2_ae_eq k] with t ht
    simp [ht]
  rw [integral_congr_ae heq, ← integral_indicator (simplex_measurableSet k)]
  rfl

/-- Weak convergence of a.e. nonnegative functions in `L²(Δ_k)` preserves a.e. nonnegativity. -/
theorem ae_nonneg_of_weak_limit_nonneg {k : ℕ} {f : ℕ → L2Simplex k} {g : L2Simplex k}
    (hf_nonneg : ∀ n, 0 ≤ᵐ[μSimplex k] (f n : (Fin k → ℝ) → ℝ))
    (hweak : ∀ ψ : L2Simplex k, Tendsto (fun n => ⟪f n, ψ⟫) atTop (𝓝 ⟪g, ψ⟫)) :
    0 ≤ᵐ[μSimplex k] (g : (Fin k → ℝ) → ℝ) := by
  -- Use a measurable representative `g_m` of `g` to form the negative set `E = {x | g_m x < 0}`
  let g_m := (Lp.aestronglyMeasurable g).mk g
  have hgm_meas : Measurable g_m := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable
  have hgm_ae : (g : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] g_m := (Lp.aestronglyMeasurable g).ae_eq_mk
  let E : Set (Fin k → ℝ) := {x | g_m x < 0}
  have hE_meas : MeasurableSet E := measurableSet_lt hgm_meas measurable_const
  let ψ : L2Simplex k := indicatorConstLp 2 hE_meas (measure_lt_top _ _).ne (1 : ℝ)
  have hψ_ae : (ψ : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] E.indicator (fun _ => (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hfn_nonneg : ∀ n, 0 ≤ ⟪f n, ψ⟫ := fun n => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hf_nonneg n, hψ_ae] with x hfx hψx
    rw [hψx]
    change 0 ≤ E.indicator (fun _ => (1 : ℝ)) x * f n x
    by_cases hx : x ∈ E
    · simp only [Set.indicator_of_mem hx, one_mul]; exact hfx
    · simp [hx]
  have hgψ_nonneg : 0 ≤ ⟪g, ψ⟫ := ge_of_tendsto (hweak ψ) (Filter.Eventually.of_forall hfn_nonneg)
  have hgψ_eq : ⟪g, ψ⟫ = ∫ x in E, g_m x ∂(μSimplex k) := by
    rw [MeasureTheory.L2.inner_def, ← integral_indicator hE_meas]
    refine integral_congr_ae ?_
    filter_upwards [hgm_ae, hψ_ae] with x hgx hψx
    rw [hgx, hψx]
    change E.indicator (fun _ => (1 : ℝ)) x * g_m x = E.indicator g_m x
    by_cases hx : x ∈ E <;> simp [hx]
  rw [hgψ_eq] at hgψ_nonneg
  have hint_neg : IntegrableOn (fun x => -g_m x) E (μSimplex k) :=
    ((Lp.memLp g).integrable one_le_two |>.congr hgm_ae).neg.integrableOn
  have hneg_le : ∫ x in E, (-g_m x) ∂(μSimplex k) ≤ 0 := by
    rw [integral_neg]; linarith
  have hneg_ge : 0 ≤ ∫ x in E, (-g_m x) ∂(μSimplex k) :=
    setIntegral_nonneg hE_meas fun x hx => le_of_lt (neg_pos.mpr hx)
  have hneg_zero : ∫ x in E, (-g_m x) ∂(μSimplex k) = 0 := le_antisymm hneg_le hneg_ge
  have hae_zero : (fun x => -g_m x) =ᵐ[(μSimplex k).restrict E] fun _ => (0 : ℝ) :=
    (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_restrict_mem hE_meas] with x hx; exact le_of_lt (neg_pos.mpr hx))
      hint_neg).mp hneg_zero
  have hE_null : μSimplex k E = 0 := by
    have hcontra : ∀ᵐ x ∂((μSimplex k).restrict E), False := by
      filter_upwards [hae_zero, ae_restrict_mem hE_meas] with x hx0 hxlt
      have : g_m x < 0 := hxlt
      have : -g_m x = 0 := hx0
      linarith
    rwa [ae_iff, not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ] at hcontra
  have hgm_nonneg : ∀ᵐ x ∂(μSimplex k), 0 ≤ g_m x := by
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) hE_null
    exact lt_of_not_ge hx
  filter_upwards [hgm_ae, hgm_nonneg] with x hgx hx0
  rwa [hgx]

/-- Pointwise absolute value `|f|` in `L²(Δ_k)`. -/
noncomputable def absL2 {k : ℕ} (f : L2Simplex k) : L2Simplex k :=
  MemLp.toLp (fun x => |f x|)
    (by
      rw [MeasureTheory.memLp_two_iff_integrable_sq (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))]
      have hsq : (fun x => |f x| ^ 2) = fun x => (f x) ^ 2 := by ext x; exact sq_abs _
      rw [hsq]
      exact (MeasureTheory.memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))

lemma absL2_ae_eq {k : ℕ} (f : L2Simplex k) :
    (absL2 f : (Fin k → ℝ) → ℝ) =ᵐ[μSimplex k] fun x => |f x| :=
  MemLp.coeFn_toLp _

lemma absL2_nonneg {k : ℕ} (f : L2Simplex k) :
    0 ≤ᵐ[μSimplex k] (absL2 f : (Fin k → ℝ) → ℝ) := by
  filter_upwards [absL2_ae_eq f] with x hx
  rw [hx]; exact abs_nonneg _

lemma absL2_norm {k : ℕ} (f : L2Simplex k) : ‖absL2 f‖ = ‖f‖ := by
  have hsq : ‖absL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    have heq : (fun t => (onSimplex k (absL2 f) t) ^ 2) =ᵐ[volume] fun t => (onSimplex k f t) ^ 2 := by
      have hae : ∀ᵐ t ∂volume, t ∈ simplex k → (absL2 f : (Fin k → ℝ) → ℝ) t = |f t| :=
        (ae_restrict_iff' (simplex_measurableSet k)).mp (absL2_ae_eq f)
      filter_upwards [hae] with t ht
      by_cases hmem : t ∈ simplex k
      · simp only [onSimplex, Set.indicator_of_mem hmem, ht hmem, sq_abs]
      · simp only [onSimplex, Set.indicator_of_notMem hmem]
    exact integral_congr_ae heq
  nlinarith [norm_nonneg (absL2 f), norm_nonneg f]

/-! ### The Bounded Self-Adjoint Maynard–Tao Operators `A_op i` and `A_u u` -/

/-- Raw pointwise definition of `(A_i f)(x) = T_i f (x_{\setminus i}) = ∫_0^{1-∑_{j≠i} x_j} f(x^{(i↦s)}) ds`. -/
noncomputable def A_raw {n : ℕ} (i : Fin (n + 1)) (f : (Fin (n + 1) → ℝ) → ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  T_op i f (fun j : Fin n => x (i.succAbove j))

lemma A_raw_ae_congr {n : ℕ} (i : Fin (n + 1)) {f g : (Fin (n + 1) → ℝ) → ℝ}
    (hfg : f =ᵐ[μSimplex (n + 1)] g) :
    A_raw i f =ᵐ[μSimplex (n + 1)] A_raw i g := by
  have hfg_vol : onSimplex (n + 1) f =ᵐ[volume] onSimplex (n + 1) g := by
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hfg
    filter_upwards [h1] with x hx
    by_cases hmem : x ∈ simplex (n + 1)
    · simp only [onSimplex, Set.indicator_of_mem hmem, hx hmem]
    · simp only [onSimplex, Set.indicator_of_notMem hmem]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hprod : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
      onSimplex (n + 1) f (e.symm p) = onSimplex (n + 1) g (e.symm p) := by
    rw [← Measure.volume_eq_prod]
    exact hmp_symm.quasiMeasurePreserving.ae hfg_vol
  have hy_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
      T_op i f y = T_op i g y := by
    have hswap : ∀ᵐ p : (Fin n → ℝ) × ℝ ∂(volume.prod volume),
        onSimplex (n + 1) f (i.insertNth p.2 p.1) = onSimplex (n + 1) g (i.insertNth p.2 p.1) :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact integral_congr_ae hy
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hfull : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume, A_raw i f x = A_raw i g x := by
    have hprod2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume, T_op i f p.2 = T_op i g p.2 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hy_ae
    have hpull := hmp.quasiMeasurePreserving.ae hprod2
    filter_upwards [hpull] with x hx
    exact hx
  exact ae_restrict_of_ae hfull

lemma A_raw_memLp {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    MemLp (A_raw i f) 2 (μSimplex (n + 1)) ∧
    ∫ x in simplex (n + 1), (A_raw i f x) ^ 2 ≤ J_func i f := by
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
  have hA_meas_vol : AEStronglyMeasurable (A_raw i f) volume := by
    have h1 : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) => T_op i f p.2) volume := by
      rw [Measure.volume_eq_prod]
      exact hT_meas.comp_snd
    exact h1.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hA_meas : AEStronglyMeasurable (A_raw i f) (μSimplex (n + 1)) := hA_meas_vol.restrict
  have hT2_int : Integrable (fun y : Fin n → ℝ => (T_op i f y) ^ 2) volume := by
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
  -- Integrability and bound of `(A_raw i f)^2` on `simplex (n + 1)` via `e.symm` + Fubini
  have hprod_bound : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (e.symm p)) (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.1 * (T_op i f p.2) ^ 2) (volume.prod volume) :=
      ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc).mul_prod hT2_int
    refine hdom.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun x => (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) x) volume :=
        ((hA_meas_vol.pow 2).indicator (simplex_measurableSet (n + 1)))
      have hm2 : AEStronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
          (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (e.symm p)) volume :=
        hm1.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
      rwa [Measure.volume_eq_prod] at hm2
    · filter_upwards with p
      have harg : (fun j : Fin n => (e.symm p) (i.succAbove j)) = p.2 := by
        ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.1 p.2 j
      by_cases hm : e.symm p ∈ simplex (n + 1)
      · have hp1 : p.1 ∈ Icc (0 : ℝ) 1 := by
          have hmem := (mem_simplex_insertNth i p.1 p.2).mp hm
          have hsum0 : 0 ≤ ∑ j : Fin n, p.2 j := Finset.sum_nonneg fun j _ => hmem.1.1 j
          exact ⟨hmem.2.1, by linarith [hmem.2.2]⟩
        simp only [Set.indicator_of_mem hm, Set.indicator_of_mem hp1, A_raw, harg, one_mul,
          Real.norm_of_nonneg (sq_nonneg _), le_rfl]
      · simp only [Set.indicator_of_notMem hm, norm_zero]
        by_cases hp1 : p.1 ∈ Icc (0 : ℝ) 1 <;> simp [hp1, sq_nonneg]
  have hsq_int : Integrable (fun x => (A_raw i f x) ^ 2) (μSimplex (n + 1)) := by
    change IntegrableOn (fun x => (A_raw i f x) ^ 2) (simplex (n + 1)) volume
    rw [← integrable_indicator_iff (simplex_measurableSet (n + 1))]
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (e.symm p)) volume := by
      rwa [Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mp h1
  refine ⟨(MeasureTheory.memLp_two_iff_integrable_sq hA_meas).mpr hsq_int, ?_⟩
  rw [← integral_indicator (simplex_measurableSet (n + 1)),
    ← hmp_symm.integral_comp' (g := (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2)),
    Measure.volume_eq_prod, integral_prod_symm _ hprod_bound]
  refine integral_mono hprod_bound.integral_prod_right hT2_int fun y => ?_
  by_cases hy : y ∈ simplex n
  · let L : ℝ := 1 - ∑ j : Fin n, y j
    have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
    have hL1 : L ≤ 1 := by
      simp only [L]
      have hsum0 : 0 ≤ ∑ j : Fin n, y j := Finset.sum_nonneg fun j _ => hy.1 j
      linarith
    have heq_s : (fun s : ℝ => (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (e.symm (s, y))) =
        (Icc (0 : ℝ) L).indicator (fun _ => (T_op i f y) ^ 2) := by
      ext s
      have harg : (fun j : Fin n => (i.insertNth (α := fun _ => ℝ) s y) (i.succAbove j)) = y := by
        ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i s y j
      by_cases hs : s ∈ Icc (0 : ℝ) L
      · have hmem : i.insertNth s y ∈ simplex (n + 1) :=
          (mem_simplex_insertNth i s y).mpr ⟨hy, hs.1, hs.2⟩
        change (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (i.insertNth s y) = _
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem hs, A_raw, harg]
      · have hnot : i.insertNth s y ∉ simplex (n + 1) := by
          rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩
        change (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (i.insertNth s y) = _
        simp only [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hs]
    rw [heq_s, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hL0]
    nlinarith [sq_nonneg (T_op i f y)]
  · have hzero : (fun s : ℝ => (simplex (n + 1)).indicator (fun x => (A_raw i f x) ^ 2) (e.symm (s, y))) =
        fun _ => 0 := by
      ext s
      have hnot : i.insertNth s y ∉ simplex (n + 1) := by
        rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy'
      exact Set.indicator_of_notMem hnot _
    rw [hzero, integral_zero]
    exact sq_nonneg _

/-- The `i`-th Maynard–Tao operator `A_i : L²(Δ_{n+1}) →L[ℝ] L²(Δ_{n+1})` with `‖A_i‖ ≤ 1`. -/
noncomputable def A_op {n : ℕ} (i : Fin (n + 1)) :
    L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  LinearMap.mkContinuous
    { toFun := fun f => (A_raw_memLp i f).1.toLp (A_raw i f)
      map_add' := fun f g => by
        apply Lp.ext
        have hsum_ae : (fun x => ((f + g : L2Simplex (n + 1)) : (Fin (n + 1) → ℝ) → ℝ) x) =ᵐ[μSimplex (n + 1)]
            fun x => f x + g x := Lp.coeFn_add f g
        have hraw_add : A_raw i (fun x => f x + g x) =ᵐ[μSimplex (n + 1)]
            fun x => A_raw i f x + A_raw i g x := by
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
          have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
          have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
          have hprod : ∀ (h : L2Simplex (n + 1)),
              Integrable (fun p : (Fin n → ℝ) × ℝ => onSimplex (n + 1) h (i.insertNth p.2 p.1))
                (volume.prod volume) := fun h => by
            have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) h (e.symm p))
                (volume.prod volume) := by
              rw [← Measure.volume_eq_prod]
              exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
                (L2Simplex.integrable_onSimplex h)
            exact (Measure.measurePreserving_swap.integrable_comp_emb
              MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
          have hy_ae : ∀ᵐ y : Fin n → ℝ ∂volume,
              T_op i (fun x => f x + g x) y = T_op i f y + T_op i g y := by
            filter_upwards [(hprod f).prod_right_ae, (hprod g).prod_right_ae] with y hyf hyg
            unfold T_op
            have heq : (fun s : ℝ => onSimplex (n + 1) (fun x => f x + g x) (i.insertNth s y)) =
                fun s => onSimplex (n + 1) f (i.insertNth s y) + onSimplex (n + 1) g (i.insertNth s y) := by
              ext s
              by_cases hm : i.insertNth s y ∈ simplex (n + 1) <;> simp [onSimplex, hm]
            rw [heq, integral_add hyf hyg]
          have hfull : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume,
              A_raw i (fun x => f x + g x) x = A_raw i f x + A_raw i g x := by
            have hprod2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume,
                T_op i (fun x => f x + g x) p.2 = T_op i f p.2 + T_op i g p.2 := by
              rw [Measure.volume_eq_prod]
              exact Measure.quasiMeasurePreserving_snd.ae hy_ae
            exact hmp.quasiMeasurePreserving.ae hprod2
          exact ae_restrict_of_ae hfull
        filter_upwards [MemLp.coeFn_toLp (A_raw_memLp i (f + g)).1,
          Lp.coeFn_add ((A_raw_memLp i f).1.toLp (A_raw i f)) ((A_raw_memLp i g).1.toLp (A_raw i g)),
          MemLp.coeFn_toLp (A_raw_memLp i f).1,
          MemLp.coeFn_toLp (A_raw_memLp i g).1,
          A_raw_ae_congr i hsum_ae, hraw_add] with x h1 h2 h3 h4 h5 h6
        simp only [h1, h2, Pi.add_apply, h3, h4, h5, h6]
      map_smul' := fun c f => by
        apply Lp.ext
        have hsmul_ae : (fun x => ((c • f : L2Simplex (n + 1)) : (Fin (n + 1) → ℝ) → ℝ) x) =ᵐ[μSimplex (n + 1)]
            fun x => c * f x := Lp.coeFn_smul c f
        have hraw_smul : ∀ x, A_raw i (fun t => c * f t) x = c * A_raw i f x := fun x => by
          unfold A_raw T_op
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          by_cases hm : i.insertNth s (fun j => x (i.succAbove j)) ∈ simplex (n + 1) <;>
            simp [onSimplex, hm]
        filter_upwards [MemLp.coeFn_toLp (A_raw_memLp i (c • f)).1,
          Lp.coeFn_smul c ((A_raw_memLp i f).1.toLp (A_raw i f)),
          MemLp.coeFn_toLp (A_raw_memLp i f).1,
          A_raw_ae_congr i hsmul_ae] with x h1 h2 h3 h4
        simp only [RingHom.id_apply, h1, h2, Pi.smul_apply, smul_eq_mul, h3, h4, hraw_smul] }
    1
    (fun f => by
      rw [one_mul]
      let g : L2Simplex (n + 1) := (A_raw_memLp i f).1.toLp (A_raw i f)
      change ‖g‖ ≤ ‖f‖
      have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
        have hI_eq : I_func (n + 1) g = ∫ x in simplex (n + 1), (A_raw i f x) ^ 2 := by
          unfold I_func
          rw [← integral_indicator (simplex_measurableSet (n + 1))]
          refine integral_congr_ae ?_
          have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp
            (MemLp.coeFn_toLp (A_raw_memLp i f).1)
          filter_upwards [h1] with x hx
          by_cases hm : x ∈ simplex (n + 1)
          · simp only [onSimplex, Set.indicator_of_mem hm, g, hx hm]
          · simp only [onSimplex, Set.indicator_of_notMem hm, sq, mul_zero]
        rw [hI_eq]
        exact le_trans (A_raw_memLp i f).2
          (continuous_fiber_cauchy_schwarz i (L2Simplex.integrable_sq_onSimplex f)
            (L2Simplex.integrable_onSimplex f)).2
      nlinarith [norm_nonneg g, norm_nonneg f])

lemma A_op_ae_eq {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    (A_op i f : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)] A_raw i f :=
  MemLp.coeFn_toLp (A_raw_memLp i f).1

lemma A_op_norm_le_one {n : ℕ} (i : Fin (n + 1)) : ‖A_op i‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- **Exact Bilinear Form Identity for `A_i`:**
`⟪f, A_i g⟫ = ∫_{Δ_n} (T_i f)(y) * (T_i g)(y) dy`. -/
theorem inner_A_op {n : ℕ} (i : Fin (n + 1)) (f g : L2Simplex (n + 1)) :
    ⟪f, A_op i g⟫ = ∫ y : Fin n → ℝ, T_op i f y * T_op i g y := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have hprod_int : Integrable (fun p : ℝ × (Fin n → ℝ) =>
      onSimplex (n + 1) f (e.symm p) * T_op i g p.2) (volume.prod volume) := by
    have hfg_int : Integrable (fun x : Fin (n + 1) → ℝ =>
        onSimplex (n + 1) f x * onSimplex (n + 1) (A_op i g) x) volume := by
      have h1 := MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f (A_op i g)
      have heq : (fun x => onSimplex (n + 1) f x * onSimplex (n + 1) (A_op i g) x) =
          (simplex (n + 1)).indicator (fun x => ⟪(f : (Fin (n + 1) → ℝ) → ℝ) x, (A_op i g : (Fin (n + 1) → ℝ) → ℝ) x⟫) := by
        ext x
        by_cases hx : x ∈ simplex (n + 1) <;> simp [onSimplex, hx, mul_comm]
      rw [heq]
      exact (integrable_indicator_iff (simplex_measurableSet (n + 1))).mpr h1
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        onSimplex (n + 1) f (e.symm p) * onSimplex (n + 1) (A_op i g) (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hfg_int
    refine h1.congr ?_
    have hae_A := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp (A_op_ae_eq i g)
    have hae_p : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
        e.symm p ∈ simplex (n + 1) → (A_op i g : (Fin (n + 1) → ℝ) → ℝ) (e.symm p) = A_raw i g (e.symm p) := by
      rw [← Measure.volume_eq_prod]
      exact hmp_symm.quasiMeasurePreserving.ae hae_A
    filter_upwards [hae_p] with p hp
    have harg : (fun j : Fin n => (e.symm p) (i.succAbove j)) = p.2 := by
      ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.1 p.2 j
    by_cases hm : e.symm p ∈ simplex (n + 1)
    · simp only [onSimplex, Set.indicator_of_mem hm, hp hm, A_raw, harg]
    · simp only [onSimplex, Set.indicator_of_notMem hm, zero_mul]
  rw [L2Simplex.inner_eq_integral_onSimplex]
  have hcongr : ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t * onSimplex (n + 1) (A_op i g) t =
      ∫ t : Fin (n + 1) → ℝ, onSimplex (n + 1) f t * A_raw i g t := by
    have hae_A := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp (A_op_ae_eq i g)
    refine integral_congr_ae ?_
    filter_upwards [hae_A] with t ht
    by_cases hm : t ∈ simplex (n + 1)
    · simp only [onSimplex, Set.indicator_of_mem hm, ht hm]
    · simp only [onSimplex, Set.indicator_of_notMem hm, zero_mul]
  rw [hcongr, ← hmp_symm.integral_comp' (g := fun t => onSimplex (n + 1) f t * A_raw i g t),
    Measure.volume_eq_prod]
  have harg_eq : (fun p : ℝ × (Fin n → ℝ) => onSimplex (n + 1) f (e.symm p) * A_raw i g (e.symm p)) =
      fun p => onSimplex (n + 1) f (e.symm p) * T_op i g p.2 := by
    ext p
    have harg : (fun j : Fin n => (e.symm p) (i.succAbove j)) = p.2 := by
      ext j; exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) i p.1 p.2 j
    simp only [A_raw, harg]
  rw [harg_eq, integral_prod_symm _ hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [integral_mul_const]
  rfl

theorem A_op_isSymmetric {n : ℕ} (i : Fin (n + 1)) : (A_op i).IsSymmetric := by
  intro f g
  change ⟪A_op i f, g⟫ = ⟪f, A_op i g⟫
  rw [real_inner_comm, inner_A_op, inner_A_op]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)

theorem inner_A_op_self {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    ⟪f, A_op i f⟫ = J_func i f := by
  rw [inner_A_op]
  unfold J_func
  simp only [sq]

theorem A_op_nonneg_of_nonneg {n : ℕ} (i : Fin (n + 1)) {f : L2Simplex (n + 1)}
    (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    0 ≤ᵐ[μSimplex (n + 1)] (A_op i f : (Fin (n + 1) → ℝ) → ℝ) := by
  have hf_vol : 0 ≤ᵐ[volume] onSimplex (n + 1) f := by
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hf
    filter_upwards [h1] with x hx
    by_cases hm : x ∈ simplex (n + 1)
    · simp only [onSimplex, Set.indicator_of_mem hm]; exact hx hm
    · simp only [onSimplex, Set.indicator_of_notMem hm]; exact le_rfl
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) i
  have hmp_symm : MeasurePreserving e.symm volume volume := hmp.symm
  have hprod : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume), 0 ≤ onSimplex (n + 1) f (e.symm p) := by
    rw [← Measure.volume_eq_prod]
    exact hmp_symm.quasiMeasurePreserving.ae hf_vol
  have hy_ae : ∀ᵐ y : Fin n → ℝ ∂volume, 0 ≤ T_op i f y := by
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    exact integral_nonneg_of_ae hy
  have hfull : ∀ᵐ x : Fin (n + 1) → ℝ ∂volume, 0 ≤ A_raw i f x := by
    have hprod2 : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂volume, 0 ≤ T_op i f p.2 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_snd.ae hy_ae
    exact hmp.quasiMeasurePreserving.ae hprod2
  filter_upwards [A_op_ae_eq i f, ae_restrict_of_ae hfull] with x hx1 hx2
  rw [hx1]; exact hx2

theorem A_op_abs_le {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    ∀ᵐ x ∂(μSimplex (n + 1)), |(A_op i f : (Fin (n + 1) → ℝ) → ℝ) x| ≤
      (A_op i (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x := by
  have hpos := A_op_nonneg_of_nonneg i (f := absL2 f - f) (by
    filter_upwards [Lp.coeFn_sub (absL2 f) f, absL2_ae_eq f] with x h1 h2
    change (0 : ℝ) ≤ (absL2 f - f : L2Simplex (n + 1)) x
    rw [h1, Pi.sub_apply, h2]
    linarith [le_abs_self (f x)])
  have hneg := A_op_nonneg_of_nonneg i (f := absL2 f + f) (by
    filter_upwards [Lp.coeFn_add (absL2 f) f, absL2_ae_eq f] with x h1 h2
    change (0 : ℝ) ≤ (absL2 f + f : L2Simplex (n + 1)) x
    rw [h1, Pi.add_apply, h2]
    linarith [neg_le_abs (f x)])
  rw [map_sub] at hpos
  rw [map_add] at hneg
  filter_upwards [hpos, hneg, Lp.coeFn_sub (A_op i (absL2 f)) (A_op i f),
    Lp.coeFn_add (A_op i (absL2 f)) (A_op i f)] with x h1 h2 hsub hadd
  have hs : 0 ≤ (A_op i (absL2 f) : L2Simplex (n + 1)) x - (A_op i f : L2Simplex (n + 1)) x := by
    have h1' : (0 : ℝ) ≤ (A_op i (absL2 f) - A_op i f : L2Simplex (n + 1)) x := h1
    rwa [hsub, Pi.sub_apply] at h1'
  have ha : 0 ≤ (A_op i (absL2 f) : L2Simplex (n + 1)) x + (A_op i f : L2Simplex (n + 1)) x := by
    have h2' : (0 : ℝ) ≤ (A_op i (absL2 f) + A_op i f : L2Simplex (n + 1)) x := h2
    rwa [hadd, Pi.add_apply] at h2'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem inner_A_op_le_abs {n : ℕ} (i : Fin (n + 1)) (f : L2Simplex (n + 1)) :
    ⟪f, A_op i f⟫ ≤ ⟪absL2 f, A_op i (absL2 f)⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_mono_ae (MeasureTheory.L2.integrable_inner f (A_op i f))
    (MeasureTheory.L2.integrable_inner (absL2 f) (A_op i (absL2 f))) ?_
  filter_upwards [absL2_ae_eq f, A_op_abs_le i f] with x habs hA
  change (A_op i f : (Fin (n + 1) → ℝ) → ℝ) x * f x ≤
    (A_op i (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x * (absL2 f : (Fin (n + 1) → ℝ) → ℝ) x
  rw [habs]
  calc (A_op i f : (Fin (n + 1) → ℝ) → ℝ) x * f x
      ≤ |(A_op i f : (Fin (n + 1) → ℝ) → ℝ) x * f x| := le_abs_self _
    _ = |(A_op i f : (Fin (n + 1) → ℝ) → ℝ) x| * |f x| := abs_mul _ _
    _ ≤ (A_op i (absL2 f) : (Fin (n + 1) → ℝ) → ℝ) x * |f x| :=
        mul_le_mul_of_nonneg_right hA (abs_nonneg _)

/-- The weighted Maynard–Tao operator `A_u = ∑ i, u_i A_i` on `L²(Δ_{n+1})`. -/
noncomputable def A_u {n : ℕ} (u : Fin (n + 1) → ℝ) :
    L2Simplex (n + 1) →L[ℝ] L2Simplex (n + 1) :=
  ∑ i : Fin (n + 1), u i • A_op i

theorem A_u_isSymmetric {n : ℕ} (u : Fin (n + 1) → ℝ) : (A_u u).IsSymmetric := by
  intro f g
  change ⟪A_u u f, g⟫ = ⟪f, A_u u g⟫
  simp only [A_u, sum_apply, smul_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    starRingEnd_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : ⟪A_op i f, g⟫ = ⟪f, A_op i g⟫ := A_op_isSymmetric i f g
  rw [hs]

theorem inner_A_u_self {n : ℕ} (u : Fin (n + 1) → ℝ) (f : L2Simplex (n + 1)) :
    ⟪f, A_u u f⟫ = ∑ i : Fin (n + 1), u i * J_func i f := by
  simp only [A_u, sum_apply, smul_apply, inner_sum, inner_smul_right, inner_A_op_self]

theorem inner_A_u_nonneg {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (f : L2Simplex (n + 1)) :
    0 ≤ ⟪f, A_u u f⟫ := by
  rw [inner_A_u_self]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (integral_nonneg fun _ => sq_nonneg _)

theorem A_u_nonneg_of_nonneg {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    {f : L2Simplex (n + 1)} (hf : 0 ≤ᵐ[μSimplex (n + 1)] (f : (Fin (n + 1) → ℝ) → ℝ)) :
    0 ≤ᵐ[μSimplex (n + 1)] (A_u u f : (Fin (n + 1) → ℝ) → ℝ) := by
  have hstep : ∀ s : Finset (Fin (n + 1)),
      0 ≤ᵐ[μSimplex (n + 1)] ((∑ i ∈ s, u i • A_op i) f : (Fin (n + 1) → ℝ) → ℝ) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_apply]
      filter_upwards [Lp.coeFn_zero ℝ 2 (μSimplex (n + 1))] with x hx
      change (0 : ℝ) ≤ (0 : L2Simplex (n + 1)) x
      rw [hx]; exact le_rfl
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply]
      filter_upwards [Lp.coeFn_add (u a • A_op a f) ((∑ i ∈ s, u i • A_op i) f),
        Lp.coeFn_smul (u a) (A_op a f), A_op_nonneg_of_nonneg a hf, ih] with x hadd hsmul ha0 hs0
      change (0 : ℝ) ≤ (u a • A_op a f + (∑ i ∈ s, u i • A_op i) f : L2Simplex (n + 1)) x
      simp only [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg (hu a) ha0) hs0
  exact hstep Finset.univ

theorem inner_A_u_le_abs {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (f : L2Simplex (n + 1)) :
    ⟪f, A_u u f⟫ ≤ ⟪absL2 f, A_u u (absL2 f)⟫ := by
  simp only [inner_A_u_self]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := inner_A_op_le_abs i f
  simp only [inner_A_op_self] at h
  exact mul_le_mul_of_nonneg_left h (hu i)

/-! ### The Weighted Variational Constant `M_var u = ‖A_u u‖` -/

/-- The weighted Maynard–Tao variational constant `M(u) = ‖A_u‖ = sup_{f ≠ 0} ∑ u_i J_i(f) / I(f)`. -/
noncomputable def M_var {n : ℕ} (u : Fin (n + 1) → ℝ) : ℝ :=
  ‖A_u u‖

theorem M_var_nonneg {n : ℕ} (u : Fin (n + 1) → ℝ) : 0 ≤ M_var u :=
  norm_nonneg _

theorem inner_A_u_le_M_var {n : ℕ} (u : Fin (n + 1) → ℝ) (f : L2Simplex (n + 1)) :
    ⟪f, A_u u f⟫ ≤ M_var u * ‖f‖ ^ 2 := by
  calc ⟪f, A_u u f⟫ ≤ |⟪f, A_u u f⟫| := le_abs_self _
    _ = ‖⟪f, A_u u f⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f‖ * ‖A_u u f‖ := norm_inner_le_norm _ _
    _ ≤ ‖f‖ * (‖A_u u‖ * ‖f‖) := mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = M_var u * ‖f‖ ^ 2 := by unfold M_var; ring

theorem sum_J_le_M_var_I {n : ℕ} (u : Fin (n + 1) → ℝ) (f : L2Simplex (n + 1)) :
    ∑ i : Fin (n + 1), u i * J_func i f ≤ M_var u * I_func (n + 1) f := by
  rw [← inner_A_u_self, L2Simplex.I_func_eq_norm_sq]
  exact inner_A_u_le_M_var u f

/-- **Rayleigh Quotient Characterization of `M_var u`:**
For any `u ≥ 0`, `M_var u = ⨆ f, (∑ u_i J_i(f)) / ‖f‖²`, and `M_var u ≤ C` whenever
`∑ u_i J_i(f) ≤ C ‖f‖²` for all `f ∈ L²(Δ_{n+1})`. -/
theorem M_var_le_of_bound {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ f : L2Simplex (n + 1), ⟪f, A_u u f⟫ ≤ C * ‖f‖ ^ 2) :
    M_var u ≤ C := by
  unfold M_var
  rw [(A_u u).norm_eq_iSup_rayleighQuotient (A_u_isSymmetric u)]
  refine ciSup_le fun f => ?_
  by_cases hf : f = 0
  · subst hf; simp [hC]
  · have hpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hnn : 0 ≤ (A_u u).rayleighQuotient f := by
      simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
        RCLike.re_to_real]
      rw [real_inner_comm]
      exact div_nonneg (inner_A_u_nonneg hu f) (le_of_lt hpos)
    rw [abs_of_nonneg hnn]
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    rw [real_inner_comm, div_le_iff₀ hpos]
    exact hbound f

theorem M_var_eq_iSup_rayleigh {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var u = ⨆ f : L2Simplex (n + 1), (∑ i : Fin (n + 1), u i * J_func i f) / ‖f‖ ^ 2 := by
  unfold M_var
  rw [(A_u u).norm_eq_iSup_rayleighQuotient (A_u_isSymmetric u)]
  refine iSup_congr fun f => ?_
  have heq : (A_u u).rayleighQuotient f = (∑ i : Fin (n + 1), u i * J_func i f) / ‖f‖ ^ 2 := by
    simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    rw [real_inner_comm, inner_A_u_self]
  rw [heq, abs_of_nonneg]
  exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (integral_nonneg fun _ => sq_nonneg _))
    (sq_nonneg _)

theorem M_var_mono {n : ℕ} {u v : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    M_var u ≤ M_var v := by
  refine M_var_le_of_bound hu (M_var_nonneg v) fun f => ?_
  calc ⟪f, A_u u f⟫ = ∑ i, u i * J_func i f := inner_A_u_self u f
    _ ≤ ∑ i, v i * J_func i f :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (huv i) (integral_nonneg fun _ => sq_nonneg _)
    _ = ⟪f, A_u v f⟫ := (inner_A_u_self v f).symm
    _ ≤ M_var v * ‖f‖ ^ 2 := inner_A_u_le_M_var v f

theorem M_var_smul {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin (n + 1) → ℝ) :
    M_var (c • u) = c * M_var u := by
  unfold M_var
  have hA : A_u (c • u) = c • A_u u := by
    unfold A_u
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]
  rw [hA, norm_smul, Real.norm_of_nonneg hc]

theorem M_var_add_le {n : ℕ} (u v : Fin (n + 1) → ℝ) :
    M_var (u + v) ≤ M_var u + M_var v := by
  unfold M_var
  have hA : A_u (u + v) = A_u u + A_u v := by
    unfold A_u
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (u i + v i) • A_op i = u i • A_op i + v i • A_op i
    exact add_smul (u i) (v i) (A_op i)
  rw [hA]
  exact norm_add_le _ _

/-- **Dimension-One Exact Constant:** `M_var (u : Fin 1 → ℝ) = u 0`, attained by `oneL2 1`. -/
theorem M_var_dim1 {u : Fin 1 → ℝ} (hu0 : 0 ≤ u 0) :
    M_var u = u 0 ∧ ∑ i : Fin 1, u i * J_func i (oneL2 1) = M_var u * ‖oneL2 1‖ ^ 2 := by
  have hle : M_var u ≤ u 0 := by
    refine M_var_le_of_bound (fun i => by fin_cases i; exact hu0) hu0 fun f => ?_
    rw [inner_A_u_self, Fin.sum_univ_one]
    have hcs := (continuous_fiber_cauchy_schwarz (0 : Fin 1) (L2Simplex.integrable_sq_onSimplex f)
      (L2Simplex.integrable_onSimplex f)).2
    rw [L2Simplex.I_func_eq_norm_sq] at hcs
    exact mul_le_mul_of_nonneg_left hcs hu0
  have hI1 : ‖oneL2 1‖ ^ 2 = 1 := by
    rw [← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    have h1 : (fun t : Fin 1 → ℝ => (onSimplex 1 (oneL2 1) t) ^ 2) =ᵐ[volume]
        (simplex 1).indicator (fun _ => (1 : ℝ)) := by
      have hae := (ae_restrict_iff' (simplex_measurableSet 1)).mp (oneL2_ae_eq 1)
      filter_upwards [hae] with t ht
      by_cases hm : t ∈ simplex 1
      · simp only [onSimplex, Set.indicator_of_mem hm, ht hm, one_pow]
      · simp only [onSimplex, Set.indicator_of_notMem hm, sq, mul_zero]
    rw [integral_congr_ae h1, integral_indicator (simplex_measurableSet 1), setIntegral_const,
      smul_eq_mul, mul_one, Measure.real]
    have hsimp1 : simplex 1 = unitCube 1 := by
      ext t
      simp only [simplex, unitCube, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
        forall_const, Fin.forall_fin_one, Fin.sum_univ_one]
    rw [hsimp1, volume_unitCube 1, ENNReal.toReal_one]
  have hJ1 : J_func (0 : Fin 1) (oneL2 1) = 1 := by
    unfold J_func
    have hT0 : T_op (0 : Fin 1) (oneL2 1) (Fin.elim0) = 1 := by
      unfold T_op
      have h1 : (fun s : ℝ => onSimplex 1 (oneL2 1) ((0 : Fin 1).insertNth s Fin.elim0)) =ᵐ[volume]
          (Icc (0 : ℝ) 1).indicator (fun _ => (1 : ℝ)) := by
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 => ℝ) (0 : Fin 1)
        have hmp_symm : MeasurePreserving e.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 1)).symm
        have hae := (ae_restrict_iff' (simplex_measurableSet 1)).mp (oneL2_ae_eq 1)
        have hae_p : ∀ᵐ p : ℝ × (Fin 0 → ℝ) ∂(volume.prod volume),
            e.symm p ∈ simplex 1 → (oneL2 1 : (Fin 1 → ℝ) → ℝ) (e.symm p) = 1 := by
          rw [← Measure.volume_eq_prod]
          exact hmp_symm.quasiMeasurePreserving.ae hae
        have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hae_p
        have hy := Measure.ae_ae_of_ae_prod hswap
        -- `Fin 0 → ℝ` is a subsingleton with positive measure `1`, so `ae` holds at `Fin.elim0`!
        have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
          have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
          change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
          rw [hpi, Measure.pi_pi]; simp
        have hfin0 : volume ({Fin.elim0} : Set (Fin 0 → ℝ)) ≠ 0 := by
          have : ({Fin.elim0} : Set (Fin 0 → ℝ)) = Set.univ := by ext y; simp [Subsingleton.elim y Fin.elim0]
          rw [this, hvol0]
          exact one_ne_zero
        have hy0 : ∀ᵐ s : ℝ ∂volume,
            (0 : Fin 1).insertNth s Fin.elim0 ∈ simplex 1 →
              (oneL2 1 : (Fin 1 → ℝ) → ℝ) ((0 : Fin 1).insertNth s Fin.elim0) = 1 := by
          by_contra hnot
          have hsub : ({Fin.elim0} : Set (Fin 0 → ℝ)) ⊆
              {y | ¬ ∀ᵐ s : ℝ ∂volume, (0 : Fin 1).insertNth s y ∈ simplex 1 →
                (oneL2 1 : (Fin 1 → ℝ) → ℝ) ((0 : Fin 1).insertNth s y) = 1} := by
            intro y hy_mem
            rw [Set.mem_singleton_iff] at hy_mem; subst hy_mem; exact hnot
          exact hfin0 (measure_mono_null hsub (ae_iff.mp hy))
        filter_upwards [hy0] with s hs
        have hmem_iff : (0 : Fin 1).insertNth s Fin.elim0 ∈ simplex 1 ↔ s ∈ Icc (0 : ℝ) 1 := by
          rw [mem_simplex_insertNth]
          simp [simplex]
        by_cases hsc : s ∈ Icc (0 : ℝ) 1
        · have hm := hmem_iff.mpr hsc
          simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hsc, hs hm]
        · have hm : (0 : Fin 1).insertNth s Fin.elim0 ∉ simplex 1 := fun h => hsc (hmem_iff.mp h)
          simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hsc]
      rw [integral_congr_ae h1, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
        mul_one, Measure.real, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal zero_le_one]
    have hconst : (fun y : Fin 0 → ℝ => (T_op (0 : Fin 1) (oneL2 1) y) ^ 2) = fun _ => (1 : ℝ) := by
      ext y; rw [Subsingleton.elim y Fin.elim0, hT0, one_pow]
    have hvol0 : volume (Set.univ : Set (Fin 0 → ℝ)) = 1 := by
      have hpi : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ => Set.univ) := by ext; simp
      change Measure.pi (fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
      rw [hpi, Measure.pi_pi]; simp
    rw [hconst, integral_const, smul_eq_mul, mul_one, Measure.real, hvol0, ENNReal.toReal_one]
  have hge : u 0 ≤ M_var u := by
    have h := sum_J_le_M_var_I u (oneL2 1)
    rw [Fin.sum_univ_one, hJ1, L2Simplex.I_func_eq_norm_sq, hI1, mul_one, mul_one] at h
    exact h
  have heq : M_var u = u 0 := le_antisymm hle hge
  refine ⟨heq, ?_⟩
  rw [Fin.sum_univ_one, hJ1, heq, hI1]

/-- Coordinate permutation isometry on `L²(Δ_m)`. -/
noncomputable def permL2 {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : L2Simplex m) : L2Simplex m :=
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := fun v => by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hpre : e ⁻¹' simplex m = simplex m := by
    ext v; simp only [Set.mem_preimage, he_eq, simplex_perm_mem]
  have hmp : MeasurePreserving e (μSimplex m) (μSimplex m) := by
    have h := measurePreserving_restrict_preimage hmp_vol (simplex_measurableSet m)
    rwa [hpre] at h
  MemLp.toLp (fun v => f (v ∘ σ))
    (by
      have hcomp := (Lp.memLp f).comp_measurePreserving hmp
      simpa only [Function.comp_def, he_eq] using hcomp)

lemma permL2_ae_eq {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : L2Simplex m) :
    (permL2 σ f : (Fin m → ℝ) → ℝ) =ᵐ[μSimplex m] fun v => f (v ∘ σ) := by
  unfold permL2
  exact MemLp.coeFn_toLp _

lemma permL2_norm {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : L2Simplex m) :
    ‖permL2 σ f‖ = ‖f‖ := by
  let e : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) σ.symm
  have hmp_vol : MeasurePreserving e volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) σ.symm
  have he_eq : ∀ v : Fin m → ℝ, e v = v ∘ σ := fun v => by
    ext i; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  have hsq : ‖permL2 σ f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← L2Simplex.I_func_eq_norm_sq, ← L2Simplex.I_func_eq_norm_sq]
    unfold I_func
    have h1 : (fun t => (onSimplex m (permL2 σ f) t) ^ 2) =ᵐ[volume]
        fun t => (onSimplex m f (e t)) ^ 2 := by
      have hae := (ae_restrict_iff' (simplex_measurableSet m)).mp (permL2_ae_eq σ f)
      filter_upwards [hae] with t ht
      rw [he_eq]
      by_cases hm : t ∈ simplex m
      · have hm' := (simplex_perm_mem σ t).mpr hm
        simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hm', ht hm]
      · have hm' : t ∘ σ ∉ simplex m := fun h => hm ((simplex_perm_mem σ t).mp h)
        simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
    rw [integral_congr_ae h1, hmp_vol.integral_comp' (g := fun t => (onSimplex m f t) ^ 2)]
  nlinarith [norm_nonneg (permL2 σ f), norm_nonneg f]

lemma J_func_permL2 {n : ℕ} (i : Fin (n + 1)) (σ : Equiv.Perm (Fin (n + 1))) (f : L2Simplex (n + 1)) :
    J_func i (permL2 σ f) = J_func (σ.symm i) f := by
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
  -- Replace `permL2 σ f` by `fun v => f (v ∘ σ)` inside `J_func i`
  have hJ_congr : J_func i (permL2 σ f) = J_func i (fun v => f (v ∘ σ)) := by
    have hae := A_raw_ae_congr i (permL2_ae_eq σ f)
    -- Better: directly show `T_op i (permL2 σ f) =ᵐ T_op i (fun v => f (v ∘ σ))`
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    have hvol : onSimplex (n + 1) (permL2 σ f) =ᵐ[volume] onSimplex (n + 1) (fun v => f (v ∘ σ)) := by
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp (permL2_ae_eq σ f)
      filter_upwards [h1] with x hx
      by_cases hm : x ∈ simplex (n + 1)
      · simp only [onSimplex, Set.indicator_of_mem hm, hx hm]
      · simp only [onSimplex, Set.indicator_of_notMem hm]
    have hprod : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
        onSimplex (n + 1) (permL2 σ f) (e.symm p) = onSimplex (n + 1) (fun v => f (v ∘ σ)) (e.symm p) := by
      rw [← Measure.volume_eq_prod]
      exact hmp_symm.quasiMeasurePreserving.ae hvol
    have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
    unfold J_func
    refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
    congr 1
    exact integral_congr_ae hy
  rw [hJ_congr]
  unfold J_func
  rw [← hmp.integral_comp' (g := fun y => (T_op q f y) ^ 2)]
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
      have h1_sub : complEquiv i (e_fin.symm r) = σ_compl.symm (complEquiv q r) := by simp [e_fin]
      have h1 : σ (q.succAbove r) = i.succAbove (e_fin.symm r) := (congrArg Subtype.val h1_sub).symm
      rw [h1, Fin.insertNth_apply_succAbove]
  have hmem_iff : i.insertNth s y ∈ simplex (n + 1) ↔ q.insertNth s (e_meas y) ∈ simplex (n + 1) := by
    rw [← hcomp_vec, simplex_perm_mem σ]
  by_cases hm : i.insertNth s y ∈ simplex (n + 1)
  · have hm' := hmem_iff.mp hm
    simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hm', hcomp_vec]
  · have hm' : q.insertNth s (e_meas y) ∉ simplex (n + 1) := fun h => hm (hmem_iff.mpr h)
    simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']

/-- **Permutation Invariance of `M_var`:** `M_var (u ∘ σ) = M_var u` for every `σ ∈ S_{n+1}`. -/
theorem M_var_perm {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) (σ : Equiv.Perm (Fin (n + 1))) :
    M_var (u ∘ σ) = M_var u := by
  have hle : ∀ (v : Fin (n + 1) → ℝ) (τ : Equiv.Perm (Fin (n + 1))),
      (∀ i, 0 ≤ v i) → M_var (v ∘ τ) ≤ M_var v := by
    intro v τ hv
    refine M_var_le_of_bound (fun i => hv (τ i)) (M_var_nonneg v) fun f => ?_
    rw [inner_A_u_self]
    have hsum : ∑ i : Fin (n + 1), v (τ i) * J_func i f =
        ∑ q : Fin (n + 1), v q * J_func q (permL2 τ f) := by
      refine Fintype.sum_equiv τ _ _ fun i => ?_
      rw [J_func_permL2 (τ i) τ f, Equiv.symm_apply_apply]
    rw [hsum, ← inner_A_u_self, ← permL2_norm τ f]
    exact inner_A_u_le_M_var v (permL2 τ f)
  refine le_antisymm (hle u σ hu) ?_
  have hback := hle (u ∘ σ) σ.symm (fun i => hu (σ i))
  have hcomp : (u ∘ σ) ∘ σ.symm = u := by ext i; simp
  rwa [hcomp] at hback

/-! ### Weighted Coordinate Slicing and Thin-Collar Support Invariance (Paper I Lemma 2.1(b),(d)) -/

/-- Slicing with the first moment of the last coordinate retained. -/
theorem L2_last_slicing_with_moment {n : ℕ} {u : Fin (n + 1) → ℝ} (_hu : ∀ i, 0 ≤ u i)
    (f : L2Simplex (n + 2)) :
    (∑ i : Fin (n + 1), u i * J_func i.castSucc f ≤
      M_var u * (‖f‖ ^ 2 - ∫ x in simplex (n+2), x (Fin.last (n+1)) * (f x)^2)) ∧
    (∑ i : Fin (n + 1), u i * J_func i.castSucc f ≤ M_var u * ‖f‖ ^ 2) ∧
    (0 < M_var u → f ≠ 0 → ∑ i : Fin (n + 1), u i * J_func i.castSucc f < M_var u * ‖f‖ ^ 2) := by
  have hF2 := L2Simplex.integrable_sq_onSimplex f
  let g : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
    fun z v => onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z ((1 - z) • v))
  -- Prove slicewise `g z ∈ L²(Δ_{n+1})` for a.e. `z ∈ (0, 1)` and integrable `I(g z)` / `J_i(g z)`
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
  have hmp_symm : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
  have hprod_F2 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      (onSimplex (n + 2) f (e.symm p)) ^ 2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
  have hI_slice_eq : ∀ z ∈ Ioo (0 : ℝ) 1,
      (1 - z) ^ (n + 1) * I_func (n + 1) (g z) =
        ∫ x : Fin (n + 1) → ℝ, (onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z x)) ^ 2 := by
    intro z hz
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
      (fun v : Fin (n + 1) → ℝ => (g z v) ^ 2) (le_of_lt h1z_pos)
    have hfinrank : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
    rw [hfinrank, smul_eq_mul] at hscale
    have hsimp : (fun x : Fin (n + 1) → ℝ => (g z ((1 - z)⁻¹ • x)) ^ 2) =
        fun x => (onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z x)) ^ 2 := by
      ext x; simp only [g, smul_inv_smul₀ (ne_of_gt h1z_pos)]
    rw [hsimp] at hscale
    rw [hscale]
    congr 1
    unfold I_func
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : v ∈ simplex (n + 1)
    · simp [onSimplex, hv]
    · have hnot : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∉ simplex (n + 2) := by
        rw [mem_simplex_insertNth]; rintro ⟨h1, _, h2⟩
        apply hv
        exact (mem_scaledSimplex_smul h1z_pos v).mp ⟨h1.1, by linarith⟩
      change (onSimplex (n + 1) (g z) v) ^ 2 = (g z v) ^ 2
      rw [onSimplex, Set.indicator_of_notMem hv]
      have hg0 : g z v = 0 := Set.indicator_of_notMem hnot f
      rw [hg0]
  have hslice_I_int : IntegrableOn (fun z : ℝ => (1 - z) ^ (n + 1) * I_func (n + 1) (g z))
      (Ioo 0 1) volume := by
    have h1 : IntegrableOn (fun z : ℝ => ∫ x : Fin (n + 1) → ℝ,
        (onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z x)) ^ 2) (Ioo 0 1) volume :=
      hprod_F2.integral_prod_left.integrableOn
    exact h1.congr_fun (fun z hz => (hI_slice_eq z hz).symm) measurableSet_Ioo
  have hJ_int : ∀ i : Fin (n + 1), Integrable (fun y : Fin (n + 1) → ℝ => (T_op i.castSucc f y) ^ 2) volume := by
    intro i
    let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i.castSucc
    have hmpi : MeasurePreserving ei.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
    have hF1 := L2Simplex.integrable_onSimplex f
    have h1p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        onSimplex (n + 2) f (i.castSucc.insertNth p.2 p.1)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => onSimplex (n + 2) f (ei.symm p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hF1
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have h2p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        (onSimplex (n + 2) f (i.castSucc.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) f (ei.symm p)) ^ 2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hF2
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    refine h2p.integral_prod_left.mono' (h1p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
    filter_upwards [h1p.prod_right_ae, h2p.prod_right_ae] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ simplex (n + 1)
    · let L : ℝ := 1 - ∑ j : Fin (n + 1), y j
      have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
      have hL1 : L ≤ 1 := by
        simp only [L]; have hsum0 : 0 ≤ ∑ j : Fin (n + 1), y j := Finset.sum_nonneg fun j _ => hy.1 j; linarith
      have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 2) f (i.castSucc.insertNth s y) = 0 := fun s hs =>
        Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) f
      have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 2) f (i.castSucc.insertNth s y)) ^ 2 :=
        integral_nonneg fun s => sq_nonneg _
      exact le_trans (bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2) (by nlinarith)
    · have hT0 : T_op i.castSucc f y = 0 := by
        unfold T_op onSimplex
        have : (fun s : ℝ => (simplex (n + 2)).indicator f (i.castSucc.insertNth s y)) = fun _ => 0 := by
          ext s
          exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') f
        rw [this, integral_zero]
      rw [hT0, sq, mul_zero]; exact integral_nonneg fun s => sq_nonneg _
  have hslice_J_int : ∀ i : Fin (n + 1), IntegrableOn (fun z : ℝ => (1 - z) ^ (n + 2) * J_func i (g z))
      (Ioo 0 1) volume := by
    intro i
    let e_last := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hmp_last : MeasurePreserving e_last.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm
    have hprod_J : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        (T_op i.castSucc f (e_last.symm p)) ^ 2) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_last.integrable_comp_emb e_last.symm.measurableEmbedding).mpr (hJ_int i)
    refine hprod_J.integral_prod_left.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioo
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have h1z_ne : 1 - z ≠ 0 := ne_of_gt h1z_pos
    have hinner : ∀ y' : Fin n → ℝ,
        T_op i.castSucc f ((Fin.last n).insertNth z y') = (1 - z) * T_op i (g z) ((1 - z)⁻¹ • y') := by
      intro y'
      unfold T_op
      have hs := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
        (fun r : ℝ => onSimplex (n + 1) (g z) (i.insertNth r ((1 - z)⁻¹ • y'))) (le_of_lt h1z_pos)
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
      · simp only [onSimplex, g, Set.indicator_of_mem hmem, hvec]
      · have hnot : (Fin.last (n + 1)).insertNth z (i.insertNth s y') ∉ simplex (n + 2) := by
          rw [mem_simplex_insertNth]; rintro ⟨hx, _, hsum⟩; apply hmem
          have hsc : i.insertNth s y' ∈ scaledSimplex (n + 1) (1 - z) := ⟨hx.1, by linarith⟩
          rw [← hvec] at hsc; exact (mem_scaledSimplex_smul h1z_pos _).mp hsc
        simp only [onSimplex, g, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hnot]
    have hscale_y := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
      (fun v' : Fin n → ℝ => (T_op i (g z) v') ^ 2) (le_of_lt h1z_pos)
    have hfinrank : Module.finrank ℝ (Fin n → ℝ) = n := by simp
    rw [hfinrank, smul_eq_mul] at hscale_y
    change ∫ y' : Fin n → ℝ, (T_op i.castSucc f ((Fin.last n).insertNth z y')) ^ 2 =
      (1 - z) ^ (n + 2) * ∫ v' : Fin n → ℝ, (T_op i (g z) v') ^ 2
    have hpow : (1 - z) ^ (n + 2) * ∫ v' : Fin n → ℝ, (T_op i (g z) v') ^ 2 =
        (1 - z) ^ 2 * ((1 - z) ^ n * ∫ v' : Fin n → ℝ, (T_op i (g z) v') ^ 2) := by ring
    rw [hpow, ← hscale_y, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y' => ?_)
    dsimp only; rw [hinner y', mul_pow]
  -- Slicewise bound: for a.e. `z ∈ Ioo 0 1`, `g z ∈ L²(Δ_{n+1})`, hence `∑ u_i J_i(g z) ≤ M_var u * I(g z)`
  have hae_gz : ∀ᵐ z : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∑ i : Fin (n + 1), u i * J_func i (g z) ≤ M_var u * I_func (n + 1) (g z) := by
    have hprod_F1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
        onSimplex (n + 2) f (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex f)
    have hae_z_int : ∀ᵐ z : ℝ ∂volume,
        Integrable (fun x : Fin (n + 1) → ℝ => (onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z x)) ^ 2) volume :=
      hprod_F2.prod_right_ae
    have hae_z_meas : ∀ᵐ z : ℝ ∂volume,
        AEStronglyMeasurable (fun x : Fin (n + 1) → ℝ => onSimplex (n + 2) f ((Fin.last (n + 1)).insertNth z x)) volume :=
      hprod_F1.prod_right_ae.mono fun _ h => h.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae_z_int,
      ae_restrict_of_ae hae_z_meas] with z hz hz_int hz_meas
    have h1z_pos : 0 < 1 - z := sub_pos.mpr hz.2
    have hmp_smul : QuasiMeasurePreserving (fun v : Fin (n + 1) → ℝ => (1 - z) • v) volume volume :=
      quasiMeasurePreserving_smul_real (ne_of_gt h1z_pos)
    have hgz_meas : AEStronglyMeasurable (g z) (μSimplex (n + 1)) :=
      (hz_meas.comp_quasiMeasurePreserving hmp_smul).restrict
    have hgz_sq : Integrable (fun v : Fin (n + 1) → ℝ => (g z v) ^ 2) (μSimplex (n + 1)) := by
      have h1 : Integrable (fun v : Fin (n + 1) → ℝ => (g z v) ^ 2) volume := by
        have hcomp := hz_int.comp_smul (ne_of_gt h1z_pos)
        exact hcomp
      exact h1.integrableOn
    have hmem : MemLp (g z) 2 (μSimplex (n + 1)) :=
      (MeasureTheory.memLp_two_iff_integrable_sq hgz_meas).mpr hgz_sq
    let gzL2 : L2Simplex (n + 1) := hmem.toLp (g z)
    have hgz_ae : (gzL2 : (Fin (n + 1) → ℝ) → ℝ) =ᵐ[μSimplex (n + 1)] g z := MemLp.coeFn_toLp hmem
    have hI_eq : I_func (n + 1) gzL2 = I_func (n + 1) (g z) := by
      unfold I_func
      refine integral_congr_ae ?_
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hgz_ae
      filter_upwards [h1] with v hv
      by_cases hm : v ∈ simplex (n + 1)
      · simp only [onSimplex, Set.indicator_of_mem hm, hv hm]
      · simp only [onSimplex, Set.indicator_of_notMem hm]
    have hJ_eq : ∀ i : Fin (n + 1), J_func i gzL2 = J_func i (g z) := by
      intro i
      let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
      have hmpi : MeasurePreserving ei.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
      have hvol : onSimplex (n + 1) gzL2 =ᵐ[volume] onSimplex (n + 1) (g z) := by
        have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 1))).mp hgz_ae
        filter_upwards [h1] with v hv
        by_cases hm : v ∈ simplex (n + 1)
        · simp only [onSimplex, Set.indicator_of_mem hm, hv hm]
        · simp only [onSimplex, Set.indicator_of_notMem hm]
      have hprod : ∀ᵐ p : ℝ × (Fin n → ℝ) ∂(volume.prod volume),
          onSimplex (n + 1) gzL2 (ei.symm p) = onSimplex (n + 1) (g z) (ei.symm p) := by
        rw [← Measure.volume_eq_prod]; exact hmpi.quasiMeasurePreserving.ae hvol
      have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod
      unfold J_func
      refine integral_congr_ae ?_
      filter_upwards [Measure.ae_ae_of_ae_prod hswap] with y hy
      congr 1; exact integral_congr_ae hy
    have hb := sum_J_le_M_var_I u gzL2
    simp only [hI_eq, hJ_eq] at hb
    exact hb
  -- Integrate the slicewise bound over `z ∈ Ioo 0 1`!
  let h : ℝ → ℝ := fun z => (1 - z) ^ (n + 1) * I_func (n + 1) (g z)
  have hI_eq : ‖f‖ ^ 2 = ∫ z in Ioo (0 : ℝ) 1, h z := by
    rw [← L2Simplex.I_func_eq_norm_sq]
    exact single_coord_slicing_I (Fin.last (n + 1)) hF2
  have hJ_sum_eq : ∑ i : Fin (n + 1), u i * J_func i.castSucc f =
      ∫ z in Ioo (0 : ℝ) 1, ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) := by
    have hstep : ∀ s : Finset (Fin (n + 1)),
        IntegrableOn (fun z : ℝ => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) (Ioo 0 1) volume ∧
        ∑ i ∈ s, u i * J_func i.castSucc f =
          ∫ z in Ioo (0 : ℝ) 1, ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z)) := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h1 := (hslice_J_int a).const_mul (u a)
        have hfun : (fun z : ℝ => ∑ i ∈ insert a s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) =
            (fun z => u a * ((1 - z) ^ (n + 2) * J_func a (g z))) +
            (fun z => ∑ i ∈ s, u i * ((1 - z) ^ (n + 2) * J_func i (g z))) := by
          ext z; exact Finset.sum_insert ha
        refine ⟨by rw [hfun]; exact h1.add ih.1, ?_⟩
        rw [Finset.sum_insert ha, last_coord_slicing_J a (hJ_int a), ih.2]
        simp only [Finset.sum_insert ha]
        rw [integral_add h1 ih.1, integral_const_mul]
    exact (hstep Finset.univ).2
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
  have hpt_ae : ∀ᵐ z : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) ≤ M_var u * ((1 - z) * h z) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_gz] with z hz hgz
    have hfactor : ∑ i : Fin (n + 1), u i * ((1 - z) ^ (n + 2) * J_func i (g z)) =
        (1 - z) ^ (n + 2) * ∑ i : Fin (n + 1), u i * J_func i (g z) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor]
    have h1z_pow : 0 ≤ (1 - z) ^ (n + 2) := pow_nonneg (sub_nonneg.mpr (le_of_lt hz.2)) _
    calc (1 - z) ^ (n + 2) * ∑ i : Fin (n + 1), u i * J_func i (g z)
        ≤ (1 - z) ^ (n + 2) * (M_var u * I_func (n + 1) (g z)) :=
          mul_le_mul_of_nonneg_left hgz h1z_pow
      _ = M_var u * ((1 - z) * h z) := by simp only [h]; ring
  have hle_1z : ∑ i : Fin (n + 1), u i * J_func i.castSucc f ≤
      M_var u * (‖f‖ ^ 2 - ∫ z in Ioo (0 : ℝ) 1, z * h z) := by
    have hsplit : ∫ z in Ioo (0 : ℝ) 1, (1 - z) * h z =
        ‖f‖ ^ 2 - ∫ z in Ioo (0 : ℝ) 1, z * h z := by
      have heq : (fun z : ℝ => (1 - z) * h z) = fun z => h z - z * h z := by ext z; ring
      rw [heq, integral_sub hslice_I_int hzh_int, hI_eq]
    rw [← hsplit, hJ_sum_eq, ← integral_const_mul]
    exact integral_mono_ae h_sum_int (h1zh_int.const_mul (M_var u)) hpt_ae
  have hmoment : (∫ x in simplex (n+2), x (Fin.last (n+1)) * (f x)^2) =
      ∫ z in Ioo (0:ℝ) 1, z * h z := by
    let i := Fin.last (n+1)
    let U := fun x : Fin (n+2) → ℝ => x i * (onSimplex (n+2) f x)^2
    have hi : Integrable U volume := by
      refine hF2.mono' ((measurable_pi_apply i).aestronglyMeasurable.mul
        hF2.aestronglyMeasurable) ?_
      filter_upwards with x
      by_cases hx : x ∈ simplex (n+2)
      · have hu := simplex_subset_unitCube _ hx i trivial
        unfold U
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hu.1,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (sq_nonneg _) hu.2
      · simp [U,onSimplex,hx]
    have he : (simplex (n+2)).indicator (fun x => x i * (f x)^2) = U := by
      ext x; by_cases hx : x ∈ simplex (n+2) <;> simp [U,onSimplex,hx]
    have hp : Integrable (fun p : ℝ × (Fin (n+1) → ℝ) => U (e.symm p)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
    rw [← integral_indicator (simplex_measurableSet _), he, ← hmp_symm.integral_comp' (g := U),
      Measure.volume_eq_prod, integral_prod _ hp]
    rw [setIntegral_congr_set Ioo_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae ?_
    have ha : ∀ᵐ z : ℝ ∂volume, z ∈ Icc (0:ℝ) 1 → z ∈ Ioo (0:ℝ) 1 :=
      (Ioo_ae_eq_Icc (a := (0:ℝ)) (b := 1) (μ := volume)).symm.mono (fun _ hz => hz.mp)
    filter_upwards [ha] with z hz
    have he' (x : Fin (n+1) → ℝ) : e.symm (z,x) = i.insertNth z x := rfl
    simp_rw [he']
    by_cases hm : z ∈ Icc (0:ℝ) 1
    · rw [Set.indicator_of_mem hm]
      change _ = z * ((1-z)^(n+1) * I_func (n+1) (g z))
      rw [hI_slice_eq z (hz hm), ← integral_const_mul]
      unfold U i; simp only [Fin.insertNth_apply_same]
    · rw [Set.indicator_of_notMem hm]
      have hzero (x : Fin (n+1) → ℝ) : U (i.insertNth z x) = 0 := by
        have hn : i.insertNth (α := fun _ => ℝ) z x ∉ simplex (n+2) := by
          intro hx
          have hzi := simplex_subset_unitCube _ hx i trivial
          rw [Fin.insertNth_apply_same] at hzi
          exact hm hzi
        simp [U,onSimplex,hn]
      simp_rw [hzero, integral_zero]
  refine ⟨by rw [hmoment]; exact hle_1z, ?_⟩
  have hzh_ge0 : 0 ≤ ∫ z in Ioo (0 : ℝ) 1, z * h z :=
    setIntegral_nonneg measurableSet_Ioo fun z hz => mul_nonneg (le_of_lt hz.1) (h_nonneg z hz)
  refine ⟨by nlinarith [M_var_nonneg u], fun hMpos hf_ne => ?_⟩
  have hf_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  have hzh_pos : 0 < ∫ z in Ioo (0 : ℝ) 1, z * h z := by
    refine lt_of_le_of_ne hzh_ge0 (Ne.symm fun hzero => ?_)
    have hae : (fun z : ℝ => z * h z) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
            exact mul_nonneg (le_of_lt hz.1) (h_nonneg z hz)) hzh_int).mp hzero
    have hae_h : h =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ => (0 : ℝ) := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with z hzh0 hz
      exact (mul_eq_zero.mp (show z * h z = 0 from hzh0)).resolve_left (ne_of_gt hz.1)
    have h0 : ‖f‖ ^ 2 = 0 := by rw [hI_eq, integral_congr_ae hae_h, integral_zero]
    linarith
  nlinarith

/-- **Weighted Last-Coordinate Slicing on `L²(Δ_{n+2})`:**
For any `u ≥ 0` and any `f ∈ L²(Δ_{n+2})`, `∑ i, u i * J_{i.castSucc}(f) ≤ M_var u * ‖f‖²`,
with **strict inequality** whenever `f ≠ 0` and `M_var u > 0`. -/
theorem L2_strict_last_coord_slicing {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i)
    (f : L2Simplex (n + 2)) :
    (∑ i : Fin (n + 1), u i * J_func i.castSucc f ≤ M_var u * ‖f‖ ^ 2) ∧
    (0 < M_var u → f ≠ 0 → ∑ i : Fin (n + 1), u i * J_func i.castSucc f < M_var u * ‖f‖ ^ 2) := by
  exact (L2_last_slicing_with_moment hu f).2

/-- **Thin-Collar Support Invariance (Paper I Lemma 2.1(d)):**
Appending a zero weight preserves `M_var`: `M_var (Fin.snoc u 0) = M_var u`. -/
theorem M_var_snoc_zero {n : ℕ} {u : Fin (n + 1) → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var (Fin.snoc u (0 : ℝ)) = M_var u := by
  have hus_nonneg : ∀ j : Fin (n + 2), 0 ≤ Fin.snoc (α := fun _ => ℝ) u (0 : ℝ) j := fun j => by
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.snoc_last]; exact le_rfl
    · intro i; simp only [Fin.snoc_castSucc]; exact hu i
  have hle : M_var (Fin.snoc u (0 : ℝ)) ≤ M_var u := by
    refine M_var_le_of_bound hus_nonneg (M_var_nonneg u) fun f => ?_
    rw [inner_A_u_self, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
    exact (L2_strict_last_coord_slicing hu f).1
  -- Lower bound via thin-collar functions `F_δ(x, z) = 1_{[0, δ]}(z) * g(x / (1 - z))`
  have hge : M_var u ≤ M_var (Fin.snoc u (0 : ℝ)) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    by_cases hM0 : M_var u = 0
    · linarith [M_var_nonneg (Fin.snoc u (0 : ℝ))]
    have hMpos : 0 < M_var u := lt_of_le_of_ne (M_var_nonneg u) (Ne.symm hM0)
    -- Pick `g : L2Simplex (n + 1)` with `g ≠ 0` and `⟪g, A_u u g⟫ / ‖g‖² > M_var u - ε' / 2`
    let ε' : ℝ := min ε (M_var u)
    have hε'0 : 0 < ε' := lt_min hε hMpos
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    have hε'_le_M : ε' ≤ M_var u := min_le_right _ _
    have hex_g : ∃ g : L2Simplex (n + 1), g ≠ 0 ∧ M_var u - ε' / 2 < (∑ i, u i * J_func i g) / ‖g‖ ^ 2 := by
      have hsup := M_var_eq_iSup_rayleigh hu
      have hlt : M_var u - ε' / 2 < ⨆ f : L2Simplex (n + 1), (∑ i, u i * J_func i f) / ‖f‖ ^ 2 := by
        rw [← hsup]; linarith
      obtain ⟨g, hg⟩ := exists_lt_of_lt_ciSup hlt
      have hg_ne : g ≠ 0 := by
        intro h0; subst h0; simp at hg; linarith
      exact ⟨g, hg_ne, hg⟩
    obtain ⟨g, hg_ne, hg_gt⟩ := hex_g
    let c_val : ℝ := (∑ i, u i * J_func i g) / ‖g‖ ^ 2
    have hc_gt : M_var u - ε / 2 < c_val := by linarith
    have hc_le : c_val ≤ M_var u := by
      rw [div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hg_ne))]
      simpa only [L2Simplex.I_func_eq_norm_sq] using sum_J_le_M_var_I u g
    -- Choose `δ ∈ (0, 1)` small enough that `(1 - δ) * c_val ≥ M_var u - ε`
    let δ : ℝ := min (1 / 2) (ε / (2 * M_var u + 1))
    have hδ0 : 0 < δ := by positivity
    have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let F_raw : (Fin (n + 2) → ℝ) → ℝ := fun t =>
      let z := t (Fin.last (n + 1))
      let x : Fin (n + 1) → ℝ := fun j => t j.castSucc
      if z ∈ Ioo (0 : ℝ) δ then onSimplex (n + 1) g ((1 - z)⁻¹ • x) else 0
    have hF_meas_vol : AEStronglyMeasurable F_raw volume := by
      have h1 : AEStronglyMeasurable (fun t : Fin (n + 2) → ℝ =>
          onSimplex (n + 1) g ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j : Fin (n + 1) => t j.castSucc)))
          (volume.restrict {t | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ}) := by
        -- Use measurable map `(z, x) ↦ (1 - z)⁻¹ • x` via `piFinSuccAbove`
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
        have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))
        have hg_m : AEStronglyMeasurable (onSimplex (n + 1) g) volume :=
          (L2Simplex.integrable_onSimplex g).aestronglyMeasurable
        let φ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun p => (1 - p.1)⁻¹ • p.2
        have hφ_qmp : QuasiMeasurePreserving φ ((volume.restrict (Ioo (0 : ℝ) δ)).prod volume) volume := by
          refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hvol0 => ?_⟩
          rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
          have hzero : ∀ z ∈ Ioo (0 : ℝ) δ, volume (Prod.mk z ⁻¹' (φ ⁻¹' s)) = 0 := by
            intro z hz
            have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
            change volume ((fun x : Fin (n + 1) → ℝ => (1 - z)⁻¹ • x) ⁻¹' s) = 0
            exact (quasiMeasurePreserving_smul_real (inv_ne_zero (ne_of_gt h1z))).preimage_null hvol0
          have hae_z : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) δ)), volume (Prod.mk z ⁻¹' (φ ⁻¹' s)) = 0 := by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
            exact hzero z hz
          rw [lintegral_congr_ae hae_z, lintegral_zero]
        have hcomp_p : AEStronglyMeasurable (fun p : ℝ × (Fin (n + 1) → ℝ) => onSimplex (n + 1) g (φ p))
            ((volume.restrict (Ioo (0 : ℝ) δ)).prod volume) :=
          hg_m.comp_quasiMeasurePreserving hφ_qmp
        have hmp_res : MeasurePreserving e
            (volume.restrict {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ})
            ((volume.restrict (Ioo (0 : ℝ) δ)).prod volume) := by
          have hpre : {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ} =
              e ⁻¹' ((Ioo (0 : ℝ) δ) ×ˢ Set.univ) := by
            ext t; simp [e, MeasurableEquiv.piFinSuccAbove]
          have h := measurePreserving_restrict_preimage hmp ((measurableSet_Ioo (a := (0 : ℝ)) (b := δ)).prod MeasurableSet.univ)
          rw [← hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h
          exact h
        have hpull := hcomp_p.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving
        refine hpull.congr (Filter.Eventually.of_forall fun t => ?_)
        change onSimplex (n + 1) g ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j => t ((Fin.last (n + 1)).succAbove j))) = _
        congr 2
        ext j
        have hj : (Fin.last (n + 1)).succAbove j = j.castSucc := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hj]
      have heq_F : F_raw = {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ}.indicator
          (fun t => onSimplex (n + 1) g ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j => t j.castSucc))) := by
        ext t
        by_cases ht : t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ
        · simp only [F_raw, Set.indicator_of_mem (show t ∈ {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ} from ht), ht, ↓reduceIte]
        · simp only [F_raw, Set.indicator_of_notMem (show t ∉ {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Ioo (0 : ℝ) δ} from ht), ht, ↓reduceIte]
      rw [heq_F]
      exact (aestronglyMeasurable_indicator_iff
        ((measurableSet_Ioo (a := (0 : ℝ)) (b := δ)).preimage
          (continuous_apply (Fin.last (n + 1))).measurable)).mpr h1
    have hF_meas : AEStronglyMeasurable F_raw (μSimplex (n + 2)) := hF_meas_vol.restrict
    have hF_sq_int : Integrable (fun t => (onSimplex (n + 2) F_raw t) ^ 2) volume := by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
      have hmp_symm : MeasurePreserving e.symm volume volume :=
        (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
      rw [← hmp_symm.integrable_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
      change Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (e.symm p)) ^ 2)
        (volume.prod volume)
      have hprod_eq : (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (e.symm p)) ^ 2) =
          fun p => if p.1 ∈ Ioo (0 : ℝ) δ then (onSimplex (n + 1) g ((1 - p.1)⁻¹ • p.2)) ^ 2 else 0 := by
        ext ⟨z, x⟩
        have hinit : (fun j : Fin (n + 1) =>
            ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z x) j.castSucc) = x := by
          ext j
          have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
            ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
            split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hj, Fin.insertNth_apply_succAbove]
        by_cases hz : z ∈ Ioo (0 : ℝ) δ
        · have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
          have hmem_iff : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2) ↔
              (1 - z)⁻¹ • x ∈ simplex (n + 1) := by
            rw [mem_simplex_insertNth]
            constructor
            · rintro ⟨hx, _, hsum⟩
              have hsc : x ∈ scaledSimplex (n + 1) (1 - z) := ⟨hx.1, by linarith⟩
              exact (mem_scaledSimplex_smul h1z ((1 - z)⁻¹ • x)).mp (by rwa [smul_inv_smul₀ (ne_of_gt h1z)])
            · intro hmem
              have hsc : x ∈ scaledSimplex (n + 1) (1 - z) := by
                have h1 := (mem_scaledSimplex_smul h1z ((1 - z)⁻¹ • x)).mpr hmem
                rwa [smul_inv_smul₀ (ne_of_gt h1z)] at h1
              exact ⟨⟨hsc.1, le_trans hsc.2 (by linarith [hz.1])⟩, le_of_lt hz.1, by linarith [hsc.2]⟩
          change (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)) ^ 2 = _
          by_cases hm : (1 - z)⁻¹ • x ∈ simplex (n + 1)
          · have hm' := hmem_iff.mpr hm
            simp only [onSimplex, Set.indicator_of_mem hm', Set.indicator_of_mem hm, F_raw,
              Fin.insertNth_apply_same, hinit, hz, ↓reduceIte]
          · have hm' : (Fin.last (n + 1)).insertNth z x ∉ simplex (n + 2) := fun h => hm (hmem_iff.mp h)
            simp only [onSimplex, Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, hz, ↓reduceIte]
        · change (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)) ^ 2 = _
          by_cases hm : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2)
          · rw [onSimplex, Set.indicator_of_mem hm]
            simp only [F_raw, Fin.insertNth_apply_same, hz, ↓reduceIte, sq, mul_zero]
          · rw [onSimplex, Set.indicator_of_notMem hm]
            simp only [hz, ↓reduceIte, sq, mul_zero]
      rw [hprod_eq]
      rw [integrable_prod_iff]
      · refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
        · by_cases hz : z ∈ Ioo (0 : ℝ) δ
          · simp only [hz, ↓reduceIte]
            have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
            exact (L2Simplex.integrable_sq_onSimplex g).comp_smul (inv_ne_zero (ne_of_gt h1z))
          · simp [hz]
        · have heq_norm : (fun z : ℝ => ∫ x : Fin (n + 1) → ℝ,
              ‖if z ∈ Ioo (0 : ℝ) δ then (onSimplex (n + 1) g ((1 - z)⁻¹ • x)) ^ 2 else 0‖) =
              (Ioo (0 : ℝ) δ).indicator (fun z => (1 - z) ^ (n + 1) * ‖g‖ ^ 2) := by
            ext z
            by_cases hz : z ∈ Ioo (0 : ℝ) δ
            · simp only [hz, ↓reduceIte, Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
              have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
              have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
                (fun v => (onSimplex (n + 1) g v) ^ 2) (le_of_lt h1z)
              have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
              rw [hfin, smul_eq_mul] at hsc
              change ∫ x : Fin (n + 1) → ℝ, (onSimplex (n + 1) g ((1 - z)⁻¹ • x)) ^ 2 =
                (1 - z) ^ (n + 1) * I_func (n + 1) g at hsc
              rw [L2Simplex.I_func_eq_norm_sq] at hsc
              exact hsc
            · simp [hz]
          rw [heq_norm]
          exact ((((continuousOn_const.sub continuousOn_id).pow (n + 1)).mul continuousOn_const).integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
      · -- AEStronglyMeasurable on `volume.prod volume`
        have hm1 : AEStronglyMeasurable (fun t => (onSimplex (n + 2) F_raw t) ^ 2) volume := by
          have heq : (fun t => (onSimplex (n + 2) F_raw t) ^ 2) =
              (simplex (n + 2)).indicator (fun t => (F_raw t) ^ 2) := by
            ext t; by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm]
          rw [heq]
          exact (hF_meas_vol.pow 2).indicator (simplex_measurableSet (n + 2))
        have hm2 : AEStronglyMeasurable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
            (onSimplex (n + 2) F_raw (e.symm p)) ^ 2) (volume.prod volume) :=
          hm1.comp_quasiMeasurePreserving (by
            have h := hmp_symm.quasiMeasurePreserving
            rwa [Measure.volume_eq_prod] at h)
        simpa only [← hprod_eq] using hm2
    have hF_mem : MemLp F_raw 2 (μSimplex (n + 2)) := by
      rw [MeasureTheory.memLp_two_iff_integrable_sq hF_meas]
      change IntegrableOn (fun t => (F_raw t) ^ 2) (simplex (n + 2)) volume
      rw [← integrable_indicator_iff (simplex_measurableSet (n + 2))]
      have heq : (simplex (n + 2)).indicator (fun t => (F_raw t) ^ 2) = fun t => (onSimplex (n + 2) F_raw t) ^ 2 := by
        ext t; by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm]
      rwa [heq]
    let F : L2Simplex (n + 2) := hF_mem.toLp F_raw
    have hF_ae : (F : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)] F_raw := MemLp.coeFn_toLp hF_mem
    -- Compute `I(F)` and `J_{i.castSucc}(F)` via `single_coord_slicing_I` and `last_coord_slicing_J`
    have hI_F : ‖F‖ ^ 2 = ‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1) := by
      rw [← L2Simplex.I_func_eq_norm_sq]
      have hI_congr : I_func (n + 2) F = I_func (n + 2) F_raw := by
        unfold I_func; refine integral_congr_ae ?_
        have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
        filter_upwards [h1] with t ht
        by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
      rw [hI_congr, single_coord_slicing_I (Fin.last (n + 1)) hF_sq_int]
      have hsub : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (le_of_lt hδ1)
      have hcongr : ∫ z in Ioo (0 : ℝ) 1,
          (1 - z) ^ (n + 1) * I_func (n + 1) (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
          ∫ z in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) δ).indicator (fun z => ‖g‖ ^ 2 * (1 - z) ^ (n + 1)) z := by
        refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        have h1z : 0 < 1 - z := sub_pos.mpr hz.2
        have hslice : ∀ v : Fin (n + 1) → ℝ,
            onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v)) =
            if z ∈ Ioo (0 : ℝ) δ then onSimplex (n + 1) g v else 0 := by
          intro v
          have hinit : (fun j : Fin (n + 1) =>
              ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z ((1 - z) • v)) j.castSucc) = (1 - z) • v := by
            ext j
            have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
              ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
              split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hj, Fin.insertNth_apply_succAbove]
          have hmem_iff : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∈ simplex (n + 2) ↔ v ∈ simplex (n + 1) := by
            rw [mem_simplex_insertNth]
            constructor
            · rintro ⟨h1, _, h2⟩; exact (mem_scaledSimplex_smul h1z v).mp ⟨h1.1, by linarith⟩
            · intro hv; have hsc := (mem_scaledSimplex_smul h1z v).mpr hv
              exact ⟨⟨hsc.1, le_trans hsc.2 (by linarith [hz.1])⟩, le_of_lt hz.1, by linarith [hsc.2]⟩
          by_cases hv : v ∈ simplex (n + 1)
          · have hm := hmem_iff.mpr hv
            simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hv, F_raw,
              Fin.insertNth_apply_same, hinit, inv_smul_smul₀ (ne_of_gt h1z)]
          · have hm : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∉ simplex (n + 2) := fun h => hv (hmem_iff.mp h)
            simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hv, ite_self]
        by_cases hzd : z ∈ Ioo (0 : ℝ) δ
        · simp only [Set.indicator_of_mem hzd]
          have hI_g : I_func (n + 1) (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
              ‖g‖ ^ 2 := by
            rw [← L2Simplex.I_func_eq_norm_sq]; unfold I_func
            refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
            by_cases hv : v ∈ simplex (n + 1)
            · change ((simplex (n + 1)).indicator _ v) ^ 2 = (onSimplex (n + 1) g v) ^ 2
              rw [Set.indicator_of_mem hv, hslice v]; simp only [hzd, ↓reduceIte]
            · simp only [onSimplex, Set.indicator_of_notMem hv]
          rw [hI_g, mul_comm]
        · simp only [Set.indicator_of_notMem hzd]
          have hI0 : I_func (n + 1) (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) = 0 := by
            unfold I_func
            have h0 : (fun v : Fin (n + 1) → ℝ =>
                (onSimplex (n + 1) (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) v) ^ 2) =
                fun _ => 0 := by
              ext v
              by_cases hv : v ∈ simplex (n + 1)
              · change ((simplex (n + 1)).indicator _ v) ^ 2 = 0
                rw [Set.indicator_of_mem hv, hslice v]; simp only [hzd, ↓reduceIte, sq, mul_zero]
              · simp [onSimplex, Set.indicator_of_notMem hv]
            rw [h0, integral_zero]
          rw [hI0, mul_zero]
      rw [hcongr, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub, integral_const_mul]
    have hJ_F : ∀ i : Fin (n + 1),
        J_func i.castSucc F = J_func i g * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 2) := by
      intro i
      have hJ_congr : J_func i.castSucc F = J_func i.castSucc F_raw := by
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i.castSucc
        have hmpi : MeasurePreserving ei.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
        have hvol : onSimplex (n + 2) F =ᵐ[volume] onSimplex (n + 2) F_raw := by
          have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
          filter_upwards [h1] with t ht
          by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
        have hprod : ∀ᵐ p : ℝ × (Fin (n + 1) → ℝ) ∂(volume.prod volume),
            onSimplex (n + 2) F (ei.symm p) = onSimplex (n + 2) F_raw (ei.symm p) := by
          rw [← Measure.volume_eq_prod]; exact hmpi.quasiMeasurePreserving.ae hvol
        unfold J_func
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)] with y hy
        congr 1; exact integral_congr_ae hy
      have hFJ_int : Integrable (fun y : Fin (n + 1) → ℝ => (T_op i.castSucc F_raw y) ^ 2) volume := by
        -- `F_raw =ᵐ F` so `T_op i.castSucc F_raw =ᵐ T_op i.castSucc F` and `(T_op i.castSucc F)^2` is integrable
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) i.castSucc
        have hmpi : MeasurePreserving ei.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i.castSucc).symm
        have hF1 := L2Simplex.integrable_onSimplex F
        have hF2 := L2Simplex.integrable_sq_onSimplex F
        have h1p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
            onSimplex (n + 2) F (i.castSucc.insertNth p.2 p.1)) (volume.prod volume) := by
          have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => onSimplex (n + 2) F (ei.symm p)) (volume.prod volume) := by
            rw [← Measure.volume_eq_prod]; exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hF1
          exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
        have h2p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
            (onSimplex (n + 2) F (i.castSucc.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
          have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F (ei.symm p)) ^ 2) (volume.prod volume) := by
            rw [← Measure.volume_eq_prod]; exact (hmpi.integrable_comp_emb ei.symm.measurableEmbedding).mpr hF2
          exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
        have hJF_int : Integrable (fun y : Fin (n + 1) → ℝ => (T_op i.castSucc F y) ^ 2) volume := by
          refine h2p.integral_prod_left.mono' (h1p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
          filter_upwards [h1p.prod_right_ae, h2p.prod_right_ae] with y hy1 hy2
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          by_cases hy : y ∈ simplex (n + 1)
          · let L : ℝ := 1 - ∑ j : Fin (n + 1), y j
            have hL0 : 0 ≤ L := by simp only [L]; linarith [hy.2]
            have hL1 : L ≤ 1 := by
              simp only [L]; have hsum0 : 0 ≤ ∑ j : Fin (n + 1), y j := Finset.sum_nonneg fun j _ => hy.1 j; linarith
            have hsupp : ∀ s : ℝ, s ∉ Icc 0 L → onSimplex (n + 2) F (i.castSucc.insertNth s y) = 0 := fun s hs =>
              Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) F
            have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 2) F (i.castSucc.insertNth s y)) ^ 2 :=
              integral_nonneg fun s => sq_nonneg _
            exact le_trans (bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2) (by nlinarith)
          · have hT0 : T_op i.castSucc F y = 0 := by
              unfold T_op onSimplex
              have : (fun s : ℝ => (simplex (n + 2)).indicator F (i.castSucc.insertNth s y)) = fun _ => 0 := by
                ext s; exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') F
              rw [this, integral_zero]
            rw [hT0, sq, mul_zero]; exact integral_nonneg fun s => sq_nonneg _
        have hvol : onSimplex (n + 2) F =ᵐ[volume] onSimplex (n + 2) F_raw := by
          have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
          filter_upwards [h1] with t ht
          by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
        have hprod : ∀ᵐ p : ℝ × (Fin (n + 1) → ℝ) ∂(volume.prod volume),
            onSimplex (n + 2) F (ei.symm p) = onSimplex (n + 2) F_raw (ei.symm p) := by
          rw [← Measure.volume_eq_prod]; exact hmpi.quasiMeasurePreserving.ae hvol
        refine hJF_int.congr ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)] with y hy
        congr 1; exact integral_congr_ae hy
      rw [hJ_congr, last_coord_slicing_J i hFJ_int]
      have hsub : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right (le_of_lt hδ1)
      have hcongr : ∫ z in Ioo (0 : ℝ) 1,
          (1 - z) ^ (n + 2) * J_func i (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
          ∫ z in Ioo (0 : ℝ) 1, (Ioo (0 : ℝ) δ).indicator (fun z => J_func i g * (1 - z) ^ (n + 2)) z := by
        refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        have h1z : 0 < 1 - z := sub_pos.mpr hz.2
        have hslice : ∀ v : Fin (n + 1) → ℝ,
            onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v)) =
            if z ∈ Ioo (0 : ℝ) δ then onSimplex (n + 1) g v else 0 := by
          intro v
          have hinit : (fun j : Fin (n + 1) =>
              ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z ((1 - z) • v)) j.castSucc) = (1 - z) • v := by
            ext j
            have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
              ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
              split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
            rw [hj, Fin.insertNth_apply_succAbove]
          have hmem_iff : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∈ simplex (n + 2) ↔ v ∈ simplex (n + 1) := by
            rw [mem_simplex_insertNth]
            constructor
            · rintro ⟨h1, _, h2⟩; exact (mem_scaledSimplex_smul h1z v).mp ⟨h1.1, by linarith⟩
            · intro hv; have hsc := (mem_scaledSimplex_smul h1z v).mpr hv
              exact ⟨⟨hsc.1, le_trans hsc.2 (by linarith [hz.1])⟩, le_of_lt hz.1, by linarith [hsc.2]⟩
          by_cases hv : v ∈ simplex (n + 1)
          · have hm := hmem_iff.mpr hv
            simp only [onSimplex, Set.indicator_of_mem hm, Set.indicator_of_mem hv, F_raw,
              Fin.insertNth_apply_same, hinit, inv_smul_smul₀ (ne_of_gt h1z)]
          · have hm : (Fin.last (n + 1)).insertNth z ((1 - z) • v) ∉ simplex (n + 2) := fun h => hv (hmem_iff.mp h)
            simp only [onSimplex, Set.indicator_of_notMem hm, Set.indicator_of_notMem hv, ite_self]
        by_cases hzd : z ∈ Ioo (0 : ℝ) δ
        · simp only [Set.indicator_of_mem hzd]
          have hJ_g : J_func i (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) =
              J_func i g := by
            unfold J_func; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
            dsimp only
            congr 1; unfold T_op; refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
            by_cases hm : i.insertNth s y ∈ simplex (n + 1)
            · change (simplex (n + 1)).indicator _ (i.insertNth s y) = onSimplex (n + 1) g (i.insertNth s y)
              rw [Set.indicator_of_mem hm, hslice (i.insertNth s y)]; simp only [hzd, ↓reduceIte]
            · simp only [onSimplex, Set.indicator_of_notMem hm]
          rw [hJ_g, mul_comm]
        · simp only [Set.indicator_of_notMem hzd]
          have hJ0 : J_func i (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) = 0 := by
            unfold J_func
            have h0 : (fun y : Fin n → ℝ =>
                (T_op i (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) y) ^ 2) =
                fun _ => 0 := by
              ext y
              have hT0 : T_op i (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) y = 0 := by
                unfold T_op
                have h0s : (fun s : ℝ => onSimplex (n + 1) (fun v => onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z ((1 - z) • v))) (i.insertNth s y)) = fun _ => 0 := by
                  ext s
                  by_cases hm : i.insertNth s y ∈ simplex (n + 1)
                  · change (simplex (n + 1)).indicator _ (i.insertNth s y) = 0
                    rw [Set.indicator_of_mem hm, hslice (i.insertNth s y)]; simp only [hzd, ↓reduceIte]
                  · simp [onSimplex, Set.indicator_of_notMem hm]
                rw [h0s, integral_zero]
              rw [hT0, sq, mul_zero]
            rw [h0, integral_zero]
          rw [hJ0, mul_zero]
      rw [hcongr, setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub, integral_const_mul]
    -- Compare the Rayleigh quotient of `F` with `(1 - δ) * c_val`
    have hD_pos : 0 < ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1) := by
      have hcont : ContinuousOn (fun z : ℝ => (1 - z) ^ (n + 1)) (Icc 0 δ) :=
        (continuousOn_const.sub continuousOn_id).pow (n + 1)
      rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (le_of_lt hδ0)]
      exact intervalIntegral.integral_pos hδ0 hcont
        (fun z hz => pow_nonneg (by linarith [hz.2, hδ1]) _)
        ⟨0, left_mem_Icc.mpr (le_of_lt hδ0), by norm_num⟩
    have hratio : (1 - δ) * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1) ≤
        ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 2) := by
      rw [← integral_const_mul]
      have h1 : IntegrableOn (fun z : ℝ => (1 - δ) * (1 - z) ^ (n + 1)) (Ioo 0 δ) volume :=
        ((((continuousOn_const.sub continuousOn_id).pow (n + 1)).integrableOn_Icc (a := (0 : ℝ)) (b := δ)).mono_set Ioo_subset_Icc_self).const_mul _
      have h2 : IntegrableOn (fun z : ℝ => (1 - z) ^ (n + 2)) (Ioo 0 δ) volume :=
        (((continuousOn_const.sub continuousOn_id).pow (n + 2)).integrableOn_Icc (a := (0 : ℝ)) (b := δ)).mono_set Ioo_subset_Icc_self
      refine setIntegral_mono_on h1 h2 measurableSet_Ioo fun z hz => ?_
      have h1z : 0 ≤ (1 - z) ^ (n + 1) := pow_nonneg (by linarith [hz.2, hδ1]) _
      have hpow : (1 - z) ^ (n + 2) = (1 - z) * (1 - z) ^ (n + 1) := by ring
      rw [hpow]
      exact mul_le_mul_of_nonneg_right (by linarith [hz.2]) h1z
    have hray : ∑ j : Fin (n + 2), Fin.snoc (α := fun _ => ℝ) u (0 : ℝ) j * J_func j F ≤
        M_var (Fin.snoc (α := fun _ => ℝ) u (0 : ℝ)) * ‖F‖ ^ 2 := by
      rw [← inner_A_u_self]; exact inner_A_u_le_M_var _ F
    rw [Fin.sum_univ_castSucc] at hray
    simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero, hJ_F, hI_F] at hray
    have hfac : ∑ i : Fin (n + 1), u i * (J_func i g * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 2)) =
        (∑ i : Fin (n + 1), u i * J_func i g) * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 2) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfac] at hray
    have hg_sq_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    have hsum_eq : ∑ i : Fin (n + 1), u i * J_func i g = c_val * ‖g‖ ^ 2 := by
      simp only [c_val]; field_simp [ne_of_gt hg_sq_pos]
    rw [hsum_eq] at hray
    have h_1δc : (1 - δ) * c_val ≤ M_var (Fin.snoc u (0 : ℝ)) := by
      have h1 : (1 - δ) * c_val * (‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1)) ≤
          M_var (Fin.snoc u (0 : ℝ)) * (‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1)) := by
        have hc_nn : 0 ≤ c_val := div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hu i) (integral_nonneg fun _ => sq_nonneg _)) (le_of_lt hg_sq_pos)
        calc (1 - δ) * c_val * (‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1))
            = c_val * ‖g‖ ^ 2 * ((1 - δ) * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1)) := by ring
          _ ≤ c_val * ‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 2) :=
              mul_le_mul_of_nonneg_left hratio (mul_nonneg hc_nn (le_of_lt hg_sq_pos))
          _ ≤ M_var (Fin.snoc u (0 : ℝ)) * (‖g‖ ^ 2 * ∫ z in Ioo (0 : ℝ) δ, (1 - z) ^ (n + 1)) := hray
      exact le_of_mul_le_mul_right h1 (mul_pos hg_sq_pos hD_pos)
    have hδ_le : δ ≤ ε / (2 * M_var u + 1) := min_le_right _ _
    have hδM : δ * M_var u ≤ ε / 2 := by
      have hden : 0 < 2 * M_var u + 1 := by linarith
      have h1 : δ * (2 * M_var u + 1) ≤ ε := (le_div_iff₀ hden).mp hδ_le
      nlinarith
    have hδc : δ * c_val ≤ ε / 2 := le_trans (mul_le_mul_of_nonneg_left hc_le (le_of_lt hδ0)) hδM
    nlinarith
  exact le_antisymm hle hge

/-! ### Strong Continuity of `L²`-Isometric Dilation & Unconditional Step 1 -/

/-- **Strong Continuity of `L²`-Isometric Dilation on `Δ_r`:**
For any `g ∈ L²(Δ_r)` with `‖g‖ = 1`, there exists `δ ∈ (0, 1)` such that for all `z ∈ [0, δ]`,
`1/2 ≤ ∫ x, (1 - z)^{-r/2} onSimplex r g ((1 - z)⁻¹ • x) * onSimplex r g x`. -/
theorem dilation_inner_ge_half {r : ℕ} {g : L2Simplex r} (hg_norm : ‖g‖ = 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ z ∈ Icc (0 : ℝ) δ,
      (1 / 2 : ℝ) ≤ ∫ x : Fin r → ℝ,
        ((1 - z) ^ (-(r : ℝ) / 2) * onSimplex r g ((1 - z)⁻¹ • x)) * onSimplex r g x := by
  have hg_mem_vol : MemLp (onSimplex r g) (ENNReal.ofReal 2) volume := by
    have h2 : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2, MeasureTheory.memLp_two_iff_integrable_sq (L2Simplex.integrable_onSimplex g).aestronglyMeasurable]
    exact L2Simplex.integrable_sq_onSimplex g
  -- Approximate `onSimplex r g` in `L²(ℝ^r)` by a continuous compactly supported function `φ`
  have hε0 : (0 : ℝ) < (1 / 12 : ℝ) ^ 2 := by norm_num
  have h2pos : (0 : ℝ) < 2 := by norm_num
  obtain ⟨φ, hφ_supp, hφ_approx, hφ_cont, _⟩ :=
    hg_mem_vol.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) h2pos hε0
  -- Choose `R > 0` with `tsupport φ ⊆ closedBall 0 R` and `M ≥ 0` bounding `|φ|`
  obtain ⟨R, hR_sub⟩ := hφ_supp.isBounded.subset_closedBall (0 : Fin r → ℝ)
  let R' : ℝ := max R 1
  have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hφ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Fin r → ℝ, |φ x| ≤ M := by
    obtain ⟨M, hM⟩ := hφ_supp.exists_bound_of_continuous hφ_cont
    exact ⟨max M 0, le_max_right _ _, fun x => le_trans (by simpa using hM x) (le_max_left _ _)⟩
  obtain ⟨M, hM0, hM_bound⟩ := hφ_bdd
  -- For `z ∈ [0, 1/2]`, `D_z φ(x) := (1 - z)^{-r/2} φ((1 - z)⁻¹ • x)` converges pointwise to `φ(x)`
  -- and is uniformly dominated on `closedBall 0 R'`!
  let D : ℝ → ((Fin r → ℝ) → ℝ) → (Fin r → ℝ) → ℝ :=
    fun z h x => (1 - z) ^ (-(r : ℝ) / 2) * h ((1 - z)⁻¹ • x)
  have hD_isom : ∀ (z : ℝ) (hz : z < 1) (h : (Fin r → ℝ) → ℝ),
      ∫ x : Fin r → ℝ, (D z h x) ^ 2 = ∫ v : Fin r → ℝ, (h v) ^ 2 := by
    intro z hz h
    have h1z : 0 < 1 - z := sub_pos.mpr hz
    have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin r → ℝ)))
      (fun v => (h v) ^ 2) (le_of_lt h1z)
    have hfin : Module.finrank ℝ (Fin r → ℝ) = r := by simp
    rw [hfin, smul_eq_mul] at hsc
    have hpow : ((1 - z) ^ (-(r : ℝ) / 2)) ^ 2 * (1 - z) ^ r = 1 := by
      rw [← Real.rpow_natCast (1 - z) r, ← Real.rpow_natCast ((1 - z) ^ _) 2,
        ← Real.rpow_mul (le_of_lt h1z), ← Real.rpow_add h1z]
      have hexp : -(r : ℝ) / 2 * (2 : ℕ) + (r : ℝ) = 0 := by push_cast; ring
      rw [hexp, Real.rpow_zero]
    have hcongr : (fun x : Fin r → ℝ => (D z h x) ^ 2) =
        fun x => ((1 - z) ^ (-(r : ℝ) / 2)) ^ 2 * (h ((1 - z)⁻¹ • x)) ^ 2 := by
      ext x; simp only [D, mul_pow]
    rw [hcongr, integral_const_mul, hsc, ← mul_assoc, hpow, one_mul]
  -- By dominated convergence, `∫ (D z φ x - φ x)^2 dx → 0` as `z → 0` within `Icc 0 (1/2)`
  have hlim_φ : Tendsto (fun z : ℝ => ∫ x : Fin r → ℝ, (D z φ x - φ x) ^ 2)
      (𝓝[Icc (0 : ℝ) (1 / 2)] 0) (𝓝 0) := by
    suffices Tendsto (fun z : ℝ => ∫ x : Fin r → ℝ, (D z φ x - φ x) ^ 2)
        (𝓝[Icc (0 : ℝ) (1 / 2)] 0) (𝓝 (∫ _x : Fin r → ℝ, (0 : ℝ))) by
      simpa only [integral_zero] using this
    let B : (Fin r → ℝ) → ℝ := (Metric.closedBall (0 : Fin r → ℝ) R').indicator
      (fun _ => (((1 / 2 : ℝ) ^ (-(r : ℝ) / 2) + 1) * M) ^ 2)
    have hB_int : Integrable B volume :=
      (integrableOn_const (by exact (MeasureTheory.measure_closedBall_lt_top).ne)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hB_int ?_
    · refine eventually_nhdsWithin_of_forall fun z hz => ?_
      have hcont_z : Continuous (fun x => (D z φ x - φ x) ^ 2) := by
        have : Continuous (D z φ) := continuous_const.mul (hφ_cont.comp (continuous_const_smul (1 - z)⁻¹))
        exact (this.sub hφ_cont).pow 2
      exact hcont_z.aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun z hz => Filter.Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1z_ge : (1 / 2 : ℝ) ≤ 1 - z := by linarith [hz.2]
      have h1z_pos : 0 < 1 - z := by linarith
      have h1z_le1 : 1 - z ≤ 1 := by linarith [hz.1]
      have hpow_le : (1 - z) ^ (-(r : ℝ) / 2) ≤ (1 / 2 : ℝ) ^ (-(r : ℝ) / 2) := by
        have hneg : -(r : ℝ) / 2 ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) r]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) h1z_ge hneg
      by_cases hx : x ∈ Metric.closedBall (0 : Fin r → ℝ) R'
      · simp only [B, Set.indicator_of_mem hx]
        have h1 : |D z φ x - φ x| ≤ ((1 / 2 : ℝ) ^ (-(r : ℝ) / 2) + 1) * M := by
          calc |D z φ x - φ x| ≤ |D z φ x| + |φ x| := abs_sub _ _
            _ = (1 - z) ^ (-(r : ℝ) / 2) * |φ ((1 - z)⁻¹ • x)| + |φ x| := by
                simp only [D, abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1z_pos _)]
            _ ≤ (1 / 2 : ℝ) ^ (-(r : ℝ) / 2) * M + M :=
                add_le_add (mul_le_mul hpow_le (hM_bound _) (abs_nonneg _) (by positivity)) (hM_bound x)
            _ = ((1 / 2 : ℝ) ^ (-(r : ℝ) / 2) + 1) * M := by ring
        have hsq := mul_self_le_mul_self (abs_nonneg _) h1
        simpa only [← sq, sq_abs] using hsq
      · simp only [B, Set.indicator_of_notMem hx]
        have hx_gt : R < ‖x‖ := by
          simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact lt_of_le_of_lt (le_max_left R 1) hx
        have hφx : φ x = 0 := by
          by_contra hne
          have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
          have hle : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hmem
          linarith
        have hφsx : φ ((1 - z)⁻¹ • x) = 0 := by
          by_contra hne
          have hmem : (1 - z)⁻¹ • x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
          have hle : ‖(1 - z)⁻¹ • x‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR_sub hmem
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt h1z_pos))] at hle
          have hge1 : 1 ≤ (1 - z)⁻¹ := one_le_inv₀ h1z_pos |>.mpr h1z_le1
          have : ‖x‖ ≤ (1 - z)⁻¹ * ‖x‖ := le_mul_of_one_le_left (norm_nonneg x) hge1
          linarith
        simp [D, hφx, hφsx]
    · refine Filter.Eventually.of_forall fun x => ?_
      have h1 : Tendsto (fun z : ℝ => (1 - z) ^ (-(r : ℝ) / 2)) (𝓝[Icc (0 : ℝ) (1 / 2)] 0) (𝓝 1) := by
        have hc : ContinuousAt (fun z : ℝ => (1 - z) ^ (-(r : ℝ) / 2)) 0 := by
          refine ContinuousAt.rpow (continuousAt_const.sub continuousAt_id) continuousAt_const ?_
          left; norm_num
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun z : ℝ => φ ((1 - z)⁻¹ • x)) (𝓝[Icc (0 : ℝ) (1 / 2)] 0) (𝓝 (φ x)) := by
        have hc_inv : ContinuousAt (fun z : ℝ => (1 - z)⁻¹) 0 :=
          (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
        have hc : ContinuousAt (fun z : ℝ => φ ((1 - z)⁻¹ • x)) 0 :=
          hφ_cont.continuousAt.comp (hc_inv.smul continuousAt_const)
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have h3 := ((h1.mul h2).sub (tendsto_const_nhds (x := φ x))).pow 2
      simpa only [D, one_mul, sub_self, zero_pow two_ne_zero] using h3
  -- Extract `δ ∈ (0, 1/2]` such that `∫ (D z φ x - φ x)^2 ≤ (1/6)^2` for all `z ∈ [0, δ]`
  have hmem_nhds := hlim_φ (Iio_mem_nhds (show (0 : ℝ) < (1 / 6 : ℝ) ^ 2 by norm_num))
  rw [Filter.mem_map, Metric.mem_nhdsWithin_iff] at hmem_nhds
  obtain ⟨η, hη_pos, hη_sub⟩ := hmem_nhds
  let δ : ℝ := min (1 / 2) (η / 2)
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨δ, hδ0, hδ1, fun z hz => ?_⟩
  have hz_ball : z ∈ Metric.ball (0 : ℝ) η ∩ Icc (0 : ℝ) (1 / 2) := by
    refine ⟨?_, hz.1, le_trans hz.2 (min_le_left _ _)⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz.1]
    exact lt_of_le_of_lt (le_trans hz.2 (min_le_right _ _)) (by linarith)
  have hφ_dz : ∫ x : Fin r → ℝ, (D z φ x - φ x) ^ 2 < (1 / 6 : ℝ) ^ 2 := hη_sub hz_ball
  -- Estimate `∫ (D z g - g)^2 ≤ 3 * (∫ (D z (g - φ))^2 + ∫ (D z φ - φ)^2 + ∫ (φ - g)^2)`
  have hgφ_sq : ∫ x : Fin r → ℝ, (onSimplex r g x - φ x) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by
    convert hφ_approx using 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  have h1z : 0 < 1 - z := sub_pos.mpr (lt_of_le_of_lt hz.2 hδ1)
  have hDg_sq_int : Integrable (fun x => (D z (onSimplex r g) x) ^ 2) volume := by
    have heq : (fun x => (D z (onSimplex r g) x) ^ 2) =
        fun x => ((1 - z) ^ (-(r : ℝ) / 2)) ^ 2 * (onSimplex r g ((1 - z)⁻¹ • x)) ^ 2 := by
      ext x; simp only [D, mul_pow]
    rw [heq]
    exact ((L2Simplex.integrable_sq_onSimplex g).comp_smul (inv_ne_zero (ne_of_gt h1z))).const_mul _
  have hDg_g_int : Integrable (fun x => D z (onSimplex r g) x * onSimplex r g x) volume := by
    have hdom := (hDg_sq_int.add (L2Simplex.integrable_sq_onSimplex g))
    have hmeas1 : AEStronglyMeasurable (D z (onSimplex r g)) volume := by
      have hm := (L2Simplex.integrable_onSimplex g).aestronglyMeasurable
      exact (hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_smul_real (inv_ne_zero (ne_of_gt h1z)))).const_mul _
    refine hdom.mono' (hmeas1.mul (L2Simplex.integrable_onSimplex g).aestronglyMeasurable) ?_
    filter_upwards with x
    change |D z (onSimplex r g) x * onSimplex r g x| ≤ (D z (onSimplex r g) x) ^ 2 + (onSimplex r g x) ^ 2
    have h1 : 0 ≤ (|D z (onSimplex r g) x| - |onSimplex r g x|) ^ 2 := sq_nonneg _
    rw [sub_sq, sq_abs, sq_abs] at h1
    rw [abs_mul]
    nlinarith
  have hφ_sq_int : Integrable (fun x => (φ x) ^ 2) volume :=
    ((continuous_pow 2).comp hφ_cont).integrable_of_hasCompactSupport
      (hφ_supp.comp_left (g := fun y : ℝ => y ^ 2) (by norm_num))
  have hDφ_sq_int : Integrable (fun x => (D z φ x) ^ 2) volume := by
    have heq : (fun x => (D z φ x) ^ 2) = fun x => ((1 - z) ^ (-(r : ℝ) / 2)) ^ 2 * (φ ((1 - z)⁻¹ • x)) ^ 2 := by
      ext x; simp only [D, mul_pow]
    rw [heq]; exact (hφ_sq_int.comp_smul (inv_ne_zero (ne_of_gt h1z))).const_mul _
  have hg_mem_2 : MemLp (onSimplex r g) 2 volume := by
    rwa [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hg_mem_vol
  have hgφ_int : Integrable (fun x => (onSimplex r g x - φ x) ^ 2) volume := by
    have hmem_sub : MemLp (fun x => onSimplex r g x - φ x) 2 volume :=
      hg_mem_2.sub ((MeasureTheory.memLp_two_iff_integrable_sq hφ_cont.aestronglyMeasurable).mpr hφ_sq_int)
    exact (MeasureTheory.memLp_two_iff_integrable_sq hmem_sub.aestronglyMeasurable).mp hmem_sub
  have hD_diff_int : Integrable (fun x => (D z (fun y => onSimplex r g y - φ y) x) ^ 2) volume := by
    have heq : (fun x => (D z (fun y => onSimplex r g y - φ y) x) ^ 2) =
        fun x => ((1 - z) ^ (-(r : ℝ) / 2)) ^ 2 * (onSimplex r g ((1 - z)⁻¹ • x) - φ ((1 - z)⁻¹ • x)) ^ 2 := by
      ext x; simp only [D, mul_pow]
    rw [heq]; exact (hgφ_int.comp_smul (inv_ne_zero (ne_of_gt h1z))).const_mul _
  have hDφ_diff_int : Integrable (fun x => (D z φ x - φ x) ^ 2) volume := by
    have hDφ_cont : Continuous (D z φ) := continuous_const.mul (hφ_cont.comp (continuous_const_smul (1 - z)⁻¹))
    have hm1 := (MeasureTheory.memLp_two_iff_integrable_sq hDφ_cont.aestronglyMeasurable).mpr hDφ_sq_int
    have hm2 := (MeasureTheory.memLp_two_iff_integrable_sq hφ_cont.aestronglyMeasurable).mpr hφ_sq_int
    exact (MeasureTheory.memLp_two_iff_integrable_sq (hm1.sub hm2).aestronglyMeasurable).mp (hm1.sub hm2)
  have hDiff_sq_int : Integrable (fun x => (D z (onSimplex r g) x - onSimplex r g x) ^ 2) volume := by
    have heq : (fun x => (D z (onSimplex r g) x - onSimplex r g x) ^ 2) =
        fun x => (D z (onSimplex r g) x) ^ 2 - 2 * (D z (onSimplex r g) x * onSimplex r g x) +
          (onSimplex r g x) ^ 2 := by ext x; ring
    rw [heq]
    exact (hDg_sq_int.sub (hDg_g_int.const_mul 2)).add (L2Simplex.integrable_sq_onSimplex g)
  have hDiff_le : ∫ x : Fin r → ℝ, (D z (onSimplex r g) x - onSimplex r g x) ^ 2 ≤
      3 * (∫ x, (D z (fun y => onSimplex r g y - φ y) x) ^ 2) +
      3 * (∫ x, (D z φ x - φ x) ^ 2) +
      3 * (∫ x, (onSimplex r g x - φ x) ^ 2) := by
    have hpt : ∀ x : Fin r → ℝ,
        (D z (onSimplex r g) x - onSimplex r g x) ^ 2 ≤
          3 * (D z (fun y => onSimplex r g y - φ y) x) ^ 2 +
          3 * (D z φ x - φ x) ^ 2 +
          3 * (onSimplex r g x - φ x) ^ 2 := by
      intro x
      have hsplit : D z (onSimplex r g) x - onSimplex r g x =
          D z (fun y => onSimplex r g y - φ y) x + (D z φ x - φ x) - (onSimplex r g x - φ x) := by
        simp only [D]; ring
      rw [hsplit]
      nlinarith [sq_nonneg (D z (fun y => onSimplex r g y - φ y) x - (D z φ x - φ x)),
        sq_nonneg (D z (fun y => onSimplex r g y - φ y) x + (onSimplex r g x - φ x)),
        sq_nonneg ((D z φ x - φ x) + (onSimplex r g x - φ x))]
    have hmono := integral_mono hDiff_sq_int
      (((hD_diff_int.const_mul 3).add (hDφ_diff_int.const_mul 3)).add (hgφ_int.const_mul 3)) hpt
    change ∫ x : Fin r → ℝ, (D z (onSimplex r g) x - onSimplex r g x) ^ 2 ≤
      ∫ x : Fin r → ℝ, (3 * (D z (fun y => onSimplex r g y - φ y) x) ^ 2 +
        3 * (D z φ x - φ x) ^ 2 + 3 * (onSimplex r g x - φ x) ^ 2) at hmono
    have h12 : Integrable (fun x => 3 * (D z (fun y => onSimplex r g y - φ y) x) ^ 2 +
        3 * (D z φ x - φ x) ^ 2) volume :=
      (hD_diff_int.const_mul 3).add (hDφ_diff_int.const_mul 3)
    rw [integral_add h12 (hgφ_int.const_mul 3),
      integral_add (hD_diff_int.const_mul 3) (hDφ_diff_int.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  rw [hD_isom z (lt_of_le_of_lt hz.2 hδ1) (fun y => onSimplex r g y - φ y)] at hDiff_le
  have hDiff_lt_1 : ∫ x : Fin r → ℝ, (D z (onSimplex r g) x - onSimplex r g x) ^ 2 < 1 := by
    nlinarith
  have hexpand : ∫ x : Fin r → ℝ, (D z (onSimplex r g) x - onSimplex r g x) ^ 2 =
      2 - 2 * ∫ x : Fin r → ℝ, D z (onSimplex r g) x * onSimplex r g x := by
    have heq : (fun x => (D z (onSimplex r g) x - onSimplex r g x) ^ 2) =
        fun x => (D z (onSimplex r g) x) ^ 2 - 2 * (D z (onSimplex r g) x * onSimplex r g x) +
          (onSimplex r g x) ^ 2 := by ext x; ring
    have hsub_i : Integrable (fun x => (D z (onSimplex r g) x) ^ 2 -
        2 * (D z (onSimplex r g) x * onSimplex r g x)) volume :=
      hDg_sq_int.sub (hDg_g_int.const_mul 2)
    rw [heq, integral_add hsub_i (L2Simplex.integrable_sq_onSimplex g),
      integral_sub hDg_sq_int (hDg_g_int.const_mul 2), integral_const_mul,
      hD_isom z (lt_of_le_of_lt hz.2 hδ1) (onSimplex r g)]
    have hI : ∫ x : Fin r → ℝ, (onSimplex r g x) ^ 2 = 1 := by
      change I_func r g = 1
      rw [L2Simplex.I_func_eq_norm_sq, hg_norm, one_pow]
    rw [hI]; ring
  linarith

/-- **Unconditional Step 1 (Paper I Theorem 1.1(b) Step 1):**
If `u ∈ (0, ∞)^{n+1}` admits a maximizer `g ∈ L²(Δ_{n+1}) \ {0}` attaining `M_var u`,
then for every `b > 0`, `M_var u < M_var (Fin.snoc u b)` strictly. -/
theorem step1_maximizer_implies_strict_dim_mono {n : ℕ}
    {u : Fin (n + 1) → ℝ} (_hu : ∀ i, 0 ≤ u i) (hMu_pos : 0 < M_var u)
    {b : ℝ} (hb : 0 < b)
    {g : L2Simplex (n + 1)} (hg_ne : g ≠ 0)
    (hg_max : ∑ i : Fin (n + 1), u i * J_func i g = M_var u * ‖g‖ ^ 2) :
    M_var u < M_var (Fin.snoc u b) := by
  -- Normalize `g` to unit `L²` norm
  let g1 : L2Simplex (n + 1) := (‖g‖⁻¹ : ℝ) • g
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hg1_norm : ‖g1‖ = 1 := by
    simp [g1, norm_smul, inv_mul_cancel₀ (ne_of_gt hg_pos)]
  have hg1_I : I_func (n + 1) g1 = 1 := by rw [L2Simplex.I_func_eq_norm_sq, hg1_norm, one_pow]
  have hg1_J : ∑ i : Fin (n + 1), u i * J_func i g1 = M_var u := by
    rw [← inner_A_u_self]
    simp only [g1, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      inner_A_u_self, hg_max]
    field_simp [ne_of_gt hg_pos]
  -- Obtain `δ ∈ (0, 1)` from strong continuity of dilation
  obtain ⟨δ, hδ0, hδ1, hδ_inner⟩ := dilation_inner_ge_half hg1_norm
  set L : ℝ := 4 * M_var u / b + 1
  set ε : ℝ := δ * Real.exp (-L)
  have hL_pos : 0 < L := by positivity
  have hε_pos : 0 < ε := mul_pos hδ0 (Real.exp_pos _)
  have hε_lt_δ : ε < δ := by
    have : Real.exp (-L) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    have := mul_lt_mul_of_pos_left this hδ0
    simpa [ε] using this
  let F_raw := logDilationFun ε δ g1
  -- Show `F_raw` defines an element `F ∈ L²(Δ_{n+2})` with all integrability hypotheses of Phase A's theorem!
  have hF_meas_vol : AEStronglyMeasurable F_raw volume := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
    have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))
    have hg_m : AEStronglyMeasurable (onSimplex (n + 1) g1) volume :=
      (L2Simplex.integrable_onSimplex g1).aestronglyMeasurable
    let φ : ℝ × (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun p => (1 - p.1)⁻¹ • p.2
    have hφ_qmp : QuasiMeasurePreserving φ ((volume.restrict (Icc ε δ)).prod volume) volume := by
      refine ⟨by fun_prop, Measure.AbsolutelyContinuous.mk fun s hs hvol0 => ?_⟩
      rw [Measure.map_apply (by fun_prop) hs, Measure.prod_apply (hs.preimage (by fun_prop))]
      have hae_z : ∀ᵐ z ∂(volume.restrict (Icc ε δ)), volume (Prod.mk z ⁻¹' (φ ⁻¹' s)) = 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
        have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
        change volume ((fun x : Fin (n + 1) → ℝ => (1 - z)⁻¹ • x) ⁻¹' s) = 0
        exact (quasiMeasurePreserving_smul_real (inv_ne_zero (ne_of_gt h1z))).preimage_null hvol0
      rw [lintegral_congr_ae hae_z, lintegral_zero]
    have hcomp_p : AEStronglyMeasurable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
        p.1⁻¹ * (1 - p.1) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 (φ p))
        ((volume.restrict (Icc ε δ)).prod volume) :=
      (Measurable.aestronglyMeasurable (by fun_prop)).mul (hg_m.comp_quasiMeasurePreserving hφ_qmp)
    have hmp_res : MeasurePreserving e
        (volume.restrict {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ})
        ((volume.restrict (Icc ε δ)).prod volume) := by
      have hpre : {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ} =
          e ⁻¹' ((Icc ε δ) ×ˢ Set.univ) := by
        ext t; simp [e, MeasurableEquiv.piFinSuccAbove]
      have h := measurePreserving_restrict_preimage hmp ((measurableSet_Icc (a := ε) (b := δ)).prod MeasurableSet.univ)
      rw [← hpre, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] at h
      exact h
    have hpull : AEStronglyMeasurable (fun t : Fin (n + 2) → ℝ =>
        (t (Fin.last (n + 1)))⁻¹ * (1 - t (Fin.last (n + 1))) ^ (-(n + 1 : ℝ) / 2) *
          onSimplex (n + 1) g1 ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j => t j.castSucc)))
        (volume.restrict {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ}) := by
      refine (hcomp_p.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving).congr
        (Filter.Eventually.of_forall fun t => ?_)
      change (t (Fin.last (n + 1)))⁻¹ * (1 - t (Fin.last (n + 1))) ^ (-(n + 1 : ℝ) / 2) *
        onSimplex (n + 1) g1 ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j => t ((Fin.last (n + 1)).succAbove j))) = _
      congr 3
      ext j
      have hj : (Fin.last (n + 1)).succAbove j = j.castSucc := by
        ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
        split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
      rw [hj]
    have heq_F : F_raw = {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ}.indicator
        (fun t => (t (Fin.last (n + 1)))⁻¹ * (1 - t (Fin.last (n + 1))) ^ (-(n + 1 : ℝ) / 2) *
          onSimplex (n + 1) g1 ((1 - t (Fin.last (n + 1)))⁻¹ • (fun j => t j.castSucc))) := by
      ext t
      by_cases ht : t (Fin.last (n + 1)) ∈ Icc ε δ
      · simp only [F_raw, logDilationFun, Set.indicator_of_mem (show t ∈ {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ} from ht), ht, ↓reduceIte]
      · simp only [F_raw, logDilationFun, Set.indicator_of_notMem (show t ∉ {t : Fin (n + 2) → ℝ | t (Fin.last (n + 1)) ∈ Icc ε δ} from ht), ht, ↓reduceIte]
    rw [heq_F]
    exact (aestronglyMeasurable_indicator_iff
      ((measurableSet_Icc (a := ε) (b := δ)).preimage
        (continuous_apply (Fin.last (n + 1))).measurable)).mpr hpull
  have hF_meas : AEStronglyMeasurable F_raw (μSimplex (n + 2)) := hF_meas_vol.restrict
  have hF2 : Integrable (fun t : Fin (n + 2) → ℝ => (onSimplex (n + 2) F_raw t) ^ 2) volume := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
    rw [← hmp_symm.integrable_comp_emb e.symm.measurableEmbedding, Measure.volume_eq_prod]
    change Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (e.symm p)) ^ 2)
      (volume.prod volume)
    have hprod_eq : (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (e.symm p)) ^ 2) =
        fun p => if p.1 ∈ Icc ε δ then
          (p.1⁻¹ * (1 - p.1) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 ((1 - p.1)⁻¹ • p.2)) ^ 2 else 0 := by
      ext ⟨z, x⟩
      have hinit : (fun j : Fin (n + 1) =>
          ((Fin.last (n + 1)).insertNth (α := fun _ => ℝ) z x) j.castSucc) = x := by
        ext j
        have hj : j.castSucc = (Fin.last (n + 1)).succAbove j := by
          ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
          split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ]; omega
        rw [hj, Fin.insertNth_apply_succAbove]
      by_cases hz : z ∈ Icc ε δ
      · have hz_pos : 0 < z := lt_of_lt_of_le hε_pos hz.1
        have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
        have hmem_iff : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2) ↔
            (1 - z)⁻¹ • x ∈ simplex (n + 1) := by
          rw [mem_simplex_insertNth]
          constructor
          · rintro ⟨hx, _, hsum⟩
            exact (mem_scaledSimplex_smul h1z ((1 - z)⁻¹ • x)).mp (by rw [smul_inv_smul₀ (ne_of_gt h1z)]; exact ⟨hx.1, by linarith⟩)
          · intro hmem
            have hsc : x ∈ scaledSimplex (n + 1) (1 - z) := by
              have h1 := (mem_scaledSimplex_smul h1z ((1 - z)⁻¹ • x)).mpr hmem
              rwa [smul_inv_smul₀ (ne_of_gt h1z)] at h1
            exact ⟨⟨hsc.1, le_trans hsc.2 (by linarith)⟩, le_of_lt hz_pos, by linarith [hsc.2]⟩
        change (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)) ^ 2 = _
        by_cases hm : (1 - z)⁻¹ • x ∈ simplex (n + 1)
        · have hm' := hmem_iff.mpr hm
          simp only [onSimplex, Set.indicator_of_mem hm', Set.indicator_of_mem hm, F_raw, logDilationFun,
            Fin.insertNth_apply_same, hinit, hz, ↓reduceIte]
        · have hm' : (Fin.last (n + 1)).insertNth z x ∉ simplex (n + 2) := fun h => hm (hmem_iff.mp h)
          simp only [onSimplex, Set.indicator_of_notMem hm', Set.indicator_of_notMem hm, hz, ↓reduceIte,
            mul_zero, sq]
      · change (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)) ^ 2 = _
        by_cases hm : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2)
        · rw [onSimplex, Set.indicator_of_mem hm]
          simp only [F_raw, logDilationFun, Fin.insertNth_apply_same, hz, ↓reduceIte, sq, mul_zero]
        · rw [onSimplex, Set.indicator_of_notMem hm]
          simp only [hz, ↓reduceIte, sq, mul_zero]
    rw [hprod_eq, integrable_prod_iff]
    · refine ⟨Filter.Eventually.of_forall fun z => ?_, ?_⟩
      · by_cases hz : z ∈ Icc ε δ
        · simp only [hz, ↓reduceIte]
          have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
          have heq : (fun x : Fin (n + 1) → ℝ =>
              (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) ^ 2) =
              fun x => (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * (onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) ^ 2 := by
            ext x; ring
          rw [heq]
          exact ((L2Simplex.integrable_sq_onSimplex g1).comp_smul (inv_ne_zero (ne_of_gt h1z))).const_mul _
        · simp [hz]
      · have heq_norm : (fun z : ℝ => ∫ x : Fin (n + 1) → ℝ,
            ‖if z ∈ Icc ε δ then (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) ^ 2 else 0‖) =
            (Icc ε δ).indicator (fun z => (z⁻¹) ^ 2) := by
          ext z
          by_cases hz : z ∈ Icc ε δ
          · simp only [hz, ↓reduceIte, Set.indicator_of_mem hz, Real.norm_of_nonneg (sq_nonneg _)]
            have h1z : 0 < 1 - z := by linarith [hz.2, hδ1]
            have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin (n + 1) → ℝ)))
              (fun v => (onSimplex (n + 1) g1 v) ^ 2) (le_of_lt h1z)
            have hfin : Module.finrank ℝ (Fin (n + 1) → ℝ) = n + 1 := by simp
            rw [hfin, smul_eq_mul] at hsc
            have hI1 : ∫ v : Fin (n + 1) → ℝ, (onSimplex (n + 1) g1 v) ^ 2 = 1 := hg1_I
            rw [hI1, mul_one] at hsc
            have hpow : ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2 * (1 - z) ^ (n + 1) = 1 := by
              rw [← Real.rpow_natCast (1 - z) (n + 1), ← Real.rpow_natCast ((1 - z) ^ _) 2,
                ← Real.rpow_mul (le_of_lt h1z), ← Real.rpow_add h1z]
              have hexp : -(n + 1 : ℝ) / 2 * (2 : ℕ) + ((n + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
              rw [hexp, Real.rpow_zero]
            have heq : (fun x : Fin (n + 1) → ℝ =>
                (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) ^ 2) =
                fun x => ((z⁻¹) ^ 2 * ((1 - z) ^ (-(n + 1 : ℝ) / 2)) ^ 2) * (onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) ^ 2 := by
              ext x; ring
            rw [heq, integral_const_mul, hsc, mul_assoc, hpow, mul_one]
          · simp [hz]
        rw [heq_norm]
        exact ((continuousOn_id.inv₀ fun (z : ℝ) (hz : z ∈ Icc ε δ) => ne_of_gt (lt_of_lt_of_le hε_pos hz.1)).pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc
    · have hm1 : AEStronglyMeasurable (fun t => (onSimplex (n + 2) F_raw t) ^ 2) volume := by
        have heq : (fun t => (onSimplex (n + 2) F_raw t) ^ 2) =
            (simplex (n + 2)).indicator (fun t => (F_raw t) ^ 2) := by
          ext t; by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm]
        rw [heq]
        exact (hF_meas_vol.pow 2).indicator (simplex_measurableSet (n + 2))
      have hm2 : AEStronglyMeasurable (fun p : ℝ × (Fin (n + 1) → ℝ) =>
          (onSimplex (n + 2) F_raw (e.symm p)) ^ 2) (volume.prod volume) :=
        hm1.comp_quasiMeasurePreserving (by
          have h := hmp_symm.quasiMeasurePreserving
          rwa [Measure.volume_eq_prod] at h)
      simpa only [← hprod_eq] using hm2
  have hF_mem : MemLp F_raw 2 (μSimplex (n + 2)) := by
    rw [MeasureTheory.memLp_two_iff_integrable_sq hF_meas]
    change IntegrableOn (fun t => (F_raw t) ^ 2) (simplex (n + 2)) volume
    rw [← integrable_indicator_iff (simplex_measurableSet (n + 2))]
    have heq : (simplex (n + 2)).indicator (fun t => (F_raw t) ^ 2) = fun t => (onSimplex (n + 2) F_raw t) ^ 2 := by
      ext t; by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm]
    rwa [heq]
  let F : L2Simplex (n + 2) := hF_mem.toLp F_raw
  have hF_ae : (F : (Fin (n + 2) → ℝ) → ℝ) =ᵐ[μSimplex (n + 2)] F_raw := MemLp.coeFn_toLp hF_mem
  have hF_l1 : Integrable (onSimplex (n + 2) F_raw) volume := by
    have h1 := L2Simplex.integrable_onSimplex F
    refine h1.congr ?_
    have h2 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
    filter_upwards [h2] with t ht
    by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
  -- Helper: `(T_op j F_raw)^2` is integrable for EVERY coordinate `j : Fin (n + 2)`
  have hT2_int_any : ∀ j : Fin (n + 2), Integrable (fun y : Fin (n + 1) → ℝ => (T_op j F_raw y) ^ 2) volume := by
    intro j
    let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) j
    have hmpj : MeasurePreserving ej.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm
    have h1p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        onSimplex (n + 2) F_raw (j.insertNth p.2 p.1)) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => onSimplex (n + 2) F_raw (ej.symm p)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (hmpj.integrable_comp_emb ej.symm.measurableEmbedding).mpr hF_l1
      exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have h2p : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        (onSimplex (n + 2) F_raw (j.insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (ej.symm p)) ^ 2) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (hmpj.integrable_comp_emb ej.symm.measurableEmbedding).mpr hF2
      exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    refine h2p.integral_prod_left.mono' (h1p.integral_prod_left.aestronglyMeasurable.pow 2) ?_
    filter_upwards [h1p.prod_right_ae, h2p.prod_right_ae] with y hy1 hy2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hy : y ∈ simplex (n + 1)
    · let L' : ℝ := 1 - ∑ m : Fin (n + 1), y m
      have hL0 : 0 ≤ L' := by simp only [L']; linarith [hy.2]
      have hL1 : L' ≤ 1 := by
        simp only [L']; have hsum0 : 0 ≤ ∑ m : Fin (n + 1), y m := Finset.sum_nonneg fun m _ => hy.1 m; linarith
      have hsupp : ∀ s : ℝ, s ∉ Icc 0 L' → onSimplex (n + 2) F_raw (j.insertNth s y) = 0 := fun s hs =>
        Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨_, h1, h2⟩; exact hs ⟨h1, h2⟩) F_raw
      have hnn : 0 ≤ ∫ s : ℝ, (onSimplex (n + 2) F_raw (j.insertNth s y)) ^ 2 :=
        integral_nonneg fun s => sq_nonneg _
      exact le_trans (bochner_cauchy_schwarz_Icc hL0 hsupp hy1 hy2) (by nlinarith)
    · have hT0 : T_op j F_raw y = 0 := by
        unfold T_op onSimplex
        have : (fun s : ℝ => (simplex (n + 2)).indicator F_raw (j.insertNth s y)) = fun _ => 0 := by
          ext s; exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hy', _, _⟩; exact hy hy') F_raw
        rw [this, integral_zero]
      rw [hT0, sq, mul_zero]; exact integral_nonneg fun s => sq_nonneg _
  -- Check `hFubini_prod` via `|F_raw(x, z) g1(x)| ≤ (F_raw(x, z)^2 + (z ∈ [ε, δ]) g1(x)^2)`
  have hFubini_prod : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
      onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth p.2 p.1) * onSimplex (n + 1) g1 p.1)
      (volume.prod volume) := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1))
    have hmp_symm : MeasurePreserving e.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n + 1))).symm
    have hF2_swap : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth p.2 p.1)) ^ 2) (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) => (onSimplex (n + 2) F_raw (e.symm p)) ^ 2)
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]; exact (hmp_symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF2
      exact (Measure.measurePreserving_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have hg2_prod : Integrable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        (onSimplex (n + 1) g1 p.1) ^ 2 * (Icc ε δ).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) :=
      (L2Simplex.integrable_sq_onSimplex g1).mul_prod
        ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
    have hm_F : AEStronglyMeasurable (fun p : (Fin (n + 1) → ℝ) × ℝ =>
        onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth p.2 p.1)) (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : ℝ × (Fin (n + 1) → ℝ) => onSimplex (n + 2) F_raw (e.symm p))
          (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact hF_l1.aestronglyMeasurable.comp_quasiMeasurePreserving hmp_symm.quasiMeasurePreserving
      exact h1.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
    refine (hF2_swap.add hg2_prod).mono'
      (hm_F.mul (L2Simplex.integrable_onSimplex g1).aestronglyMeasurable.comp_fst) ?_
    filter_upwards with ⟨x, z⟩
    change |onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x) * onSimplex (n + 1) g1 x| ≤
      (onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)) ^ 2 +
        (onSimplex (n + 1) g1 x) ^ 2 * (Icc ε δ).indicator (fun _ => (1 : ℝ)) z
    by_cases hz : z ∈ Icc ε δ
    · rw [Set.indicator_of_mem hz, mul_one, abs_mul]
      have h1 : 0 ≤ (|onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x)| - |onSimplex (n + 1) g1 x|) ^ 2 :=
        sq_nonneg _
      rw [sub_sq, sq_abs, sq_abs] at h1
      nlinarith
    · have hF0 : onSimplex (n + 2) F_raw ((Fin.last (n + 1)).insertNth z x) = 0 := by
        by_cases hm : (Fin.last (n + 1)).insertNth z x ∈ simplex (n + 2)
        · rw [onSimplex, Set.indicator_of_mem hm]
          simp only [F_raw, logDilationFun, Fin.insertNth_apply_same, hz, ↓reduceIte]
        · exact Set.indicator_of_notMem hm F_raw
      rw [hF0, Set.indicator_of_notMem hz]
      simp
  -- Check `hinner_ge` from `hδ_inner`
  have hinner_ge : ∀ z ∈ Icc ε δ,
      (1 / 2 : ℝ) ≤ ∫ x : Fin (n + 1) → ℝ,
        (z⁻¹ * (1 - z) ^ (-(n + 1 : ℝ) / 2) * onSimplex (n + 1) g1 ((1 - z)⁻¹ • x)) *
          z * onSimplex (n + 1) g1 x := by
    intro z hz
    have hz_pos : 0 < z := lt_of_lt_of_le hε_pos hz.1
    have h1 := hδ_inner z ⟨le_of_lt hz_pos, hz.2⟩
    refine le_trans h1 (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hz_ne : z ≠ 0 := ne_of_gt hz_pos
    have hexp : -(((n + 1 : ℕ) : ℝ)) / 2 = -((n : ℝ) + 1) / 2 := by push_cast; ring
    rw [hexp]
    field_simp [hz_ne]
  -- Apply Phase A's `logarithmic_dilation_strict_monotonicity`!
  have hmain := logarithmic_dilation_strict_monotonicity hb hMu_pos hδ0 hδ1 hg1_I hg1_J
    (L2Simplex.integrable_sq_onSimplex g1) hF2 (fun i => hT2_int_any i.castSucc)
    (hT2_int_any (Fin.last (n + 1))) hFubini_prod hinner_ge
  -- Transfer `I_func` and `J_func` from `F_raw` to `F : L2Simplex (n + 2)`
  have hI_eq : I_func (n + 2) F = I_func (n + 2) F_raw := by
    unfold I_func; refine integral_congr_ae ?_
    have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
    filter_upwards [h1] with t ht
    by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
  have hJ_eq : ∀ j : Fin (n + 2), J_func j F = J_func j F_raw := by
    intro j
    let ej := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) j
    have hmpj : MeasurePreserving ej.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) j).symm
    have hvol : onSimplex (n + 2) F =ᵐ[volume] onSimplex (n + 2) F_raw := by
      have h1 := (ae_restrict_iff' (simplex_measurableSet (n + 2))).mp hF_ae
      filter_upwards [h1] with t ht
      by_cases hm : t ∈ simplex (n + 2) <;> simp [onSimplex, hm, ht]
    have hprod : ∀ᵐ p : ℝ × (Fin (n + 1) → ℝ) ∂(volume.prod volume),
        onSimplex (n + 2) F (ej.symm p) = onSimplex (n + 2) F_raw (ej.symm p) := by
      rw [← Measure.volume_eq_prod]; exact hmpj.quasiMeasurePreserving.ae hvol
    unfold J_func; refine integral_congr_ae ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)] with y hy
    congr 1; exact integral_congr_ae hy
  have hupper := sum_J_le_M_var_I (Fin.snoc u b) F
  rw [Fin.sum_univ_castSucc] at hupper
  simp only [Fin.snoc_castSucc, Fin.snoc_last, hJ_eq, hI_eq] at hupper
  have hlt : M_var u * I_func (n + 2) F_raw < M_var (Fin.snoc u b) * I_func (n + 2) F_raw :=
    lt_of_lt_of_le hmain.2 hupper
  exact lt_of_mul_lt_mul_right hlt (le_of_lt hmain.1)

end MaynardTaoAnalytic
