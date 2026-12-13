module

public import MaynardTaoAnalytic.FiberAndRadiusBounds

@[expose] public section

/-!
# Radius-Integration Lower Bounds (`M_n ≥ E(1/n) ≥ log(n + 1) - 1`, `M_n ≥ B(n)`)
# and Unconditional Adjacent-Increment Lower Bound (Paper III eq. (1))

This module formalizes:
1. `Mk_ge_double_integral_div_radiusE`: Master radius-averaging inequality on `(0, ∞)` via
   Tonelli (`lintegral`), showing for all `k ≥ 0` (`n = k + 1`, `a = 1 / n`):
   `(∬_{t, t' > 0} (a + t)⁻¹ (a + t')⁻¹ exp(-max t t')) / E(a) ≤ M_n`.
2. `Mk_ge_radius_E` and `Mk_ge_log_sub_one`: `M_n ≥ E(1 / n) ≥ log(n + 1) - 1` for all `n ≥ 1`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical ENNReal NNReal BigOperators

/-! ### Section 1: Elementary 1D Exponential Integrals on `(s, ∞)` -/

private lemma finset_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (C : ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfC : ∀ i ∈ s, f i ≤ C) :
    ∏ i ∈ s, f i ≤ C ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 := hf0 a (Finset.mem_insert_self a s)
    have haC := hfC a (Finset.mem_insert_self a s)
    have hprod0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul haC
      (ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfC i (Finset.mem_insert_of_mem hi)))
      hprod0 (le_trans ha0 haC)

lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (s : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-(c * x))) (Ioi s) volume := by
  -- Use `exp_neg_integrableOn_Ioi` scaled by `c` via `integrable_comp_mul_left_iff`
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi (c * s)) volume := by
    have hpos : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi (0 : ℝ)) volume :=
      integrableOn_exp_neg_Ioi
    -- Split or use `exp(-x) = exp(-(c*s)) * exp(-(x - c*s))` via `integrable_comp_add_right`
    have htr : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ => Real.exp (-u))) volume :=
      hpos.integrable_indicator measurableSet_Ioi
    have hsh := htr.comp_sub_right (c * s)
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine (hsh.const_mul (Real.exp (-(c * s)))).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : c * s < x
    · have h0 : 0 < x - c * s := sub_pos.mpr hx
      have hxm : x ∈ Ioi (c * s) := hx
      have h0m : x - c * s ∈ Ioi (0 : ℝ) := h0
      simp only [Set.indicator_of_mem hxm, Set.indicator_of_mem h0m, ← Real.exp_add]
      rw [show -(c * s) + -(x - c * s) = -x by ring]
    · have h0 : ¬ 0 < x - c * s := by linarith
      have hxm : x ∉ Ioi (c * s) := hx
      have h0m : x - c * s ∉ Ioi (0 : ℝ) := h0
      simp only [Set.indicator_of_notMem hxm, Set.indicator_of_notMem h0m, mul_zero]
  have h1i := h1.integrable_indicator measurableSet_Ioi
  have hsc := (MeasureTheory.integrable_comp_mul_left_iff (g := (Ioi (c * s)).indicator (fun y : ℝ => Real.exp (-y)))
    (ne_of_gt hc)).mpr h1i
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hsc.congr (Eventually.of_forall fun x => ?_)
  have hiff : c * s < c * x ↔ s < x := mul_lt_mul_iff_right₀ hc
  by_cases hx : s < x
  · have hxm : x ∈ Ioi s := hx
    have hcxm : c * x ∈ Ioi (c * s) := hiff.mpr hx
    simp only [Set.indicator_of_mem hxm, Set.indicator_of_mem hcxm]
  · have hxm : x ∉ Ioi s := hx
    have hcxm : c * x ∉ Ioi (c * s) := fun h => hx (hiff.mp h)
    simp only [Set.indicator_of_notMem hxm, Set.indicator_of_notMem hcxm]

lemma integral_exp_neg_Ioi_shift (s : ℝ) :
    ∫ x in Ioi s, Real.exp (-x) = Real.exp (-s) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -Real.exp (-t)) (Real.exp (-x)) x := fun x => by
    have h1 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert h1.neg using 1
    ring
  have hlim : Tendsto (fun t : ℝ => -Real.exp (-t)) atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi s) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi zero_lt_one s
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ => -Real.exp (-t)) (f' := fun x : ℝ => Real.exp (-x))
    (a := s) (m := 0) (fun x _ => hderiv x) hint hlim
  linarith

lemma integrableOn_mul_exp_neg_Ioi (s : ℝ) :
    IntegrableOn (fun x : ℝ => x * Real.exp (-x)) (Ioi s) volume := by
  have hhalf : IntegrableOn (fun x : ℝ => Real.exp (-((1 / 2 : ℝ) * x))) (Ioi s) volume :=
    integrableOn_exp_neg_mul_Ioi (by norm_num) s
  have h1 : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi s) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi zero_lt_one s
  -- `|x * e^{-x}| ≤ 2 * e^{-x/2} + |s| * e^{-x}` on `x > s` (since `e^{t} ≥ t` for all `t`, so `|x| e^{-x/2} ≤ 2` for `x ≥ 0`, and for `s < x < 0`, `|x| ≤ |s|`)
  refine ((hhalf.const_mul (2 : ℝ)).add (h1.const_mul |s|)).mono' ?_ ?_
  · exact (measurable_id.mul (measurable_id.neg.exp)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases hx0 : 0 ≤ x
    · have hexp_ge : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
      have hmul : x * Real.exp (-x) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * x)) := by
        have hsplit : Real.exp (-x) = Real.exp (-(x / 2)) * Real.exp (-((1 / 2 : ℝ) * x)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        have hle2 : x * Real.exp (-(x / 2)) ≤ 2 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
          linarith
        have hmul' := mul_le_mul_of_nonneg_right hle2 (Real.exp_pos (-((1 / 2 : ℝ) * x))).le
        linarith
      rw [abs_of_nonneg hx0]
      change x * Real.exp (-x) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * x)) + |s| * Real.exp (-x)
      linarith [mul_nonneg (abs_nonneg s) (Real.exp_pos (-x)).le]
    · have hx_lt : x < 0 := lt_of_not_ge hx0
      have habs : |x| ≤ |s| := by
        have hsx : s < x := Set.mem_Ioi.mp hx
        rw [abs_of_neg hx_lt, abs_of_neg (lt_trans hsx hx_lt)]
        linarith
      have hle : |x| * Real.exp (-x) ≤ |s| * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      change |x| * Real.exp (-x) ≤ 2 * Real.exp (-((1 / 2 : ℝ) * x)) + |s| * Real.exp (-x)
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.exp_pos (-((1 / 2 : ℝ) * x))).le]

lemma integral_mul_exp_neg_Ioi_shift (s : ℝ) :
    ∫ x in Ioi s, x * Real.exp (-x) = (1 + s) * Real.exp (-s) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(t + 1)) (-1) x := by
      have ha : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const (1 : ℝ)
      exact ha.neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_id x).neg.exp
    convert h1.mul h2 using 1
    ring
  have hlim : Tendsto (fun t : ℝ => -(t + 1) * Real.exp (-t)) atTop (nhds 0) := by
    have h0 : Tendsto (fun t : ℝ => t * Real.exp (-t)) atTop (nhds 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have heq : (fun t : ℝ => -(t + 1) * Real.exp (-t)) =
        fun t => -(t * Real.exp (-t) + Real.exp (-t)) := by ext t; ring
    rw [heq]
    simpa using (h0.add h1).neg
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (f := fun t : ℝ => -(t + 1) * Real.exp (-t))
    (f' := fun x : ℝ => x * Real.exp (-x))
    (a := s) (m := 0) (fun x _ => hderiv x) (integrableOn_mul_exp_neg_Ioi s) hlim
  linarith

lemma lintegral_exp_neg_Ioi_shift (s : ℝ) :
    ∫⁻ x in Ioi s, ENNReal.ofReal (Real.exp (-x)) = ENNReal.ofReal (Real.exp (-s)) := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi s) volume := by
    simpa using integrableOn_exp_neg_mul_Ioi zero_lt_one s
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x => (Real.exp_pos _).le), integral_exp_neg_Ioi_shift]

lemma lintegral_mul_exp_neg_Ioi_shift {s : ℝ} (hs : 0 ≤ s) :
    ∫⁻ x in Ioi s, ENNReal.ofReal (x * Real.exp (-x)) =
      ENNReal.ofReal ((1 + s) * Real.exp (-s)) := by
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (integrableOn_mul_exp_neg_Ioi s)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        exact mul_nonneg (le_trans hs (le_of_lt (Set.mem_Ioi.mp hx))) (Real.exp_pos _).le),
    integral_mul_exp_neg_Ioi_shift]

private lemma volume_scaledSimplex_lt_top (n : ℕ) {R : ℝ} (_hR : 0 ≤ R) :
    volume (scaledSimplex n R) < ⊤ := by
  have hsub : scaledSimplex n R ⊆ Set.pi Set.univ (fun _ : Fin n => Icc (0 : ℝ) R) := by
    intro y hy i _
    exact ⟨hy.1 i, le_trans (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)) hy.2⟩
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [MeasureTheory.volume_pi_pi]
  refine ENNReal.prod_lt_top fun i _ => ?_
  simp [Real.volume_Icc]

/-! ### Section 2: Master Radius-Integration Lower Bound (`Mk_ge_double_integral_div_radiusE`) -/

/-- Positive orthant `posOrthant n = {y : Fin n → ℝ | ∀ i, 0 < y i}`. -/
def posOrthant (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Ioi (0 : ℝ))

lemma posOrthant_measurableSet (n : ℕ) : MeasurableSet (posOrthant n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioi

/-- Product `lintegral` on `posOrthant n`:
`∫⁻ y in posOrthant n, ∏ i, f (y i) = (∫⁻ t in Ioi 0, f t) ^ n`. -/
lemma lintegral_posOrthant_prod (n : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in posOrthant n, ∏ i : Fin n, f (y i) = (∫⁻ t in Ioi (0 : ℝ), f t) ^ n := by
  induction n with
  | zero =>
    have h1 : posOrthant 0 = Set.univ := by ext y; simp [posOrthant]
    rw [h1, Measure.restrict_univ, pow_zero]
    have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ (fun _ : Fin 0 => Set.univ) := by
      ext y; simp
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul, huniv,
      MeasureTheory.volume_pi_pi]
  | succ n ih =>
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (0 : Fin (n + 1))
    have hmp : MeasurePreserving e0.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (n + 1))).symm
    have hrew : ∫⁻ y in posOrthant (n + 1), ∏ i : Fin (n + 1), f (y i) =
        ∫⁻ y : Fin (n + 1) → ℝ, (posOrthant (n + 1)).indicator (fun y => ∏ i : Fin (n + 1), f (y i)) y :=
      (lintegral_indicator (posOrthant_measurableSet (n + 1)) _).symm
    rw [hrew, ← hmp.lintegral_comp_emb e0.symm.measurableEmbedding, Measure.volume_eq_prod]
    have hm_prod : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        (posOrthant (n + 1)).indicator (fun y => ∏ i : Fin (n + 1), f (y i)) (e0.symm p)) := by
      have hm1 : Measurable (fun y : Fin (n + 1) → ℝ => ∏ i : Fin (n + 1), f (y i)) :=
        Finset.measurable_prod Finset.univ fun i _ => hf.comp (measurable_pi_apply i)
      exact (hm1.indicator (posOrthant_measurableSet (n + 1))).comp e0.symm.measurable
    rw [lintegral_prod _ hm_prod.aemeasurable]
    have hsplit : ∀ (t : ℝ) (z : Fin n → ℝ),
        (posOrthant (n + 1)).indicator (fun y => ∏ i : Fin (n + 1), f (y i)) (e0.symm (t, z)) =
        (Ioi (0 : ℝ)).indicator f t *
          (posOrthant n).indicator (fun z => ∏ j : Fin n, f (z j)) z := by
      intro t z
      have hmem : e0.symm (t, z) ∈ posOrthant (n + 1) ↔ t ∈ Ioi (0 : ℝ) ∧ z ∈ posOrthant n := by
        simp only [posOrthant, Set.mem_univ_pi, Set.mem_Ioi]
        constructor
        · intro h
          refine ⟨by simpa [e0] using h 0, fun j => by simpa [e0] using h j.succ⟩
        · rintro ⟨ht, hz⟩ i
          refine Fin.cases ?_ ?_ i
          · simpa [e0] using ht
          · intro j; simpa [e0] using hz j
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · by_cases hz : z ∈ posOrthant n
        · rw [Set.indicator_of_mem (hmem.mpr ⟨ht, hz⟩), Set.indicator_of_mem ht,
            Set.indicator_of_mem hz, Fin.prod_univ_succ]
          simp [e0]
        · rw [Set.indicator_of_notMem (fun h => hz (hmem.mp h).2), Set.indicator_of_notMem hz, mul_zero]
      · rw [Set.indicator_of_notMem (fun h => ht (hmem.mp h).1), Set.indicator_of_notMem ht, zero_mul]
    simp_rw [hsplit]
    have hconst : ∀ t : ℝ,
        ∫⁻ z : Fin n → ℝ, (Ioi (0 : ℝ)).indicator f t *
          (posOrthant n).indicator (fun z => ∏ j : Fin n, f (z j)) z =
        (Ioi (0 : ℝ)).indicator f t * (∫⁻ z in posOrthant n, ∏ j : Fin n, f (z j)) := fun t => by
      have hm_z : Measurable (fun z : Fin n → ℝ => (posOrthant n).indicator (fun z => ∏ j : Fin n, f (z j)) z) :=
        (Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j)).indicator
          (posOrthant_measurableSet n)
      rw [lintegral_const_mul _ hm_z, lintegral_indicator (posOrthant_measurableSet n)]
    simp_rw [hconst, ih]
    rw [lintegral_mul_const _ (hf.indicator measurableSet_Ioi),
      lintegral_indicator measurableSet_Ioi, pow_succ']

/-- Coordinate-sum weighted product `lintegral` on `posOrthant n`:
`∫⁻ y in posOrthant n, (∑ i, y i) * ∏ j, f (y j) = n * (∫⁻ t in Ioi 0, t * f t) * (∫⁻ t in Ioi 0, f t)^(n-1)`. -/
lemma lintegral_posOrthant_sum_mul_prod (k : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in posOrthant (k + 1), (∑ i : Fin (k + 1), ENNReal.ofReal (y i)) * ∏ j : Fin (k + 1), f (y j) =
      ((k + 1 : ℕ) : ℝ≥0∞) * (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * f t) *
        (∫⁻ t in Ioi (0 : ℝ), f t) ^ k := by
  have hdist : ∀ y : Fin (k + 1) → ℝ,
      (∑ i : Fin (k + 1), ENNReal.ofReal (y i)) * ∏ j : Fin (k + 1), f (y j) =
      ∑ i : Fin (k + 1), ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j) :=
    fun y => Finset.sum_mul _ _ _
  simp_rw [hdist]
  have hsum_lint : ∀ S : Finset (Fin (k + 1)),
      ∫⁻ y in posOrthant (k + 1), ∑ i ∈ S, ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j) =
      ∑ i ∈ S, ∫⁻ y in posOrthant (k + 1), ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp_rw [Finset.sum_insert hi]
      have hm_i : Measurable (fun y : Fin (k + 1) → ℝ =>
          ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j)) :=
        (ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).mul
          (Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j))
      rw [lintegral_add_left hm_i, ih]
  rw [hsum_lint Finset.univ]
  have heach : ∀ i : Fin (k + 1),
      ∫⁻ y in posOrthant (k + 1), ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j) =
        (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal t * f t) * (∫⁻ t in Ioi (0 : ℝ), f t) ^ k := by
    intro i
    let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) i
    have hmp : MeasurePreserving ei.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    rw [← lintegral_indicator (posOrthant_measurableSet (k + 1)),
      ← hmp.lintegral_comp_emb ei.symm.measurableEmbedding, Measure.volume_eq_prod]
    have hm_p : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        (posOrthant (k + 1)).indicator
          (fun y => ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j)) (ei.symm p)) :=
      (((ENNReal.measurable_ofReal.comp (measurable_pi_apply i)).mul
        (Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j))).indicator
          (posOrthant_measurableSet (k + 1))).comp ei.symm.measurable
    rw [lintegral_prod _ hm_p.aemeasurable]
    have hsplit : ∀ (t : ℝ) (z : Fin k → ℝ),
        (posOrthant (k + 1)).indicator
          (fun y => ENNReal.ofReal (y i) * ∏ j : Fin (k + 1), f (y j)) (ei.symm (t, z)) =
        (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal t * f t) t *
          (posOrthant k).indicator (fun z => ∏ j : Fin k, f (z j)) z := by
      intro t z
      have hmem : ei.symm (t, z) ∈ posOrthant (k + 1) ↔ t ∈ Ioi (0 : ℝ) ∧ z ∈ posOrthant k := by
        simp only [posOrthant, Set.mem_univ_pi, Set.mem_Ioi]
        constructor
        · intro h
          refine ⟨by simpa [ei] using h i, fun j => by simpa [ei] using h (i.succAbove j)⟩
        · rintro ⟨ht, hz⟩ l
          refine Fin.succAboveCases i ?_ ?_ l
          · simpa [ei] using ht
          · intro j; simpa [ei] using hz j
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · by_cases hz : z ∈ posOrthant k
        · rw [Set.indicator_of_mem (hmem.mpr ⟨ht, hz⟩), Set.indicator_of_mem ht,
            Set.indicator_of_mem hz]
          have hprod : ∏ j : Fin (k + 1), f (ei.symm (t, z) j) =
              f t * ∏ j : Fin k, f (z j) := by
            rw [Fin.prod_univ_succAbove _ i]
            simp [ei]
          have hcoord : ei.symm (t, z) i = t := by simp [ei]
          rw [hprod, hcoord, mul_assoc]
        · rw [Set.indicator_of_notMem (fun h => hz (hmem.mp h).2), Set.indicator_of_notMem hz, mul_zero]
      · rw [Set.indicator_of_notMem (fun h => ht (hmem.mp h).1), Set.indicator_of_notMem ht, zero_mul]
    simp_rw [hsplit]
    have hconst : ∀ t : ℝ,
        ∫⁻ z : Fin k → ℝ, (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal t * f t) t *
          (posOrthant k).indicator (fun z => ∏ j : Fin k, f (z j)) z =
        (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal t * f t) t *
          (∫⁻ z in posOrthant k, ∏ j : Fin k, f (z j)) := fun t => by
      have hm_z : Measurable (fun z : Fin k → ℝ => (posOrthant k).indicator (fun z => ∏ j : Fin k, f (z j)) z) :=
        (Finset.measurable_prod Finset.univ fun j _ => hf.comp (measurable_pi_apply j)).indicator
          (posOrthant_measurableSet k)
      rw [lintegral_const_mul _ hm_z, lintegral_indicator (posOrthant_measurableSet k)]
    simp_rw [hconst, lintegral_posOrthant_prod k hf]
    rw [lintegral_mul_const'' (f := fun t => (Ioi (0 : ℝ)).indicator (fun t => ENNReal.ofReal t * f t) t)
      _ ((ENNReal.measurable_ofReal.mul hf).indicator measurableSet_Ioi).aemeasurable,
      lintegral_indicator measurableSet_Ioi]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- **Master Radius-Integration Lower Bound:**
For every `k : ℕ` (`n = k + 1`, `a = 1 / n`),
`(∬_{t, t' > 0} (a + t)⁻¹ (a + t')⁻¹ exp(-max t t')) / radiusE a ≤ M_var (fun _ : Fin (k + 1) => 1)`. -/
theorem Mk_ge_double_integral_div_radiusE (k : ℕ) :
    let a : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
    (∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ),
        (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-max t t')) / radiusE a ≤
      M_var (fun _ : Fin (k + 1) => (1 : ℝ)) := by
  intro a
  set n : ℕ := k + 1
  have ha : 0 < a := by positivity
  set g : ℝ → ℝ := fun t => (a + t)⁻¹
  have hg_pos : ∀ {t : ℝ}, 0 ≤ t → 0 < g t := fun {t} ht => inv_pos.mpr (by linarith)
  have hg_le : ∀ {t : ℝ}, 0 ≤ t → g t ≤ a⁻¹ := fun {t} ht => inv_anti₀ ha (by linarith)
  have hg_meas : Measurable g := (measurable_const.add measurable_id).inv
  -- Step 1: For every radius `R > 0`, apply `sum_J_le_M_var_I` to `x ↦ ∏ i, g (R * x i)` on `Δ_n`
  have hslice_ineq : ∀ R : ℝ, 0 < R →
      ∑ _i : Fin n, Real.exp (-R) *
        (∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
          (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2) ≤
      M_var (fun _ : Fin n => (1 : ℝ)) * (R * Real.exp (-R)) *
        ∫ y in scaledSimplex n R, ∏ i : Fin n, (g (y i)) ^ 2 := by
    intro R hR
    let F_raw : (Fin n → ℝ) → ℝ := fun x => ∏ i : Fin n, g (R * x i)
    have hF_meas : Measurable F_raw :=
      Finset.measurable_prod Finset.univ fun i _ => hg_meas.comp (measurable_const.mul (measurable_pi_apply i))
    have hF_memLp : MemLp F_raw 2 (μSimplex n) := by
      refine MemLp.of_bound hF_meas.aestronglyMeasurable ((a⁻¹) ^ n) ?_
      filter_upwards [ae_restrict_mem (simplex_measurableSet n)] with x hx
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (hg_pos (mul_nonneg (le_of_lt hR) (hx.1 i))).le)]
      simpa only [Finset.card_univ, Fintype.card_fin] using finset_prod_le_pow Finset.univ (fun i => g (R * x i)) (a⁻¹)
        (fun i _ => (hg_pos (mul_nonneg (le_of_lt hR) (hx.1 i))).le)
        (fun i _ => hg_le (mul_nonneg (le_of_lt hR) (hx.1 i)))
    let F_L2 : L2Simplex n := hF_memLp.toLp F_raw
    have hF_coe : (F_L2 : (Fin n → ℝ) → ℝ) =ᵐ[μSimplex n] F_raw := MemLp.coeFn_toLp hF_memLp
    have hvar := sum_J_le_M_var_I (fun _ : Fin n => (1 : ℝ)) F_L2
    simp only [one_mul] at hvar
    have hI_eq : R ^ n * I_func n F_L2 = ∫ y in scaledSimplex n R, ∏ i : Fin n, (g (y i)) ^ 2 := by
      have h1 : I_func n F_L2 = ∫ x in simplex n, (F_raw x) ^ 2 := by
        unfold I_func
        rw [← integral_indicator (simplex_measurableSet n)]
        refine integral_congr_ae ?_
        have hc := (ae_restrict_iff' (simplex_measurableSet n)).mp hF_coe
        filter_upwards [hc] with x hx
        by_cases hxm : x ∈ simplex n <;> simp [onSimplex, hxm, hx]
      rw [h1, ← integral_indicator (simplex_measurableSet n),
        ← integral_indicator (scaledSimplex_measurableSet n R)]
      have hch := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
        (fun y : Fin n → ℝ => (scaledSimplex n R).indicator (fun y => ∏ i : Fin n, (g (y i)) ^ 2) y)
        (inv_nonneg.mpr (le_of_lt hR))
      have hfr : Module.finrank ℝ (Fin n → ℝ) = n := by simp
      rw [hfr, smul_eq_mul, inv_inv] at hch
      have heq_f : (fun x : Fin n → ℝ => (simplex n).indicator (fun x => (F_raw x) ^ 2) x) =
          fun x => (scaledSimplex n R).indicator (fun y => ∏ i : Fin n, (g (y i)) ^ 2) (R • x) := by
        ext x
        have hmem := mem_scaledSimplex_smul hR x
        by_cases hx : x ∈ simplex n
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.mpr hx)]
          simp only [F_raw, Pi.smul_apply, smul_eq_mul, Finset.prod_pow]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.mp h))]
      rw [heq_f, hch, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hR), one_pow, one_mul]
    have hJ_eq : ∀ i : Fin n,
        R ^ (n + 1) * J_func i F_L2 =
          ∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2 := by
      intro i
      unfold J_func
      have hT_congr : ∀ᵐ z : Fin k → ℝ ∂volume, T_op i F_L2 z = T_op i F_raw z := by
        let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin n => ℝ) i
        have hmpi : MeasurePreserving ei.symm volume volume :=
          (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
        have hae_v : ∀ᵐ v : Fin n → ℝ ∂volume, onSimplex n F_L2 v = onSimplex n F_raw v := by
          have hc := (ae_restrict_iff' (simplex_measurableSet n)).mp hF_coe
          filter_upwards [hc] with v hv
          by_cases hvm : v ∈ simplex n <;> simp [onSimplex, hvm, hv]
        have hpr : ∀ᵐ p : (Fin k → ℝ) × ℝ ∂(volume.prod volume),
            onSimplex n F_L2 (i.insertNth p.2 p.1) = onSimplex n F_raw (i.insertNth p.2 p.1) := by
          have h1 := hmpi.quasiMeasurePreserving.ae hae_v
          rw [Measure.volume_eq_prod] at h1
          exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae h1
        filter_upwards [Measure.ae_ae_of_ae_prod hpr] with z hz
        exact integral_congr_ae hz
      rw [integral_congr_ae (by filter_upwards [hT_congr] with z hz; rw [hz])]
      have hT_pt : ∀ z : Fin k → ℝ,
          T_op i F_raw z = R⁻¹ * (scaledSimplex k R).indicator
            (fun w => (∏ j : Fin k, g (w j)) * ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) (R • z) := by
        intro z
        unfold T_op
        have hmem_z := mem_scaledSimplex_smul hR z
        by_cases hz : z ∈ simplex k
        · rw [Set.indicator_of_mem (hmem_z.mpr hz)]
          set Lz : ℝ := 1 - ∑ j : Fin k, z j
          have hfun : (fun s : ℝ => onSimplex n F_raw (i.insertNth s z)) =
              (Icc (0 : ℝ) Lz).indicator (fun s => (∏ j : Fin k, g (R * z j)) * g (R * s)) := by
            ext s
            have hm_iff : i.insertNth (α := fun _ => ℝ) s z ∈ simplex n ↔ s ∈ Icc (0 : ℝ) Lz := by
              rw [mem_simplex_insertNth]; simp [hz, Lz]
            by_cases hs : s ∈ Icc (0 : ℝ) Lz
            · rw [onSimplex, Set.indicator_of_mem (hm_iff.mpr hs), Set.indicator_of_mem hs]
              simp only [F_raw]
              rw [Fin.prod_univ_succAbove _ i, mul_comm]
              simp
            · rw [onSimplex, Set.indicator_of_notMem (fun h => hs (hm_iff.mp h)), Set.indicator_of_notMem hs]
          rw [hfun, integral_indicator measurableSet_Icc, setIntegral_congr_set Ioo_ae_eq_Icc.symm,
            integral_const_mul]
          have hch_t := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ))
            (fun t : ℝ => (Ioo (0 : ℝ) (R * Lz)).indicator g t) (inv_nonneg.mpr (le_of_lt hR))
          simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul] at hch_t
          have hind_s : (fun s : ℝ => (Ioo (0 : ℝ) (R * Lz)).indicator g (R * s)) =
              (Ioo (0 : ℝ) Lz).indicator (fun s => g (R * s)) := by
            ext s
            have hiff : R * s ∈ Ioo (0 : ℝ) (R * Lz) ↔ s ∈ Ioo (0 : ℝ) Lz := by
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨pos_of_mul_pos_right h1 (le_of_lt hR), lt_of_mul_lt_mul_left h2 (le_of_lt hR)⟩
              · rintro ⟨h1, h2⟩; exact ⟨mul_pos hR h1, mul_lt_mul_of_pos_left h2 hR⟩
            by_cases hs : s ∈ Ioo (0 : ℝ) Lz
            · rw [Set.indicator_of_mem (hiff.mpr hs), Set.indicator_of_mem hs]
            · rw [Set.indicator_of_notMem (fun h => hs (hiff.mp h)), Set.indicator_of_notMem hs]
          rw [← integral_indicator measurableSet_Ioo, ← hind_s, hch_t, integral_indicator measurableSet_Ioo]
          have hRLz : R * Lz = R - ∑ j : Fin k, (R • z) j := by
            simp only [Lz, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
          rw [hRLz]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        · rw [Set.indicator_of_notMem (fun h => hz (hmem_z.mp h)), mul_zero]
          have h0 : (fun s : ℝ => onSimplex n F_raw (i.insertNth s z)) = fun _ => 0 := by
            ext s; unfold onSimplex
            exact Set.indicator_of_notMem (by rw [mem_simplex_insertNth]; rintro ⟨hz', _, _⟩; exact hz hz') _
          rw [h0, integral_zero]
      simp_rw [hT_pt, mul_pow]
      rw [integral_const_mul]
      have hsq_ind : ∀ z : Fin k → ℝ,
          ((scaledSimplex k R).indicator
            (fun w => (∏ j : Fin k, g (w j)) * ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) (R • z)) ^ 2 =
          (scaledSimplex k R).indicator
            (fun w => (∏ j : Fin k, (g (w j)) ^ 2) * (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2) (R • z) := by
        intro z
        by_cases hzm : R • z ∈ scaledSimplex k R
        · simp only [Set.indicator_of_mem hzm, mul_pow, Finset.prod_pow]
        · simp [hzm]
      simp_rw [hsq_ind]
      have hch_z := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Fin k → ℝ)))
        (fun w : Fin k → ℝ => (scaledSimplex k R).indicator
          (fun w => (∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2) w)
        (inv_nonneg.mpr (le_of_lt hR))
      have hfr_k : Module.finrank ℝ (Fin k → ℝ) = k := by simp
      rw [hfr_k, smul_eq_mul, inv_inv] at hch_z
      rw [hch_z, integral_indicator (scaledSimplex_measurableSet k R)]
      have hpow_c : R ^ (n + 1) * (R⁻¹ ^ 2 * R⁻¹ ^ k) = 1 := by
        have h1 : 2 + k = n + 1 := by omega
        rw [← pow_add, h1, ← mul_pow, mul_inv_cancel₀ (ne_of_gt hR), one_pow]
      set Ival := ∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
          (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2
      calc R ^ (n + 1) * (R⁻¹ ^ 2 * (R⁻¹ ^ k * Ival))
          = (R ^ (n + 1) * (R⁻¹ ^ 2 * R⁻¹ ^ k)) * Ival := by ring
        _ = Ival := by rw [hpow_c, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hvar (mul_nonneg (Real.exp_pos (-R)).le (pow_nonneg (le_of_lt hR) (n + 1)))
    rw [Finset.mul_sum] at hmul
    have hlhs_eq : ∑ i : Fin n, Real.exp (-R) * R ^ (n + 1) * J_func i F_L2 =
        ∑ _i : Fin n, Real.exp (-R) *
          (∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2) :=
      Finset.sum_congr rfl fun i _ => by rw [mul_assoc, hJ_eq i]
    have hrhs_eq : Real.exp (-R) * R ^ (n + 1) * (M_var (fun _ : Fin n => (1 : ℝ)) * I_func n F_L2) =
        M_var (fun _ : Fin n => (1 : ℝ)) * (R * Real.exp (-R)) *
          ∫ y in scaledSimplex n R, ∏ i : Fin n, (g (y i)) ^ 2 := by
      rw [← hI_eq, pow_succ]; ring
    linarith
  -- Step 2: 1D integrals `B`, `C`, `E`, `D`
  let B : ℝ := ∫ x in Ioi (0 : ℝ), Real.exp (-x) * (g x) ^ 2
  let C : ℝ := ∫ x in Ioi (0 : ℝ), x * Real.exp (-x) * (g x) ^ 2
  let E : ℝ := radiusE a
  let D : ℝ := ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ), g t * g t' * Real.exp (-max t t')
  have hB_int : IntegrableOn (fun x : ℝ => Real.exp (-x) * (g x) ^ 2) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_neg_Ioi.const_mul (a⁻¹ ^ 2)).mono' ?_ ?_
    · exact ((measurable_id.neg.exp).mul (hg_meas.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      have hsq : (g x) ^ 2 ≤ a⁻¹ ^ 2 := sq_le_sq' (by linarith [hg_pos (le_of_lt hx), inv_pos.mpr ha]) (hg_le (le_of_lt hx))
      have h1 := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-x)).le
      linarith
  have hC_int : IntegrableOn (fun x : ℝ => x * Real.exp (-x) * (g x) ^ 2) (Ioi (0 : ℝ)) volume := by
    refine (integrableOn_exp_div_add ha).mono' ?_ ?_
    · exact ((measurable_id.mul (measurable_id.neg.exp)).mul (hg_meas.pow_const 2)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := Set.mem_Ioi.mp hx
      have hax : 0 < a + x := by linarith
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (le_of_lt hx0) (Real.exp_pos _).le) (sq_nonneg _))]
      have hle : x / (a + x) ≤ 1 := (div_le_one hax).mpr (by linarith)
      have heq : x * Real.exp (-x) * (g x) ^ 2 = (x / (a + x)) * (Real.exp (-x) / (a + x)) := by
        simp only [g]; field_simp [ne_of_gt hax]
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg (Real.exp_pos _).le (le_of_lt hax)) hle
  have hB_pos : 0 < B := by
    have hlo : 0 < ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) * (g x) ^ 2 := by
      have hmono : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) * (a + 1)⁻¹ ^ 2 ≤
          ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) * (g x) ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (hB_int.mono_set (fun x hx => Set.mem_Ioi.mpr hx.1)) measurableSet_Ioo fun x hx => ?_
        have hexp : Real.exp (-1) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith [hx.2])
        have hg1 : (a + 1)⁻¹ ≤ g x := inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2])
        exact mul_le_mul hexp (sq_le_sq' (by linarith [inv_pos.mpr (by linarith : 0 < a + 1)]) hg1)
          (sq_nonneg _) (Real.exp_pos _).le
      have hval : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) * (a + 1)⁻¹ ^ 2 = Real.exp (-1) * (a + 1)⁻¹ ^ 2 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_mul]
      linarith [show (0 : ℝ) < Real.exp (-1) * (a + 1)⁻¹ ^ 2 by positivity]
    have hge : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) * (g x) ^ 2 ≤ B :=
      setIntegral_mono_set hB_int
        (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        (Eventually.of_forall fun x hx => Set.mem_Ioi.mpr hx.1)
    linarith
  have hE_pos : 0 < E := by
    have hge : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) ≤ E :=
      setIntegral_mono_set (integrableOn_exp_div_add ha)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact div_nonneg (Real.exp_pos _).le (by linarith [Set.mem_Ioi.mp hx]))
        (Eventually.of_forall fun x hx => Set.mem_Ioi.mpr hx.1)
    have hlo : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) / (a + 1) ≤
        ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((integrableOn_exp_div_add ha).mono_set (fun x hx => Set.mem_Ioi.mpr hx.1))
        measurableSet_Ioo fun x hx =>
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hx.2]))
          (by linarith [hx.1]) (by linarith [hx.2])
    have hval : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) / (a + 1) = Real.exp (-1) / (a + 1) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
    linarith [show (0 : ℝ) < Real.exp (-1) / (a + 1) by positivity]
  have hBC_eq : B + (n : ℝ) * C = (n : ℝ) * E := by
    have hsum : B + (n : ℝ) * C = ∫ x in Ioi (0 : ℝ), (Real.exp (-x) * (g x) ^ 2 +
        (n : ℝ) * (x * Real.exp (-x) * (g x) ^ 2)) := by
      rw [integral_add hB_int (hC_int.const_mul (n : ℝ)), integral_const_mul]
    rw [hsum]
    have hrew : ∀ x ∈ Ioi (0 : ℝ),
        Real.exp (-x) * (g x) ^ 2 + (n : ℝ) * (x * Real.exp (-x) * (g x) ^ 2) =
        (n : ℝ) * (Real.exp (-x) / (a + x)) := by
      intro x hx
      have hax : a + x ≠ 0 := ne_of_gt (by linarith [Set.mem_Ioi.mp hx])
      have hna : (n : ℝ) * a = 1 := by simp only [a, n]; field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
      have hfac : (1 + (n : ℝ) * x) = (n : ℝ) * (a + x) := by linarith
      calc Real.exp (-x) * (g x) ^ 2 + (n : ℝ) * (x * Real.exp (-x) * (g x) ^ 2)
          = (1 + (n : ℝ) * x) * (Real.exp (-x) / (a + x) ^ 2) := by simp only [g, inv_pow]; ring
        _ = ((n : ℝ) * (a + x)) * (Real.exp (-x) / (a + x) ^ 2) := by rw [hfac]
        _ = (n : ℝ) * (Real.exp (-x) / (a + x)) := by field_simp [hax]
    rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul]
    rfl
  -- Helper: `scaledSimplex m R =ᵐ[volume] posOrthant m ∩ {y | ∑ y < R}` for all `m` and `R > 0`
  have hsymm_diff_all : ∀ (m : ℕ) {R : ℝ}, 0 < R →
      (scaledSimplex m R : Set (Fin m → ℝ)) =ᵐ[volume]
        (posOrthant m ∩ {y : Fin m → ℝ | ∑ i : Fin m, y i < R}) := by
    intro m R hR0
    cases m with
    | zero =>
      rw [MeasureTheory.ae_eq_set]
      constructor
      · have h0 : scaledSimplex 0 R \ (posOrthant 0 ∩ {y : Fin 0 → ℝ | ∑ i : Fin 0, y i < R}) = ∅ := by
          ext w; simp [scaledSimplex, posOrthant, hR0]
        rw [h0, measure_empty]
      · have h0 : (posOrthant 0 ∩ {y : Fin 0 → ℝ | ∑ i : Fin 0, y i < R}) \ scaledSimplex 0 R = ∅ := by
          ext w; simp [scaledSimplex, posOrthant, le_of_lt hR0]
        rw [h0, measure_empty]
    | succ m' =>
      rw [MeasureTheory.ae_eq_set]
      have hnull : volume ((⋃ i : Fin (m' + 1), {y : Fin (m' + 1) → ℝ | y i = 0}) ∪
          {y : Fin (m' + 1) → ℝ | ∑ i : Fin (m' + 1), y i = R}) = 0 := by
        refine measure_union_null (measure_iUnion_null fun i => ?_) ?_
        · let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) i
          have hmp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
          have hpre : ei.symm ⁻¹' {y : Fin (m' + 1) → ℝ | y i = 0} = ({(0 : ℝ)} : Set ℝ) ×ˢ Set.univ := by
            ext ⟨t, z⟩; simp [ei]
          rw [← hmp.measure_preimage (MeasurableSet.nullMeasurableSet
            (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)),
            hpre, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        · let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m' + 1) => ℝ) (0 : Fin (m' + 1))
          have hmp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin (m' + 1))).symm
          have hmeas_H : MeasurableSet {y : Fin (m' + 1) → ℝ | ∑ i : Fin (m' + 1), y i = R} :=
            measurableSet_eq_fun (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
              measurable_const
          have hmeas_pre := hmeas_H.preimage e0.symm.measurable
          rw [← hmp.measure_preimage hmeas_H.nullMeasurableSet, Measure.volume_eq_prod,
            Measure.prod_apply_symm hmeas_pre]
          have hfib : ∀ z : Fin m' → ℝ,
              volume ((fun t => (t, z)) ⁻¹' (e0.symm ⁻¹' {y : Fin (m' + 1) → ℝ | ∑ i : Fin (m' + 1), y i = R})) = 0 := by
            intro z
            have hset : (fun t => (t, z)) ⁻¹' (e0.symm ⁻¹' {y : Fin (m' + 1) → ℝ | ∑ i : Fin (m' + 1), y i = R}) =
                {R - ∑ j : Fin m', z j} := by
              ext t
              simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.sum_univ_succ,
                e0, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
                Fin.insertNth_apply_same]
              have hrest : ∑ i : Fin m', Fin.insertNth (α := fun _ : Fin (m' + 1) => ℝ) 0 t z i.succ =
                  ∑ j : Fin m', z j := by
                refine Finset.sum_congr rfl fun i _ => ?_
                have h0 : (0 : Fin (m' + 1)).succAbove i = i.succ := congrFun Fin.succAbove_zero i
                rw [← h0, Fin.insertNth_apply_succAbove]
              rw [hrest]
              constructor <;> intro h <;> linarith
            rw [hset, Real.volume_singleton]
          simp_rw [hfib, lintegral_zero]
      constructor
      · refine measure_mono_null (fun y hy => ?_) hnull
        simp only [Set.mem_sdiff, Set.mem_inter_iff, scaledSimplex, posOrthant, Set.mem_univ_pi,
          Set.mem_Ioi, Set.mem_ofPred_eq] at hy
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra hall; push Not at hall
        exact hy.2 ⟨fun i => lt_of_le_of_ne (hy.1.1 i) (Ne.symm (hall.1 i)), lt_of_le_of_ne hy.1.2 hall.2⟩
      · refine measure_mono_null (fun y hy => ?_) hnull
        exfalso
        simp only [Set.mem_sdiff, Set.mem_inter_iff, scaledSimplex, posOrthant, Set.mem_univ_pi,
          Set.mem_Ioi, Set.mem_ofPred_eq] at hy
        exact hy.2 ⟨fun i => le_of_lt (hy.1.1 i), le_of_lt hy.1.2⟩
  -- Evaluate `lintegral` of RHS of `hslice_ineq` over `R ∈ Ioi 0`
  have hM_nn : 0 ≤ M_var (fun _ : Fin n => (1 : ℝ)) := M_var_nonneg _
  have hB_lint : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2) = ENNReal.ofReal B :=
    (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hB_int
      (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))).symm
  have hC_lint : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x * ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2) =
      ENNReal.ofReal C := by
    have heq : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x * ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * Real.exp (-x) * (g x) ^ 2) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      rw [← ENNReal.ofReal_mul (le_of_lt (Set.mem_Ioi.mp hx)), mul_assoc]
    rw [heq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hC_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          exact mul_nonneg (mul_nonneg (le_of_lt (Set.mem_Ioi.mp hx)) (Real.exp_pos _).le) (sq_nonneg _))]
  have hRHS_lint :
      ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (M_var (fun _ : Fin n => (1 : ℝ)) * (R * Real.exp (-R)) *
          ∫ y in scaledSimplex n R, ∏ i : Fin n, (g (y i)) ^ 2) =
        ENNReal.ofReal (M_var (fun _ : Fin n => (1 : ℝ)) * B ^ k * ((n : ℝ) * E)) := by
    have hinner : ∀ R ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (M_var (fun _ : Fin n => (1 : ℝ)) * (R * Real.exp (-R)) *
            ∫ y in scaledSimplex n R, ∏ i : Fin n, (g (y i)) ^ 2) =
        ENNReal.ofReal (M_var (fun _ : Fin n => (1 : ℝ))) *
          ∫⁻ y in posOrthant n,
            (if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) *
              ∏ i : Fin n, ENNReal.ofReal ((g (y i)) ^ 2) := by
      intro R hR
      have hR0 : 0 < R := Set.mem_Ioi.mp hR
      rw [ENNReal.ofReal_mul (mul_nonneg hM_nn (mul_nonneg (le_of_lt hR0) (Real.exp_pos _).le)),
        ENNReal.ofReal_mul hM_nn, mul_assoc]
      congr 1
      have hint_y : IntegrableOn (fun y : Fin n → ℝ => ∏ i : Fin n, (g (y i)) ^ 2)
          (scaledSimplex n R) volume := by
        refine (integrableOn_const (C := ((a⁻¹) ^ 2) ^ n) (ne_of_lt (volume_scaledSimplex_lt_top n (le_of_lt hR0)))).mono' ?_ ?_
        · exact (Finset.measurable_prod Finset.univ fun i _ =>
            (hg_meas.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (scaledSimplex_measurableSet n R)] with y hy
          rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => sq_nonneg _)]
          simpa only [Finset.card_univ, Fintype.card_fin] using finset_prod_le_pow Finset.univ (fun i => (g (y i)) ^ 2) ((a⁻¹) ^ 2)
            (fun i _ => sq_nonneg _)
            (fun i _ => sq_le_sq' (by linarith [hg_pos (hy.1 i), inv_pos.mpr ha]) (hg_le (hy.1 i)))
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_y
        (Eventually.of_forall fun y => Finset.prod_nonneg fun i _ => sq_nonneg _),
        Measure.restrict_congr_set (hsymm_diff_all n hR0),
        Set.inter_comm,
        ← Measure.restrict_restrict (measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
          measurable_const),
        ← lintegral_const_mul'' (f := fun y : Fin n → ℝ => ENNReal.ofReal (∏ i : Fin n, (g (y i)) ^ 2)) _
          (ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun i _ =>
            (hg_meas.comp (measurable_pi_apply i)).pow_const 2)).aemeasurable,
        ← lintegral_indicator (measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
          measurable_const)]
      refine setLIntegral_congr_fun (posOrthant_measurableSet n) fun y _ => ?_
      have hprod_ofReal : ENNReal.ofReal (∏ i : Fin n, (g (y i)) ^ 2) =
          ∏ i : Fin n, ENNReal.ofReal ((g (y i)) ^ 2) :=
        ENNReal.ofReal_prod_of_nonneg fun i _ => sq_nonneg _
      by_cases hsum : ∑ i : Fin n, y i < R
      · simp [hsum, hprod_ofReal]
      · simp [hsum]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hm_rhs_pair : Measurable (fun p : ℝ × (Fin n → ℝ) =>
        (if ∑ i : Fin n, p.2 i < p.1 then ENNReal.ofReal (p.1 * Real.exp (-p.1)) else 0) *
          ∏ i : Fin n, ENNReal.ofReal ((g (p.2 i)) ^ 2)) :=
      Measurable.mul
        (Measurable.ite (measurableSet_lt (Finset.measurable_sum Finset.univ fun i _ =>
            (measurable_pi_apply i).comp measurable_snd) measurable_fst)
          (ENNReal.measurable_ofReal.comp (measurable_fst.mul (measurable_fst.neg.exp))) measurable_const)
        (Finset.measurable_prod Finset.univ fun i _ =>
          ENNReal.measurable_ofReal.comp ((hg_meas.comp ((measurable_pi_apply i).comp measurable_snd)).pow_const 2))
    rw [lintegral_const_mul'' (f := fun R : ℝ =>
        ∫⁻ y in posOrthant n,
          (if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) *
            ∏ i : Fin n, ENNReal.ofReal ((g (y i)) ^ 2)) _
        (Measurable.lintegral_prod_right' hm_rhs_pair).aemeasurable,
      lintegral_lintegral_swap hm_rhs_pair.aemeasurable]
    have hR_eval : ∀ y ∈ posOrthant n,
        ∫⁻ R in Ioi (0 : ℝ),
          (if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) *
            ∏ i : Fin n, ENNReal.ofReal ((g (y i)) ^ 2) =
        (1 + ∑ i : Fin n, ENNReal.ofReal (y i)) *
          ∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2) := by
      intro y hy
      have hy0 : ∀ i, 0 ≤ y i := fun i => le_of_lt (hy i (Set.mem_univ i))
      have hsum_nn : 0 ≤ ∑ i : Fin n, y i := Finset.sum_nonneg fun i _ => hy0 i
      have hm_R : Measurable (fun R : ℝ =>
          if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          (ENNReal.measurable_ofReal.comp (measurable_id.mul (measurable_id.neg.exp))) measurable_const
      rw [lintegral_mul_const'' (f := fun R : ℝ =>
          if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) _ hm_R.aemeasurable]
      have hite : ∫⁻ R in Ioi (0 : ℝ),
          (if ∑ i : Fin n, y i < R then ENNReal.ofReal (R * Real.exp (-R)) else 0) =
          ∫⁻ R in Ioi (∑ i : Fin n, y i), ENNReal.ofReal (R * Real.exp (-R)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun R => ?_
        by_cases h1 : ∑ i : Fin n, y i < R
        · have hR0 : 0 < R := lt_of_le_of_lt hsum_nn h1
          simp [Set.mem_Ioi, h1, hR0]
        · simp [Set.mem_Ioi, h1]
      rw [hite, lintegral_mul_exp_neg_Ioi_shift hsum_nn,
        ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add zero_le_one hsum_nn,
        ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ => hy0 i)]
      have hexp_prod : ENNReal.ofReal (Real.exp (-(∑ i : Fin n, y i))) *
          ∏ i : Fin n, ENNReal.ofReal ((g (y i)) ^ 2) =
          ∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2) := by
        rw [← Finset.sum_neg_distrib, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun i _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      rw [mul_assoc, hexp_prod]
    rw [setLIntegral_congr_fun (posOrthant_measurableSet n) hR_eval]
    have hsplit_add : ∀ y : Fin n → ℝ,
        (1 + ∑ i : Fin n, ENNReal.ofReal (y i)) *
          ∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2) =
        (∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2)) +
          (∑ i : Fin n, ENNReal.ofReal (y i)) *
            ∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2) := fun y => by
      rw [add_mul, one_mul]
    simp_rw [hsplit_add]
    have hf_m : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.neg.exp).mul (hg_meas.pow_const 2))
    rw [lintegral_add_left (f := fun x : Fin n → ℝ => ∏ i : Fin n, ENNReal.ofReal (Real.exp (-x i) * (g (x i)) ^ 2))
        (Finset.measurable_prod Finset.univ fun i _ => hf_m.comp (measurable_pi_apply i)),
      lintegral_posOrthant_prod n hf_m]
    have hsum_eval : ∫⁻ y in posOrthant n, (∑ i : Fin n, ENNReal.ofReal (y i)) *
        ∏ i : Fin n, ENNReal.ofReal (Real.exp (-y i) * (g (y i)) ^ 2) =
        ((n : ℕ) : ℝ≥0∞) * (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal x * ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2)) *
          (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2)) ^ k :=
      lintegral_posOrthant_sum_mul_prod k hf_m
    rw [hsum_eval, hB_lint, hC_lint, pow_succ']
    have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (mul_nonneg (le_of_lt (Set.mem_Ioi.mp hx)) (Real.exp_pos _).le) (sq_nonneg _)
    have hcomb : ENNReal.ofReal B * ENNReal.ofReal B ^ k +
        ((n : ℕ) : ℝ≥0∞) * ENNReal.ofReal C * ENNReal.ofReal B ^ k =
        ENNReal.ofReal (B ^ k * ((n : ℝ) * E)) := by
      rw [← add_mul, ← ENNReal.ofReal_pow (le_of_lt hB_pos),
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ← ENNReal.ofReal_add (le_of_lt hB_pos) (mul_nonneg (Nat.cast_nonneg n) hC_nn),
        hBC_eq, mul_comm, ← ENNReal.ofReal_mul (pow_nonneg (le_of_lt hB_pos) k)]
    rw [hcomb, ← ENNReal.ofReal_mul hM_nn, mul_assoc]
  -- Step 3: Evaluate `D` and the `u`-fiber `lintegral`
  have hhalf_int : IntegrableOn (fun t : ℝ => Real.exp (-t / 2)) (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_exp_neg_mul_Ioi (show (0 : ℝ) < 1 / 2 by norm_num) 0
    refine h1.congr_fun (fun t _ => by dsimp only; rw [show -(1 / 2 * t) = -t / 2 by ring]) measurableSet_Ioi
  have hD_int : Integrable (fun p : ℝ × ℝ =>
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) p)
      (volume.prod volume) := by
    have hm : Measurable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) p) :=
      (((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).mul
        ((measurable_fst.max measurable_snd).neg.exp)).indicator (measurableSet_Ioi.prod measurableSet_Ioi)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p => a⁻¹ ^ 2 * Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2)) p) (volume.prod volume) := by
      have h1i : Integrable ((Ioi (0 : ℝ)).indicator (fun t : ℝ => Real.exp (-t / 2))) volume :=
        hhalf_int.integrable_indicator measurableSet_Ioi
      refine ((h1i.mul_prod h1i).const_mul (a⁻¹ ^ 2)).congr (Eventually.of_forall fun p => ?_)
      by_cases h1p : p.1 ∈ Ioi (0 : ℝ) <;> by_cases h2p : p.2 ∈ Ioi (0 : ℝ) <;>
        simp [Set.mem_prod, h1p, h2p, mul_assoc]
    refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem hp]
      have hp1 : 0 ≤ p.1 := le_of_lt (Set.mem_Ioi.mp hp.1)
      have hp2 : 0 ≤ p.2 := le_of_lt (Set.mem_Ioi.mp hp.2)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hg_pos hp1).le (hg_pos hp2).le) (Real.exp_pos _).le)]
      have hexp : Real.exp (-max p.1 p.2) ≤ Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [le_max_left p.1 p.2, le_max_right p.1 p.2])
      have hgg : g p.1 * g p.2 ≤ a⁻¹ ^ 2 := by
        rw [sq]; exact mul_le_mul (hg_le hp1) (hg_le hp2) (hg_pos hp2).le (inv_nonneg.mpr (le_of_lt ha))
      calc g p.1 * g p.2 * Real.exp (-max p.1 p.2)
          ≤ a⁻¹ ^ 2 * (Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2)) :=
            mul_le_mul hgg hexp (Real.exp_pos _).le (sq_nonneg _)
        _ = a⁻¹ ^ 2 * Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) := by ring
    · simp [hp]
  have hD_lint :
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ t' in Ioi (0 : ℝ),
        ENNReal.ofReal (g t * g t' * Real.exp (-max t t')) = ENNReal.ofReal D := by
    have h1 : ∫⁻ p : ℝ × ℝ,
        ENNReal.ofReal ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) p) ∂(volume.prod volume) =
        ENNReal.ofReal D := by
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hD_int (Eventually.of_forall fun p => by
        by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hp]
          exact mul_nonneg (mul_nonneg (hg_pos (le_of_lt hp.1)).le (hg_pos (le_of_lt hp.2)).le)
            (Real.exp_pos _).le
        · simp [hp])]
      congr 1
      rw [integral_prod _ hD_int]
      dsimp only [D]
      rw [← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun t' => ?_)
        by_cases ht' : t' ∈ Ioi (0 : ℝ) <;> simp [Set.mem_prod, ht, ht']
      · rw [Set.indicator_of_notMem ht]
        have hz : (fun t' : ℝ => (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) (t, t')) = fun _ => 0 := by
          ext t'; simp [Set.mem_prod, ht]
        dsimp only
        rw [hz, integral_zero]
    rw [← h1]
    symm
    rw [lintegral_prod (f := fun p : ℝ × ℝ => ENNReal.ofReal ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) p))
      (ENNReal.measurable_ofReal.comp
        ((((hg_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).mul
          ((measurable_fst.max measurable_snd).neg.exp)).indicator
            (measurableSet_Ioi.prod measurableSet_Ioi))).aemeasurable]
    symm
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem ht, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t' => ?_
      by_cases ht' : t' ∈ Ioi (0 : ℝ) <;> simp [Set.mem_prod, ht, ht']
    · rw [Set.indicator_of_notMem ht]
      have hz : (fun t' : ℝ => ENNReal.ofReal ((Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
          (fun p => g p.1 * g p.2 * Real.exp (-max p.1 p.2)) (t, t'))) = fun _ => 0 := by
        ext t'; simp [Set.mem_prod, ht]
      rw [hz, lintegral_zero]
  have hu_fib :
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-u)) *
          (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) ^ 2 = ENNReal.ofReal D := by
    rw [← hD_lint]
    have hsq : ∀ u : ℝ,
        ENNReal.ofReal (Real.exp (-u)) * (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) ^ 2 =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ t' in Ioi (0 : ℝ),
          if max t t' < u then ENNReal.ofReal (g t * g t' * Real.exp (-u)) else 0 := by
      intro u
      rw [sq]
      have h1 : ∀ t ∈ Ioi (0 : ℝ),
          ∫⁻ t' in Ioi (0 : ℝ), (if max t t' < u then ENNReal.ofReal (g t * g t' * Real.exp (-u)) else 0) =
          (if t < u then ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (g t) *
            ∫⁻ t' in Ioo (0 : ℝ) u, ENNReal.ofReal (g t') else 0) := by
        intro t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        by_cases htu : t < u
        · simp only [htu, ↓reduceIte]
          rw [← lintegral_const_mul'' (f := fun t' : ℝ => ENNReal.ofReal (g t')) _
              (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun t' => ?_
          by_cases ht'0 : 0 < t'
          · by_cases ht'u : t' < u
            · have hmax : max t t' < u := max_lt htu ht'u
              have ht'm : t' ∈ Ioi (0 : ℝ) := ht'0
              have ht'oo : t' ∈ Ioo (0 : ℝ) u := ⟨ht'0, ht'u⟩
              simp only [Set.indicator_of_mem ht'm, Set.indicator_of_mem ht'oo, hmax, ↓reduceIte]
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
                ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos _).le (hg_pos (le_of_lt ht0)).le)]
              congr 1; ring
            · have hmax : ¬ max t t' < u := fun h => ht'u (lt_of_le_of_lt (le_max_right _ _) h)
              simp [Set.mem_Ioi, Set.mem_Ioo, ht'0, ht'u]
          · simp [Set.mem_Ioi, Set.mem_Ioo, ht'0]
        · simp only [htu, ↓reduceIte]
          have h0 : ∀ t' ∈ Ioi (0 : ℝ),
              (if max t t' < u then ENNReal.ofReal (g t * g t' * Real.exp (-u)) else 0) = 0 :=
            fun t' _ => by
              have hnot : ¬ max t t' < u := fun h => htu (lt_of_le_of_lt (le_max_left _ _) h)
              simp [hnot]
          rw [setLIntegral_congr_fun measurableSet_Ioi h0, lintegral_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioi h1]
      have h2 : ∫⁻ t in Ioi (0 : ℝ),
          (if t < u then ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (g t) *
            ∫⁻ t' in Ioo (0 : ℝ) u, ENNReal.ofReal (g t') else 0) =
          ENNReal.ofReal (Real.exp (-u)) * (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) *
            (∫⁻ t' in Ioo (0 : ℝ) u, ENNReal.ofReal (g t')) := by
        set I_g := ∫⁻ t' in Ioo (0 : ℝ) u, ENNReal.ofReal (g t')
        have hrhs : ENNReal.ofReal (Real.exp (-u)) * (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) * I_g =
            ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (g t) * I_g := by
          rw [lintegral_mul_const'' (f := fun t : ℝ => ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (g t)) I_g
              (measurable_const.mul (ENNReal.measurable_ofReal.comp hg_meas)).aemeasurable,
            lintegral_const_mul'' (f := fun t : ℝ => ENNReal.ofReal (g t)) (ENNReal.ofReal (Real.exp (-u)))
              (ENNReal.measurable_ofReal.comp hg_meas).aemeasurable]
        rw [hrhs, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        by_cases ht0 : 0 < t
        · by_cases htu : t < u <;> simp [Set.mem_Ioi, Set.mem_Ioo, ht0, htu]
        · simp [Set.mem_Ioi, Set.mem_Ioo, ht0]
      rw [h2, mul_assoc]
    simp_rw [hsq]
    rw [lintegral_lintegral_swap (by
      exact (Measurable.lintegral_prod_right' (f := fun p : (ℝ × ℝ) × ℝ =>
        if max p.1.2 p.2 < p.1.1 then ENNReal.ofReal (g p.1.2 * g p.2 * Real.exp (-p.1.1)) else 0)
        (Measurable.ite (measurableSet_lt ((measurable_snd.comp measurable_fst).max measurable_snd)
            (measurable_fst.comp measurable_fst))
          (ENNReal.measurable_ofReal.comp (((hg_meas.comp (measurable_snd.comp measurable_fst)).mul
            (hg_meas.comp measurable_snd)).mul ((measurable_fst.comp measurable_fst).neg.exp)))
          measurable_const)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [lintegral_lintegral_swap (by
      exact (Measurable.ite (measurableSet_lt (measurable_const.max measurable_snd) measurable_fst)
        (ENNReal.measurable_ofReal.comp ((measurable_const.mul (hg_meas.comp measurable_snd)).mul
          (measurable_fst.neg.exp))) measurable_const).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t' ht' => ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have ht'0 : 0 < t' := Set.mem_Ioi.mp ht'
    have hmax0 : 0 ≤ max t t' := le_max_of_le_left (le_of_lt ht0)
    have hrew_u : ∫⁻ u in Ioi (0 : ℝ),
        (if max t t' < u then ENNReal.ofReal (g t * g t' * Real.exp (-u)) else 0) =
        ENNReal.ofReal (g t * g t') * ∫⁻ u in Ioi (max t t'), ENNReal.ofReal (Real.exp (-u)) := by
      rw [← lintegral_const_mul'' (f := fun u : ℝ => ENNReal.ofReal (Real.exp (-u))) _
          (ENNReal.measurable_ofReal.comp (measurable_id.neg.exp)).aemeasurable,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun u => ?_
      by_cases hu : max t t' < u
      · have hu0 : u ∈ Ioi (0 : ℝ) := lt_of_le_of_lt hmax0 hu
        have hum : u ∈ Ioi (max t t') := hu
        simp only [Set.indicator_of_mem hu0, Set.indicator_of_mem hum, hu, ↓reduceIte]
        rw [ENNReal.ofReal_mul (mul_nonneg (hg_pos (le_of_lt ht0)).le (hg_pos (le_of_lt ht'0)).le)]
      · have hum : u ∉ Ioi (max t t') := hu
        rw [Set.indicator_of_notMem hum]
        by_cases hu0 : u ∈ Ioi (0 : ℝ)
        · rw [Set.indicator_of_mem hu0]; simp only [hu, ↓reduceIte]
        · rw [Set.indicator_of_notMem hu0]
    rw [hrew_u, lintegral_exp_neg_Ioi_shift,
      ← ENNReal.ofReal_mul (mul_nonneg (hg_pos (le_of_lt ht0)).le (hg_pos (le_of_lt ht'0)).le)]
  -- Step 4: Evaluate `lintegral` of LHS of `hslice_ineq` over `R ∈ Ioi 0`
  have hLHS_lint :
      ENNReal.ofReal ((n : ℝ) * B ^ k * D) =
      ∫⁻ R in Ioi (0 : ℝ), ENNReal.ofReal (∑ _i : Fin n, Real.exp (-R) *
        (∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
          (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2)) := by
    have hterm_eq : ∀ R ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (∑ _i : Fin n, Real.exp (-R) *
          (∫ w in scaledSimplex k R, (∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2)) =
        ((n : ℕ) : ℝ≥0∞) * ∫⁻ w in posOrthant k,
          (if ∑ j : Fin k, w j < R then
            ENNReal.ofReal (Real.exp (-R)) *
              (∫⁻ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), ENNReal.ofReal (g t)) ^ 2
          else 0) * ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2) := by
      intro R hR
      have hR0 : 0 < R := Set.mem_Ioi.mp hR
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      have hmeas_w : Measurable (fun w : Fin k → ℝ =>
          ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) := by
        have hm : Measurable (fun p : (Fin k → ℝ) × ℝ =>
            if 0 < p.2 ∧ p.2 < R - ∑ j : Fin k, p.1 j then g p.2 else 0) :=
          Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd (measurable_const.sub
              (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).comp measurable_fst))))
            (hg_meas.comp measurable_snd) measurable_const
        have heq : (fun w : Fin k → ℝ => ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) =
            fun w => ∫ t : ℝ, if 0 < t ∧ t < R - ∑ j : Fin k, w j then g t else 0 := by
          ext w; rw [← integral_indicator measurableSet_Ioo]
          congr 1; ext t; by_cases ht : 0 < t ∧ t < R - ∑ j : Fin k, w j <;> simp [Set.mem_Ioo, ht]
        rw [heq]; exact hm.stronglyMeasurable.integral_prod_right'.measurable
      have hint_w : IntegrableOn (fun w : Fin k → ℝ =>
          (∏ j : Fin k, (g (w j)) ^ 2) * (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2)
          (scaledSimplex k R) volume := by
        refine (integrableOn_const (C := ((a⁻¹) ^ 2) ^ k * (R * a⁻¹) ^ 2)
          (ne_of_lt (volume_scaledSimplex_lt_top k (le_of_lt hR0)))).mono' ?_ ?_
        · exact ((Finset.measurable_prod Finset.univ fun j _ =>
            (hg_meas.comp (measurable_pi_apply j)).pow_const 2).mul (hmeas_w.pow_const 2)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem (scaledSimplex_measurableSet k R)] with w hw
          rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ => sq_nonneg _) (sq_nonneg _))]
          have hp1 : ∏ j : Fin k, (g (w j)) ^ 2 ≤ ((a⁻¹) ^ 2) ^ k := by
            simpa only [Finset.card_univ, Fintype.card_fin] using finset_prod_le_pow Finset.univ (fun j => (g (w j)) ^ 2) ((a⁻¹) ^ 2)
              (fun j _ => sq_nonneg _)
              (fun j _ => sq_le_sq' (by linarith [hg_pos (hw.1 j), inv_pos.mpr ha]) (hg_le (hw.1 j)))
          have hL_nn : 0 ≤ R - ∑ j : Fin k, w j := by linarith [hw.2]
          have hL_le : R - ∑ j : Fin k, w j ≤ R := by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hw.1 j]
          have hint_t : ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t ≤ R * a⁻¹ := by
            calc ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t
                ≤ ∫ _t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), a⁻¹ := by
                  refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioo
                    fun t ht => hg_le (le_of_lt ht.1)
                  exact (integrableOn_const (C := a⁻¹) (by simp)).mono'
                    hg_meas.aestronglyMeasurable (by
                      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                      rw [Real.norm_of_nonneg (hg_pos (le_of_lt ht.1)).le]; exact hg_le (le_of_lt ht.1))
              _ = (R - ∑ j : Fin k, w j) * a⁻¹ := by
                  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
                    ENNReal.toReal_ofReal hL_nn]
              _ ≤ R * a⁻¹ := mul_le_mul_of_nonneg_right hL_le (inv_nonneg.mpr (le_of_lt ha))
          have hint_t_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t :=
            setIntegral_nonneg measurableSet_Ioo fun t ht => (hg_pos (le_of_lt ht.1)).le
          exact mul_le_mul hp1 (sq_le_sq' (by linarith [mul_nonneg (le_of_lt hR0) (inv_nonneg.mpr (le_of_lt ha))]) hint_t)
            (sq_nonneg _) (pow_nonneg (sq_nonneg _) _)
      have hmw_en : Measurable (fun w : Fin k → ℝ =>
          ENNReal.ofReal ((∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2)) :=
        ENNReal.measurable_ofReal.comp ((Finset.measurable_prod Finset.univ fun j _ =>
          (hg_meas.comp (measurable_pi_apply j)).pow_const 2).mul (hmeas_w.pow_const 2))
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_w
        (Eventually.of_forall fun w => mul_nonneg (Finset.prod_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)),
        Measure.restrict_congr_set (hsymm_diff_all k hR0),
        Set.inter_comm,
        ← Measure.restrict_restrict (measurableSet_lt (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)
          measurable_const),
        ← lintegral_const_mul'' (f := fun w : Fin k → ℝ => ENNReal.ofReal ((∏ j : Fin k, (g (w j)) ^ 2) *
            (∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t) ^ 2)) _ hmw_en.aemeasurable,
        ← lintegral_indicator (measurableSet_lt (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)
          measurable_const)]
      refine setLIntegral_congr_fun (posOrthant_measurableSet k) fun w _ => ?_
      by_cases hsum : ∑ j : Fin k, w j < R
      · have hm : w ∈ {w : Fin k → ℝ | ∑ j : Fin k, w j < R} := hsum
        simp only [Set.indicator_of_mem hm, hsum, ↓reduceIte]
        have hint_t : IntegrableOn g (Ioo (0 : ℝ) (R - ∑ j : Fin k, w j)) volume :=
          (integrableOn_const (C := a⁻¹) (by simp)).mono' hg_meas.aestronglyMeasurable (by
            filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
            rw [Real.norm_of_nonneg (hg_pos (le_of_lt ht.1)).le]; exact hg_le (le_of_lt ht.1))
        have hgt_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), g t :=
          setIntegral_nonneg measurableSet_Ioo fun t ht => (hg_pos (le_of_lt ht.1)).le
        rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ => sq_nonneg _),
          ENNReal.ofReal_pow hgt_nn,
          MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_t
            (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
                exact (hg_pos (le_of_lt ht.1)).le),
          ENNReal.ofReal_prod_of_nonneg fun j _ => sq_nonneg _]
        ring
      · simp [hsum]
    rw [setLIntegral_congr_fun measurableSet_Ioi hterm_eq]
    have hm_fib : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        ∫⁻ t in Ioo (0 : ℝ) (p.1 - ∑ j : Fin k, p.2 j), ENNReal.ofReal (g t)) := by
      have heq : (fun p : ℝ × (Fin k → ℝ) =>
          ∫⁻ t in Ioo (0 : ℝ) (p.1 - ∑ j : Fin k, p.2 j), ENNReal.ofReal (g t)) =
          fun p => ∫⁻ t : ℝ, if 0 < t ∧ t < p.1 - ∑ j : Fin k, p.2 j then ENNReal.ofReal (g t) else 0 := by
        ext p; rw [← lintegral_indicator measurableSet_Ioo]
        congr 1; ext t; by_cases ht : 0 < t ∧ t < p.1 - ∑ j : Fin k, p.2 j <;> simp [Set.mem_Ioo, ht]
      rw [heq]
      exact Measurable.lintegral_prod_right' (f := fun q : (ℝ × (Fin k → ℝ)) × ℝ =>
          if 0 < q.2 ∧ q.2 < q.1.1 - ∑ j : Fin k, q.1.2 j then ENNReal.ofReal (g q.2) else 0)
        (Measurable.ite ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt measurable_snd ((measurable_fst.comp measurable_fst).sub
            (Finset.measurable_sum Finset.univ fun j _ =>
              (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)))))
          (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd)) measurable_const)
    have hm_pair : Measurable (fun p : ℝ × (Fin k → ℝ) =>
        (if ∑ j : Fin k, p.2 j < p.1 then
          ENNReal.ofReal (Real.exp (-p.1)) *
            (∫⁻ t in Ioo (0 : ℝ) (p.1 - ∑ j : Fin k, p.2 j), ENNReal.ofReal (g t)) ^ 2
        else 0) * ∏ j : Fin k, ENNReal.ofReal ((g (p.2 j)) ^ 2)) :=
      Measurable.mul
        (Measurable.ite (measurableSet_lt (Finset.measurable_sum Finset.univ fun j _ =>
            (measurable_pi_apply j).comp measurable_snd) measurable_fst)
          ((ENNReal.measurable_ofReal.comp (measurable_fst.neg.exp)).mul (hm_fib.pow_const 2))
          measurable_const)
        (Finset.measurable_prod Finset.univ fun j _ =>
          ENNReal.measurable_ofReal.comp ((hg_meas.comp ((measurable_pi_apply j).comp measurable_snd)).pow_const 2))
    rw [lintegral_const_mul'' (f := fun R : ℝ =>
        ∫⁻ w in posOrthant k,
          (if ∑ j : Fin k, w j < R then
            ENNReal.ofReal (Real.exp (-R)) *
              (∫⁻ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), ENNReal.ofReal (g t)) ^ 2
          else 0) * ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2)) _
        (Measurable.lintegral_prod_right' hm_pair).aemeasurable,
      lintegral_lintegral_swap hm_pair.aemeasurable]
    have hw_eval : ∀ w ∈ posOrthant k,
        ∫⁻ R in Ioi (0 : ℝ),
          (if ∑ j : Fin k, w j < R then
            ENNReal.ofReal (Real.exp (-R)) *
              (∫⁻ t in Ioo (0 : ℝ) (R - ∑ j : Fin k, w j), ENNReal.ofReal (g t)) ^ 2
          else 0) * ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2) =
        ENNReal.ofReal D * ∏ j : Fin k, ENNReal.ofReal (Real.exp (-w j) * (g (w j)) ^ 2) := by
      intro w hw
      have hw0 : ∀ j, 0 ≤ w j := fun j => le_of_lt (hw j (Set.mem_univ j))
      have hsum_nn : 0 ≤ ∑ j : Fin k, w j := Finset.sum_nonneg fun j _ => hw0 j
      set S : ℝ := ∑ j : Fin k, w j
      have hm_R1 : Measurable (fun R : ℝ =>
          if S < R then ENNReal.ofReal (Real.exp (-R)) *
            (∫⁻ t in Ioo (0 : ℝ) (R - S), ENNReal.ofReal (g t)) ^ 2 else 0) :=
        Measurable.ite (measurableSet_lt measurable_const measurable_id)
          ((ENNReal.measurable_ofReal.comp (measurable_id.neg.exp)).mul
            ((hm_fib.comp (measurable_id.prodMk measurable_const)).pow_const 2))
          measurable_const
      rw [lintegral_mul_const'' (f := fun R : ℝ =>
          if S < R then ENNReal.ofReal (Real.exp (-R)) *
            (∫⁻ t in Ioo (0 : ℝ) (R - S), ENNReal.ofReal (g t)) ^ 2 else 0) _ hm_R1.aemeasurable]
      have hite_R : ∫⁻ R in Ioi (0 : ℝ),
          (if S < R then ENNReal.ofReal (Real.exp (-R)) *
            (∫⁻ t in Ioo (0 : ℝ) (R - S), ENNReal.ofReal (g t)) ^ 2 else 0) =
          ENNReal.ofReal (Real.exp (-S)) * ENNReal.ofReal D := by
        have hm_u : Measurable (fun u : ℝ => ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) := by
          have heq : (fun u : ℝ => ∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) =
              fun u => ∫⁻ t : ℝ, if 0 < t ∧ t < u then ENNReal.ofReal (g t) else 0 := by
            ext u; rw [← lintegral_indicator measurableSet_Ioo]
            congr 1; ext t; by_cases ht : 0 < t ∧ t < u <;> simp [Set.mem_Ioo, ht]
          rw [heq]
          exact Measurable.lintegral_prod_right' (Measurable.ite
            ((measurableSet_lt measurable_const measurable_snd).inter
              (measurableSet_lt measurable_snd measurable_fst))
            (ENNReal.measurable_ofReal.comp (hg_meas.comp measurable_snd)) measurable_const)
        rw [← hu_fib, ← lintegral_const_mul'' (f := fun u : ℝ =>
            ENNReal.ofReal (Real.exp (-u)) * (∫⁻ t in Ioo (0 : ℝ) u, ENNReal.ofReal (g t)) ^ 2) _
          ((ENNReal.measurable_ofReal.comp (measurable_id.neg.exp)).mul (hm_u.pow_const 2)).aemeasurable,
          ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        have htr := MeasureTheory.lintegral_add_right_eq_self (μ := volume)
          (fun u : ℝ => (Ioi (0 : ℝ)).indicator (fun R =>
            if S < R then ENNReal.ofReal (Real.exp (-R)) *
              (∫⁻ t in Ioo (0 : ℝ) (R - S), ENNReal.ofReal (g t)) ^ 2 else 0) u) S
        rw [← htr]
        refine lintegral_congr fun u => ?_
        by_cases hu : 0 < u
        · have huS : 0 < u + S := by linarith
          have hSlt : S < u + S := by linarith
          have hum : u ∈ Ioi (0 : ℝ) := hu
          have huSm : u + S ∈ Ioi (0 : ℝ) := huS
          simp only [Set.indicator_of_mem huSm, Set.indicator_of_mem hum,
            hSlt, ↓reduceIte, add_sub_cancel_right]
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            show -S + -u = -(u + S) by ring]
        · have hnot : ¬ S < u + S := by linarith
          have hum : u ∉ Ioi (0 : ℝ) := hu
          rw [Set.indicator_of_notMem hum]
          by_cases huS : u + S ∈ Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem huS]; simp [hnot]
          · rw [Set.indicator_of_notMem huS]
      rw [hite_R]
      have hexp_prod : ENNReal.ofReal (Real.exp (-S)) *
          ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2) =
          ∏ j : Fin k, ENNReal.ofReal (Real.exp (-w j) * (g (w j)) ^ 2) := by
        simp only [S, ← Finset.sum_neg_distrib, Real.exp_sum,
          ENNReal.ofReal_prod_of_nonneg (fun j _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      calc ENNReal.ofReal (Real.exp (-S)) * ENNReal.ofReal D *
              ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2)
          = ENNReal.ofReal D * (ENNReal.ofReal (Real.exp (-S)) *
              ∏ j : Fin k, ENNReal.ofReal ((g (w j)) ^ 2)) := by ring
        _ = ENNReal.ofReal D * ∏ j : Fin k, ENNReal.ofReal (Real.exp (-w j) * (g (w j)) ^ 2) := by
            rw [hexp_prod]
    rw [setLIntegral_congr_fun (posOrthant_measurableSet k) hw_eval]
    have hf_m : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-x) * (g x) ^ 2)) :=
      ENNReal.measurable_ofReal.comp ((measurable_id.neg.exp).mul (hg_meas.pow_const 2))
    rw [lintegral_const_mul'' (f := fun w : Fin k → ℝ =>
        ∏ j : Fin k, ENNReal.ofReal (Real.exp (-w j) * (g (w j)) ^ 2)) _
        (Finset.measurable_prod Finset.univ fun j _ => hf_m.comp (measurable_pi_apply j)).aemeasurable,
      lintegral_posOrthant_prod k hf_m, hB_lint,
      ← ENNReal.ofReal_pow (le_of_lt hB_pos), ← ENNReal.ofReal_natCast n]
    have hD_nn : 0 ≤ D := setIntegral_nonneg measurableSet_Ioi fun t ht =>
      setIntegral_nonneg measurableSet_Ioi fun t' ht' =>
        mul_nonneg (mul_nonneg (hg_pos (le_of_lt ht)).le (hg_pos (le_of_lt ht')).le) (Real.exp_pos _).le
    rw [← ENNReal.ofReal_mul hD_nn, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1; ring
  -- Step 5: Compare `hLHS_lint ≤ hRHS_lint` and cancel `n * B ^ k * E > 0`
  have hcomp_enn : ENNReal.ofReal ((n : ℝ) * B ^ k * D) ≤
      ENNReal.ofReal (M_var (fun _ : Fin n => (1 : ℝ)) * B ^ k * ((n : ℝ) * E)) := by
    rw [hLHS_lint, ← hRHS_lint]
    refine setLIntegral_mono' measurableSet_Ioi fun R hR => ?_
    exact ENNReal.ofReal_le_ofReal (hslice_ineq R (Set.mem_Ioi.mp hR))
  have hcomp_real : (n : ℝ) * B ^ k * D ≤ M_var (fun _ : Fin n => (1 : ℝ)) * B ^ k * ((n : ℝ) * E) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hM_nn (pow_nonneg (le_of_lt hB_pos) k))
      (mul_nonneg (Nat.cast_nonneg n) (le_of_lt hE_pos)))).mp hcomp_enn
  rw [div_le_iff₀ hE_pos]
  have hmul_le : D * ((n : ℝ) * B ^ k) ≤ (M_var (fun _ : Fin n => (1 : ℝ)) * E) * ((n : ℝ) * B ^ k) := by
    linarith
  exact le_of_mul_le_mul_right hmul_le (by positivity)

/-- **Radius Lower Bound `M_n ≥ E(1/n)`:** for every `k : ℕ` (`n = k + 1`),
`radiusE (1 / (k + 1)) ≤ M_var (fun _ : Fin (k + 1) => 1)`. -/
theorem Mk_ge_radius_E (k : ℕ) :
    radiusE (1 / ((k + 1 : ℕ) : ℝ)) ≤ M_var (fun _ : Fin (k + 1) => (1 : ℝ)) := by
  set a : ℝ := 1 / ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hmaster := Mk_ge_double_integral_div_radiusE k
  have hE_pos : 0 < radiusE a := by
    have hge : ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) ≤ radiusE a :=
      setIntegral_mono_set (integrableOn_exp_div_add ha)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            exact div_nonneg (Real.exp_pos _).le (by linarith [Set.mem_Ioi.mp hx]))
        (Eventually.of_forall fun x hx => Set.mem_Ioi.mpr hx.1)
    have hlo : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) / (a + 1) ≤
        ∫ x in Ioo (0 : ℝ) 1, Real.exp (-x) / (a + x) := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        ((integrableOn_exp_div_add ha).mono_set (fun x hx => Set.mem_Ioi.mpr hx.1))
        measurableSet_Ioo fun x hx =>
        div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith [hx.2]))
          (by linarith [hx.1]) (by linarith [hx.2])
    have hval : ∫ _x in Ioo (0 : ℝ) 1, Real.exp (-1) / (a + 1) = Real.exp (-1) / (a + 1) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal zero_le_one, one_mul]
    linarith [show (0 : ℝ) < Real.exp (-1) / (a + 1) by positivity]
  have hhalf_int : IntegrableOn (fun t : ℝ => Real.exp (-t / 2)) (Ioi (0 : ℝ)) volume := by
    have h1 := integrableOn_exp_neg_mul_Ioi (show (0 : ℝ) < 1 / 2 by norm_num) 0
    refine h1.congr_fun (fun t _ => by dsimp only; rw [show -(1 / 2 * t) = -t / 2 by ring]) measurableSet_Ioi
  have hD_ge : (radiusE a) ^ 2 ≤
      ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-max t t') := by
    have hE_sq : (radiusE a) ^ 2 =
        ∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t')) := by
      rw [sq]
      unfold radiusE
      have hinner : ∀ t : ℝ,
          ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t')) =
            (Real.exp (-t) / (a + t)) * ∫ t' in Ioi (0 : ℝ), Real.exp (-t') / (a + t') := by
        intro t
        have heq : (fun t' : ℝ => (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t'))) =
            fun t' => (Real.exp (-t) / (a + t)) * (Real.exp (-t') / (a + t')) := by
          ext t'; rw [neg_add, Real.exp_add]; ring
        rw [heq, integral_const_mul]
      simp_rw [hinner, integral_mul_const]
    rw [hE_sq]
    have hInt_lo : IntegrableOn (fun t : ℝ =>
        ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t'))) (Ioi (0 : ℝ)) volume := by
      have heq : (fun t : ℝ => ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t'))) =
          fun t => (Real.exp (-t) / (a + t)) * radiusE a := by
        ext t
        have h1 : (fun t' : ℝ => (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t'))) =
            fun t' => (Real.exp (-t) / (a + t)) * (Real.exp (-t') / (a + t')) := by
          ext t'; rw [neg_add, Real.exp_add]; ring
        rw [h1, integral_const_mul]; rfl
      rw [heq]; exact (integrableOn_exp_div_add ha).mul_const _
    have hInt_hi : IntegrableOn (fun t : ℝ =>
        ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-max t t')) (Ioi (0 : ℝ)) volume := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p => a⁻¹ ^ 2 * Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2)) p) (volume.prod volume) := by
        have h1i := hhalf_int.integrable_indicator measurableSet_Ioi
        refine ((h1i.mul_prod h1i).const_mul (a⁻¹ ^ 2)).congr (Eventually.of_forall fun p => ?_)
        by_cases h1p : p.1 ∈ Ioi (0 : ℝ) <;> by_cases h2p : p.2 ∈ Ioi (0 : ℝ) <;>
          simp [Set.mem_prod, h1p, h2p, mul_assoc]
      have hprod_int : Integrable (fun p : ℝ × ℝ =>
          (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p => (a + p.1)⁻¹ * (a + p.2)⁻¹ * Real.exp (-max p.1 p.2)) p) (volume.prod volume) := by
        have hm : Measurable (fun p : ℝ × ℝ =>
            (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
              (fun p => (a + p.1)⁻¹ * (a + p.2)⁻¹ * Real.exp (-max p.1 p.2)) p) :=
          (((((measurable_const.add measurable_fst).inv).mul ((measurable_const.add measurable_snd).inv)).mul
            ((measurable_fst.max measurable_snd).neg.exp))).indicator (measurableSet_Ioi.prod measurableSet_Ioi)
        refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
        by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
        · simp only [Set.indicator_of_mem hp]
          have hp1 : 0 ≤ p.1 := le_of_lt hp.1
          have hp2 : 0 ≤ p.2 := le_of_lt hp.2
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith))
            (inv_nonneg.mpr (by linarith))) (Real.exp_pos _).le)]
          have hexp : Real.exp (-max p.1 p.2) ≤ Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) := by
            rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith [le_max_left p.1 p.2, le_max_right p.1 p.2])
          have hgg : (a + p.1)⁻¹ * (a + p.2)⁻¹ ≤ a⁻¹ ^ 2 := by
            rw [sq]; exact mul_le_mul (inv_anti₀ ha (by linarith)) (inv_anti₀ ha (by linarith))
              (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (le_of_lt ha))
          calc (a + p.1)⁻¹ * (a + p.2)⁻¹ * Real.exp (-max p.1 p.2)
              ≤ a⁻¹ ^ 2 * (Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2)) :=
                mul_le_mul hgg hexp (Real.exp_pos _).le (sq_nonneg _)
            _ = a⁻¹ ^ 2 * Real.exp (-p.1 / 2) * Real.exp (-p.2 / 2) := by ring
        · simp [hp]
      rw [← integrable_indicator_iff measurableSet_Ioi]
      refine hprod_int.integral_prod_left.congr (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun t' => ?_)
        by_cases ht' : t' ∈ Ioi (0 : ℝ) <;> simp [Set.mem_prod, ht, ht']
      · rw [Set.indicator_of_notMem ht]
        dsimp only
        have hz : (fun t' : ℝ => (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)).indicator
            (fun p => (a + p.1)⁻¹ * (a + p.2)⁻¹ * Real.exp (-max p.1 p.2)) (t, t')) = fun _ => 0 := by
          ext t'; simp [Set.mem_prod, ht]
        rw [hz, integral_zero]
    refine setIntegral_mono_on hInt_lo hInt_hi measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hlo_t : IntegrableOn (fun t' : ℝ => (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t')))
        (Ioi (0 : ℝ)) volume := by
      have heq : (fun t' : ℝ => (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-(t + t'))) =
          fun t' => (Real.exp (-t) / (a + t)) * (Real.exp (-t') / (a + t')) := by
        ext t'; rw [neg_add, Real.exp_add]; ring
      rw [heq]; exact (integrableOn_exp_div_add ha).const_mul _
    have hhi_t : IntegrableOn (fun t' : ℝ => (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-max t t'))
        (Ioi (0 : ℝ)) volume := by
      refine (hhalf_int.const_mul ((a + t)⁻¹ * a⁻¹)).mono' ?_ ?_
      · exact (((measurable_const.mul ((measurable_const.add measurable_id).inv)).mul
          ((measurable_const.max measurable_id).neg.exp))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t' ht'
        have ht'0 : 0 ≤ t' := le_of_lt ht'
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (by linarith))
          (inv_nonneg.mpr (by linarith))) (Real.exp_pos _).le)]
        have hexp : Real.exp (-max t t') ≤ Real.exp (-t' / 2) :=
          Real.exp_le_exp.mpr (by linarith [le_max_right t t'])
        have hmul := mul_le_mul (inv_anti₀ ha (by linarith : a ≤ a + t')) hexp
          (Real.exp_pos _).le (inv_nonneg.mpr (le_of_lt ha))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by linarith : 0 ≤ a + t))
        linarith
    refine setIntegral_mono_on hlo_t hhi_t measurableSet_Ioi fun t' ht' => ?_
    have ht'0 : 0 < t' := Set.mem_Ioi.mp ht'
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (inv_nonneg.mpr (by linarith)) (inv_nonneg.mpr (by linarith)))
    have : max t t' ≤ t + t' := max_le (by linarith) (by linarith)
    linarith
  have hdiv : radiusE a ≤
      (∫ t in Ioi (0 : ℝ), ∫ t' in Ioi (0 : ℝ), (a + t)⁻¹ * (a + t')⁻¹ * Real.exp (-max t t')) / radiusE a := by
    rw [le_div_iff₀ hE_pos, ← sq]; exact hD_ge
  exact le_trans hdiv hmaster

/-- **Logarithmic Radius Lower Bound `M_n ≥ log(n + 1) - 1`:** for every `k : ℕ` (`n = k + 1`). -/
theorem Mk_ge_log_sub_one (k : ℕ) :
    Real.log ((k + 1 : ℝ) + 1) - 1 ≤ M_var (fun _ : Fin (k + 1) => (1 : ℝ)) := by
  have h1 := radiusE_ge_log_sub_one (n := k)
  have h2 := Mk_ge_radius_E k
  push_cast at h2
  exact le_trans h1 h2

end MaynardTaoAnalytic
