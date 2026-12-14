module

public import MaynardTaoAnalytic.WeightedDeletion

@[expose] public section

/-! Paper III, Lemma 2.5(b). Retain the full factor M(a,t) in the deletion
inequality by applying the integrating factor to the relative increment. -/
namespace MaynardTaoAnalytic

open Set Filter Topology Real
open scoped Classical RealInnerProductSpace

private lemma snoc_increasing {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 ≤ a i)
    {t : ℝ} (ht : 0 ≤ t) : M_var a ≤ M_var (Fin.snoc a t) := by
  rw [← M_var_snoc_zero ha]
  exact M_var_mono (Fin.lastCases (by simp) (fun i => by simpa using ha i))
    (Fin.lastCases (by simpa using ht) (fun i => by simp))

private lemma ratio_bound_pos {k : ℕ} {a' : Fin (k + 1) → ℝ} (ha' : ∀ i, 0 < a' i)
    (hm : 0 < M_var a') {b : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) :
    (M_var (Fin.snoc a' b) - M_var a') / M_var (Fin.snoc a' b) ≤
      exp (-M_var a' * (b⁻¹ - 1)) * ((M_var (Fin.snoc a' 1) - M_var a') / M_var (Fin.snoc a' 1)) := by
  set m := M_var a'
  let φ : ℝ → ℝ := fun t =>
    ((M_var (Fin.snoc a' t) - m) / M_var (Fin.snoc a' t)) * exp (m / t)
  have hderiv_φ : ∀ t ∈ Icc b 1, ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt φ d t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hb0 ht.1
    have hu : ∀ i : Fin (k + 2), 0 < Fin.snoc (α := fun _ => ℝ) a' t i :=
      Fin.lastCases (by simpa using ht_pos) (fun i => by simpa using ha' i)
    have hhf := (hellmann_feynman_partial hu (Fin.last (k + 1))).1
    have hM_deriv : HasDerivAt (fun s : ℝ => M_var (Fin.snoc a' s))
        (J_func (Fin.last (k + 1)) (Fhat hu)) t := by
      have hhf' : HasDerivAt (fun t₁ : ℝ => M_var (Function.update (Fin.snoc (α := fun _ => ℝ) a' t) (Fin.last (k + 1))
          (Fin.snoc (α := fun _ => ℝ) a' t (Fin.last (k + 1)) + t₁)))
          (J_func (Fin.last (k + 1)) (Fhat hu)) (t - t) := by
        rwa [sub_self]
      have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
      have hcomp := HasDerivAt.comp (h := fun s : ℝ => s - t) t hhf' hs
      rw [mul_one] at hcomp
      refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      dsimp only [Function.comp_apply]
      congr 1; ext j
      refine Fin.lastCases ?_ ?_ j
      · rw [Fin.snoc_last, Function.update_self, Fin.snoc_last]; ring
      · intro i; rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last i), Fin.snoc_castSucc]
    have hexp_deriv : HasDerivAt (fun s : ℝ => Real.exp (m / s))
        (Real.exp (m / t) * (-m / t ^ 2)) t := by
      have hdiv : HasDerivAt (fun s : ℝ => m / s) (-m / t ^ 2) t := by
        have h1 := (hasDerivAt_inv (ne_of_gt ht_pos)).const_mul m
        convert h1 using 1
        · ext s; rw [div_eq_mul_inv]
        · ring
      simpa [mul_comm] using hdiv.exp
    let M := M_var (Fin.snoc a' t)
    let J := J_func (Fin.last (k + 1)) (Fhat hu)
    have hM : 0 < M := hm.trans_le (snoc_increasing (fun i => (ha' i).le) ht_pos.le)
    have hdel : M * (M - m) / t ^ 2 ≤ J := weighted_deletion_ineq_pos ha' ht_pos
    have hd := ((hM_deriv.sub_const m).div hM_deriv hM.ne').mul hexp_deriv
    refine ⟨_, ?_, hd⟩
    change 0 ≤ (J * M - (M - m) * J) / M ^ 2 * exp (m / t) +
        (M - m) / M * (exp (m / t) * (-m / t ^ 2))
    rw [show (J * M - (M - m) * J) / M ^ 2 * exp (m / t) +
        (M - m) / M * (exp (m / t) * (-m / t ^ 2)) =
        (m * exp (m / t) / M ^ 2) * (J - M * (M - m) / t ^ 2) by field_simp; ring]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hdel)
  have hmono : MonotoneOn φ (Icc b 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc b 1)
      (fun t ht => (hderiv_φ t ht).choose_spec.2.continuousAt.continuousWithinAt)
      (fun t ht => (hderiv_φ t (interior_subset ht)).choose_spec.2.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        obtain ⟨d, hd0, hd⟩ := hderiv_φ t (interior_subset ht)
        rw [hd.deriv]; exact hd0)
  have hle := hmono ⟨le_rfl, hb1⟩ ⟨hb1, le_rfl⟩ hb1
  dsimp only [φ] at hle
  rw [div_one] at hle
  have hpos_e : 0 < Real.exp (m / b) := Real.exp_pos _
  have hdiv := (le_div_iff₀ hpos_e).mpr hle
  have hexp_eq : Real.exp m / Real.exp (m / b) = Real.exp (-m * (b⁻¹ - 1)) := by
    rw [← Real.exp_sub]; congr 1; rw [div_eq_mul_inv]; ring
  rw [← hexp_eq, div_mul_eq_mul_div, mul_comm (Real.exp m)]
  exact hdiv

/-- Multiplicative interpolation of the relative increment, including zero coordinates. -/
theorem weighted_relative_interpolation_le {k : ℕ} {a : Fin (k + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hm : 0 < M_var a) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    (M_var (Fin.snoc a b) - M_var a) / M_var (Fin.snoc a b) ≤
      exp (-M_var a * (b⁻¹ - 1)) * ((M_var (Fin.snoc a 1) - M_var a) / M_var (Fin.snoc a 1)) := by
  let v : ℝ → Fin (k + 1) → ℝ := fun ε i => a i + ε
  have hv : Tendsto v (𝓝[>] 0) (𝓝 a) := by
    have hc : Continuous v := by unfold v; fun_prop
    simpa [v] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hsn (x : ℝ) : Tendsto (fun ε => M_var (Fin.snoc (v ε) x))
      (𝓝[>] 0) (𝓝 (M_var (Fin.snoc a x))) := by
    have h : Tendsto (fun ε => Fin.snoc (α := fun _ => ℝ) (v ε) x)
        (𝓝[>] 0) (𝓝 (Fin.snoc a x)) := by
      rw [tendsto_pi_nhds]
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]; exact tendsto_const_nhds
      · intro j; simp only [Fin.snoc_castSucc]; exact tendsto_pi_nhds.mp hv j
    exact ((continuous_M_var (k+1)).tendsto _).comp h
  have hM := ((continuous_M_var k).tendsto a).comp hv
  have hr (x : ℝ) (hx : 0 < x) : Tendsto (fun ε => (M_var (Fin.snoc (v ε) x) - M_var (v ε)) / M_var (Fin.snoc (v ε) x)) (𝓝[>] 0) (𝓝 ((M_var (Fin.snoc a x) - M_var a) / M_var (Fin.snoc a x))) := by
    have h := hsn x
    exact (h.sub hM).div h (hm.trans_le (snoc_increasing ha hx.le)).ne'
  have hq := (Real.continuous_exp.continuousAt.tendsto.comp
    (hM.neg.mul_const (b⁻¹ - 1))).mul (hr 1 zero_lt_one)
  refine le_of_tendsto_of_tendsto (hr b hb) hq ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  exact ratio_bound_pos (a' := v ε) (fun i => add_pos_of_nonneg_of_pos (ha i) hε)
    (hm.trans_le (M_var_mono ha (fun i => le_add_of_nonneg_right hε.le))) hb hb1

/-- Both comparisons in the exponential harmonic-mean inequality. -/
theorem weighted_harmonic_interpolation_le {k : ℕ} {a : Fin (k + 1) → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hm : 0 < M_var a) {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    let q := exp (-M_var a * (b⁻¹ - 1))
    M_var (Fin.snoc a b) ≤ ((1 - q) / M_var a + q / M_var (Fin.snoc a 1))⁻¹ ∧
      ((1 - q) / M_var a + q / M_var (Fin.snoc a 1))⁻¹ ≤
        (1 - q) * M_var a + q * M_var (Fin.snoc a 1) := by
  intro q
  have hr := weighted_relative_interpolation_le ha hm hb hb1
  have hx := hm.trans_le (snoc_increasing ha hb.le)
  have hy := hm.trans_le (snoc_increasing ha zero_le_one)
  have hq : 0 < q := exp_pos _
  have hq1 : 0 ≤ 1 - q := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (one_le_inv₀ hb |>.mpr hb1))))
  have hd : 0 < (1 - q) / M_var a + q / M_var (Fin.snoc a 1) := by positivity
  constructor
  · rw [← one_div, le_div_iff₀ hd]
    change _ ≤ q * _ at hr
    field_simp at hr ⊢
    linarith
  · rw [← one_div, div_le_iff₀ hd]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg hq.le hq1) (sq_nonneg (M_var a - M_var (Fin.snoc a 1)))]

end MaynardTaoAnalytic
