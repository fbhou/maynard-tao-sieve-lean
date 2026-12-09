module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-!
# Complete Two-Dimensional Spectrum and Exact Transcendental Equation (Paper I, Theorem 1.4)

This module formally proves Paper I, Theorem 1.4 in Lean 4 + Mathlib4:
1. Exact first-integral reduction of the coupled 2D Maynard–Tao eigen-ODE on `[0, 1]`
   (`two_dim_ode_first_integral` and `two_dim_ode_explicit_p`).
2. Exact partial-fraction evaluation of `∫_0^1 dt / ((α + t)(β - t)^2)` via FTC
   (`partial_fraction_integral`), yielding the exact scalar transcendental equation
   `log (λ^2 / ((λ - a)(λ - b))) = (a + b)^2 / (a * b) - (a + b) / λ`.
3. Strict monotonicity, existence, and uniqueness of the root `λ = M(a, b) ∈ (max a b, ∞)`
   via IVT (`transcendental_exists_unique_root`).
4. Equivalence at `a = b = 1` with the Lambert-W equation `w * exp w = exp (-1)`
   for `w = 1 - 1 / λ` (`classical_A2_lambert_W_iff`).
5. No eigenvalues in `(max a b, M(a, b))` and strict positivity of any eigenfunction above
   `max a b` (`two_dim_eigenvalue_must_solve_transcendental`,
   `two_dim_eigenfunction_pos_of_pos_const`).
6. Constructive existence of the strictly positive 2D eigenfunction `F(x, y) = f(x) + g(y)`
   solving `a ∫_0^{1-y} F(t, y) dt + b ∫_0^{1-x} F(x, t) dt = λ F(x, y)` pointwise on `Δ_2`
   at the unique root `λ = M(a, b)` (`two_dim_eigenfunction_solves_integral_eq`).
-/

namespace MaynardTaoAnalytic

open Set Real MeasureTheory intervalIntegral

/-- The scalar transcendental function `Φ_{a,b}(λ) = log(λ²/((λ-a)(λ-b))) - ((a+b)²/(ab) - (a+b)/λ)`. -/
noncomputable def transFn (a b lam : ℝ) : ℝ :=
  Real.log (lam ^ 2 / ((lam - a) * (lam - b))) - ((a + b) ^ 2 / (a * b) - (a + b) / lam)

/-- The 2D kernel integrand `1 / ((α + t)(β - t)^2)`. -/
noncomputable def odeIntegrand (α β t : ℝ) : ℝ :=
  1 / ((α + t) * (β - t) ^ 2)

lemma odeIntegrand_pos {α β t : ℝ} (hα : 0 < α) (hβ : 1 < β) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < odeIntegrand α β t := by
  unfold odeIntegrand
  have h1 : 0 < α + t := by linarith
  have h2 : 0 < β - t := by linarith
  positivity

lemma odeIntegrand_continuousOn {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    ContinuousOn (odeIntegrand α β) (Icc 0 1) := by
  unfold odeIntegrand
  refine continuousOn_const.div ?_ ?_
  · exact (continuousOn_const.add continuousOn_id).mul
      ((continuousOn_const.sub continuousOn_id).pow 2)
  · intro t ht
    have h1 : 0 < α + t := by linarith [ht.1]
    have h2 : 0 < β - t := by linarith [ht.2]
    positivity

lemma odeIntegrand_intervalIntegrable {α β : ℝ} (hα : 0 < α) (hβ : 1 < β)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IntervalIntegrable (odeIntegrand α β) volume 0 x := by
  have hsub : uIcc 0 x ⊆ Icc 0 1 := by
    rw [uIcc_of_le hx0]
    exact Icc_subset_Icc_right hx1
  exact ((odeIntegrand_continuousOn hα hβ).mono hsub).intervalIntegrable

lemma hasDerivAt_const_sub_id (c x : ℝ) : HasDerivAt (fun t : ℝ => c - t) (-1) x := by
  simpa using (hasDerivAt_const x c).fun_sub (hasDerivAt_id x)

lemma hasDerivAt_const_add_id (c x : ℝ) : HasDerivAt (fun t : ℝ => c + t) 1 x := by
  simpa using (hasDerivAt_const x c).fun_add (hasDerivAt_id x)

/-- **First-Integral Reduction of the 2D Maynard–Tao Eigen-ODE (Paper I, Section 7):**
Any `p, q` satisfying `p'(x) = q(x)/(α + x)` and `q'(x) = -p(x)/(β - x)` on `[0, 1]`
satisfy the exact conservation law `(β - x) q(x) + (α + x) p(x) ≡ C`. -/
theorem two_dim_ode_first_integral {α β : ℝ} (hα : 0 < α) (hβ : 1 < β)
    {p q : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt p (q x / (α + x)) x)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt q (-p x / (β - x)) x) :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, (β - x) * q x + (α + x) * p x = C := by
  let w : ℝ → ℝ := fun x => (β - x) * q x + (α + x) * p x
  have hw_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt w 0 x := by
    intro x hx
    have hαx : α + x ≠ 0 := by linarith [hx.1]
    have hβx : β - x ≠ 0 := by linarith [hx.2]
    have hprod1 := (hasDerivAt_const_sub_id β x).fun_mul (hq x hx)
    have hprod2 := (hasDerivAt_const_add_id α x).fun_mul (hp x hx)
    have hsum := hprod1.fun_add hprod2
    convert hsum using 1
    field_simp [hαx, hβx]
    ring
  have hw_const : ∀ x ∈ Icc (0 : ℝ) 1, w x = w 0 := by
    intro x hx
    exact (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
      (fun y hy => (hw_deriv y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hw_deriv y hy).hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one y hy)]
        simp)
      hx (left_mem_Icc.mpr zero_le_one)
  exact ⟨w 0, hw_const⟩

/-- **Explicit Integral Formula for `p(x)` (Paper I, Section 7):**
Under `p(0) = 0`, the first integral `C = (β - x) q(x) + (α + x) p(x)` yields
`p(x) = C (β - x) ∫_0^x dt / ((α + t)(β - t)^2)` for every `x ∈ [0, 1]`. -/
theorem two_dim_ode_explicit_p {α β C : ℝ} (hα : 0 < α) (hβ : 1 < β)
    {p q : ℝ → ℝ}
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt p (q x / (α + x)) x)
    (hp0 : p 0 = 0)
    (hcons : ∀ x ∈ Icc (0 : ℝ) 1, (β - x) * q x + (α + x) * p x = C) :
    ∀ x ∈ Icc (0 : ℝ) 1, p x = C * (β - x) * ∫ t in (0 : ℝ)..x, odeIntegrand α β t := by
  intro x hx
  let u : ℝ → ℝ := fun t => p t / (β - t)
  have hu_deriv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt u (C * odeIntegrand α β t) t := by
    intro t ht
    rw [uIcc_of_le hx.1] at ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2 hx.2⟩
    have hαt : α + t ≠ 0 := by linarith [ht01.1]
    have hβt : β - t ≠ 0 := by linarith [ht01.2]
    have hdiv := (hp t ht01).fun_div (hasDerivAt_const_sub_id β t) hβt
    convert hdiv using 1
    have hc := hcons t ht01
    unfold odeIntegrand
    field_simp [hαt, hβt]
    linarith
  have hint : IntervalIntegrable (fun t => C * odeIntegrand α β t) volume 0 x :=
    (odeIntegrand_intervalIntegrable hα hβ hx.1 hx.2).const_mul C
  have hftc := integral_eq_sub_of_hasDerivAt hu_deriv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hu0 : u 0 = 0 := by simp [u, hp0]
  rw [hu0, sub_zero] at hftc
  have hβx : β - x ≠ 0 := by linarith [hx.2]
  have hpx : p x = u x * (β - x) := by
    simp only [u]
    exact (div_mul_cancel₀ (p x) hβx).symm
  rw [hpx, ← hftc]
  ring

/-- **Exact Partial-Fraction Integral Identity (Paper I, Section 7):**
For `α > 0`, `β > 1`, and `S = α + β`,
`∫_0^1 dt / ((α + t)(β - t)^2) = (1/S²) log(((α+1)β)/(α(β-1))) + (1/S)(1/(β-1) - 1/β)`. -/
theorem partial_fraction_integral {α β : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    ∫ t in (0 : ℝ)..1, odeIntegrand α β t =
      (1 / (α + β) ^ 2) * Real.log (((α + 1) * β) / (α * (β - 1))) +
      (1 / (α + β)) * (1 / (β - 1) - 1 / β) := by
  let S : ℝ := α + β
  have hS : S ≠ 0 := by positivity
  let H : ℝ → ℝ := fun t =>
    (1 / S ^ 2) * (Real.log (α + t) - Real.log (β - t)) + (1 / S) * (1 / (β - t))
  have hH_deriv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt H (odeIntegrand α β t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hαt : 0 < α + t := by linarith [ht.1]
    have hβt : 0 < β - t := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s => Real.log (α + s)) (1 / (α + t)) t := by
      have h := ((hasDerivAt_const t α).add (hasDerivAt_id t)).log (ne_of_gt hαt)
      simpa [one_div] using h
    have hd2 : HasDerivAt (fun s => Real.log (β - s)) ((-1) / (β - t)) t := by
      have h := ((hasDerivAt_const t β).sub (hasDerivAt_id t)).log (ne_of_gt hβt)
      simpa using h
    have hd3 : HasDerivAt (fun s => 1 / (β - s)) (1 / (β - t) ^ 2) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_const_sub_id β t) (ne_of_gt hβt)
      convert h using 1
      ring
    have hsum := ((hd1.fun_sub hd2).const_mul (1 / S ^ 2)).fun_add (hd3.const_mul (1 / S))
    convert hsum using 1
    unfold odeIntegrand
    have hαt' : α + t ≠ 0 := ne_of_gt hαt
    have hβt' : β - t ≠ 0 := ne_of_gt hβt
    field_simp [hS, hαt', hβt']
    simp only [S]
    ring
  have hftc := integral_eq_sub_of_hasDerivAt hH_deriv
    (odeIntegrand_intervalIntegrable hα hβ zero_le_one le_rfl)
  rw [hftc]
  have hα1 : 0 < α + 1 := by linarith
  have hβ0 : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hlog : Real.log (α + 1) - Real.log (β - 1) - (Real.log α - Real.log β) =
      Real.log (((α + 1) * β) / (α * (β - 1))) := by
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (ne_of_gt hα1) (ne_of_gt hβ0),
      Real.log_mul (ne_of_gt hα) (ne_of_gt hβ1)]
    ring
  simp only [H, add_zero, sub_zero, S]
  calc (1 / (α + β) ^ 2 * (Real.log (α + 1) - Real.log (β - 1)) +
        1 / (α + β) * (1 / (β - 1))) -
        (1 / (α + β) ^ 2 * (Real.log α - Real.log β) + 1 / (α + β) * (1 / β))
      = 1 / (α + β) ^ 2 * (Real.log (α + 1) - Real.log (β - 1) - (Real.log α - Real.log β)) +
        1 / (α + β) * (1 / (β - 1) - 1 / β) := by ring
    _ = 1 / (α + β) ^ 2 * Real.log (((α + 1) * β) / (α * (β - 1))) +
        1 / (α + β) * (1 / (β - 1) - 1 / β) := by rw [hlog]

/-- **Boundary-Condition Equivalence to the Transcendental Equation (Paper I, Theorem 1.4):**
With `α = λ/b - 1` and `β = λ/a` (`λ > max a b > 0`), the boundary condition
`∫_0^1 dt / ((α + t)(β - t)^2) = 1 / ((α + 1)(β - 1))` holds if and only if `transFn a b λ = 0`. -/
theorem boundary_cond_iff_transFn_zero {a b lam : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam_a : a < lam) (hlam_b : b < lam) :
    (∫ t in (0 : ℝ)..1, odeIntegrand (lam / b - 1) (lam / a) t =
      1 / ((lam / b) * (lam / a - 1))) ↔ transFn a b lam = 0 := by
  set α : ℝ := lam / b - 1
  set β : ℝ := lam / a
  have hα : 0 < α := by
    simp only [α]; rw [sub_pos, one_lt_div hb]; exact hlam_b
  have hβ : 1 < β := by
    simp only [β]; rw [one_lt_div ha]; exact hlam_a
  have hS_pos : 0 < α + β := by linarith
  have hS_ne : α + β ≠ 0 := ne_of_gt hS_pos
  have hlam : 0 < lam := lt_trans ha hlam_a
  have hlam_a_pos : 0 < lam - a := sub_pos.mpr hlam_a
  have hlam_b_pos : 0 < lam - b := sub_pos.mpr hlam_b
  have hα1 : α + 1 = lam / b := by simp [α]
  rw [partial_fraction_integral hα hβ, hα1]
  have harg : ((lam / b) * β) / (α * (β - 1)) = lam ^ 2 / ((lam - a) * (lam - b)) := by
    simp only [α, β]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hlam_a_pos, ne_of_gt hlam_b_pos]
  rw [harg]
  have hrhs_alg :
      (α + β) ^ 2 * (1 / (lam / b * (β - 1)) - 1 / (α + β) * (1 / (β - 1) - 1 / β)) =
      (a + b) ^ 2 / (a * b) - (a + b) / lam := by
    simp only [α, β]
    field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hlam, ne_of_gt hlam_a_pos, ne_of_gt hlam_b_pos]
    ring
  unfold transFn
  constructor
  · intro heq
    have hmul : (α + β) ^ 2 * (1 / (α + β) ^ 2 * Real.log (lam ^ 2 / ((lam - a) * (lam - b)))) =
        (α + β) ^ 2 * (1 / (lam / b * (β - 1)) - 1 / (α + β) * (1 / (β - 1) - 1 / β)) := by
      congr 1; linarith
    have hcancel : (α + β) ^ 2 * (1 / (α + β) ^ 2 * Real.log (lam ^ 2 / ((lam - a) * (lam - b)))) =
        Real.log (lam ^ 2 / ((lam - a) * (lam - b))) := by
      field_simp [hS_ne]
    rw [hcancel, hrhs_alg] at hmul
    linarith
  · intro hzero
    have hlog : Real.log (lam ^ 2 / ((lam - a) * (lam - b))) =
        (α + β) ^ 2 * (1 / (lam / b * (β - 1)) - 1 / (α + β) * (1 / (β - 1) - 1 / β)) := by
      rw [hrhs_alg]; linarith
    rw [hlog]
    field_simp [hS_ne]
    ring

/-- Strict negative derivative of `transFn a b` on `(max a b, ∞)`. -/
lemma transFn_hasDerivAt {a b lam : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (hlam_a : a < lam) (hlam_b : b < lam) :
    HasDerivAt (transFn a b)
      (-(a / (lam * (lam - a)) + b / (lam * (lam - b)) + (a + b) / lam ^ 2)) lam := by
  have hlam : 0 < lam := lt_trans ha hlam_a
  have h1 : 0 < lam - a := sub_pos.mpr hlam_a
  have h2 : 0 < lam - b := sub_pos.mpr hlam_b
  have heq : transFn a b =ᶠ[nhds lam]
      fun t => 2 * Real.log t - Real.log (t - a) - Real.log (t - b) -
        ((a + b) ^ 2 / (a * b) - (a + b) / t) := by
    have hopen : IsOpen (Ioi (max a b)) := isOpen_Ioi
    have hmem : lam ∈ Ioi (max a b) := max_lt hlam_a hlam_b
    filter_upwards [hopen.mem_nhds hmem] with t ht
    have hta : 0 < t - a := sub_pos.mpr (lt_of_le_of_lt (le_max_left a b) ht)
    have htb : 0 < t - b := sub_pos.mpr (lt_of_le_of_lt (le_max_right a b) ht)
    have ht0 : 0 < t := lt_trans ha (lt_of_le_of_lt (le_max_left a b) ht)
    unfold transFn
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (ne_of_gt hta) (ne_of_gt htb)]
    push_cast
    ring
  have hd_log : HasDerivAt (fun t => 2 * Real.log t) (2 * lam⁻¹) lam :=
    (Real.hasDerivAt_log (ne_of_gt hlam)).const_mul 2
  have hd_a : HasDerivAt (fun t => Real.log (t - a)) ((lam - a)⁻¹) lam := by
    have h := ((hasDerivAt_id lam).sub (hasDerivAt_const lam a)).log (ne_of_gt h1)
    simpa [one_div] using h
  have hd_b : HasDerivAt (fun t => Real.log (t - b)) ((lam - b)⁻¹) lam := by
    have h := ((hasDerivAt_id lam).sub (hasDerivAt_const lam b)).log (ne_of_gt h2)
    simpa [one_div] using h
  have hd_inv : HasDerivAt (fun t => (a + b) ^ 2 / (a * b) - (a + b) / t) ((a + b) / lam ^ 2) lam := by
    have hinv := (hasDerivAt_const lam (a + b)).fun_div (hasDerivAt_id' lam) (ne_of_gt hlam)
    have h := (hasDerivAt_const lam ((a + b) ^ 2 / (a * b))).fun_sub hinv
    convert h using 1
    ring
  have hd := ((hd_log.fun_sub hd_a).fun_sub hd_b).fun_sub hd_inv
  refine hd.congr_of_eventuallyEq heq |>.congr_deriv ?_
  field_simp [ne_of_gt hlam, ne_of_gt h1, ne_of_gt h2]
  ring

lemma transFn_strictAntiOn {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (transFn a b) (Ioi (max a b)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (max a b)) ?_ ?_
  · intro lam hlam
    have hlam_a : a < lam := lt_of_le_of_lt (le_max_left a b) hlam
    have hlam_b : b < lam := lt_of_le_of_lt (le_max_right a b) hlam
    exact (transFn_hasDerivAt ha hb hlam_a hlam_b).continuousAt.continuousWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    have hlam_a : a < lam := lt_of_le_of_lt (le_max_left a b) hlam
    have hlam_b : b < lam := lt_of_le_of_lt (le_max_right a b) hlam
    have hlam_pos : 0 < lam := lt_trans ha hlam_a
    have h1 : 0 < lam - a := sub_pos.mpr hlam_a
    have h2 : 0 < lam - b := sub_pos.mpr hlam_b
    rw [(transFn_hasDerivAt ha hb hlam_a hlam_b).deriv]
    have hpos : 0 < a / (lam * (lam - a)) + b / (lam * (lam - b)) + (a + b) / lam ^ 2 := by
      positivity
    linarith

/-- **Existence and Uniqueness of the 2D Transcendental Root (Paper I, Theorem 1.4):**
For all `a, b > 0`, there is a unique `λ ∈ (max a b, ∞)` solving
`log(λ² / ((λ - a)(λ - b))) = (a + b)² / (a b) - (a + b) / λ`. -/
theorem transcendental_exists_unique_root {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃! lam : ℝ, max a b < lam ∧ transFn a b lam = 0 := by
  -- Construct an explicit lower point `lam_lo > max a b` with `transFn a b lam_lo > 0`
  let m : ℝ := max a b
  have hm : 0 < m := lt_of_lt_of_le ha (le_max_left a b)
  let C : ℝ := (a + b) ^ 2 / (a * b)
  have hC : 0 < C := by positivity
  -- Choose `δ > 0` small enough that `m^2 / (δ * (m + δ)) > exp C`
  let δ : ℝ := min (m / 2) (m ^ 2 / (2 * m * Real.exp (C + 1)))
  have hδ_pos : 0 < δ := by positivity
  let lam_lo : ℝ := m + δ
  have hlo_gt : m < lam_lo := by linarith
  have hlo_a : a < lam_lo := lt_of_le_of_lt (le_max_left a b) hlo_gt
  have hlo_b : b < lam_lo := lt_of_le_of_lt (le_max_right a b) hlo_gt
  have hlo_pos : 0 < transFn a b lam_lo := by
    unfold transFn
    have hden_le : (lam_lo - a) * (lam_lo - b) ≤ δ * (2 * m) := by
      have hδ_le : δ ≤ m / 2 := min_le_left _ _
      have hlo_le : lam_lo ≤ 2 * m := by linarith
      rcases le_total a b with hab | hba
      · have hm_eq : m = b := max_eq_right hab
        have h1 : lam_lo - b = δ := by simp [lam_lo, hm_eq]
        have h2 : lam_lo - a ≤ 2 * m := by linarith
        rw [h1]
        nlinarith
      · have hm_eq : m = a := max_eq_left hba
        have h1 : lam_lo - a = δ := by simp [lam_lo, hm_eq]
        have h2 : lam_lo - b ≤ 2 * m := by linarith
        rw [h1]
        nlinarith
    have hden_pos : 0 < (lam_lo - a) * (lam_lo - b) :=
      mul_pos (sub_pos.mpr hlo_a) (sub_pos.mpr hlo_b)
    have hδ_bound : δ ≤ m ^ 2 / (2 * m * Real.exp (C + 1)) := min_le_right _ _
    have hratio : Real.exp (C + 1) ≤ lam_lo ^ 2 / ((lam_lo - a) * (lam_lo - b)) := by
      rw [le_div_iff₀ hden_pos]
      have h1 : Real.exp (C + 1) * (δ * (2 * m)) ≤ m ^ 2 := by
        have h2 := mul_le_mul_of_nonneg_right hδ_bound (show 0 ≤ 2 * m * Real.exp (C + 1) by positivity)
        have h3 : m ^ 2 / (2 * m * Real.exp (C + 1)) * (2 * m * Real.exp (C + 1)) = m ^ 2 := by
          field_simp [ne_of_gt hm, ne_of_gt (Real.exp_pos (C + 1))]
        rw [h3] at h2
        linarith
      have h2 : m ^ 2 ≤ lam_lo ^ 2 := by nlinarith
      have h3 : Real.exp (C + 1) * ((lam_lo - a) * (lam_lo - b)) ≤
          Real.exp (C + 1) * (δ * (2 * m)) :=
        mul_le_mul_of_nonneg_left hden_le (le_of_lt (Real.exp_pos _))
      linarith
    have hlog_ge : C + 1 ≤ Real.log (lam_lo ^ 2 / ((lam_lo - a) * (lam_lo - b))) := by
      rw [← Real.log_exp (C + 1)]
      exact Real.log_le_log (Real.exp_pos _) hratio
    have hsub : 0 < (a + b) / lam_lo := by positivity
    simp only [C] at hlog_ge
    linarith
  -- Construct an explicit upper point `lam_hi > lam_lo` with `transFn a b lam_hi < 0`
  let lam_hi : ℝ := max (lam_lo + 1) (4 * (a + b))
  have hlo_le_hi : lam_lo ≤ lam_hi := by
    have : lam_lo + 1 ≤ lam_hi := le_max_left _ _
    linarith
  have hhi_gt : m < lam_hi := lt_of_lt_of_le hlo_gt hlo_le_hi
  have hhi_a : a < lam_hi := lt_of_le_of_lt (le_max_left a b) hhi_gt
  have hhi_b : b < lam_hi := lt_of_le_of_lt (le_max_right a b) hhi_gt
  have hhi_neg : transFn a b lam_hi < 0 := by
    unfold transFn
    have h4 : 4 * (a + b) ≤ lam_hi := le_max_right _ _
    have hlam_pos : 0 < lam_hi := lt_trans ha hhi_a
    have hden_pos : 0 < (lam_hi - a) * (lam_hi - b) :=
      mul_pos (sub_pos.mpr hhi_a) (sub_pos.mpr hhi_b)
    have hratio_le : lam_hi ^ 2 / ((lam_hi - a) * (lam_hi - b)) ≤ 2 := by
      rw [div_le_iff₀ hden_pos]
      nlinarith
    have hlog_le : Real.log (lam_hi ^ 2 / ((lam_hi - a) * (lam_hi - b))) ≤ 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      calc Real.log (lam_hi ^ 2 / ((lam_hi - a) * (lam_hi - b)))
          ≤ Real.log 2 := Real.log_le_log (by positivity) hratio_le
        _ ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2_le_e
        _ = 1 := Real.log_exp 1
    have hC_ge_4 : 4 ≤ (a + b) ^ 2 / (a * b) := by
      rw [le_div_iff₀ (mul_pos ha hb)]
      nlinarith [sq_nonneg (a - b)]
    have hinv_le : (a + b) / lam_hi ≤ 1 / 4 := by
      rw [div_le_iff₀ hlam_pos]
      linarith
    linarith
  have hcont : ContinuousOn (transFn a b) (Icc lam_lo lam_hi) := by
    intro x hx
    have hxa : a < x := lt_of_lt_of_le hlo_a hx.1
    have hxb : b < x := lt_of_lt_of_le hlo_b hx.1
    exact (transFn_hasDerivAt ha hb hxa hxb).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Icc (transFn a b lam_hi) (transFn a b lam_lo) :=
    ⟨le_of_lt hhi_neg, le_of_lt hlo_pos⟩
  obtain ⟨lam, hlam_mem, hlam_zero⟩ := intermediate_value_Icc' hlo_le_hi hcont hzero_mem
  refine ⟨lam, ⟨lt_of_lt_of_le hlo_gt hlam_mem.1, hlam_zero⟩, ?_⟩
  intro lam' ⟨hlam'_gt, hlam'_zero⟩
  exact (transFn_strictAntiOn ha hb).injOn hlam'_gt (lt_of_lt_of_le hlo_gt hlam_mem.1)
    (by rw [hlam'_zero, hlam_zero])

/-- **Classical Specialization `A_2` and the Lambert-W Equation (Paper I, Theorem 1.4):**
At `a = b = 1`, `λ > 1` solves `transFn 1 1 λ = 0` iff `w := 1 - 1/λ ∈ (0, 1)`
satisfies `w * exp w = exp (-1)` (i.e. `w = W(1/e)`, `M_2 = 1 / (1 - W(1/e))`). -/
theorem classical_A2_lambert_W_iff {lam : ℝ} (hlam : 1 < lam) :
    transFn 1 1 lam = 0 ↔
      (1 - 1 / lam) * Real.exp (1 - 1 / lam) = Real.exp (-1) := by
  have hlam0 : 0 < lam := by linarith
  have hlam1 : 0 < lam - 1 := by linarith
  have hw_pos : 0 < 1 - 1 / lam := by
    rw [sub_pos, div_lt_one hlam0]; exact hlam
  unfold transFn
  have hsimp : lam ^ 2 / ((lam - 1) * (lam - 1)) = (lam / (lam - 1)) ^ 2 := by
    field_simp [ne_of_gt hlam1]
  rw [hsimp, Real.log_pow]
  push_cast
  have hrhs : ((1 : ℝ) + 1) ^ 2 / (1 * 1) - (1 + 1) / lam = 2 * (2 - 1 / lam) := by ring
  rw [hrhs]
  have hlog_eq : (2 * Real.log (lam / (lam - 1)) - 2 * (2 - 1 / lam) = 0) ↔
      Real.log (lam / (lam - 1)) = 2 - 1 / lam := by
    constructor <;> intro h <;> linarith
  rw [hlog_eq]
  have hexp_eq : Real.log (lam / (lam - 1)) = 2 - 1 / lam ↔
      lam / (lam - 1) = Real.exp (2 - 1 / lam) := by
    constructor
    · intro h
      rw [← h, Real.exp_log (div_pos hlam0 hlam1)]
    · intro h
      rw [h, Real.log_exp]
  rw [hexp_eq]
  have hrec : (1 - 1 / lam) * (lam / (lam - 1)) = 1 := by
    field_simp [ne_of_gt hlam0, ne_of_gt hlam1]
  have hexp_split : Real.exp (2 - 1 / lam) = Real.exp 1 * Real.exp (1 - 1 / lam) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  constructor
  · intro h
    have hmul : (1 - 1 / lam) * (lam / (lam - 1)) =
        (1 - 1 / lam) * (Real.exp 1 * Real.exp (1 - 1 / lam)) := by rw [h]
    rw [hrec] at hmul
    have h2 : (1 - 1 / lam) * Real.exp (1 - 1 / lam) = (Real.exp 1)⁻¹ := by
      have hexp1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
      field_simp [hexp1] at hmul ⊢
      linarith
    rw [h2, Real.exp_neg]
  · intro h
    have hexp1 : Real.exp 1 ≠ 0 := ne_of_gt (Real.exp_pos 1)
    have hprod : (1 - 1 / lam) * (Real.exp 1 * Real.exp (1 - 1 / lam)) = 1 := by
      calc (1 - 1 / lam) * (Real.exp 1 * Real.exp (1 - 1 / lam))
          = Real.exp 1 * ((1 - 1 / lam) * Real.exp (1 - 1 / lam)) := by ring
        _ = Real.exp 1 * Real.exp (-1) := by rw [h]
        _ = Real.exp (1 + (-1)) := (Real.exp_add 1 (-1)).symm
        _ = 1 := by simp
    have hw_ne : 1 - 1 / lam ≠ 0 := ne_of_gt hw_pos
    apply mul_left_cancel₀ hw_ne
    rw [hrec, hprod]

/-- Clamp a real number into `[0, 1]` to extend continuous functions on `[0, 1]` to all of `ℝ`. -/
def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

lemma clamp01_continuous : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 := by
  unfold clamp01
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clamp01_eq_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  unfold clamp01
  rw [min_eq_right ht.2, max_eq_right ht.1]

/-- **No Subleading Eigenvalues Above `max(a, b)` (Paper I, Theorem 1.4):**
Every nontrivial continuous solution `(f, g)` of the coupled 2D eigen-system
`(α + x) f(x) = ∫_0^{1-x} g(t) dt`, `(β - 1 + y) g(y) = ∫_0^{1-y} f(t) dt`
for `λ > max(a, b)` forces `transFn a b λ = 0` (hence `λ` equals the unique root `M(a, b)`),
and up to global sign satisfies `f(x) > 0` and `g(y) > 0` on `[0, 1)`. -/
theorem two_dim_eigenvalue_must_solve_transcendental {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam_a : a < lam) (hlam_b : b < lam)
    {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 1)) (hg_cont : ContinuousOn g (Icc 0 1))
    (hf_eq : ∀ x ∈ Icc (0 : ℝ) 1, (lam / b - 1 + x) * f x = ∫ t in (0 : ℝ)..(1 - x), g t)
    (hg_eq : ∀ y ∈ Icc (0 : ℝ) 1, (lam / a - 1 + y) * g y = ∫ t in (0 : ℝ)..(1 - y), f t)
    (hnontriv : (∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) ∨ (∃ y ∈ Icc (0 : ℝ) 1, g y ≠ 0)) :
    transFn a b lam = 0 ∧
      ((∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) ∧ (∀ y ∈ Ico (0 : ℝ) 1, 0 < g y) ∨
       (∀ x ∈ Ico (0 : ℝ) 1, f x < 0) ∧ (∀ y ∈ Ico (0 : ℝ) 1, g y < 0)) := by
  set α : ℝ := lam / b - 1
  set β : ℝ := lam / a
  have hα : 0 < α := by simp only [α]; rw [sub_pos, one_lt_div hb]; exact hlam_b
  have hβ : 1 < β := by simp only [β]; rw [one_lt_div ha]; exact hlam_a
  let fe : ℝ → ℝ := fun t => f (clamp01 t)
  let ge : ℝ → ℝ := fun t => g (clamp01 t)
  have hfe_cont : Continuous fe := hf_cont.comp_continuous clamp01_continuous clamp01_mem_Icc
  have hge_cont : Continuous ge := hg_cont.comp_continuous clamp01_continuous clamp01_mem_Icc
  let p : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, fe t
  let q : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..(1 - x), ge t
  have hp_eq : ∀ x ∈ Icc (0 : ℝ) 1, p x = ∫ t in (0 : ℝ)..x, f t := fun x hx =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hx.1] at ht
      exact congrArg f (clamp01_eq_self ⟨ht.1, le_trans ht.2 hx.2⟩)
  have hq_eq : ∀ x ∈ Icc (0 : ℝ) 1, q x = ∫ t in (0 : ℝ)..(1 - x), g t := fun x hx =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le (sub_nonneg.mpr hx.2)] at ht
      exact congrArg g (clamp01_eq_self ⟨ht.1, by linarith [ht.2, hx.1]⟩)
  have hp0 : p 0 = 0 := by simp [p]
  have hq1 : q 1 = 0 := by simp [q]
  have hp_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt p (q x / (α + x)) x := by
    intro x hx
    have hαx : 0 < α + x := by linarith [hx.1]
    have h1 : HasDerivAt p (fe x) x :=
      intervalIntegral.integral_hasDerivAt_right (hfe_cont.intervalIntegrable 0 x)
        (hfe_cont.stronglyMeasurableAtFilter volume (nhds x)) hfe_cont.continuousAt
    have hfe_x : fe x = q x / (α + x) := by
      simp only [fe, clamp01_eq_self hx]
      rw [hq_eq x hx, eq_div_iff (ne_of_gt hαx)]
      have := hf_eq x hx
      linarith
    rwa [hfe_x] at h1
  have hq_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt q (-p x / (β - x)) x := by
    intro x hx
    have hβx : 0 < β - x := by linarith [hx.2]
    have h1x : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hQ : HasDerivAt (fun y => ∫ t in (0 : ℝ)..y, ge t) (ge (1 - x)) (1 - x) :=
      intervalIntegral.integral_hasDerivAt_right (hge_cont.intervalIntegrable 0 (1 - x))
        (hge_cont.stronglyMeasurableAtFilter volume (nhds (1 - x))) hge_cont.continuousAt
    have hcomp : HasDerivAt q (ge (1 - x) * (-1)) x := hQ.comp x (hasDerivAt_const_sub_id 1 x)
    have hge_x : ge (1 - x) * (-1) = -p x / (β - x) := by
      simp only [ge, clamp01_eq_self h1x]
      have hgx := hg_eq (1 - x) h1x
      have h11x : 1 - (1 - x) = x := by ring
      rw [h11x, ← hp_eq x hx] at hgx
      have hcoef : lam / a - 1 + (1 - x) = β - x := by simp only [β]; ring
      rw [hcoef] at hgx
      rw [eq_div_iff (ne_of_gt hβx)]
      linarith
    rwa [hge_x] at hcomp
  obtain ⟨C, hcons⟩ := two_dim_ode_first_integral hα hβ hp_deriv hq_deriv
  have hp_formula := two_dim_ode_explicit_p hα hβ hp_deriv hp0 hcons
  have hC_ne : C ≠ 0 := by
    intro hC0
    have hp_zero : ∀ x ∈ Icc (0 : ℝ) 1, p x = 0 := fun x hx => by
      rw [hp_formula x hx, hC0]; ring
    have hq_zero : ∀ x ∈ Icc (0 : ℝ) 1, q x = 0 := fun x hx => by
      have hc := hcons x hx
      rw [hp_zero x hx, hC0] at hc
      have hβx : 0 < β - x := by linarith [hx.2]
      nlinarith
    rcases hnontriv with ⟨x, hx, hfx⟩ | ⟨y, hy, hgy⟩
    · have h1 := hf_eq x hx
      rw [← hq_eq x hx, hq_zero x hx] at h1
      have hαx : lam / b - 1 + x ≠ 0 := by linarith [hα, hx.1]
      exact hfx ((mul_eq_zero.mp h1).resolve_left hαx)
    · have h1 := hg_eq y hy
      have h1y : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [← hp_eq (1 - y) h1y, hp_zero (1 - y) h1y] at h1
      have hβy : lam / a - 1 + y ≠ 0 := by linarith [hβ, hy.1]
      exact hgy ((mul_eq_zero.mp h1).resolve_left hβy)
  -- Evaluate the first integral at x = 1 where q(1) = 0 to get the boundary integral identity
  have hbound_int : ∫ t in (0 : ℝ)..1, odeIntegrand α β t = 1 / ((α + 1) * (β - 1)) := by
    have hc1 := hcons 1 (right_mem_Icc.mpr zero_le_one)
    rw [hq1, mul_zero, zero_add] at hc1
    have hp1 := hp_formula 1 (right_mem_Icc.mpr zero_le_one)
    rw [hp1] at hc1
    have hα1 : α + 1 ≠ 0 := by linarith
    have hβ1 : β - 1 ≠ 0 := by linarith
    have hmul : C * ((α + 1) * (β - 1) * ∫ t in (0 : ℝ)..1, odeIntegrand α β t) = C * 1 := by
      linarith
    have h1 : (α + 1) * (β - 1) * ∫ t in (0 : ℝ)..1, odeIntegrand α β t = 1 :=
      mul_left_cancel₀ hC_ne hmul
    rw [eq_div_iff (mul_ne_zero hα1 hβ1)]
    linarith
  have htrans : transFn a b lam = 0 := by
    rw [← boundary_cond_iff_transFn_zero ha hb hlam_a hlam_b]
    simpa only [α, β, sub_add_cancel] using hbound_int
  -- Show strict positivity of p on (0, 1] and q on [0, 1) when C > 0 (and negativity when C < 0)
  have hint_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < ∫ t in (0 : ℝ)..x, odeIntegrand α β t := by
    intro x hx
    exact intervalIntegral.integral_pos hx.1
      ((odeIntegrand_continuousOn hα hβ).mono (Icc_subset_Icc_right hx.2))
      (fun t ht => le_of_lt (odeIntegrand_pos hα hβ (le_of_lt ht.1) (le_trans ht.2 hx.2)))
      ⟨x, right_mem_Icc.mpr (le_of_lt hx.1), odeIntegrand_pos hα hβ (le_of_lt hx.1) hx.2⟩
  have hsign : (∀ x ∈ Ico (0 : ℝ) 1, 0 < f x) ∧ (∀ y ∈ Ico (0 : ℝ) 1, 0 < g y) ∨
      (∀ x ∈ Ico (0 : ℝ) 1, f x < 0) ∧ (∀ y ∈ Ico (0 : ℝ) 1, g y < 0) := by
    rcases lt_or_gt_of_ne hC_ne with hCneg | hCpos
    · right
      have hp_neg : ∀ x ∈ Ioc (0 : ℝ) 1, p x < 0 := fun x hx => by
        rw [hp_formula x ⟨le_of_lt hx.1, hx.2⟩]
        have hβx : 0 < β - x := by linarith [hx.2]
        have hi := hint_pos x hx
        exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hCneg hβx) hi
      have hq_neg : ∀ x ∈ Ico (0 : ℝ) 1, q x < 0 := by
        intro x hx
        -- q(1) - q(x) = ∫_x^1 (-p(t)/(β-t)) dt > 0 since p < 0 on (0, 1]
        have hftc : ∫ t in x..(1 : ℝ), (-p t / (β - t)) = q 1 - q x := by
          refine integral_eq_sub_of_hasDerivAt
            (fun t ht => hq_deriv t (by rw [uIcc_of_le (le_of_lt hx.2)] at ht; exact ⟨le_trans hx.1 ht.1, ht.2⟩))
            ?_
          refine (ContinuousOn.intervalIntegrable ?_)
          rw [uIcc_of_le (le_of_lt hx.2)]
          refine (ContinuousOn.neg ?_).div (continuousOn_const.sub continuousOn_id)
            (fun t ht => by linarith [ht.2])
          exact (fun t ht => (hp_deriv t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
        have hint_gt : 0 < ∫ t in x..(1 : ℝ), (-p t / (β - t)) := by
          refine intervalIntegral.integral_pos hx.2 ?_ ?_ ⟨1, right_mem_Icc.mpr (le_of_lt hx.2), ?_⟩
          · refine (ContinuousOn.neg ?_).div (continuousOn_const.sub continuousOn_id)
              (fun t ht => by linarith [ht.2])
            exact (fun t ht => (hp_deriv t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
          · intro t ht
            by_cases ht0 : t = 0
            · subst ht0; simp [hp0]
            · have ht_pos : 0 < t := lt_of_le_of_lt hx.1 ht.1
              have hpt := hp_neg t ⟨ht_pos, ht.2⟩
              have hβt : 0 < β - t := by linarith [ht.2]
              exact le_of_lt (div_pos (neg_pos.mpr hpt) hβt)
          · have hp1 := hp_neg 1 ⟨zero_lt_one, le_rfl⟩
            exact div_pos (neg_pos.mpr hp1) (by linarith)
        rw [hq1, zero_sub] at hftc
        linarith
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have h1 := hf_eq x ⟨hx.1, le_of_lt hx.2⟩
        rw [← hq_eq x ⟨hx.1, le_of_lt hx.2⟩] at h1
        have hqx := hq_neg x hx
        have hαx : 0 < lam / b - 1 + x := by linarith [hα, hx.1]
        nlinarith
      · have h1 := hg_eq y ⟨hy.1, le_of_lt hy.2⟩
        have h1y : 1 - y ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [← hp_eq (1 - y) ⟨le_of_lt h1y.1, h1y.2⟩] at h1
        have hp1y := hp_neg (1 - y) h1y
        have hβy : 0 < lam / a - 1 + y := by linarith [hβ, hy.1]
        nlinarith
    · left
      have hp_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < p x := fun x hx => by
        rw [hp_formula x ⟨le_of_lt hx.1, hx.2⟩]
        have hβx : 0 < β - x := by linarith [hx.2]
        have hi := hint_pos x hx
        positivity
      have hq_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < q x := by
        intro x hx
        have hftc : ∫ t in x..(1 : ℝ), (p t / (β - t)) = q x - q 1 := by
          have h := integral_eq_sub_of_hasDerivAt
            (fun t ht => hq_deriv t (by rw [uIcc_of_le (le_of_lt hx.2)] at ht; exact ⟨le_trans hx.1 ht.1, ht.2⟩))
            (ContinuousOn.intervalIntegrable (by
              rw [uIcc_of_le (le_of_lt hx.2)]
              refine (ContinuousOn.neg ?_).div (continuousOn_const.sub continuousOn_id)
                (fun t ht => by linarith [ht.2])
              exact (fun t ht => (hp_deriv t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)))
          have hneg : ∫ t in x..(1 : ℝ), (p t / (β - t)) = -(∫ t in x..(1 : ℝ), (-p t / (β - t))) := by
            rw [← intervalIntegral.integral_neg]
            refine intervalIntegral.integral_congr fun t _ => by ring
          rw [hneg, h]; ring
        have hint_gt : 0 < ∫ t in x..(1 : ℝ), (p t / (β - t)) := by
          refine intervalIntegral.integral_pos hx.2 ?_ ?_ ⟨1, right_mem_Icc.mpr (le_of_lt hx.2), ?_⟩
          · refine ContinuousOn.div ?_ (continuousOn_const.sub continuousOn_id)
              (fun t ht => by linarith [ht.2])
            exact (fun t ht => (hp_deriv t ⟨le_trans hx.1 ht.1, ht.2⟩).continuousAt.continuousWithinAt)
          · intro t ht
            by_cases ht0 : t = 0
            · subst ht0; simp [hp0]
            · have ht_pos : 0 < t := lt_of_le_of_lt hx.1 ht.1
              exact le_of_lt (div_pos (hp_pos t ⟨ht_pos, ht.2⟩) (by linarith [ht.2]))
          · exact div_pos (hp_pos 1 ⟨zero_lt_one, le_rfl⟩) (by linarith)
        rw [hq1, sub_zero] at hftc
        linarith
      refine ⟨fun x hx => ?_, fun y hy => ?_⟩
      · have h1 := hf_eq x ⟨hx.1, le_of_lt hx.2⟩
        rw [← hq_eq x ⟨hx.1, le_of_lt hx.2⟩] at h1
        have hqx := hq_pos x hx
        have hαx : 0 < lam / b - 1 + x := by linarith [hα, hx.1]
        nlinarith
      · have h1 := hg_eq y ⟨hy.1, le_of_lt hy.2⟩
        have h1y : 1 - y ∈ Ioc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        rw [← hp_eq (1 - y) ⟨le_of_lt h1y.1, h1y.2⟩] at h1
        have hp1y := hp_pos (1 - y) h1y
        have hβy : 0 < lam / a - 1 + y := by linarith [hβ, hy.1]
        nlinarith
  exact ⟨htrans, hsign⟩

/-- **Constructive Existence of the Strictly Positive 2D Eigenfunction (Paper I, Theorem 1.4):**
At the unique root `λ = M(a, b) > max a b` of `transFn a b λ = 0`, the explicit closed-form
functions `f, g` define a continuous strictly positive eigenfunction `F(x, y) = f(x) + g(y)` on `Δ_2`
solving `a ∫_0^{1-y} F(t, y) dt + b ∫_0^{1-x} F(x, t) dt = λ F(x, y)` pointwise on `Δ_2`. -/
theorem two_dim_eigenfunction_constructive {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam_a : a < lam) (hlam_b : b < lam)
    (hroot : transFn a b lam = 0) :
    ∃ (f g : ℝ → ℝ),
      ContinuousOn f (Icc 0 1) ∧ ContinuousOn g (Icc 0 1) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 → 0 < f x + g y) ∧
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
        a * (∫ t in (0 : ℝ)..(1 - y), (f t + g y)) +
        b * (∫ t in (0 : ℝ)..(1 - x), (f x + g t)) = lam * (f x + g y)) := by
  set α : ℝ := lam / b - 1
  set β : ℝ := lam / a
  have hα : 0 < α := by simp only [α]; rw [sub_pos, one_lt_div hb]; exact hlam_b
  have hβ : 1 < β := by simp only [β]; rw [one_lt_div ha]; exact hlam_a
  have hbound : ∫ t in (0 : ℝ)..1, odeIntegrand α β t = 1 / ((α + 1) * (β - 1)) := by
    have h := (boundary_cond_iff_transFn_zero ha hb hlam_a hlam_b).mpr hroot
    have hα1 : α + 1 = lam / b := by simp [α]
    rwa [hα1]
  let J : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, odeIntegrand α β (clamp01 t)
  have hI_cont : Continuous (fun t => odeIntegrand α β (clamp01 t)) :=
    (odeIntegrand_continuousOn hα hβ).comp_continuous clamp01_continuous clamp01_mem_Icc
  have hJ_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt J (odeIntegrand α β x) x := by
    intro x hx
    have h := intervalIntegral.integral_hasDerivAt_right (hI_cont.intervalIntegrable 0 x)
      (hI_cont.stronglyMeasurableAtFilter volume (nhds x)) hI_cont.continuousAt
    simpa only [clamp01_eq_self hx] using h
  have hJ_eq : ∀ x ∈ Icc (0 : ℝ) 1, J x = ∫ t in (0 : ℝ)..x, odeIntegrand α β t := fun x hx =>
    intervalIntegral.integral_congr fun t ht => by
      rw [uIcc_of_le hx.1] at ht
      exact congrArg (odeIntegrand α β) (clamp01_eq_self ⟨ht.1, le_trans ht.2 hx.2⟩)
  let p : ℝ → ℝ := fun x => (β - x) * J x
  let q : ℝ → ℝ := fun x => (1 - (α + x) * p x) / (β - x)
  let f : ℝ → ℝ := fun x => q x / (α + x)
  let g : ℝ → ℝ := fun y => p (1 - y) / (β - 1 + y)
  have hp_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt p (f x) x := by
    intro x hx
    have hαx : α + x ≠ 0 := by linarith [hx.1]
    have hβx : β - x ≠ 0 := by linarith [hx.2]
    have hp_d := (hasDerivAt_const_sub_id β x).fun_mul (hJ_deriv x hx)
    convert hp_d using 1
    simp only [f, q, p, odeIntegrand]
    field_simp [hαx, hβx]
    ring
  have hq_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt q (-g (1 - x)) x := by
    intro x hx
    have hβx : β - x ≠ 0 := by linarith [hx.2]
    have hαx : α + x ≠ 0 := by linarith [hx.1]
    have hnum : HasDerivAt (fun t => 1 - (α + t) * p t) (-(1 * p x + (α + x) * f x)) x := by
      have hprod := (hasDerivAt_const_add_id α x).fun_mul (hp_deriv x hx)
      have hsub := (hasDerivAt_const x (1 : ℝ)).fun_sub hprod
      convert hsub using 1
      ring
    have hdiv := hnum.fun_div (hasDerivAt_const_sub_id β x) hβx
    convert hdiv using 1
    simp only [g, f, q]
    have h11 : 1 - (1 - x) = x := by ring
    have hβ1 : β - 1 + (1 - x) = β - x := by ring
    rw [h11, hβ1]
    field_simp [hαx, hβx]
    ring
  have hp0 : p 0 = 0 := by simp [p, J]
  have hq1 : q 1 = 0 := by
    simp only [q, p, hJ_eq 1 (right_mem_Icc.mpr zero_le_one), hbound]
    have hα1 : α + 1 ≠ 0 := by linarith
    have hβ1 : β - 1 ≠ 0 := by linarith
    field_simp [hα1, hβ1]
    ring
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hp_cont : ContinuousOn p (Icc 0 1) := fun x hx => (hp_deriv x hx).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn q (Icc 0 1) := fun x hx => (hq_deriv x hx).continuousAt.continuousWithinAt
    exact hq_cont.div (continuousOn_const.add continuousOn_id) (fun x hx => by linarith [hx.1])
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hp_cont : ContinuousOn p (Icc 0 1) := fun x hx => (hp_deriv x hx).continuousAt.continuousWithinAt
    have hcomp : ContinuousOn (fun y => p (1 - y)) (Icc 0 1) :=
      hp_cont.comp (continuousOn_const.sub continuousOn_id) (fun y hy => ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    exact hcomp.div ((continuousOn_const.sub continuousOn_const).add continuousOn_id)
      (fun y hy => by linarith [hy.1])
  -- Compute ∫_0^x f = p(x) and ∫_0^{1-x} g = q(x)
  have hint_f : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..x, f t = p x := by
    intro x hx
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun t ht => hp_deriv t (by rw [uIcc_of_le hx.1] at ht; exact ⟨ht.1, le_trans ht.2 hx.2⟩))
      ((hf_cont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
    rw [hftc, hp0, sub_zero]
  have hint_g : ∀ x ∈ Icc (0 : ℝ) 1, ∫ t in (0 : ℝ)..(1 - x), g t = q x := by
    intro x hx
    have hftc := integral_eq_sub_of_hasDerivAt
      (fun t ht => hq_deriv t (by rw [uIcc_of_le hx.2] at ht; exact ⟨le_trans hx.1 ht.1, ht.2⟩))
      (ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hx.2]
        refine ContinuousOn.neg ?_
        exact hg_cont.comp (continuousOn_const.sub continuousOn_id)
          (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1, hx.1]⟩)))
    have hchg : ∫ t in (0 : ℝ)..(1 - x), g t = ∫ s in x..(1 : ℝ), g (1 - s) := by
      have h := intervalIntegral.integral_comp_sub_left g (1 : ℝ) (a := x) (b := 1)
      simp
    have hneg : ∫ s in x..(1 : ℝ), g (1 - s) = -(∫ s in x..(1 : ℝ), -g (1 - s)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => by ring
    rw [hchg, hneg, hftc, hq1]
    ring
  -- Check strict positivity of p on (0, 1] and q on [0, 1)
  have hp_pos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < p x := by
    intro x hx
    simp only [p, hJ_eq x ⟨le_of_lt hx.1, hx.2⟩]
    have hβx : 0 < β - x := by linarith [hx.2]
    have hi : 0 < ∫ t in (0 : ℝ)..x, odeIntegrand α β t :=
      intervalIntegral.integral_pos hx.1
        ((odeIntegrand_continuousOn hα hβ).mono (Icc_subset_Icc_right hx.2))
        (fun t ht => le_of_lt (odeIntegrand_pos hα hβ (le_of_lt ht.1) (le_trans ht.2 hx.2)))
        ⟨x, right_mem_Icc.mpr (le_of_lt hx.1), odeIntegrand_pos hα hβ (le_of_lt hx.1) hx.2⟩
    exact mul_pos hβx hi
  have hq_pos : ∀ x ∈ Ico (0 : ℝ) 1, 0 < q x := by
    intro x hx
    have hq_int : q x = ∫ t in (0 : ℝ)..(1 - x), g t := (hint_g x ⟨hx.1, le_of_lt hx.2⟩).symm
    rw [hq_int]
    refine intervalIntegral.integral_pos (sub_pos.mpr hx.2)
      (hg_cont.mono (Icc_subset_Icc_right (by linarith [hx.1]))) ?_
      ⟨0, left_mem_Icc.mpr (sub_nonneg.mpr (le_of_lt hx.2)), ?_⟩
    · intro t ht
      simp only [g]
      by_cases ht1 : t = 1
      · subst ht1; simp [hp0]
      · have h1t : 1 - t ∈ Ioc (0 : ℝ) 1 := by
          have ht_lt : t < 1 := lt_of_le_of_ne (by linarith [ht.2, hx.1]) ht1
          exact ⟨by linarith, by linarith [ht.1]⟩
        exact le_of_lt (div_pos (hp_pos (1 - t) h1t) (by linarith [ht.1]))
    · simp only [g, sub_zero, add_zero]
      exact div_pos (hp_pos 1 ⟨zero_lt_one, le_rfl⟩) (by linarith)
  refine ⟨f, g, hf_cont, hg_cont, ?_, ?_⟩
  · -- Strict positivity F(x, y) = f(x) + g(y) > 0 everywhere on Δ_2
    intro x y hx0 hy0 hxy
    have hfx_nonneg : 0 ≤ f x := by
      by_cases hx1 : x = 1
      · subst hx1; simp [f, hq1]
      · exact le_of_lt (div_pos (hq_pos x ⟨hx0, lt_of_le_of_ne (by linarith) hx1⟩) (by linarith))
    have hgy_nonneg : 0 ≤ g y := by
      by_cases hy1 : y = 1
      · subst hy1; simp [g, hp0]
      · exact le_of_lt (div_pos (hp_pos (1 - y) ⟨by linarith [lt_of_le_of_ne (by linarith) hy1], by linarith⟩) (by linarith))
    by_cases hx1 : x = 1
    · have hy0' : y = 0 := by linarith
      subst hx1; subst hy0'
      have hgy_pos : 0 < g 0 := by
        simp only [g, sub_zero, add_zero]
        exact div_pos (hp_pos 1 ⟨zero_lt_one, le_rfl⟩) (by linarith)
      linarith
    · have hfx_pos : 0 < f x :=
        div_pos (hq_pos x ⟨hx0, lt_of_le_of_ne (by linarith) hx1⟩) (by linarith)
      linarith
  · -- Pointwise 2D integral eigenvalue equation on Δ_2
    intro x y hx0 hy0 hxy
    have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    have hy_mem : y ∈ Icc (0 : ℝ) 1 := ⟨hy0, by linarith⟩
    have h1y_mem : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hI1 : ∫ t in (0 : ℝ)..(1 - y), (f t + g y) = p (1 - y) + (1 - y) * g y := by
      have hf_int : IntervalIntegrable f volume 0 (1 - y) :=
        (hf_cont.mono (by rw [uIcc_of_le h1y_mem.1]; exact Icc_subset_Icc_right h1y_mem.2)).intervalIntegrable
      rw [intervalIntegral.integral_add hf_int intervalIntegrable_const,
        hint_f (1 - y) h1y_mem, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hI2 : ∫ t in (0 : ℝ)..(1 - x), (f x + g t) = (1 - x) * f x + q x := by
      have hg_int : IntervalIntegrable g volume 0 (1 - x) :=
        (hg_cont.mono (by rw [uIcc_of_le (sub_nonneg.mpr hx_mem.2)]; exact Icc_subset_Icc_right (by linarith))).intervalIntegrable
      rw [intervalIntegral.integral_add intervalIntegrable_const hg_int,
        hint_g x hx_mem, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hI1, hI2]
    have hpx_eq : p (1 - y) = (β - 1 + y) * g y := by
      simp only [g]
      have hden : β - 1 + y ≠ 0 := by linarith
      exact (mul_div_cancel₀ _ hden).symm
    have hqx_eq : q x = (α + x) * f x := by
      simp only [f]
      have hden : α + x ≠ 0 := by linarith
      exact (mul_div_cancel₀ _ hden).symm
    rw [hpx_eq, hqx_eq]
    simp only [α, β]
    field_simp [ne_of_gt ha, ne_of_gt hb]
    ring

end MaynardTaoAnalytic
