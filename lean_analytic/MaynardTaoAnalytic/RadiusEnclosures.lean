module

public import MaynardTaoAnalytic.RadiusCalculus
public import MaynardTaoAnalytic.LargeResidualCliqueBounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Outward bounds for the two exponential integrals fed to Certificate C.
The estimate of Euler's constant uses integer lower sums of harmonic numbers. -/
namespace MaynardTaoAnalytic
open Real Set MeasureTheory Filter Topology Finset
open scoped Classical

private def lowerH : ℕ → ℕ
  | 0 => 0
  | n+1 => lowerH n + 10000000000 / (n+1)

private lemma lowerH_bounds (n : ℕ) :
    (lowerH n:ℝ) ≤ 10000000000 * (harmonic n:ℝ) ∧
    10000000000 * (harmonic n:ℝ) ≤ (lowerH n:ℝ) + n := by
  induction n with
  | zero => simp [lowerH]
  | succ n ih =>
    have h₁ : 10000000000 / (n+1) * (n+1) ≤ (10000000000 : ℕ) := Nat.div_mul_le_self _ _
    have h₂ : (10000000000:ℕ) < (10000000000/(n+1)+1)*(n+1) := by
      exact (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self _)
    have h₁' : ((10000000000/(n+1) : ℕ):ℝ) * (n+1) ≤ 10000000000 := by exact_mod_cast h₁
    have h₂' : (10000000000:ℝ) < (((10000000000/(n+1):ℕ):ℝ)+1)*(n+1) := by exact_mod_cast h₂
    rw [← le_div_iff₀ (by positivity)] at h₁'
    rw [← div_lt_iff₀ (by positivity)] at h₂'
    rw [lowerH, harmonic_succ]
    push_cast
    rw [div_eq_mul_inv] at h₁' h₂'
    constructor <;> linarith

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
private lemma lowerH_4096 : lowerH 4096 = 88951036966 := by decide +kernel

theorem euler_constant_enclosure :
    577/1000 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 578/1000 := by
  have h := lowerH_bounds 4096
  rw [lowerH_4096] at h
  have h1 := eulerMascheroniSeq_lt_eulerMascheroniConstant 4095
  have h2 := eulerMascheroniConstant_lt_eulerMascheroniSeq' 4096
  have h3 := congrArg (fun x : ℚ => (x:ℝ)) (harmonic_succ 4095)
  have hl : log 4096 = 12 * log 2 := by
    rw [show (4096:ℝ) = 2^12 by norm_num, Real.log_pow]; norm_num
  unfold eulerMascheroniSeq at h1
  unfold eulerMascheroniSeq' at h2
  change (harmonic 4096 : ℝ) = ((harmonic 4095 + ((4096:ℕ):ℚ)⁻¹ : ℚ):ℝ) at h3
  generalize harmonic 4096 = H at h h2 h3
  generalize harmonic 4095 = G at h1 h3
  norm_num at h h1 h2 h3
  constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9]

private noncomputable def regularE (a : ℝ) := exp (-a) * radiusE a + log a

private lemma regularE_zero :
    Tendsto regularE (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
  let f (a x : ℝ) := log (a+x) * exp (-x)
  have hf0 : IntegrableOn (f 0) (Ioi 0) volume := by
    simp only [f, zero_add]
    by_contra h
    have he := eulerMascheroniConstant_eq_neg_integral_log
    rw [integral_undef h] at he
    linarith [one_half_lt_eulerMascheroniConstant]
  have hf : Tendsto (fun a => ∫ x in Ioi (0:ℝ), f a x) (𝓝[>] 0)
      (𝓝 (-eulerMascheroniConstant)) := by
    have he : -eulerMascheroniConstant = ∫ x in Ioi (0:ℝ), f 0 x := by
      simp only [f, zero_add, eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
    rw [he]
    have hi := hf0.norm.add x_exp_neg_integrable
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
    · exact Eventually.of_forall fun a => (show Measurable (f a) by unfold f; fun_prop).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (0:ℝ) < 1))] with a (ha : 0 < a) ha1
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      simp only [f, Pi.add_apply, zero_add, Real.norm_eq_abs, abs_mul, abs_exp, ← add_mul]
      refine mul_le_mul_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (exp_pos _).le
      · linarith [Real.log_le_log hx (le_add_of_nonneg_left ha.le), neg_le_abs (log x)]
      · linarith [Real.log_le_sub_one_of_pos (show 0 < a+x by positivity), abs_nonneg (log x)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact (((continuousAt_id.add continuousAt_const).log
        (show (0:ℝ)+x ≠ 0 by linarith)).mul continuousAt_const).continuousWithinAt
  have hex : Tendsto (fun a : ℝ => exp (-a)) (𝓝[>] 0) (𝓝 1) := by
    simpa using (show Continuous (fun a : ℝ => exp (-a)) by fun_prop).continuousAt
      (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hlog : Tendsto (fun a : ℝ => log a * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have herr : Tendsto (fun a : ℝ => log a * (1-exp (-a))) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_zero_iff_norm_tendsto_zero.mp hlog)
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos ha]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) (abs_nonneg _)
    · linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)]
    · linarith [Real.add_one_le_exp (-a)]
  have hl := (hex.mul hf).add herr
  rw [one_mul, add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  unfold regularE f
  rw [radiusE_log_identity ha]
  ring

private lemma regularE_deriv {a : ℝ} (ha : 0 < a) :
    HasDerivAt regularE ((1-exp (-a))/a) a := by
  have h := (((hasDerivAt_id' a).neg.exp).mul (radiusE_hasDerivAt ha)).add
    (Real.hasDerivAt_log ha.ne')
  convert h using 1
  · funext x; rfl
  simp only [Pi.neg_apply]; field_simp; ring


private lemma regularE_bounds {a : ℝ} (ha : 0 < a) :
    -eulerMascheroniConstant + a - a^2/4 ≤ regularE a ∧
      regularE a ≤ -eulerMascheroniConstant + a := by
  let f := fun x => regularE x - x + x^2/4
  let g := fun x => x - regularE x
  have hf (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((1-exp (-x))/x - 1 + (2*x)/4) x := by
    convert ((regularE_deriv hx).sub (hasDerivAt_id' x)).add
      (((hasDerivAt_id' x).pow 2).div_const 4) using 1
    ring
  have hg (x : ℝ) (hx : 0 < x) :
      HasDerivAt g (1 - (1-exp (-x))/x) x := (hasDerivAt_id' x).sub (regularE_deriv hx)
  have hmono : MonotoneOn f (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(hf x h).deriv]
    have hh : 1-x/2 ≤ (1-exp (-x))/x := by
      rw [le_div_iff₀ h]; linarith [exp_neg_le_one_sub_add_half_sq h.le]
    linarith
  have hmono' : MonotoneOn g (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) (fun x hx =>
      (hg x hx).continuousAt.continuousWithinAt) (fun x hx =>
      (hg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h : 0 < x := interior_subset hx
    rw [(hg x h).deriv, sub_nonneg, div_le_one h]
    linarith [Real.add_one_le_exp (-x)]
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tf : Tendsto f (𝓝[>] 0) (𝓝 (-eulerMascheroniConstant)) := by
    simpa [f] using (regularE_zero.sub hi).add ((hi.pow 2).div_const 4)
  have tg : Tendsto g (𝓝[>] 0) (𝓝 eulerMascheroniConstant) := by
    simpa [g] using hi.sub regularE_zero
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ x ≤ a :=
    (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (hi.eventually (ge_mem_nhds ha))
  have h1 : -eulerMascheroniConstant ≤ f a :=
    le_of_tendsto tf (he.mono fun x hx => hmono hx.1 ha hx.2)
  have h2 : eulerMascheroniConstant ≤ g a :=
    le_of_tendsto tg (he.mono fun x hx => hmono' hx.1 ha hx.2)
  unfold f at h1; unfold g at h2
  constructor <;> linarith

private lemma log_36_gt_358 : 3.58 < log 36 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := (abs_le.mp (Real.exp_bound (x := 0.58) (by norm_num) (n := 7) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h3 : exp 3 ≤ 2.719^3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  rw [show (3.58:ℝ) = 3+0.58 by norm_num, exp_add]
  exact lt_of_le_of_lt (mul_le_mul h3 (show exp 0.58 ≤ 1.787 by linarith)
    (exp_pos _).le (by norm_num)) (by norm_num)

/-- Both outward estimates in Paper III's rounding lemma, for all real reciprocal
dimensions 0 < a ≤ 1/36. -/
theorem radiusE_rounding_enclosures {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/36) :
    let L := (1+a) * (log (1/a) - 578/1000 + a - a^2/4)
    3 < L ∧ L ≤ radiusE a ∧
      radiusE (2*a) ≤ (log ((1/a)/2) - 577/1000 + 2*a)/(1-2*a) := by
  intro L
  obtain ⟨hγ1, hγ2⟩ := euler_constant_enclosure
  have hlog : 3.58 < log (1/a) := log_36_gt_358.trans_le
    (log_le_log (by norm_num) ((le_div_iff₀ ha).mpr (by linarith)))
  have hpos : 3 < log (1/a) - 578/1000 + a - a^2/4 := by nlinarith
  have hl : L ≤ radiusE a := by
    have h := (regularE_bounds ha).1
    rw [regularE, exp_neg, inv_mul_eq_div] at h
    have h1 : log (1/a) - 578/1000 + a - a^2/4 ≤ radiusE a / exp a := by
      rw [one_div, log_inv]; linarith
    exact (mul_le_mul (show 1+a ≤ exp a by linarith [Real.add_one_le_exp a]) h1
      (by linarith) (exp_pos _).le).trans_eq (mul_div_cancel₀ _ (exp_pos _).ne')
  refine ⟨lt_of_lt_of_le hpos (le_mul_of_one_le_left (by linarith) (by linarith)), hl, ?_⟩
  have h2 := (regularE_bounds (show 0 < 2*a by positivity)).2
  unfold regularE at h2
  rw [le_div_iff₀ (by linarith), log_div (by positivity) (by norm_num), one_div, log_inv]
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) ha.ne'] at h2
  linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(2*a)))
    (radiusE_nonneg (by positivity : 0 < 2*a))]

end MaynardTaoAnalytic
