module

public import MaynardTaoAnalytic.AsymptoticsAndIncrementLower
public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! The exponential radius integral, its logarithmic derivative and Euler's constant. -/
namespace MaynardTaoAnalytic
open Real Filter Topology MeasureTheory Set
open scoped Classical

lemma x_exp_neg_integrable :
    IntegrableOn (fun x : ℝ => x * exp (-x)) (Ioi 0) volume := by
  simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
    (by norm_num : (-1 : ℝ) < 1) one_pos one_pos

private lemma log_shift_bound {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) :
    |log (a + x)| ≤ a + |log a| + x := by
  have hl := Real.log_le_log ha (le_add_of_nonneg_right hx)
  have hu := Real.log_le_sub_one_of_pos (show 0 < a + x by positivity)
  rw [abs_le]
  constructor <;> linarith [neg_le_abs (log a), abs_nonneg (log a)]

private lemma log_shift_integrable {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => log (a + x) * exp (-x)) (Ioi 0) volume := by
  refine ((integrableOn_exp_neg_Ioi.const_mul (a + |log a|)).add
    x_exp_neg_integrable).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  simp only [Real.norm_eq_abs, abs_mul, abs_exp, Pi.add_apply, ← add_mul]
  exact mul_le_mul_of_nonneg_right (log_shift_bound ha hx.le) (exp_pos _).le

lemma radiusE_log_identity {a : ℝ} (ha : 0 < a) :
    radiusE a = (∫ x in Ioi (0 : ℝ), log (a + x) * exp (-x)) - log a := by
  let f := fun x : ℝ => log (a + x) * exp (-x)
  have hfi : IntegrableOn f (Ioi 0) volume := log_shift_integrable ha
  have ht : Tendsto f atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun x : ℝ => (a + |log a| + x) * exp (-x)) atTop (𝓝 0) from ?_)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      simp only [f, Real.norm_eq_abs, abs_mul, abs_exp]
      exact mul_le_mul_of_nonneg_right (log_shift_bound ha hx) (exp_pos _).le
    · simpa only [pow_one, mul_zero, add_zero, add_mul] using
        (tendsto_exp_neg_atTop_nhds_zero.const_mul (a + |log a|)).add
          (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
  have hd (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivAt f (exp (-x) / (a + x) - f x) x := by
    have hax : 0 < a + x := add_pos_of_pos_of_nonneg ha hx
    have h := (((hasDerivAt_id' x).const_add a).log hax.ne').mul (hasDerivAt_id' x).neg.exp
    convert h using 1
    simp only [f, Pi.neg_apply]; ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd
    ((integrableOn_exp_div_add ha).sub hfi) ht
  rw [integral_sub (integrableOn_exp_div_add ha) hfi] at h
  simp only [f, add_zero, neg_zero, exp_zero, mul_one, zero_sub] at h
  unfold radiusE
  linarith

theorem radiusE_ge_neg_gamma_sub_log {a : ℝ} (ha : 0 < a) :
    -eulerMascheroniConstant - log a ≤ radiusE a := by
  rw [radiusE_log_identity ha, Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
  refine sub_le_sub ?_ le_rfl
  have hint : IntegrableOn (fun x : ℝ => log x * exp (-x)) (Ioi 0) volume := by
    by_contra h
    have hc := Real.eulerMascheroniConstant_eq_neg_integral_log
    rw [integral_undef h] at hc
    linarith [Real.one_half_lt_eulerMascheroniConstant]
  have hint' := log_shift_integrable ha
  exact setIntegral_mono_on hint hint' measurableSet_Ioi fun x hx =>
    mul_le_mul_of_nonneg_right (Real.log_le_log hx (le_add_of_nonneg_left ha.le)) (exp_pos _).le

theorem Mk_ge_log_sub_gamma (k : ℕ) :
    log ((k + 1 : ℕ) : ℝ) - eulerMascheroniConstant ≤ M_var (fun _ : Fin (k + 1) => 1) := by
  refine le_trans ?_ (Mk_ge_radius_E k)
  have h := radiusE_ge_neg_gamma_sub_log (show 0 < (1 : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
  rw [one_div, log_inv] at h
  rw [one_div]
  linarith

theorem exists_Mk_sub_log_limit_bounds :
    ∃ c ∈ Icc (-eulerMascheroniConstant) 0,
      Tendsto (fun k : ℕ => M_var (fun _ : Fin (k + 1) => 1) - log ((k + 1 : ℕ) : ℝ))
        atTop (𝓝 c) := by
  obtain ⟨c, ht, _, hc⟩ := exists_Mk_sub_log_limit
  exact ⟨c, ⟨ge_of_tendsto ht (Eventually.of_forall fun k => by linarith [Mk_ge_log_sub_gamma k]), hc⟩, ht⟩

lemma radiusE_nonneg {a : ℝ} (ha : 0 < a) : 0 ≤ radiusE a :=
  setIntegral_nonneg measurableSet_Ioi fun x (hx : 0 < x) => by positivity

lemma radiusE_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    radiusE b ≤ radiusE a :=
  setIntegral_mono_on (integrableOn_exp_div_add (ha.trans_le hab))
    (integrableOn_exp_div_add ha) measurableSet_Ioi fun x (hx : 0 < x) =>
      div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by linarith)

theorem radiusE_hasDerivAt {a : ℝ} (ha : 0 < a) :
    HasDerivAt radiusE (radiusE a - 1 / a) a := by
  let F := fun b x : ℝ => exp (-x) / (b + x)
  let D := fun b x : ℝ => -(exp (-x) / (b + x) ^ 2)
  have hhalf : 0 < a / 2 := half_pos ha
  have hd (x b : ℝ) (hx : 0 < x) (hb : a / 2 < b) :
      HasDerivAt (fun y => F y x) (D b x) b := by
    have h := (hasDerivAt_const b (exp (-x))).div ((hasDerivAt_id' b).add_const x)
      (show b + x ≠ 0 by dsimp; linarith)
    convert h using 1
    simp only [D]; ring
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := D)
    (Ioi_mem_nhds (show a / 2 < a by linarith))
    (Eventually.of_forall fun b => (show Measurable (F b) by unfold F; fun_prop).aestronglyMeasurable)
    (integrableOn_exp_div_add ha) (integrableOn_exp_div_add_sq ha).neg.aestronglyMeasurable
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      intro b (hb : a / 2 < b)
      have hb' := hhalf.trans hb
      simp only [D, norm_neg, Real.norm_of_nonneg (show 0 ≤ exp (-x) / (b+x)^2 by positivity)]
      exact div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by gcongr))
    (integrableOn_exp_div_add_sq hhalf)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
      exact fun b hb => hd x b hx hb)
  have hder (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) :
      HasDerivAt (F a) (D a x - F a x) x := by
    have hax : 0 < a + x := add_pos_of_pos_of_nonneg ha hx
    have h := (hasDerivAt_id' x).neg.exp.div ((hasDerivAt_id' x).const_add a) hax.ne'
    convert h using 1
    simp only [F, D, Pi.neg_apply]; field_simp; ring
  have ht : Tendsto (F a) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun x => exp (-x) / a) atTop (𝓝 0) by
      simpa using tendsto_exp_neg_atTop_nhds_zero.div_const a)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      unfold F; positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      exact div_le_div_of_nonneg_left (exp_pos _).le ha (le_add_of_nonneg_right hx)
  have hfi : IntegrableOn (F a) (Ioi 0) volume := integrableOn_exp_div_add ha
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hder (hh.1.sub hfi) ht
  rw [integral_sub hh.1 hfi] at h
  have hz : F a 0 = 1 / a := by simp [F]
  rw [hz] at h
  have he : (∫ x in Ioi (0 : ℝ), D a x) = radiusE a - 1 / a := by
    change _ = (∫ x in Ioi (0 : ℝ), F a x) - 1 / a
    linarith
  rw [← he]
  exact hh.2


/-- Apply the mean value theorem to E(a) + log a, whose derivative is E(a). -/
lemma radiusE_double_bounds {a : ℝ} (ha : 0 < a) :
    log 2 - a * radiusE a ≤ radiusE a - radiusE (2*a) ∧
      radiusE a - radiusE (2*a) ≤ log 2 := by
  let f := fun x => radiusE x + log x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (radiusE x) x := by
    convert (radiusE_hasDerivAt hx).add (Real.hasDerivAt_log hx.ne') using 1
    rw [one_div]; ring
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope f radiusE (show a < 2*a by linarith)
    (fun t ht => (hd t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => hd t (ha.trans ht.1))
  rw [eq_div_iff (by linarith : 2*a-a ≠ 0)] at h
  simp only [f, log_mul (by norm_num : (2:ℝ) ≠ 0) ha.ne'] at h
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (radiusE_antitone ha hx.1.le) ha.le]
  · nlinarith [mul_nonneg ha.le (radiusE_nonneg (ha.trans hx.1))]

/-- Paper III's rounding bound as a function of the reciprocal dimension. -/
noncomputable def roundingB (a : ℝ) : ℝ :=
  (1 - a) * radiusE a + 2 - (2 * radiusE (2*a) - 14/100) / radiusE a

lemma log_36_ge : (3.5 : ℝ) ≤ log 36 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h3 : exp 3 ≤ (2.72 : ℝ)^3 := by
    rw [show (3:ℝ) = (3:ℕ)*1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  have hh : exp (1/2) ≤ 1.7 := by
    rw [exp_half, sqrt_le_iff]
    constructor <;> linarith [Real.exp_one_lt_d9]
  rw [show (3.5:ℝ) = 3 + 1/2 by norm_num, exp_add]
  exact (mul_le_mul h3 hh (exp_pos _).le (by norm_num)).trans (by norm_num)

lemma radiusE_rounding_lower {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/36) :
    (2.8:ℝ) < radiusE a := by
  have hl := log_le_log ha hu
  rw [one_div, log_inv] at hl
  linarith [radiusE_ge_neg_gamma_sub_log ha, log_36_ge, eulerMascheroniConstant_lt_two_thirds]

/-- The derivative with respect to log n, where a=1/n. -/
theorem roundingB_log_derivative {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/36) :
    ∃ d : ℝ, HasDerivAt roundingB d a ∧ 3/4 ≤ -a*d := by
  let E := radiusE a
  let F := radiusE (2*a)
  have hE : 2.8 < E := radiusE_rounding_lower ha hu
  have he : 0 < E := by linarith
  have hf : 0 ≤ F := radiusE_nonneg (by positivity)
  have hd := radiusE_hasDerivAt ha
  have hd2 := (radiusE_hasDerivAt (show 0 < 2*a by positivity)).comp a
    ((hasDerivAt_id' a).const_mul 2)
  have h := ((((hasDerivAt_id' a).const_sub 1).mul hd).add_const 2).sub
    (((hd2.const_mul 2).sub_const (14/100)).div hd he.ne')
  let D := 1 - a + a^2*E - 2*(E-F)/E^2 + 2*a*F/E - 14/100*(1-a*E)/E^2
  refine ⟨-D/a, ?_, ?_⟩
  · convert h using 1
    · funext x; rfl
    simp only [D, Function.comp_apply, E, F]
    have he' : 0 < radiusE a := he
    field_simp
    ring
  · rw [show -a * (-D/a) = D by field_simp]
    have hlog : log 2 ≤ 0.7 := by
      rw [log_le_iff_le_exp (by norm_num)]
      exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
        (Real.sum_le_exp_of_nonneg (x := 0.7) (by norm_num) 5)
    have hEF : E-F ≤ 0.7 := (radiusE_double_bounds ha).2.trans hlog
    have h1 : 2*(E-F)/E^2 ≤ 0.18 := by
      rw [div_le_iff₀ (sq_pos_of_pos he)]
      nlinarith
    have h2 : 14/100*(1-a*E)/E^2 ≤ 0.02 := by
      rw [div_le_iff₀ (sq_pos_of_pos he)]
      nlinarith [mul_pos ha he]
    unfold D
    linarith [show 0 ≤ a^2*E by positivity, show 0 ≤ 2*a*F/E by positivity]

end MaynardTaoAnalytic
