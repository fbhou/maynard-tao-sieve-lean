module

public import MaynardTaoAnalytic.RadiusCalculus

@[expose] public section

/-! Paper III, explicit lower estimate for rounding.  The two triangles are
handled with one integrable kernel and its transpose.  We use strict triangles,
so no exceptional diagonal needs to be removed in the comparison. -/
namespace MaynardTaoAnalytic
open Real Filter Topology MeasureTheory Set
open scoped Classical

private noncomputable def G (a x : ℝ) := exp (-x) / (a+x)
private noncomputable def W (a x : ℝ) := (2+x-a) * exp (-x)
private noncomputable def tri (a x y : ℝ) := G a x * (Iio x).indicator (W a) y
private noncomputable def K (a x y : ℝ) := (a+x)⁻¹ * (a+y)⁻¹ * exp (-max x y)
private noncomputable abbrev posVol := volume.restrict (Ioi (0:ℝ))

private lemma integrable_W (a : ℝ) : Integrable (W a) posVol := by
  refine ((integrableOn_exp_neg_Ioi.const_mul (2-a)).add x_exp_neg_integrable).congr
    (Eventually.of_forall fun x => ?_)
  simp only [W, Pi.add_apply]; ring

private lemma tri_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (tri a)) (posVol.prod posVol) := by
  have hg : Integrable (G a) posVol := integrableOn_exp_div_add ha
  refine ((hg.mul_prod (integrable_W a)).indicator
    (measurableSet_lt (measurable_snd (α := ℝ) (β := ℝ)) measurable_fst)).congr ?_
  filter_upwards with p
  simp only [Function.uncurry, tri]
  by_cases h : p.2 < p.1 <;> simp [h]

private lemma K_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (K a)) (posVol.prod posVol) := by
  have hi : Integrable (fun x : ℝ => exp (-(1/2) * x)) posVol := by
    simpa [posVol, IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 0) one_pos (by norm_num : (0:ℝ) < 1/2)
  refine ((hi.mul_prod hi).const_mul (a⁻¹ * a⁻¹)).mono'
    (show Measurable (Function.uncurry (K a)) by unfold Function.uncurry K; fun_prop).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
  have hx : 0 < p.1 := hp
  have hy : 0 < p.2 := hq
  simp only [Function.uncurry, K, Real.norm_of_nonneg
    (show 0 ≤ (a+p.1)⁻¹ * (a+p.2)⁻¹ * exp (-max p.1 p.2) by positivity), ← exp_add]
  refine mul_le_mul (mul_le_mul (inv_anti₀ ha (by linarith)) (inv_anti₀ ha (by linarith))
    (by positivity) (by positivity)) (exp_le_exp.mpr ?_) (by positivity) (by positivity)
  linarith [le_max_left p.1 p.2, le_max_right p.1 p.2]

private lemma tri_le {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (h : y ≤ x) :
    (1-a) * (G a x * G a y) + G a x * W a y / 2 ≤ K a x y := by
  unfold K G W
  rw [max_eq_left h]
  have hpoly : (1-a) + (a+y)*(2+y-a)/2 ≤ exp y := by
    nlinarith [quadratic_le_exp_of_nonneg hy.le, sq_nonneg a]
  have hmul := mul_le_mul_of_nonneg_right hpoly
    (show 0 ≤ exp (-x) / (a+x) * (exp (-y) / (a+y)) by positivity)
  have hcancel : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hax : 0 < a+x := by positivity
  have hay : 0 < a+y := by positivity
  calc
    _ = ((1-a) + (a+y)*(2+y-a)/2) * (exp (-x) / (a+x) * (exp (-y) / (a+y))) := by field_simp
    _ ≤ _ := hmul
    _ = _ := by field_simp; ring_nf; nlinarith [congrArg (fun z => z * exp (-x)) hcancel]

private lemma kernel_le {a x y : ℝ} (ha : 0 < a) (hu : a ≤ 1/36) (hx : 0 < x) (hy : 0 < y) :
    (1-a) * (G a x * G a y) + (tri a x y + tri a y x) / 2 ≤ K a x y := by
  rcases lt_trichotomy x y with h|h|h
  · have e : K a x y = K a y x := by unfold K; rw [max_comm, mul_comm (a+x)⁻¹]
    rw [e, mul_comm (G a x)]
    simpa [tri, h, h.not_gt] using tri_le ha hy hx h.le
  · subst y
    have hw : 0 ≤ G a x * W a x / 2 := by
      unfold W G
      have : 0 ≤ 2+x-a := by linarith
      positivity
    simp [tri]
    linarith [tri_le ha hx hx le_rfl]
  · simpa [tri, h, h.not_gt] using tri_le ha hx hy h.le

private lemma W_integral (a : ℝ) {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioo (0:ℝ) x, W a y) = (3-a) - (3+x-a)*exp (-x) := by
  let f := fun y : ℝ => -(3+y-a)*exp (-y)
  have hd (y : ℝ) (_ : y ∈ uIcc (0:ℝ) x) : HasDerivAt f (W a y) y := by
    have h := ((((hasDerivAt_id' y).const_add 3).sub_const a).neg).mul
      (hasDerivAt_id' y).neg.exp
    convert h using 1
    simp only [W, Pi.neg_apply]; ring
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((show Continuous (W a) by unfold W; fun_prop).intervalIntegrable _ _)]
  simp only [f, add_zero, neg_zero, exp_zero]; ring

private lemma exp_double_integral :
    (∫ x in Ioi (0:ℝ), exp (-(2*x))) = 1/2 := by
  simpa only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, one_div, mul_one] using
    integral_comp_mul_left_Ioi (fun x => exp (-x)) 0 (by norm_num : (0:ℝ) < 2)

private lemma G_double_integral (a : ℝ) :
    (∫ x in Ioi (0:ℝ), exp (-(2*x))/(a+x)) = radiusE (2*a) := by
  have h := integral_comp_mul_left_Ioi (G (2*a)) 0 (by norm_num : (0:ℝ) < 2)
  rw [mul_zero, smul_eq_mul] at h
  have hfun : (fun x => exp (-(2*x))/(a+x)) = fun x => 2 * G (2*a) (2*x) := by
    ext x
    unfold G
    rw [← mul_add, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [hfun, integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0), one_mul]
  rfl

private lemma tri_integral {a : ℝ} (ha : 0 < a) :
    (∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), tri a x y) =
      (3-a)*radiusE a - (3-2*a)*radiusE (2*a) - 1/2 := by
  have h2 : IntegrableOn (fun x => exp (-(2*x))) (Ioi (0:ℝ)) volume := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by norm_num : (-1:ℝ) < 0) one_pos (by norm_num : (0:ℝ) < 2)
  have hg : IntegrableOn (fun x => exp (-(2*x))/(a+x)) (Ioi (0:ℝ)) volume := by
    refine (integrableOn_exp_div_add ha).mono'
      (show Measurable (fun x => exp (-(2*x))/(a+x)) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity)
  have hi := (integrableOn_exp_div_add ha).const_mul (3-a)
  have hj := hg.const_mul (3-2*a)
  rw [← G_double_integral, ← exp_double_integral, radiusE, ← integral_const_mul,
      ← integral_const_mul, ← integral_sub hi hj, ← integral_sub (f := fun x => (3-a)*(exp (-x)/(a+x)) - (3-2*a)*(exp (-(2*x))/(a+x))) (hi.sub hj) h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  simp only [tri, integral_const_mul, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio, W_integral a hx, G]
  have hx' : 0 < x := hx
  rw [show -(2*x) = -x + -x by ring, exp_add]
  field_simp; ring


private lemma taylor_integral {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/36) :
    (1-a) * (radiusE a)^2 + ((3-a)*radiusE a - (3-2*a)*radiusE (2*a) - 1/2) ≤
      ∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), K a x y := by
  let μ := posVol.prod posVol
  let B := fun p : ℝ × ℝ => G a p.1 * G a p.2
  let T := Function.uncurry (tri a)
  have hg : Integrable (G a) posVol := integrableOn_exp_div_add ha
  have hb : Integrable B μ := hg.mul_prod hg
  have ht : Integrable T μ := tri_integrable ha
  have hs : Integrable (fun p => T p.swap) μ := ht.swap
  have hk : Integrable (Function.uncurry (K a)) μ := K_integrable ha
  have hB : ∫ p, B p ∂μ = radiusE a ^ 2 := by
    rw [integral_prod B hb]
    simp only [B, integral_const_mul, integral_mul_const, sq]
    rfl
  have hT : ∫ p, T p ∂μ = (3-a)*radiusE a - (3-2*a)*radiusE (2*a) - 1/2 := by
    rw [integral_prod T ht]; exact tri_integral ha
  have hS : (∫ p, T p.swap ∂μ) = ∫ p, T p ∂μ := by
    rw [integral_prod _ hs, integral_prod _ ht]
    exact (integral_integral_swap (f := tri a) ht).symm
  have hi : Integrable (fun p => (T p + T p.swap) / 2) μ := (ht.add hs).div_const 2
  have hle : (∫ p, (1-a)*B p + (T p + T p.swap)/2 ∂μ) ≤
      ∫ p, Function.uncurry (K a) p ∂μ := by
    refine integral_mono_ae ((hb.const_mul _).add hi) hk ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp hq
    exact kernel_le ha hu hp hq
  rw [integral_add (hb.const_mul _) hi, integral_const_mul, integral_div, integral_add ht hs,
    hB, hS, hT, integral_prod _ hk] at hle
  change _ ≤ ∫ x, ∫ y, Function.uncurry (K a) (x,y) ∂posVol ∂posVol
  linarith

lemma log_two_gt_69 : (0.69 : ℝ) < log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := (abs_le.mp (Real.exp_bound (x := 0.69) (by norm_num) (n := 6) (by decide))).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Paper III, Lemma 3.5. The quadratic Taylor contribution supplies 0.14. -/
theorem Mk_ge_roundingB {k : ℕ} (hk : 36 ≤ k + 1) :
    roundingB (1 / ((k + 1 : ℕ) : ℝ)) ≤ M_var (fun _ : Fin (k + 1) => 1) := by
  let a := 1 / ((k + 1 : ℕ) : ℝ)
  have ha : 0 < a := by positivity
  have hu : a ≤ 1/36 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk)
  have he : 0 < radiusE a := lt_trans (by norm_num) (radiusE_rounding_lower ha hu)
  have hlog : log 2 ≤ 0.7 := by
    rw [log_le_iff_le_exp (by norm_num)]
    exact le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (x := 0.7) (by norm_num) 5)
  obtain ⟨hlo, hhi⟩ := radiusE_double_bounds ha
  have hmargin : 14/100 ≤ (1-a)*(radiusE a - radiusE (2*a)) - 1/2 + a * radiusE (2*a) := by
    nlinarith [mul_le_mul_of_nonneg_left hhi ha.le, log_two_gt_69]
  refine le_trans ?_ (Mk_ge_double_integral_div_radiusE k)
  change roundingB a ≤ (∫ x in Ioi (0:ℝ), ∫ y in Ioi (0:ℝ), K a x y) / radiusE a
  rw [le_div_iff₀ he, roundingB, sub_mul, div_mul_cancel₀ _ he.ne']
  exact le_trans (by linarith) (taylor_integral ha hu)


private lemma harmonic_upper {k : ℕ} (hk : 7 ≤ k) :
    harmonicSum (k+1) ≤ log ((k+1 : ℕ) : ℝ) + 0.65 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h8 : log 8 = 3 * log 2 := by
      rw [show (8:ℝ) = (2:ℝ)^3 by norm_num, Real.log_pow]; norm_num
    norm_num [harmonicSum, Finset.sum_range_succ]
    linarith [log_two_gt_69]
  | succ k _ ih =>
    rw [harmonicSum_succ]
    have h := inv_succ_le_log_ratio k
    rw [log_div (by positivity) (by positivity)] at h
    change harmonicSum (k+1) + _ ≤ log ((k+2 : ℕ) : ℝ) + 0.65
    linarith

private lemma log_upper_36 {x : ℝ} (hx : 36 ≤ x) : log x ≤ (x-1)*0.11 := by
  have h36 : log 36 ≤ 3.8 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h := Real.log_le_sub_one_of_pos (show 0 < x/36 by linarith)
  rw [log_div (by linarith) (by norm_num)] at h
  linarith

private lemma increment_numeric {x m H : ℝ} (hx : 36 ≤ x) (hm : 1 ≤ m)
    (hm' : m ≤ log x + 0.11) (hH : 0 ≤ H) (hH' : H ≤ log x + 0.65) :
    1.5 / x^2 ≤ m / (exp (m + H) - 1) := by
  have hx' : 0 < x := by linarith
  let U := log x + 0.11
  have hU : 3.5 ≤ U := by unfold U; linarith [log_le_log (by norm_num) hx, log_36_ge]
  have hsmall : exp 0.76 ≤ 2.2 := by
    have h := (abs_le.mp (Real.exp_bound (x := 0.76) (by norm_num) (n := 5) (by decide))).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hupper : exp (U+H) ≤ 2.2*x^2 := by
    calc
      _ ≤ exp (0.76 + (log x + log x)) := exp_le_exp.mpr (by unfold U; linarith)
      _ = exp 0.76 * x^2 := by rw [exp_add, exp_add, exp_log hx', sq]
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
  have hratio : U ≤ m * exp (U-m) := by
    have hmu : m ≤ U := hm'
    nlinarith [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (U-m)) (show 0 ≤ m by linarith)]
  calc
    _ ≤ U / exp (U+H) := by
      rw [div_le_div_iff₀ (by positivity) (exp_pos _)]
      nlinarith [mul_le_mul_of_nonneg_right hU (sq_nonneg x)]
    _ ≤ m / exp (m+H) := by
      rw [div_le_div_iff₀ (exp_pos _) (exp_pos _)]
      have h := mul_le_mul_of_nonneg_right hratio (exp_pos (m+H)).le
      rwa [mul_assoc, ← exp_add, show U-m+(m+H) = U+H by ring] at h
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith)
      (by linarith [Real.add_one_le_exp (m+H)]) (by linarith)

/-- Paper III, rounding increment bound g_w for every w ≥ 37 (w=k+2). -/
theorem g_w_ge_three_halves_div_w {k : ℕ} (hk : 36 ≤ k+1) :
    3 / (2 * ((k+2 : ℕ) : ℝ)) ≤ ((k+3 : ℕ) : ℝ) *
      (M_var (fun _ : Fin (k+2) => (1:ℝ)) - M_var (fun _ : Fin (k+1) => (1:ℝ))) := by
  have hx : (36:ℝ) ≤ ((k+1 : ℕ) : ℝ) := by exact_mod_cast hk
  have hm : 1 ≤ M_var (fun _ : Fin (k+1) => (1:ℝ)) := by
    refine le_trans ?_ (Mk_ge_two_k_div k)
    rw [le_div_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hu : M_var (fun _ : Fin (k+1) => (1:ℝ)) ≤ log ((k+1 : ℕ) : ℝ) + 0.11 := by
    cases k with
    | zero => omega
    | succ k =>
      refine (Mk_le_k_log_k_div k).trans ?_
      have h := log_upper_36 hx
      rw [div_le_iff₀ (by positivity)]
      push_cast at h ⊢; rw [show (k:ℝ) + 1 + 1 = k + 2 by ring] at h ⊢; linarith
  have h := increment_numeric hx hm hu (harmonicSum_nonneg (k+1)) (harmonic_upper (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans (Mk_increment_lower_bound k)) (by positivity))
  push_cast
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

end MaynardTaoAnalytic
