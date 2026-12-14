module

public import MaynardTaoAnalytic.WeightRounding
public import MaynardTaoAnalytic.RadiusCalculus

@[expose] public section

/-! Paper IV, critical transition between two growing weight classes.
At a trial threshold one can round the b's to units for the upper bound.
For the converse, start with extra b's in place of the units and round only
those extra coordinates. Both comparisons have an explicit vanishing error. -/
namespace MaynardTaoAnalytic
open Set Real Filter Topology
open scoped Classical

theorem exists_Mk_val_limit :
    ∃ c ∈ Icc (-eulerMascheroniConstant) 0,
      Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c) := by
  obtain ⟨c, hc, ht⟩ := exists_Mk_sub_log_limit_bounds
  refine ⟨c, hc, (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  exact ht

noncomputable def transitionMass (b D z : ℝ) := exp (-z) + D * exp (-z/b)

lemma transitionMass_strictAnti {b D : ℝ} (hb : 0 < b) (hD : 0 < D) :
    StrictAnti (transitionMass b D) := by
  intro x y h
  unfold transitionMass
  exact add_lt_add (exp_lt_exp.mpr (neg_lt_neg h))
    (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg h) hb)) hD)

theorem critical_root_exists_unique {b D : ℝ} (hb : 0 < b) (hD : 0 < D) (c : ℝ) :
    ∃! z : ℝ, transitionMass b D z = exp (-c) := by
  have hlim : Tendsto (transitionMass b D) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const hb)
    change Tendsto (fun x => exp (-x) + D * exp (-x/b)) atTop (𝓝 0)
    simpa only [Function.comp_def, id_eq, neg_div, mul_zero, add_zero] using
      Real.tendsto_exp_neg_atTop_nhds_zero.add (h.const_mul D)
  obtain ⟨x, hx, hxc⟩ := ((hlim.eventually (gt_mem_nhds (exp_pos (-c)))).and
    (eventually_ge_atTop c)).exists
  have hc : exp (-c) ≤ transitionMass b D c := le_add_of_nonneg_right (by positivity)
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc' hxc
    (show ContinuousOn (transitionMass b D) _ by unfold transitionMass; fun_prop) ⟨hx.le, hc⟩
  exact ⟨z, hz, fun y hy => (transitionMass_strictAnti hb hD).injective (hy.trans hz.symm)⟩

theorem critical_root_strict {b D c z : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-c)) :
    max c (b * (log D + c)) < z := by
  unfold transitionMass at hz
  refine max_lt ?_ ?_
  · have hh : exp (-z) < exp (-c) := by linarith [mul_pos hD (exp_pos (-z/b))]
    linarith [exp_lt_exp.mp hh]
  · have hh : exp (log D + -z/b) < exp (-c) := by
      rw [exp_add, exp_log hD]; linarith [exp_pos (-z)]
    have h := exp_lt_exp.mp hh
    rw [neg_div] at h
    rw [mul_comm, ← lt_div_iff₀ hb]; linarith

private noncomputable def factor (b z : ℝ) := exp (-z * (b⁻¹-1))

private lemma factor_pos (b z : ℝ) : 0 < factor b z := exp_pos _

private lemma factor_identity (b z : ℝ) :
    exp (-z) * factor b z = exp (-z/b) := by
  unfold factor; rw [← exp_add]; congr 1; ring

private lemma upper_center {b D c z : ℝ} (hD : 0 < D)
    (hz : transitionMass b D z = exp (-c)) :
    log (1 + D * factor b z) + c = z := by
  have hp := factor_pos b z
  have h : exp (-z) * (1 + D * factor b z) = exp (-c) := by
    unfold transitionMass at hz
    rw [mul_add, mul_one, mul_left_comm, factor_identity]; exact hz
  have ht := congrArg log h
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_exp] at ht
  linarith

private lemma lower_center {b D c z s : ℝ} (hb : 0 < b) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-c)) (hs : s < z) :
    s < b * (log (D + (factor b s)⁻¹) + c) := by
  have hp := factor_pos b s
  have h : exp (-c) < exp (-s/b) * (D + (factor b s)⁻¹) := by
    rw [← hz, mul_add, mul_comm _ D, ← factor_identity,
      mul_inv_cancel_right₀ hp.ne', add_comm, factor_identity]
    exact transitionMass_strictAnti hb hD hs
  have ht := Real.log_lt_log (exp_pos _) h
  rw [log_mul (exp_pos _).ne' (by positivity), log_exp, log_exp, neg_div] at ht
  rw [mul_comm, ← div_lt_iff₀ hb]; linarith

private lemma q_identity {b : ℝ} (hb : 0 < b) (s : ℝ) {n : ℕ} (hn : 0 < n) :
    qThresh (log n + s) b = (n:ℝ) / ((n:ℝ) ^ b⁻¹) * factor b s := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [qThresh, ite_eq_left hb, Real.rpow_def_of_pos hn', factor]
  conv_rhs => lhs; lhs; rw [← Real.exp_log hn']
  rw [← exp_sub, ← exp_add]
  congr 1; ring

private lemma approx_index {N : ℕ → ℕ} {x : ℕ → ℝ} {c a : ℝ}
    (hc : Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c))
    (hx : Tendsto x atTop atTop) (ha : 0 < a)
    (hr : Tendsto (fun n => (N n : ℝ) / x n) atTop (𝓝 a)) :
    Tendsto N atTop atTop ∧
      Tendsto (fun n => Mk_val (N n) - log (x n)) atTop (𝓝 (log a + c)) := by
  have hN : Tendsto N atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine (hr.pos_mul_atTop ha hx).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  refine ⟨hN, ((hr.log ha.ne').add (hc.comp hN)).congr' ?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0), hN.eventually (eventually_gt_atTop 0)]
    with n hn hn'
  simp only [Function.comp_apply, log_div (by positivity : (N n:ℝ) ≠ 0) hn.ne']
  ring

private lemma error_tendsto {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => 2 / sqrt ((N n:ℝ)+1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hN)))

private lemma threshold_eventually (s : ℝ) :
    ∀ᶠ n : ℕ in atTop, 0 ≤ log n + s :=
  (tendsto_atTop_add_const_right _ s
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually (eventually_ge_atTop 0)


private lemma critical_upper {b D c z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hc : Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c))
    (hz : transitionMass b D z = exp (-c)) {h : ℕ → ℕ}
    (hh : Tendsto (fun n => (h n : ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    {s : ℝ} (hs : z < s) :
    ∀ᶠ n in atTop, twoClassM b n (h n) - log n < s := by
  let p (n : ℕ) := qThresh (log n + z) b
  let μ (n : ℕ) : ℝ := n + (h n:ℝ) * p n
  let N (n : ℕ) := ⌊μ n⌋₊
  have hμ (n : ℕ) : (n:ℝ) ≤ μ n :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (qThresh_nonneg _ _))
  have htop : Tendsto μ atTop atTop := tendsto_atTop_mono hμ tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n => μ n / n) atTop (𝓝 (1 + D * factor b z)) := by
    refine ((hh.mul_const (factor b z)).const_add 1).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    unfold μ p
    rw [q_identity hb z hn]
    field_simp
  have hN : Tendsto (fun n => (N n:ℝ) / n) atTop (𝓝 (1 + D * factor b z)) := by
    have hmul := (tendsto_nat_floor_div_atTop.comp htop).mul hr
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [htop.eventually (eventually_gt_atTop 0)] with n hn
    simp only [Function.comp_apply, N]
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn.ne']
  have hp := factor_pos b z
  obtain ⟨ht, hm⟩ := approx_index hc tendsto_natCast_atTop_atTop (by positivity) hN
  rw [upper_center hD hz] at hm
  have hl := ((tendsto_const_nhds (x := (0:ℝ))).max (hm.sub_const z)).add (error_tendsto ht)
  rw [sub_self, max_self, add_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (sub_pos.mpr hs)), threshold_eventually z] with n hn ht'
  have hdiff : |μ n - N n| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ((Nat.cast_nonneg _).trans (hμ n))))]
    exact le_of_lt (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _))
  have hstep := two_class_rounding hb.le hb1 ht' n (N n) 0 (h n) hdiff
  rw [zero_add, twoClassM_no_tail] at hstep
  change max 0 (Mk_val (N n) - log n - z) + _ < s-z at hn
  rw [← sub_sub] at hstep
  have hmain := (le_max_right _ _).trans hstep
  rw [← sub_sub] at hmain
  linarith

private lemma critical_lower {b D c z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hc : Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c))
    (hz : transitionMass b D z = exp (-c)) {h : ℕ → ℕ}
    (hh : Tendsto (fun n => (h n : ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D))
    {s : ℝ} (hs : s < z) :
    ∀ᶠ n in atTop, s < twoClassM b n (h n) - log n := by
  let X (n : ℕ) := (n:ℝ)^b⁻¹
  let J (n : ℕ) := ⌊(factor b s)⁻¹ * X n⌋₊
  have hp := factor_pos b s
  have hx : Tendsto X atTop atTop := (tendsto_rpow_atTop (inv_pos.mpr hb)).comp
    tendsto_natCast_atTop_atTop
  have hj : Tendsto (fun n => ((h n + J n : ℕ) : ℝ) / X n)
      atTop (𝓝 (D + (factor b s)⁻¹)) := by
    simpa only [Nat.cast_add, add_div, Function.comp_apply, J, X] using
      hh.add ((tendsto_nat_floor_mul_div_atTop (inv_pos.mpr hp).le).comp hx)
  obtain ⟨_, hm⟩ := approx_index (N := fun n => h n + J n) hc hx (by positivity) hj
  have hl := (hm.const_mul b).sub (error_tendsto (N := id) tendsto_id)
  rw [sub_zero] at hl
  filter_upwards [hl.eventually (lt_mem_nhds (lower_center hb hD hz hs)),
    threshold_eventually s, eventually_gt_atTop (0:ℕ)] with n hn ht hn'
  have hX : 0 < X n := by unfold X; positivity
  let p := qThresh (log n + s) b
  have hp0 : 0 ≤ p := qThresh_nonneg _ _
  have hp1 : p ≤ 1 := qThresh_le_one ht hb1
  have he : (factor b s)⁻¹ * X n * p = n := by
    unfold p; rw [q_identity hb s hn']
    change _ * ((n:ℝ) / X n * _) = _
    field_simp
  have hj0 : (J n : ℝ) ≤ (factor b s)⁻¹ * X n := Nat.floor_le (by positivity)
  have hj1 : (factor b s)⁻¹ * X n < (J n : ℝ)+1 := Nat.lt_floor_add_one _
  have hd : |(↑(0:ℕ):ℝ) + J n*p - n| ≤ 1 := by
    rw [Nat.cast_zero, zero_add, abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hj0 hp0, mul_le_mul_of_nonneg_right hj1.le hp0]
  have hstep := two_class_rounding hb.le hb1 ht 0 n (h n) (J n) hd
  rw [twoClassM_no_prefix hb.le] at hstep
  change s < b * (Mk_val (h n + J n) - log (X n)) - 2 / sqrt ((n:ℝ)+1) at hn
  have hlog : b * log (X n) = log n := by
    unfold X; rw [Real.log_rpow (by positivity), ← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul]
  by_contra! hle
  rw [max_eq_left (by linarith : twoClassM b n (h n) - (log n + s) ≤ 0)] at hstep
  linarith [(le_max_right _ _).trans hstep]

/-- Paper IV, Theorem 1.2(c), critical location for a general converging count ratio.
No quantitative convergence rate for the unweighted sequence is assumed. -/
theorem critical_two_class_transition {b D c z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hc : Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c))
    (hz : transitionMass b D z = exp (-c)) {h : ℕ → ℕ}
    (hh : Tendsto (fun n => (h n : ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D)) :
    Tendsto (fun n => twoClassM b n (h n) - log n) atTop (𝓝 z) :=
  tendsto_order.mpr ⟨fun _ hs => critical_lower hb hb1 hD hc hz hh hs,
    fun _ hs => critical_upper hb hb1 hD hc hz hh hs⟩

theorem critical_transition_exists {b D : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D) :
    ∃ c ∈ Icc (-eulerMascheroniConstant) 0, ∃ z : ℝ,
      Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c) ∧
      transitionMass b D z = exp (-c) ∧ max c (b * (log D + c)) < z ∧
      ∀ h : ℕ → ℕ, Tendsto (fun n => (h n : ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 D) →
        Tendsto (fun n => twoClassM b n (h n) - log n) atTop (𝓝 z) := by
  obtain ⟨c, hcb, hc⟩ := exists_Mk_val_limit
  obtain ⟨z, hz, _⟩ := critical_root_exists_unique hb hD c
  exact ⟨c, hcb, z, hc, hz, critical_root_strict hb hD hz,
    fun _ hh => critical_two_class_transition hb hb1 hD hc hz hh⟩

end MaynardTaoAnalytic
