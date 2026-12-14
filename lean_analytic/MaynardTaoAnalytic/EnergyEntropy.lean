module

public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

/-! Relative entropy of energy marginals, with a finite error in terms of the
unweighted sequence. No positive lower cutoff is imposed on the weights. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Set Finset
open scoped Classical RealInnerProductSpace

noncomputable def roundingExcess (t : ℝ) : ℝ :=
  let N := ⌊exp (t-sieveConstant)⌋₊
  max 0 (Mk_val N - t) + 2 / sqrt ((N:ℝ)+1)

noncomputable def energyError (t : ℝ) := exp (-t/4) + 3 * roundingExcess (t/3)

theorem energyError_tendsto : Tendsto energyError atTop (𝓝 0) := by
  have h₁ : Tendsto (fun t : ℝ => exp (-t/4)) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def, id_eq] using tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))
  have h₂ : Tendsto roundingExcess atTop (𝓝 0) := rounded_excess_tendsto
  unfold energyError
  simpa only [Function.comp_def, id_eq, mul_zero, add_zero] using h₁.add
    ((h₂.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 3))).const_mul 3)

private lemma entropy_tilt {t x p J : ℝ} (ht : 256 ≤ t) (hx : 0 < x) (hx1 : x ≤ 1)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hJ : 0 ≤ J) (hz : p = 0 → J = 0) :
    let a := exp (sieveConstant - t/x)
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 3 ∧
      weightMass t v = exp (-sieveConstant) * (sqrt p * sqrt a) ∧
      (x^2*J/t)*log (p/a) ≤ 2*(v*J-x*J) := by
  intro a
  rcases hp.eq_or_lt with he|hp'
  · refine ⟨0, le_rfl, by norm_num, ?_, ?_⟩
    · simp [weightMass, ← he]
    · simp [hz he.symm]
  have ht0 : 0 < t := by linarith
  have ha : 0 < a := exp_pos _
  let z := log (p/a)/2
  let d := t/x-z
  have hd : t/3 ≤ d := by
    have hc : -1 ≤ sieveConstant := by
      linarith [sieveConstant_spec.1.1, eulerMascheroniConstant_lt_two_thirds]
    have htx : t ≤ t/x := (le_div_iff₀ hx).mpr (mul_le_of_le_one_right ht0.le hx1)
    have hl : log p ≤ 0 := log_nonpos hp hp1
    unfold d z a
    rw [log_div hp'.ne' (exp_pos _).ne', log_exp]
    linarith
  have hd0 : 0 < d := by linarith
  have hv := div_pos ht0 hd0
  refine ⟨t/d, hv.le, (div_le_iff₀ hd0).mpr (by linarith), ?_, ?_⟩
  · rw [weightMass, ite_eq_left hv]
    have he : -t / (t/d) = -d := by field_simp
    rw [he]
    apply (Real.log_injOn_pos (exp_pos _) (show 0 < exp (-sieveConstant)*(sqrt p*sqrt a) by positivity))
    rw [log_exp, log_mul (exp_pos _).ne' (by positivity), log_exp,
      log_mul (by positivity) (by positivity), log_sqrt hp, log_sqrt ha.le]
    unfold d z a; rw [log_div hp'.ne' (exp_pos _).ne', log_exp]; ring
  · have he : t/d - x - x^2/t*z = x^2*z^2/(t*d) := by
      field_simp
      unfold d; field_simp; ring
    have h := mul_le_mul_of_nonneg_right
      (show 0 ≤ t/d - x - x^2/t*z by rw [he]; positivity) hJ
    unfold z at h
    ring_nf at h ⊢
    linarith

/-- Hellinger comparison for two finite probability distributions. The convention
log 0 = 0 is harmless since the logarithm is multiplied by its numerator. -/
theorem entropy_l1_sq_le {k : ℕ} {p q : Fin k → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hp1 : ∑ i, p i = 1) (hq1 : ∑ i, q i = 1) :
    (∑ i, |p i - q i|)^2 ≤ 4 * ∑ i, p i * log (p i/q i) := by
  have hpoint (i) : (sqrt (p i) - sqrt (q i))^2 ≤ p i*log (p i/q i) - p i + q i := by
    rcases (hp i).eq_or_lt with he|hi
    · simp [← he, Real.sq_sqrt (hq i).le]
    have hl := log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr (hq i)) (sqrt_pos.mpr hi))
    rw [log_div (sqrt_pos.mpr (hq i)).ne' (sqrt_pos.mpr hi).ne', log_sqrt (hq i).le, log_sqrt hi.le] at hl
    have h := mul_le_mul_of_nonneg_left hl hi.le
    have he : p i * (sqrt (q i)/sqrt (p i)) = sqrt (p i)*sqrt (q i) := by
      rw [← mul_div_assoc, div_eq_iff (by positivity)]
      nlinarith [congrArg (fun z => z * sqrt (q i)) (Real.sq_sqrt hi.le)]
    rw [mul_sub, mul_sub, he] at h
    rw [log_div hi.ne' (hq i).ne']
    linarith [Real.sq_sqrt hi.le, Real.sq_sqrt (hq i).le]
  have hm (i) : (sqrt (p i)+sqrt (q i))^2 ≤ 2*(p i+q i) := by
    linarith [sq_nonneg (sqrt (p i)-sqrt (q i)), Real.sq_sqrt (hp i), Real.sq_sqrt (hq i).le]
  have he (i) : |p i-q i| = |sqrt (p i)-sqrt (q i)| * (sqrt (p i)+sqrt (q i)) := by
    have h : (sqrt (p i)-sqrt (q i)) * (sqrt (p i)+sqrt (q i)) = p i-q i := by
      linarith [Real.sq_sqrt (hp i), Real.sq_sqrt (hq i).le]
    simpa only [abs_mul, abs_of_nonneg (add_nonneg (sqrt_nonneg (p i)) (sqrt_nonneg (q i)))] using
      (congrArg abs h).symm
  have h1 := sum_le_sum (s := univ) (fun i _ => hpoint i)
  have h2 := sum_le_sum (s := univ) (fun i _ => hm i)
  rw [sum_add_distrib, sum_sub_distrib, hp1, hq1, sub_add_cancel] at h1
  rw [← Finset.mul_sum, sum_add_distrib, hp1, hq1] at h2
  simp_rw [he]
  refine (sum_mul_sq_le_sq_mul_sq univ (fun i => |sqrt (p i)-sqrt (q i)|)
    (fun i => sqrt (p i)+sqrt (q i))).trans ?_
  simp only [sq_abs]
  rw [mul_comm]
  exact mul_le_mul (h2.trans (by norm_num)) h1 (by positivity) (by norm_num)


/-- Paper IV, relative entropy of the rescaled energy marginals. The finite
error is explicit and tends to zero without a bound on the number of weights. -/
theorem energy_relative_entropy {k : ℕ} {u : Fin (k+1) → ℝ}
    (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1) {t : ℝ} (ht : 256 ≤ t)
    (hm : (∑ i, exp (-t / u i)) = exp (-sieveConstant))
    {F : L2Simplex (k+1)} (hn : ‖F‖ = 1) (hQ : 0 < ⟪F, A_u u F⟫) :
    let ε := M_var u - ⟪F, A_u u F⟫
    let a := fun i => exp (sieveConstant - t/u i)
    let r := fun i => u i ^ 2 * J_func i F / t
    let m := ∑ i, r i
    let p := fun i => r i / m
    0 < m ∧ (∑ i, a i) = 1 ∧ (∑ i, p i) = 1 ∧
      m * (∑ i, p i * log (p i / a i)) ≤ 2 * (ε + energyError t) ∧
      (∑ i, |r i - m * a i|)^2 ≤ 8 * m * (ε + energyError t) := by
  intro ε a r m p
  have ht0 : 0 < t := by linarith
  have ha (i) : 0 < a i := exp_pos _
  have ha1 : ∑ i, a i = 1 := by
    have he (i) : a i = exp sieveConstant * exp (-t/u i) := by
      unfold a; rw [← exp_add, neg_div, sub_eq_add_neg]
    simp_rw [he]
    rw [← Finset.mul_sum, hm, ← exp_add, add_neg_cancel, exp_zero]
  have hj (i : Fin (k+1)) : 0 ≤ J_func i F := by
    unfold J_func; exact MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hr (i) : 0 ≤ r i := div_nonneg (mul_nonneg (sq_nonneg _) (hj i)) ht0.le
  have hz (i) (h : r i = 0) : J_func i F = 0 :=
    (mul_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right ht0.ne')).resolve_left
      (pow_ne_zero 2 (hu i).ne')
  have hpos : 0 < m := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hr i) fun h => ?_
    have h0 := (sum_eq_zero_iff_of_nonneg (s := univ) (fun i _ => hr i)).mp h.symm
    rw [inner_A_u_self, sum_eq_zero (fun i hi => by rw [hz i (h0 i hi), mul_zero])] at hQ
    exact (lt_irrefl 0) hQ
  have hp (i) : 0 ≤ p i := div_nonneg (hr i) hpos.le
  have hp1 : ∑ i, p i = 1 := by
    unfold p; rw [← sum_div]; exact div_self hpos.ne'
  have hpr (i) : m * p i = r i := mul_div_cancel₀ _ hpos.ne'
  have hp_le (i) : p i ≤ 1 := (single_le_sum (fun j _ => hp j) (mem_univ i)).trans_eq hp1
  choose v hv hv3 he hdiff using fun i => entropy_tilt ht (hu i) (hu1 i)
    (hp i) (hp_le i) (hj i) (fun h => hz i (by rw [← hpr, h, mul_zero]))
  have hsum : (∑ i, sqrt (p i) * sqrt (a i)) ≤ 1 := by
    have h := sum_le_sum (s := univ) (fun i _ =>
      show sqrt (p i)*sqrt (a i) ≤ (p i+a i)/2 by
        linarith [sq_nonneg (sqrt (p i)-sqrt (a i)), Real.sq_sqrt (hp i), Real.sq_sqrt (ha i).le])
    rw [← sum_div, sum_add_distrib, hp1, ha1] at h
    linarith
  have hmass : (∑ i, weightMass (t/3) ((1/3:ℝ) * v i)) ≤ exp (-sieveConstant) := by
    have hsc (i) : weightMass (t/3) ((1/3:ℝ) * v i) = weightMass t (v i) := by
      rcases (hv i).eq_or_lt with h|h
      · simp [← h, weightMass]
      · rw [weightMass, weightMass, ite_eq_left (by positivity : 0 < (1/3:ℝ)*v i), ite_eq_left h]
        congr 1; field_simp
    simp_rw [hsc, he]
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (exp_pos _).le hsum
  have hup : M_var v - t ≤ 3 * roundingExcess (t/3) := by
    have h := implicit_upper_of_le (u := (1/3:ℝ) • v) (T := t/3) (c := sieveConstant)
      (fun i => mul_nonneg (by norm_num) (hv i))
      (fun i => by rw [Pi.smul_apply, smul_eq_mul]; linarith [hv3 i]) (by positivity) hmass
    rw [M_var_any_smul (by norm_num : (0:ℝ) ≤ 1/3)] at h
    change 1/3 * M_var v - t/3 ≤ roundingExcess (t/3) at h
    linarith
  have hlo : t - exp (-t/4) ≤ M_var u := (implicit_two_sided hu hu1 ht hm).1
  have hbound : m * (∑ i, p i * log (p i / a i)) ≤ 2 * (ε + energyError t) := by
    rw [Finset.mul_sum]
    have htest := inner_A_u_le_M_var v F
    rw [hn, one_pow, mul_one, inner_A_u_self] at htest
    calc
      _ ≤ ∑ i, 2*(v i * J_func i F - u i * J_func i F) := by
        refine sum_le_sum fun i _ => ?_
        rw [← mul_assoc, hpr]
        exact hdiff i
      _ ≤ _ := by
        rw [← Finset.mul_sum, sum_sub_distrib, ← inner_A_u_self u]
        unfold ε energyError
        linarith
  refine ⟨hpos, ha1, hp1, hbound, ?_⟩
  have heq (i) : |r i - m * a i| = m * |p i - a i| := by
    rw [← hpr, ← mul_sub, abs_mul, abs_of_pos hpos]
  simp_rw [heq]
  rw [← Finset.mul_sum, mul_pow]
  have h₁ := mul_le_mul_of_nonneg_left (entropy_l1_sq_le hp ha hp1 ha1) (sq_nonneg m)
  have h₂ := mul_le_mul_of_nonneg_left hbound hpos.le
  linarith

end MaynardTaoAnalytic
