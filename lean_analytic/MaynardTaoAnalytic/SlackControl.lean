module

public import MaynardTaoAnalytic.AdaptiveRounding

@[expose] public section

/-! Paper IV. Keep the slack term in the fiber inequality. A large
Rayleigh quotient forces small expected slack. This removes a factor T
from the cost of inserting a coordinate at threshold T. -/
namespace MaynardTaoAnalytic
open Real Set Filter MeasureTheory Finset
open scoped Classical RealInnerProductSpace

variable {k : ℕ}

noncomputable def coordMass (f : L2Simplex k) (i : Fin k) : ℝ :=
  ∫ x in simplex k, x i * (f x)^2

noncomputable def slackMass (f : L2Simplex k) : ℝ :=
  ∫ x in simplex k, (1-∑ j, x j) * (f x)^2

lemma coordMass_nonneg (f : L2Simplex k) (i : Fin k) : 0 ≤ coordMass f i :=
  setIntegral_nonneg (simplex_measurableSet k) fun _ hx => mul_nonneg (hx.1 i) (sq_nonneg _)

lemma slackMass_nonneg (f : L2Simplex k) : 0 ≤ slackMass f :=
  setIntegral_nonneg (simplex_measurableSet k) fun _ hx =>
    mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg _)

private lemma square_int (f : L2Simplex k) : IntegrableOn (fun x => (f x)^2) (simplex k) volume := by
  rw [← integrable_indicator_iff (simplex_measurableSet _)]
  convert L2Simplex.integrable_sq_onSimplex f using 1
  ext x; by_cases h : x ∈ simplex k <;> simp [onSimplex,h]

private lemma coord_int (f : L2Simplex k) (i : Fin k) :
    IntegrableOn (fun x => x i * (f x)^2) (simplex k) volume := by
  have h := square_int f
  refine h.mono' ((measurable_pi_apply i).aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet k)] with x hx
  have hi := simplex_subset_unitCube _ hx i trivial
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hi.1, abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_left (sq_nonneg _) hi.2

private lemma slack_int (f : L2Simplex k) :
    IntegrableOn (fun x => (1-∑ j, x j) * (f x)^2) (simplex k) volume := by
  simp_rw [sub_mul, one_mul, Finset.sum_mul]
  exact (square_int f).sub (integrable_finsetSum _ fun i _ => coord_int f i)

theorem coord_add_slack (f : L2Simplex k) : ∑ i, coordMass f i + slackMass f = ‖f‖^2 := by
  unfold coordMass slackMass
  have h := fun i (_ : i ∈ (univ : Finset (Fin k))) => (coord_int f i).integrable
  rw [← integral_finsetSum _ h, ← integral_add (integrable_finsetSum _ h) (slack_int f)]
  rw [← L2Simplex.I_func_eq_norm_sq]
  unfold I_func onSimplex
  rw [← integral_indicator (simplex_measurableSet _)]
  congr 1; ext x
  by_cases hx : x ∈ simplex k
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, ← Finset.sum_mul]; ring
  · simp [hx]

lemma coordMass_le (f : L2Simplex k) (i : Fin k) : coordMass f i ≤ ‖f‖^2 := by
  have h := Finset.single_le_sum (s := univ) (fun j _ => coordMass_nonneg f j) (mem_univ i)
  linarith [coord_add_slack f, slackMass_nonneg f]

lemma fiber_cost {x T : ℝ} (hx : 0 ≤ x) (ht : x < T)
    (f : L2Simplex (k+1)) (i : Fin (k+1)) :
    x * J_func i f ≤ T * (coordMass f i + exp 1 * weightMass T x * slackMass f) := by
  have ht0 := hx.trans_lt ht
  rcases hx.eq_or_lt with rfl | h
  · simp only [zero_mul, weightMass, lt_irrefl, ↓reduceIte, mul_zero, add_zero]
    exact mul_nonneg ht0.le (coordMass_nonneg f _)
  let p := exp (1-T/x)
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := exp_lt_one_iff.mpr (sub_neg.mpr ((one_lt_div h).mpr ht))
  have hp : p = exp 1 * weightMass T x := by
    rw [weightMass, ite_eq_left h, ← exp_add, neg_div, ← sub_eq_add_neg]
  have hcoeff : x * (log (1/p)/(1-p)) ≤ T := by
    have he : T/x ≤ exp (T/x-1) := by linarith [add_one_le_exp (T/x-1)]
    have htp : T*p ≤ x := by
      rw [show p = (exp (T/x-1))⁻¹ by rw [← exp_neg, neg_sub],
        ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      rw [div_le_iff₀ h] at he
      linarith
    rw [one_div, log_inv, show log p = 1-T/x from log_exp _, ← mul_div_assoc,
      div_le_iff₀ (by linarith)]
    rw [neg_sub, mul_sub, mul_div_cancel₀ _ h.ne']
    linarith
  have hcs := fiber_weighted_cs_bound i hp0 hp1 f
  have heq : (∫ y in simplex (k+1), (p*(1-∑ j, y j)+y i)*(f y)^2) =
      coordMass f i + p*slackMass f := by
    unfold coordMass slackMass
    simp_rw [add_mul, mul_assoc]
    rw [integral_add ((slack_int f).const_mul p) (coord_int f i), integral_const_mul, add_comm]
  rw [heq] at hcs
  rw [← hp]
  refine (mul_le_mul_of_nonneg_left hcs h.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcoeff
    (add_nonneg (coordMass_nonneg f i) (mul_nonneg hp0.le (slackMass_nonneg f)))

theorem slack_upper {T : ℝ} (ht : 2 ≤ T) {u : Fin (k+1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hm : ∑ i, weightMass (T+1) (u i) ≤ 100)
    (f : L2Simplex (k+1)) :
    ⟪f,A_u u f⟫ ≤ (T+9)*(‖f‖^2 - slackMass f/2) := by
  have hs (i) : exp 1 * weightMass (T+9) (u i) ≤ exp (-7) * weightMass (T+1) (u i) := by
    unfold weightMass; split_ifs with h
    · rw [← exp_add, ← exp_add, exp_le_exp]
      field_simp; linarith [hu1 i]
    · simp
  have hsum : ∑ i, exp 1 * weightMass (T+9) (u i) ≤ 1/2 := by
    refine (sum_le_sum (s := univ) (fun i _ => hs i)).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
    rw [exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos _)]
    have he : (5/2:ℝ)^7 ≤ exp 7 := by
      rw [show (7:ℝ) = (7:ℕ)*1 by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
    linarith
  rw [inner_A_u_self]
  refine (sum_le_sum (s := univ) (fun i _ =>
    fiber_cost (hu i) (by linarith [hu1 i] : u i < T+9) f i)).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ T+9)
  linarith [coord_add_slack f, mul_le_mul_of_nonneg_right hsum (slackMass_nonneg f)]

theorem slack_near_threshold {T : ℝ} (ht : 2 ≤ T) {u : Fin (k+1) → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hm : ∑ i, weightMass (T+1) (u i) ≤ 100)
    (f : L2Simplex (k+1)) (hf : T*‖f‖^2 ≤ ⟪f,A_u u f⟫) :
    T * slackMass f ≤ 18 * ‖f‖^2 := by
  linarith [slack_upper ht hu hu1 hm f, slackMass_nonneg f]


lemma slicing_loss {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (f : L2Simplex (k+1)) :
    ∑ i, u i * J_func i.castSucc f ≤ M_var_any u * (‖f‖^2 - coordMass f (Fin.last k)) := by
  cases k with
  | zero => simp [M_var_any]
  | succ k => exact (L2_last_slicing_with_moment hu f).1

/-- Uniform cost of one extra coordinate. The total exponential mass is
evaluated at T+1 and includes the new coordinate. -/
theorem slack_excess_step {T b : ℝ} (hT : 2 ≤ T) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hm : (∑ i, weightMass (T+1) (u i)) + weightMass (T+1) b ≤ 100) :
    max 0 (M_var_any (Fin.snoc u b)-T) ≤
      max 0 (M_var_any u-T) + 54*weightMass T b := by
  let v := Fin.snoc (α := fun _ => ℝ) u b
  let A := max (M_var_any u) T
  have hA : M_var_any u ≤ A := le_max_left _ _
  have hAT : T ≤ A := le_max_right _ _
  have hp := weightMass_nonneg T b
  have hv : ∀ i, 0 ≤ v i := Fin.lastCases (by simpa [v] using hb) (fun i => by simpa [v] using hu i)
  have hv1 : ∀ i, v i ≤ 1 := Fin.lastCases (by simpa [v] using hb1) (fun i => by simpa [v] using hu1 i)
  have hmv : ∑ i, weightMass (T+1) (v i) ≤ 100 := by
    rw [Fin.sum_univ_castSucc]; simpa only [v, Fin.snoc_castSucc, Fin.snoc_last] using hm
  have hbound : M_var v ≤ A + 54*weightMass T b := by
    refine M_var_le_of_bound hv (by linarith) fun f => ?_
    by_cases hq : T*‖f‖^2 ≤ ⟪f,A_u v f⟫
    · have hslack := slack_near_threshold hT hv hv1 hmv f hq
      have hcoord := (slicing_loss hu f).trans
        (mul_le_mul_of_nonneg_right hA (sub_nonneg.mpr (coordMass_le f (Fin.last k))))
      have hlast := fiber_cost hb (by linarith : b < T) f (Fin.last k)
      have he : exp 1 * (T*slackMass f) ≤ 3 * (18*‖f‖^2) :=
        mul_le_mul (by linarith [Real.exp_one_lt_d9]) hslack
          (mul_nonneg (by linarith) (slackMass_nonneg f)) (by norm_num)
      rw [inner_A_u_self, Fin.sum_univ_castSucc]
      simp only [v, Fin.snoc_castSucc, Fin.snoc_last]
      linarith [mul_le_mul_of_nonneg_right he hp,
        mul_le_mul_of_nonneg_right hAT (coordMass_nonneg f (Fin.last k))]
    · exact (lt_of_not_ge hq).le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hh : max 0 (M_var_any u-T) = A-T := by
    unfold A; rw [← max_sub_sub_right, sub_self, max_comm]
  rw [hh]
  change max 0 (M_var v-T) ≤ _
  exact max_le (by linarith) (by linarith)

end MaynardTaoAnalytic
