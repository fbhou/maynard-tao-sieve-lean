module

public import MaynardTaoAnalytic.DeficitProfile
public import MaynardTaoAnalytic.FiberComparison
public import MaynardTaoAnalytic.SlackControl

@[expose] public section

/-! Pass from the local reciprocal estimates to a strict defect in the
unweighted Rayleigh quotient. -/
namespace MaynardTaoAnalytic.Deficit

open Finset Set MeasureTheory Real
open scoped Classical RealInnerProductSpace
noncomputable section

variable {n : ℕ} {a : ℝ}

def spare (x : Fin n → ℝ) := 1 - ∑ j, x j
def weight (a : ℝ) (i : Fin n) (x : Fin n → ℝ) :=
  let s := spare x
  x i + a*s - step*((x i+s) *
    (score a (Y a s x i) (V a s x i) (P s x i) (frac s (x i)) (quant a s (x i)) - margin*a))

lemma weight_measurable (a : ℝ) (i : Fin n) : Measurable (weight a i) := by
  have hd (j : Fin n) : Measurable fun x => dropCoord x i j := by
    by_cases h : j = i
    · simp [dropCoord,h]
    · simp only [dropCoord,Function.update_of_ne h]
      exact measurable_pi_apply j
  have hs : Measurable (spare (n := n)) := by unfold spare; fun_prop
  have h₁ : Measurable (fun x => Y a (spare x) x i) := by
    unfold Y meanY avg quant
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => ?_)
    exact (hd j).div ((hd j).add (measurable_const.mul (hs.add (measurable_pi_apply i))))
  have h₂ : Measurable (fun x => V a (spare x) x i) := by
    unfold V meanV avg
    refine measurable_const.mul (Finset.measurable_fun_sum _ fun j _ => ?_)
    have h := (hd j).div ((hd j).add (measurable_const (a := a) |>.mul (hs.add (measurable_pi_apply i))))
    exact h.mul (measurable_const.sub h)
  have h₃ : Measurable (fun x => P (spare x) x i) := by
    unfold P loadSq
    exact Finset.measurable_fun_sum _ fun j _ =>
      ((hd j).div ((hd j).add (hs.add (measurable_pi_apply i)))).pow_const _
  unfold weight
  dsimp only
  unfold score mainTerm auxTerm curve gate bump frac quant
  fun_prop

lemma weight_bounds (ha : 0 < a) (ha1 : a ≤ 1) (han : a*n = 1)
    (i : Fin n) (x : Fin n → ℝ) (hx : x ∈ simplex n) :
    0 ≤ weight a i x ∧ weight a i x ≤ 2 := by
  have hs : 0 ≤ spare x := sub_nonneg.mpr hx.2
  have h := (perturbed_bounds ha ha1 hs (hx.1 i)
    (y_bounds ha han hs hx.1 i) (v_bounds ha han hs hx.1 i) (p_nn (spare x) x i)).2.2.2
  have hxi : x i + a*spare x ≤ 1 := by
    have h' := single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)
    unfold spare; nlinarith [hx.2]
  exact ⟨le_trans (by have := hx.1 i; positivity) h.1, h.2.trans (by linarith)⟩

lemma weight_total (ha : 0 < a) (ha1 : a ≤ 1) (han : a*n = 1)
    {x : Fin n → ℝ} (hx : x ∈ simplex n) :
    ∑ i, weight a i x ≤ 1 + 10*step*a - step*margin*spare x := by
  have hs : 0 ≤ spare x := sub_nonneg.mpr hx.2
  have hsum : ∑ i, x i = 1-spare x := by unfold spare; ring
  have h := mul_le_mul_of_nonneg_left (score_gain ha ha1 han hs hsum hx.1) step_pos.le
  simp only [weight, sum_sub_distrib, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  linarith only [h,hsum,congrArg (fun t => t*spare x) han]

lemma restrict_weight (ha : 0 < a) (ha1 : a < 1) (han : a*(↑(n+1:ℕ):ℝ) = 1)
    (i : Fin (n+1)) (y : Fin n → ℝ) (hy : y ∈ simplex n)
    (hL : 0 < 1-∑ j, y j) :
    let L := 1 - ∑ j, y j
    let w := fun t => weight a i (i.insertNth t y)
    ContinuousOn w (Icc 0 L) ∧ (∀ t ∈ Icc 0 L, 0 < w t) ∧
      (∫ t in Icc 0 L, (w t)⁻¹) ≤ log (1/a)/(1-a) := by
  intro L w
  let z : Fin (n+1) → ℝ := i.insertNth 0 y
  have hz (j) : 0 ≤ z j := by
    refine i.succAboveCases ?_ ?_ j
    · simp [z]
    · intro k; simpa [z] using hy.1 k
  let A := meanY a L z
  let B := meanV a L z
  let Q := loadSq L z
  have hA : 0 ≤ A ∧ A ≤ 1 := avg_bounds ha han fun j => quant_bounds ha hL.le (hz j)
  have hB : 0 ≤ B ∧ B ≤ 1 := avg_bounds ha han fun j => curve_bounds (quant_bounds ha hL.le (hz j))
  have hQ : 0 ≤ Q := by unfold Q loadSq; positivity
  have he : w = profile a L A B Q := by
    ext t
    let x : Fin (n+1) → ℝ := i.insertNth t y
    have hxi : x i = t := Fin.insertNth_apply_same _ _ _
    have hs : spare x = L-t := by
      unfold spare L; rw [Fin.sum_univ_succAbove _ i, hxi]
      simp only [x, Fin.insertNth_apply_succAbove]; ring
    have hd : dropCoord x i = z := by
      ext j; refine i.succAboveCases ?_ ?_ j
      · simp [dropCoord,z]
      · intro k; simp [dropCoord,x,z,Fin.succAbove_ne]
    change weight a i x = _
    simp only [weight, Y,V,P,hs,hxi,hd,sub_add_cancel,add_sub_cancel, frac,quant,profile,A,B,Q]
  rw [he]
  exact ⟨profile_cont ha hL A B Q, fun _ ht =>
    (profile_control ha ha1.le hL ht hA hB hQ).1, profile_integral ha ha1 hL hA hB hQ⟩

private lemma square_integral (f : L2Simplex n) :
    (∫ x in simplex n, (f x)^2) = ‖f‖^2 := by
  rw [← L2Simplex.I_func_eq_norm_sq, I_func, ← integral_indicator (simplex_measurableSet _)]
  congr 1; ext x; by_cases h : x ∈ simplex n <;> simp [onSimplex,h]

private lemma slack_integrable (f : L2Simplex n) :
    IntegrableOn (fun x => spare x*(f x)^2) (simplex n) volume := by
  refine weighted_integrable f (by unfold spare; fun_prop) (fun x hx => ?_)
  unfold spare
  exact ⟨sub_nonneg.mpr hx.2, by linarith [sum_nonneg (s := Finset.univ) fun j _ => hx.1 j]⟩

theorem defect_bound (ha : 0 < a) (ha1 : a < 1) (han : a*(↑(n+1:ℕ):ℝ) = 1)
    (f : L2Simplex (n+1)) :
    ⟪f,A_u (fun _ => 1) f⟫ ≤
      log (1/a)/(1-a) * ((1+10*step*a)*‖f‖^2 - step*margin*slackMass f) := by
  have hc := div_nonneg (log_nonneg ((one_le_div ha).mpr ha1.le)) (sub_nonneg.mpr ha1.le)
  have h (i : Fin (n+1)) := general_fiber_bound i (weight_measurable a i)
    (weight_bounds ha ha1.le han i) (restrict_weight ha ha1 han i) f
  have hi (i : Fin (n+1)) (_ : i ∈ Finset.univ) :=
    (weighted_integrable f (weight_measurable a i) (weight_bounds ha ha1.le han i)).integrable
  rw [inner_A_u_self]
  simp only [one_mul]
  refine (sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, ← integral_finsetSum _ hi]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := (sq_integrable f).const_mul (1+10*step*a)
  have ht := (slack_integrable f).const_mul (step*margin)
  refine (integral_mono_ae (integrable_finsetSum _ hi) (hs.sub ht) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (simplex_measurableSet _)] with x hx
    rw [← Finset.sum_mul, Pi.sub_apply]
    simpa only [sub_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right (weight_total ha ha1.le han hx) (sq_nonneg (f x))
  · rw [integral_sub' hs ht, integral_const_mul, integral_const_mul, square_integral]
    rfl

theorem double_slack_bound (ha : 0 < a) (ha2 : 2*a < 1)
    (han : a*(↑(n+1:ℕ):ℝ) = 1) (f : L2Simplex (n+1)) :
    ⟪f,A_u (fun _ => 1) f⟫ ≤ log (1/(2*a))/(1-2*a) * (‖f‖^2 + slackMass f) := by
  have h2a : 0 < 2*a := by positivity
  have h (i : Fin (n+1)) : J_func i f ≤ log (1/(2*a))/(1-2*a) *
      (coordMass f i + 2*a*slackMass f) := by
    refine (fiber_weighted_cs_bound i h2a ha2 f).trans_eq ?_
    congr 1
    unfold coordMass slackMass
    simp_rw [add_mul, mul_assoc (2*a)]
    have hcoord := weighted_integrable f (W := fun x => x i) (by fun_prop) (fun x hx =>
      ⟨hx.1 i, le_trans (simplex_subset_unitCube _ hx i trivial).2 (by norm_num)⟩)
    have hsl := slack_integrable f
    unfold spare at hsl
    rw [integral_add (hsl.const_mul (2*a)) hcoord, integral_const_mul, add_comm]
  rw [inner_A_u_self]
  simp only [one_mul]
  refine (sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by congr 1; linarith [coord_add_slack f,congrArg (fun t => t*slackMass f) han])

end
end MaynardTaoAnalytic.Deficit
