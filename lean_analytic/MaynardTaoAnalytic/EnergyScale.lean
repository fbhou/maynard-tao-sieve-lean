module

public import MaynardTaoAnalytic.ImplicitRate

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Quantitative energy shares and root estimates on bounded weight
intervals, with all large-dimension thresholds uniform in the list. -/
open Finset Topology
variable {n : ℕ} {a B t : ℝ} {u : Fin (n+1) → ℝ}

def sizeLog (n : ℕ) := log (↑(n+1:ℕ):ℝ)

lemma sizeLog_top : Tendsto sizeLog atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1))

def root (u : Fin (n+1) → ℝ) (t : ℝ) := (∑ i,exp (-t/u i)) = exp (-sieveConstant)

def target (u : Fin (n+1) → ℝ) (t : ℝ) (i : Fin (n+1)) :=
  let b := fun j : Fin (n+1) => exp (sieveConstant-t/u j)/u j
  b i/(∑ j,b j)

lemma root_range (ha : 0 < a) (hl : ∀ i,a ≤ u i) (hu : ∀ i,u i ≤ 1)
    (hr : root u t) (hL : 2 ≤ sizeLog n) :
    a/2 * sizeLog n ≤ t ∧ t ≤ sizeLog n := by
  let N := ((n+1:ℕ):ℝ)
  have hN : 0 < N := by unfold N;positivity
  have he : exp (sizeLog n) = N := exp_log hN
  have ht (x : ℝ) : (∑ _ : Fin (n+1), exp (x-sizeLog n)) = exp x := by
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,exp_sub,he]
    exact mul_div_cancel₀ _ hN.ne'
  have hs : StrictAnti (fun y : ℝ => ∑ i, exp (-y/u i)) := by
    intro x y hxy
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hxy) (ha.trans_le (hl i)))
  refine ⟨hs.le_iff_ge.mp ?_,hs.le_iff_ge.mp ?_⟩
  · rw [hr]
    refine le_trans (b:=exp 1) (exp_le_exp.mpr ?_) ?_
    · linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds]
    rw [← ht 1]
    apply sum_le_sum
    intro i _
    rw [exp_le_exp,le_div_iff₀ (ha.trans_le (hl i))]
    linarith [mul_le_mul_of_nonpos_left (hl i) (show 1-sizeLog n ≤ 0 by linarith),
      mul_le_mul_of_nonneg_left hL ha.le]
  · rw [hr]
    refine le_trans (b:=exp 0) ?_ (exp_le_exp.mpr (neg_nonneg.mpr sieveConstant_spec.1.2))
    rw [← ht 0]
    apply sum_le_sum
    intro i _
    rw [exp_le_exp,div_le_iff₀ (ha.trans_le (hl i))]
    nlinarith [hu i]

lemma scaled_root (hB : 0 < B) (hr : root u t) :
    root (B⁻¹ • u) (t/B) := by
  unfold root
  refine Eq.trans (sum_congr rfl fun i _ => ?_) hr
  rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,← neg_div,div_div_div_cancel_right₀ hB.ne']

lemma target_scale (hB : 0 < B) (u : Fin (n+1) → ℝ) (t : ℝ) (i : Fin (n+1)) :
    target (B⁻¹ • u) (t/B) i = target u t i := by
  have he (j) : exp (sieveConstant - t/B/(B⁻¹ • u) j)/(B⁻¹ • u) j =
      B * (exp (sieveConstant-t/u j)/u j) := by
    rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_div_div_cancel_right₀ hB.ne',
      div_div_eq_mul_div];ring
  unfold target
  simp_rw [he]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hB.ne']

lemma rescaled_operator (B : ℝ) (u : Fin (n+1) → ℝ) :
    A_u (B⁻¹ • u) = B⁻¹ • A_u u := by
  simp only [A_u,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

lemma scaled_energy (B : ℝ) (u : Fin (n+1) → ℝ) (f : L2Simplex (n+1)) :
    ⟪f,A_u (B⁻¹ • u) f⟫ = ⟪f,A_u u f⟫/B := by
  rw [rescaled_operator,smul_apply,inner_smul_right,inv_mul_eq_div]

lemma scaled_interval (hB : 0 < B) (hl : ∀ i,a ≤ u i) (hu : ∀ i,u i ≤ B) :
    (∀ i,a/B ≤ (B⁻¹ • u) i) ∧ (∀ i,(B⁻¹ • u) i ≤ 1) := by
  constructor
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hl i) hB.le
  · intro i
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,div_le_one hB]
    exact hu i

lemma range_eventually (ha : 0 < a) {P : ℝ → Prop} (hP : ∀ᶠ t in atTop,P t) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ 1) →
      ∀ {t},root u t → P t := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hP
  filter_upwards [sizeLog_top.eventually (eventually_ge_atTop 2),
    (sizeLog_top.const_mul_atTop (by positivity : 0 < a/2)).eventually
      (eventually_ge_atTop A)] with n hn h
  intro u hl hu t hr
  exact hA t (h.trans (root_range ha hl hu hr hn).1)

lemma energy_box (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ 1) →
      ∀ {t},root u t → energyError t ≤ (12800000/a) * remainder (sizeLog n) := by
  filter_upwards [range_eventually ha energy_error_rate,
    sizeLog_top.eventually (eventually_ge_atTop 2)] with n h hn
  intro u hl hu t hr
  obtain ⟨h₁,h₂⟩ := root_range ha hl hu hr hn
  have hx : 0 < sizeLog n := by linarith
  have ht : 0 < t := (show 0 < a/2*sizeLog n by positivity).trans_le h₁
  refine (h hl hu hr).trans ?_
  have he : log t/t ≤ log (sizeLog n)/(a/2*sizeLog n) :=
    div_le_div₀ (log_nonneg (by linarith)) (log_le_log ht h₂) (by positivity) h₁
  unfold remainder
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6400000)).trans_eq ?_
  field_simp;ring

end
end MaynardTaoAnalytic.Rates
