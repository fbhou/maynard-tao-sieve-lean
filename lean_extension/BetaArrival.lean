module

public import BetaReciprocal

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The weighted square at one arrival configuration.  The input e may
be merely integrable with the indicated weighted energy. -/
variable {s a : ℝ}

lemma price_square (hs : 0 ≤ s) {x : ℝ} (hx : 0 < x) (z u : ℝ) :
    2*z*(u/x) ≤ price s x*u^2/x + z^2*row s x := by
  have hw := price_pos hs x
  rw [row]
  field_simp
  linarith only [sq_nonneg (price s x*u-z)]

theorem arrival (e : ℝ → ℝ) (ha : 0 < a) (hs : a ≤ s)
    (hi : IntegrableOn (fun x => e x/x) (Icc a s))
    (hq : IntegrableOn (fun x => price s x*e x^2/x) (Icc a s)) :
    (∫ x in Icc a s,e x/x)^2 ≤ ∫ x in Icc a s,price s x*e x^2/x := by
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mp (row_int
    (ha.le.trans hs) ha (ha.trans_le hs))
  have hv := reciprocal_budget ha hs
  rw [intervalIntegral.integral_of_le hs,←integral_Icc_eq_integral_Ioc] at hv
  let z := ∫ x in Icc a s,e x/x
  have h := setIntegral_mono_on (hi.integrable.const_mul (2*z))
    (hq.integrable.add (hr.integrable.const_mul (z^2))) measurableSet_Icc
    (fun x hx => price_square (ha.le.trans hs) (ha.trans_le hx.1) z (e x))
  simp only [Pi.add_apply] at h
  rw [integral_const_mul,integral_add hq (hr.integrable.const_mul _),integral_const_mul] at h
  have hh := mul_le_mul_of_nonneg_left hv (sq_nonneg z)
  change 2*z*z ≤ _ at h
  change z^2 ≤ _
  linarith only [hh,h]

lemma cutoff_weight : 3/4*(2*π^2)^((1:ℝ)/3) * cut^((2:ℝ)/3) < 52/1000 := by
  rw [Real.rpow_def_of_pos cut_pos,cut,Real.log_exp,
      show -(11/2:ℝ)*(2/3) = -(11/3) by norm_num]
  exact small_weight

section Fields
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped RealInnerProductSpace

/-- Pull-through inequality before integration. The residual is a_x P U,
and L=x a_x U. -/
theorem mixed_sign (P : E →L[ℝ] E) (hp : ∀ x,0 ≤ ⟪P x,x⟫)
    (x : ℝ) (hx : 0 < x) (u h r : E) (he : P u + x • u = h+r) :
    let L := x • u
    ⟪L-h,L⟫ ≤ ⟪r,L⟫ ∧ ⟪L-h,h⟫ + ‖L-h‖^2 ≤ ⟪r,L⟫ ∧ ‖L‖ ≤ ‖h‖+‖r‖ := by
  intro L
  have hv : P u + L = h+r := he
  have hh : L-h = r-P u := by rw [sub_eq_sub_iff_add_eq_add,add_comm L,hv,add_comm h]
  have hu : ⟪L-h,L⟫ ≤ ⟪r,L⟫ := by
    rw [hh,inner_sub_left]
    exact sub_le_self _ (by rw [show L=x • u by rfl,real_inner_smul_right];exact mul_nonneg hx.le (hp u))
  have hq : ⟪L-h,L-h⟫ = ⟪L-h,L⟫-⟪L-h,h⟫ := inner_sub_right _ _ _
  rw [real_inner_self_eq_norm_sq] at hq
  refine ⟨hu,by linarith only [hq,hu],?_⟩
  rw [inner_sub_left,real_inner_self_eq_norm_sq] at hu
  rcases (norm_nonneg L).eq_or_lt with h0|h0
  · rw [←h0];positivity
  apply le_of_mul_le_mul_right _ h0
  linarith only [hu,(le_abs_self _).trans (abs_real_inner_le_norm h L),
    (le_abs_self _).trans (abs_real_inner_le_norm r L)]
end Fields

end
end XorOpenProblems.Coefficient
