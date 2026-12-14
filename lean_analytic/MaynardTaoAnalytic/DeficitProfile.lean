module

public import MaynardTaoAnalytic.DeficitIntegrals
public import MaynardTaoAnalytic.DeficitWeight

@[expose] public section

/-! The corrected weight has no larger reciprocal integral than the
classical affine weight on any nondegenerate simplex fiber. -/
namespace MaynardTaoAnalytic.Deficit
open MeasureTheory Set
open scoped Classical
noncomputable section

variable {a L A B Q : ℝ}

lemma profile_cont (ha : 0 < a) (hL : 0 < L) (A B Q : ℝ) :
    ContinuousOn (profile a L A B Q) (Icc 0 L) := by
  change ContinuousOn (fun x => linearWeight a L x -
    step*(L*(score a A B Q (x/L) (qvar a L x) - margin*a))) _
  have hy := qvar_cont ha hL
  have hw : ContinuousOn (linearWeight a L) (Icc 0 L) := by unfold linearWeight; fun_prop
  unfold score mainTerm curve auxTerm bump
  fun_prop

def upper (a L A B Q x : ℝ) :=
  let t := x/L
  let D := dens a L x
  let g := gate A B / (4+Q) / 100000000
  let h := 1/1000000/(4+Q)/100000000 + margin/2
  a * (D * mainTerm A B (qvar a L x)) +
    g * (a/1000 * D - D*bump t) + h * (D*t^2 - a*D)

lemma upper_point (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L)
    (hA : 0 ≤ A ∧ A ≤ 1) (hB : 0 ≤ B ∧ B ≤ 1) (hQ : 0 ≤ Q)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    (profile a L A B Q x)⁻¹ ≤ (linearWeight a L x)⁻¹ + step * upper a L A B Q x := by
  refine (profile_control ha ha1 hL hx hA hB hQ).2.trans ?_
  change (linearWeight a L x)⁻¹ + step * (L * (score a A B Q (x/L) (qvar a L x) +
    margin/2*((x/L)^2-a)))/(linearWeight a L x)^2 ≤ _
  rw [mul_div_assoc, mul_div_right_comm]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ step_pos.le)
  change dens a L x * _ ≤ _
  have ht : 0 ≤ x/L := div_nonneg hx.1 hL.le
  have hd : 0 ≤ dens a L x := by unfold dens; positivity
  apply le_of_sub_nonneg
  convert (show 0 ≤ dens a L x * (x/L)^3 / (1000000*(4+Q)*100000000) by positivity) using 1
  unfold upper score auxTerm
  field_simp
  ring

lemma upper_cont (ha : 0 < a) (hL : 0 < L) (A B Q : ℝ) :
    ContinuousOn (upper a L A B Q) (Icc 0 L) := by
  have hy := qvar_cont ha hL
  have hd := dens_cont ha hL
  unfold upper mainTerm bump curve
  dsimp only
  fun_prop

lemma upper_integral (ha : 0 < a) (ha1 : a ≤ 1) (hL : 0 < L) (A B : ℝ) (hQ : 0 ≤ Q) :
    (∫ x in Icc 0 L, upper a L A B Q x) ≤ 0 := by
  let D := dens a L
  let c := gate A B / (4+Q) / 100000000
  let e := 1/1000000/(4+Q)/100000000 + margin/2
  have hc : 0 ≤ c := by unfold c gate; positivity
  have he : 0 ≤ e := by have hm := margin_pos; unfold e; positivity
  have hy := qvar_cont ha hL
  have hd : ContinuousOn D (Icc 0 L) := dens_cont ha hL
  have hi : IntegrableOn D (Icc 0 L) volume := hd.integrableOn_Icc
  have h1 : IntegrableOn (fun x => D x*mainTerm A B (qvar a L x)) (Icc 0 L) volume :=
    (show ContinuousOn _ _ by unfold mainTerm curve; fun_prop).integrableOn_Icc
  have h2 : IntegrableOn (fun x => D x*bump (x/L)) (Icc 0 L) volume :=
    (show ContinuousOn _ _ by unfold bump; fun_prop).integrableOn_Icc
  have h3 : IntegrableOn (fun x => D x*(x/L)^2) (Icc 0 L) volume :=
    (show ContinuousOn _ _ by fun_prop).integrableOn_Icc
  have h4 : IntegrableOn (fun x => a/1000 * D x - D x*bump (x/L)) (Icc 0 L) volume :=
    (hi.const_mul _).sub h2
  have h5 : IntegrableOn (fun x => D x*(x/L)^2 - a*D x) (Icc 0 L) volume := h3.sub (hi.const_mul _)
  have h6 : IntegrableOn (fun x => a*(D x*mainTerm A B (qvar a L x)) +
      c * (a/1000 * D x - D x*bump (x/L))) (Icc 0 L) volume :=
    (h1.const_mul _).add (h4.const_mul _)
  change (∫ x in Icc 0 L, a*(D x*mainTerm A B (qvar a L x)) +
    c * (a/1000 * D x - D x*bump (x/L)) + e*(D x*(x/L)^2 - a*D x)) ≤ 0
  rw [integral_add h6 (h5.const_mul _), integral_add (h1.const_mul _) (h4.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (hi.const_mul _) h2, integral_sub h3 (hi.const_mul _),
    integral_const_mul, integral_const_mul]
  unfold D
  rw [density_centered ha hL, density_total ha hL, show a*(1/a)=1 by field_simp,
    show a/1000*(1/a) = 1/1000 by field_simp, mul_zero, zero_add]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (density_bump ha ha1 hL)))
    (mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr (density_t2 ha hL)))

lemma classical_integral (ha : 0 < a) (ha1 : a < 1) (hL : 0 < L) :
    (∫ x in Icc 0 L, (linearWeight a L x)⁻¹) = Real.log (1/a)/(1-a) := by
  have he : (fun x => (linearWeight a L x)⁻¹) =
      fun x => a⁻¹ * (L+(1/a-1)*x)⁻¹ := by
    ext x; rw [← mul_inv, linearWeight]; congr 1; field_simp; ring
  rw [he, integral_const_mul, integral_inv_affine_fiber hL ha ha1]
  field_simp

theorem profile_integral (ha : 0 < a) (ha1 : a < 1) (hL : 0 < L)
    (hA : 0 ≤ A ∧ A ≤ 1) (hB : 0 ≤ B ∧ B ≤ 1) (hQ : 0 ≤ Q) :
    (∫ x in Icc 0 L, (profile a L A B Q x)⁻¹) ≤ Real.log (1/a)/(1-a) := by
  have hprof := (profile_cont ha hL A B Q).inv₀
    (fun _ hx => (profile_control ha ha1.le hL hx hA hB hQ).1.ne')
  have hw := (show ContinuousOn (linearWeight a L) (Icc 0 L) by unfold linearWeight; fun_prop).inv₀
    (fun _ hx => (weight_pos ha hL hx).ne')
  have hu := (upper_cont ha hL A B Q).integrableOn_Icc (μ := volume)
  refine (setIntegral_mono_on hprof.integrableOn_Icc
    (hw.integrableOn_Icc.add (hu.const_mul step)) measurableSet_Icc
    (fun x hx => upper_point ha ha1.le hL hA hB hQ hx)).trans ?_
  simp only [Pi.add_apply, Pi.inv_apply]
  rw [integral_add (f := fun x => (linearWeight a L x)⁻¹) hw.integrableOn_Icc (hu.const_mul step), integral_const_mul, classical_integral ha ha1 hL]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos step_pos.le
    (upper_integral ha ha1.le hL A B hQ))

end
end MaynardTaoAnalytic.Deficit
