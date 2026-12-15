module

public import PriceData

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Control the regularization x ↦ x+b at the singular end of the
price integral by an explicitly integrable error. -/

variable {h : Table} {b s p C t : ℝ}

lemma fee_error {z : ℝ} (ht : 0 ≤ t) (hb : 0 < b) (hz : z ≤ 10)
    (hd : 0 < 1+t*z) :
    2*t/(b+t^2*(1+t*z)) + 2*F t z ≤ 2*t/(b+t^2)+80*b/(√b+t)^2 := by
  let d := 1+t*z
  have hd' : 0 < d := hd
  have h₀ : 0 < b+t^2*d := by positivity
  have h₁ : 0 < b+t^2 := by positivity
  have hi : z*(b+t^2*d+t^2) ≤ 20*d*(b+t^2*d) := by
    rcases le_total z 0 with hx | hx
    · exact (mul_nonpos_of_nonpos_of_nonneg hx (by positivity)).trans (by positivity)
    have hh : 1 ≤ d := le_add_of_nonneg_right (mul_nonneg ht hx)
    have hw : t^2 ≤ b+t^2*d := le_trans (le_mul_of_one_le_right (sq_nonneg _) hh)
       (le_add_of_nonneg_left hb.le)
    linarith only [mul_le_mul_of_nonneg_right hz (by positivity : 0 ≤ b+t^2*d+t^2),
      mul_le_mul_of_nonneg_right hh h₀.le,hw]
  have hj : 2*t/(b+t^2*d)+2*F t z ≤ 2*t/(b+t^2)+40*b/(b+t^2) := by
    have he : 2*t/(b+t^2*d)+2*F t z-2*t/(b+t^2) =
        (2*b*(z*(b+t^2*d+t^2)))/(d*(b+t^2*d)*(b+t^2)) := by
      rw [F]
      change 2*t/(b+t^2*d)+2*(z/d)-2*t/(b+t^2) = _
      field_simp
      unfold d
      ring
    rw [←sub_le_iff_le_add',he,div_le_div_iff₀ (by positivity) h₁]
    linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ b*(b+t^2))]
  refine hj.trans (add_le_add_right ?_ _)
  rw [div_le_div_iff₀ h₁ (by positivity)]
  have hx : (√b+t)^2 ≤ 2*(b+t^2) := by
    linarith only [Real.sq_sqrt hb.le,sq_nonneg (√b-t)]
  linarith only [mul_le_mul_of_nonneg_left hx hb.le]

def kernel (b t : ℝ) := 2*t/(b+t^2)+80*b/(√b+t)^2

lemma kernel_cont (hb : 0 < b) (s : ℝ) :
    ContinuousOn (kernel b) (Icc 0 s) := by
  unfold kernel
  exact ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_id.pow 2)) (fun x _ => (show 0 < b+x^2 by positivity).ne')).add
    (continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
      (fun x hx => pow_ne_zero _ (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hb)
        (show 0 ≤ x from hx.1)).ne'))

lemma kernel_int (hb : 0 < b) (hs : 0 ≤ s) :
    (∫ t in Icc (0:ℝ) (√s),kernel b t) ≤ log (s+b)-log b+80*√b := by
  let f := fun t => log (b+t^2)-80*b/(√b+t)
  have hd (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (√s)) : HasDerivAt f (kernel b t) t := by
    rw [uIcc_of_le (sqrt_nonneg _)] at ht
    have hp : 0 < √b + t := add_pos_of_pos_of_nonneg (sqrt_pos.mpr hb) ht.1
    have hw := ((hasDerivAt_pow 2 t).const_add b).log (by positivity : b+t^2 ≠ 0)
    have hx := ((hasDerivAt_const t (80*b)).div ((hasDerivAt_id' t).const_add (√b)) hp.ne')
    convert hw.sub hx using 1
    simp only [kernel,Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  have hi := (kernel_cont hb (√s)).integrableOn_Icc (μ:=volume)
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (sqrt_nonneg _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (sqrt_nonneg _)).mpr hi)]
  simp only [f,Real.sq_sqrt hs,zero_pow two_ne_zero,add_zero,add_comm b s]
  have he : 80*b/√b = 80*√b := by
    rw [div_eq_iff (sqrt_pos.mpr hb).ne',mul_assoc,←sq,Real.sq_sqrt hb.le]
  rw [he]
  linarith only [show 0 ≤ 80*b/(√b+√s) by positivity]

lemma bare_integral (hh : Regular h C) (hb : 0 < b) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    (∫ x in Icc (0:ℝ) s,(fee h b s p x)⁻¹) + 2*(∫ t in Icc (0:ℝ) (√s),term h s p t)
      ≤ log (s+b)-log b+80*√b := by
  let g := fun x => (fee h b s p x)⁻¹
  have hc : ContinuousOn g (Icc 0 s) :=
    (hh.fee_cont b s p).continuousOn.inv₀ (fun x hx => (hh.fee_pos hb hp hx).ne')
  have hv : MapsTo (fun t : ℝ => t^2) (Icc 0 (√s)) (Icc 0 s) :=
    fun t ht => ⟨sq_nonneg _,(Real.le_sqrt ht.1 hs).mp ht.2⟩
  have hz : ContinuousOn g ((fun t : ℝ => t^2) '' uIcc 0 (√s)) := by
    rw [uIcc_of_le (sqrt_nonneg _)]
    exact hc.mono hv.image_subset
  have he := intervalIntegral.integral_comp_mul_deriv'
    (f':=fun t : ℝ => 2*t) (fun t _ => by simpa using hasDerivAt_pow 2 t)
    (by fun_prop) hz
  rw [zero_pow two_ne_zero,Real.sq_sqrt hs,intervalIntegral.integral_of_le (sqrt_nonneg _),
    intervalIntegral.integral_of_le hs,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at he
  have hi : IntegrableOn (fun t : ℝ => (g ∘ fun x => x^2) t*(2*t)) (Icc 0 (√s)) :=
    ((hc.comp (by fun_prop) hv).mul (continuousOn_const.mul continuousOn_id)).integrableOn_Icc
  have hj := (hh.term_cont hs hp).integrableOn_Icc (μ:=volume)
  change (∫ x in Icc (0:ℝ) s,g x)+_ ≤ _
  rw [←he,←integral_const_mul,←integral_add hi (hj.integrable.const_mul _)]
  refine le_trans ?_ (kernel_int hb hs)
  refine setIntegral_mono_on (f:=fun t => (g ∘ fun x => x^2) t*(2*t)+2*term h s p t)
    (hi.integrable.add (hj.integrable.const_mul 2))
    (kernel_cont hb _).integrableOn_Icc measurableSet_Icc ?_
  intro t ht
  have hsmall := (Real.le_sqrt ht.1 hs).mp ht.2
  have h₀ := hh.height (s-t^2) (p+t^3) (sub_nonneg.mpr hsmall)
    (add_nonneg hp (pow_nonneg ht.1 3))
  have h₁ := fee_error ht.1 hb (le_trans (le_abs_self _) h₀)
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (hh.denominator hs hp ht))
  simp only [Function.comp_apply,g,fee,Real.sqrt_sq ht.1,coeff,mark_square ht.1,term,kernel]
  rwa [inv_mul_eq_div]

end
end XorOpenProblems.DirectUpper
