module

public import LadderLimit
public import Tilt

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A square-root multiplier for the unused radius. We first evaluate
the two translation integrals without any probabilistic hypotheses. -/
variable {s a η x : ℝ}

def rise (s x : ℝ) := √s-√(s-x)
def slope (s x : ℝ) := (√s+√(s-x))⁻¹
def curve (s x : ℝ) := 2*√s*slope s x-1

lemma slope_cont (hs : 0 < s) : Continuous (slope s) := by
  exact (continuous_const.add (Real.continuous_sqrt.comp
    (continuous_const.sub continuous_id'))).inv₀
    fun _ => (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hs) (sqrt_nonneg _)).ne'

lemma curve_cont (hs : 0 < s) : Continuous (curve s) :=
  (continuous_const.mul (slope_cont hs)).sub continuous_const

lemma slope_eq (hs : 0 < s) (hx : x ≤ s) : x*slope s x = rise s x := by
  unfold slope rise
  have hp := add_pos_of_pos_of_nonneg (sqrt_pos.mpr hs) (sqrt_nonneg (s-x))
  rw [←div_eq_mul_inv,div_eq_iff hp.ne']
  linarith only [Real.sq_sqrt hs.le,Real.sq_sqrt (sub_nonneg.mpr hx)]

lemma curve_eq (hs : 0 < s) (hx : x ≤ s) : x*curve s x = rise s x^2 := by
  rw [curve,mul_sub,mul_one,←mul_assoc,mul_comm x,mul_assoc,slope_eq hs hx,rise]
  linarith only [Real.sq_sqrt hs.le,Real.sq_sqrt (sub_nonneg.mpr hx)]

lemma curve_nn (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ curve s x := by
  have h₁ := add_pos_of_pos_of_nonneg (sqrt_pos.mpr hs) (sqrt_nonneg (s-x))
  rw [curve,slope,sub_nonneg,←div_eq_mul_inv,le_div_iff₀ h₁]
  linarith only [sqrt_le_sqrt (sub_le_self s hx)]

lemma slope_primitive {r : ℝ} (hr : 0 < r) :
    (∫ z in (0:ℝ)..r,(r+z)⁻¹*(2*z)) = (2-2*log 2)*r := by
  let f (z : ℝ) := 2*z-2*r*log (r+z)
  have hd (z : ℝ) (hz : z ∈ uIcc 0 r) : HasDerivAt f ((r+z)⁻¹*(2*z)) z := by
    rw [uIcc_of_le hr.le] at hz
    have hp := add_pos_of_pos_of_nonneg hr hz.1
    have hi := hasDerivAt_id' z
    convert (hi.const_mul 2).sub (((hi.const_add r).log hp.ne').const_mul (2*r)) using 1
    field_simp
    ring
  have hc : ContinuousOn (fun z => (r+z)⁻¹*(2*z)) (Icc 0 r) :=
    ((continuousOn_const.add continuousOn_id).inv₀ (fun z (hz : z ∈ Icc (0:ℝ) r) =>
      (add_pos_of_pos_of_nonneg hr hz.1).ne')).mul (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.le).mpr hc.integrableOn_Icc)]
  unfold f
  rw [add_zero,←two_mul,log_mul (by norm_num) hr.ne']
  ring

lemma slope_integral (hs : 0 < s) :
    (∫ x in Icc 0 s,slope s x) = (2-2*log 2)*√s := by
  let f := fun y => (√s+√y)⁻¹
  have hf : Continuous f :=
    (continuous_const.add Real.continuous_sqrt).inv₀
      fun _ => (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hs) (sqrt_nonneg _)).ne'
  have hd (x : ℝ) : HasDerivAt (fun t => t^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have he := intervalIntegral.integral_comp_sub_left f (a:=(0:ℝ)) (b:=s) s
  rw [sub_self,sub_zero] at he
  change (∫ x in Icc 0 s,f (s-x)) = _
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hs.le,he]
  have ht := intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=√s)
    (fun z _ => hd z) (by fun_prop) (g:=f) hf.continuousOn
  rw [zero_pow two_ne_zero,sq_sqrt hs.le] at ht
  rw [←ht,←slope_primitive (sqrt_pos.mpr hs)]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (sqrt_nonneg _)]
  intro x hx
  simp only [Function.comp_apply,f,sqrt_sq hx.1]

lemma curve_integral (hs : 0 < s) :
    (∫ x in Icc 0 s,curve s x) = (2*(2-2*log 2)-1)*s := by
  have hi := (slope_cont hs).continuousOn.integrableOn_Icc (a:=0) (b:=s) (μ:=volume)
  unfold curve
  rw [integral_sub (hi.integrable.const_mul _) (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    integral_const_mul,slope_integral hs,setIntegral_const,smul_eq_mul,Measure.real,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal hs.le]
  rw [show 2*√s*((2-2*log 2)*√s) = 2*(2-2*log 2)*(√s)^2 by ring,sq_sqrt hs.le]
  ring

end
end XorOpenProblems.Ladder
