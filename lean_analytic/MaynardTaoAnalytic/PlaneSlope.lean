module

public import MaynardTaoAnalytic.PlaneMass
public import MaynardTaoAnalytic.SlopePolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A pointwise slope bound for the planar profile.
The numerical inputs are two short rational inequalities. -/
open Set Relative
variable {ψ : ℝ → ℝ} {x : ℝ}

def slopePlane (x : ℝ) := plane*(plane+1)/DerivBound.denom plane x
def rise (ψ : ℝ → ℝ) (x : ℝ) := 1-smoothPlane plane ψ x

lemma plane_pos : 0 < plane := by linarith [plane_range.1]

lemma slope_cont : ContinuousOn slopePlane I := by
  unfold slopePlane
  exact continuousOn_const.div (by unfold DerivBound.denom;fun_prop)
    fun _ hx => (DerivBound.positive plane_pos hx).ne'

lemma Profile.rise_val (hp : Profile plane ψ) (hx : x ∈ I) : rise ψ x=1-ψ x := by
  rw [rise,hp.value plane_pos hx]

lemma Profile.rise_deriv (hp : Profile plane ψ) (hx : x ∈ I) :
    HasDerivAt (rise ψ) (slopePlane x) x := by
  have h := (hp.derivative plane_pos hx).const_sub 1
  have hh := hp.conservation plane_pos hx
  have ht : 0 < plane+x := add_pos_of_pos_of_nonneg plane_pos hx.1
  have hu : 0 < plane+1-x := by linarith [hx.2,plane_pos]
  have he : slopePlane x= - (-(ψ x+ψ (1-x))/(plane+x)) := by
    rw [slopePlane,DerivBound.denom,← hh]
    field_simp
  rw [he]
  exact h

lemma Profile.rise_integral (hp : Profile plane ψ) (hx : x ∈ I) :
    (∫ t in Icc 0 x,slopePlane t) = 1-ψ x := by
  have hs : uIcc 0 x ⊆ I := by
    rw [uIcc_of_le hx.1];exact Icc_subset_Icc_right hx.2
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=rise ψ) (f':=slopePlane)
    (fun _ ht => hp.rise_deriv (hs ht)) ((slope_cont.mono hs).intervalIntegrable)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1,he,
    hp.rise_val hx,hp.rise_val ⟨le_rfl,zero_le_one⟩,hp.norm,sub_self,sub_zero]

lemma Profile.rise_le (hp : Profile plane ψ) (hx : x ∈ I) :
    1-ψ x ≤ plane*(plane+1)*DerivBound.integralP.ev x := by
  have h : Icc 0 x ⊆ I := Icc_subset_Icc_right hx.2
  rw [← hp.rise_integral hx,DerivBound.average hx,← integral_const_mul]
  have hi : IntegrableOn slopePlane (Icc 0 x) := (slope_cont.mono h).integrableOn_Icc
  have hj : IntegrableOn DerivBound.envelope.ev (Icc 0 x) := DerivBound.envelope.cont.continuousOn.integrableOn_Icc (a:=0) (b:=x)
  refine setIntegral_mono_on hi (hj.const_mul _) measurableSet_Icc fun t ht => ?_
  have hd := DerivBound.positive plane_pos (h ht)
  rw [slopePlane,div_le_iff₀ hd,mul_assoc]
  exact le_mul_of_one_le_right (mul_nonneg plane_pos.le (by linarith [plane_pos]))
    (DerivBound.lower plane_enclosure.1 (h ht))

theorem Profile.nine_slope (hp : Profile plane ψ) (hx : x ∈ I) :
    5*(1-ψ x) ≤ 9*x*slopePlane x := by
  have hh := DerivBound.upper plane_enclosure.1 plane_enclosure.2 hx
  have hd := DerivBound.positive plane_pos hx
  refine le_trans (mul_le_mul_of_nonneg_left (hp.rise_le hx)
    (by norm_num : (0:ℝ) ≤ 5)) ?_
  rw [slopePlane,← mul_div_assoc,le_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_left hh
    (mul_nonneg plane_pos.le (by linarith [plane_pos] : 0 ≤ plane+1))]

end
end MaynardTaoAnalytic.Low

