module

public import RootSmall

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

/-! A family of supporting inequalities. A is a weight on the
centered square-root observable. -/
variable {s η t y A r : ℝ}

structure Support (t y A r : ℝ) : Prop where
  tpos : 0 < t
  ypos : 0 < y
  apos : 0 < A
  linear : 1/y ≤ t*(613705/1000000)+A*r
  quadratic : A+(227412/1000000)*t^2 ≤ 1

lemma dual_int (he : 0 < η) (hs : η^2 ≤ s) (t : ℝ) :
    (∫ x in Icc (η^2) s,dual s t x) = log s - log (η^2)
      - 2*t*(∫ x in Icc (η^2) s,slope s x) + t^2*(∫ x in Icc (η^2) s,curve s x) := by
  have ha := pow_pos he 2
  have hp := ha.trans_le hs
  have hr : ContinuousOn (fun x : ℝ => x⁻¹) (Icc (η^2) s) :=
    continuousOn_id.inv₀ (fun _ hx => (ha.trans_le hx.1).ne')
  have hi := hr.integrableOn_Icc (μ:=volume)
  have hj := ((slope_cont hp).continuousOn.integrableOn_Icc
    (μ:=volume) (a:=η^2) (b:=s)).integrable.const_mul (2*t)
  have hk := ((curve_cont hp).continuousOn.integrableOn_Icc
    (μ:=volume) (a:=η^2) (b:=s)).integrable.const_mul (t^2)
  have hh : IntegrableOn (fun x => x⁻¹-2*t*slope s x) (Icc (η^2) s) := hi.integrable.sub hj
  rw [←reciprocal_int ha hs,←integral_const_mul,←integral_const_mul,←integral_sub hi hj,
    ←integral_add hh hk]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => dual_decomp hp (ha.trans_le hx.1) hx.2 t

lemma tangent (hs : 0 < s) (hy : 0 < y) :
    log s ≤ 2*log y-2+2*(1/y)*√s := by
  have hh := Real.log_le_sub_one_of_pos (div_pos (sqrt_pos.mpr hs) hy)
  rw [Real.log_div (sqrt_pos.mpr hs).ne' hy.ne',Real.log_sqrt hs.le,div_eq_mul_inv (√s)] at hh
  rw [one_div]
  linarith only [hh]

def topPrice (η t y A r : ℝ) := -log (η^2)+2*log y-2+A*r^2+2*t*η

theorem dual_bound (p : Support t y A r) (he : 0 < η) (hs : η^2 ≤ s) :
    (∫ x in Icc (η^2) s,dual s t x) + A*(√s-r)^2 ≤ s+topPrice η t y A r := by
  have hp := (pow_pos he 2).trans_le hs
  rw [dual_int he hs,topPrice]
  linarith only [tangent hp p.ypos,
    mul_le_mul_of_nonneg_right p.linear (sqrt_nonneg s),
    mul_le_mul_of_nonneg_right p.quadratic hp.le,
    mul_le_mul_of_nonneg_left (slope_lower he hs) p.tpos.le,
    mul_le_mul_of_nonneg_left (curve_upper he hs) (sq_nonneg t),
    congrArg (A * ·) (Real.sq_sqrt hp.le)]

end
end XorOpenProblems.Ladder
