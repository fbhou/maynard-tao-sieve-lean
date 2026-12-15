module

public import LiftRate

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact logarithm on the moving interval. We keep the offset in the
denominator before integrating. -/
variable {n : ℕ} {a b m B : ℝ}

lemma rec_int (ha : 0 < a) (hm : 0 < m) (b : ℝ) :
    IntegrableOn (fun t => 1/(a+m*t)) (Icc 0 b) := by
  have hc : ContinuousOn (fun t => 1/(a+m*t)) (Icc 0 b) :=
    continuousOn_const.div (by fun_prop)
      (fun t ht => (add_pos_of_pos_of_nonneg ha (mul_nonneg hm.le ht.1)).ne')
  exact hc.integrableOn_Icc

lemma log_segment (ha : 0 < a) (hm : 0 < m) (hb : 0 ≤ b) :
    m*(∫ t in Ioo (0:ℝ) b,1/(a+m*t)) = log (a+m*b)-log a := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 b) :
      HasDerivAt (fun t => log (a+m*t)) (m*(1/(a+m*t))) t := by
    rw [uIcc_of_le hb] at ht
    have hp := (add_pos_of_pos_of_nonneg ha (mul_nonneg hm.le ht.1)).ne'
    simpa [div_eq_mul_inv] using! ((((hasDerivAt_id' t).const_mul m).const_add a).log hp)
  have hi := (rec_int ha hm b).integrable.const_mul m
  rw [←integral_const_mul,setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd ?_,mul_zero,add_zero]
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
  exact hi

def smallPrice (n : ℕ) (B a : ℝ) :=
  log (dim n*(a+gap (n+1))+2*B)-log (dim n*(a+gap (n+1)))

lemma segment_eq (s : Large B n) (ha : 0 ≤ a) :
    mid n*(∫ t in Ioo 0 (Ky.width B n),1/(a+gap (n+1)+mid n*t)) = smallPrice n B a := by
  have hg := gap_pos (n+1)
  have hm := mid_pos n
  have hd := dim_pos n
  have hh := s.pos
  have he : dim n*(a+gap (n+1))+2*B =
      dim n*(a+gap (n+1)+mid n*Ky.width B n) := by
    rw [mul_add _ _ (mid n*Ky.width B n),←mul_assoc,←freq,width_mul]
  rw [log_segment (by positivity) hm hh.le,smallPrice,he,
    log_mul hd.ne' (by positivity),log_mul hd.ne' (by positivity)]
  ring

lemma segment_shift (n : ℕ) (B : ℝ) :
    smallPrice n B (shiftLv n) = log (1+2*B) := by
  rw [smallPrice,shiftLv,sub_add_cancel,mul_one_div_cancel (dim_pos _).ne',log_one,sub_zero]

lemma segment_zero (n : ℕ) (B : ℝ) :
    smallPrice n B 0 = log (sizeGap n+2*B)-log (sizeGap n) := by rw [smallPrice,zero_add,sizeGap]

end
end XorOpenProblems.Transition
