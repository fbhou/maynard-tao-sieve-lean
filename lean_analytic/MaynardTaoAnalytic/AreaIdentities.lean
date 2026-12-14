module

public import MaynardTaoAnalytic.CoreTests
public import MaynardTaoAnalytic.RimTests
public import MaynardTaoAnalytic.GramTests
public import MaynardTaoAnalytic.ReciprocalWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The exact integrals on the two sides of the cutoff. -/
open Set Certificate
namespace Witness

lemma core_full (x : ℝ) :
    (∫ y in Icc (0:ℝ) (1/2),coreWeighted.ev x y) = aLeft.ev x := by
  have hh := RP.equal left_test x
  rw [Bi.from0_eval _ _ _ (by rw [half_val];norm_num),half_val] at hh
  exact hh

lemma core_short {x : ℝ} (h : x ≤ 1) :
    (∫ y in Icc (0:ℝ) (1-x),coreWeighted.ev x y) = (1-x)^4*aRight.ev x := by
  have hh := RP.equal right_test x
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_sub,RP.ev_one,RP.ev_X];exact sub_nonneg.mpr h),
    RP.ev_sub,RP.ev_one,RP.ev_X,RP.ev_mul,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X] at hh
  exact hh

lemma rim_full (x : ℝ) :
    (∫ y in Icc (1/2:ℝ) 1,rimWeighted.ev x y) = bRight.ev x := by
  have h₁ := RP.equal rim_top x
  have h₂ := RP.equal rim_right x
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_one];norm_num),RP.ev_one] at h₁
  rw [Bi.from0_eval _ _ _ (by rw [half_val];norm_num),half_val,RP.ev_sub] at h₂
  rw [row_join (f:=rimWeighted.ev x) (R2.section₂ (f:=rimWeighted.ev) rimWeighted.reg x)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 ≤ 1),h₂] at h₁
  linarith only [h₁]

lemma rim_short {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    (∫ y in Icc (1-x) 1,rimWeighted.ev x y) = x*bLeft.ev x := by
  have h₁ := RP.equal rim_top x
  have h₂ := RP.equal rim_left x
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_one];norm_num),RP.ev_one] at h₁
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_sub,RP.ev_one,RP.ev_X];exact sub_nonneg.mpr h.2),
    RP.ev_sub,RP.ev_one,RP.ev_X,RP.ev_sub,RP.ev_mul,RP.ev_X] at h₂
  rw [row_join (f:=rimWeighted.ev x) (R2.section₂ (f:=rimWeighted.ev) rimWeighted.reg x)
    (sub_nonneg.mpr h.2) (sub_le_self _ h.1),h₂] at h₁
  linarith only [h₁]

lemma gram_short {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    (∫ y in Icc x 1,gramWeighted.ev x y) = (1-x)^4*gArea.ev x := by
  have h₁ := RP.equal gram_top x
  have h₂ := RP.equal gram_base x
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_one];norm_num),RP.ev_one] at h₁
  rw [Bi.from0_eval _ _ _ (by rw [RP.ev_X];exact h.1),RP.ev_X,
    RP.ev_sub,RP.ev_mul,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X] at h₂
  rw [row_join (f:=gramWeighted.ev x) (R2.section₂ (f:=gramWeighted.ev) gramWeighted.reg x)
    h.1 h.2,h₂] at h₁
  linarith only [h₁]

end Witness

end
end MaynardTaoAnalytic.Quartic

