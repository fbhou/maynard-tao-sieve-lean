module

public import MaynardTaoAnalytic.OuterIntegrals

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Real-variable meaning of the reciprocal polynomial bounds. -/
open Set Certificate
namespace Witness

lemma half_val (x : ℝ) : oneHalf.ev x = 1/2 := by
  rw [oneHalf,RP.ev_frac _ (by decide)]
  norm_num

lemma dval (x : ℝ) : D.ev x = density x := by
  rw [D,RP.make_val _ (by decide)]
  norm_num [Z.val,density];ring

lemma uval (x : ℝ) : U.ev x = 1+x+x^2+x^3+x^4+2*x^5 := by
  rw [U,RP.make_val _ (by decide)]
  norm_num [Z.val];ring

lemma u1val (x : ℝ) : U1.ev x = U.ev (1-x) := by
  rw [U1,RP.make_val _ (by decide),uval]
  norm_num [Z.val];ring

lemma uv (y : ℝ) : V.ev y = U.ev y^4*y*density y := by
  rw [V,RP.ev_mul,RP.ev_mul,RP.ev_pow,RP.ev_X,dval]

lemma u1v (y : ℝ) : V1.ev y = U.ev (1-y)*density y := by
  rw [V1,RP.ev_mul,u1val,dval]

lemma u_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ U.ev x := by rw [uval];positivity

lemma u_mul {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    1 ≤ U.ev x*(1-x) := by
  rw [uval]
  linarith only [mul_nonneg (pow_nonneg hx.1 5) (show 0 ≤ 1-2*x by linarith [hx.2])]

lemma u4 {x : ℝ} (hx : x ∈ Icc (0:ℝ) (1/2)) :
    1 ≤ U.ev x^4*(1-x)^4 := by
  rw [← mul_pow]
  exact one_le_pow₀ (u_mul hx)

lemma u_right {x : ℝ} (hx : x ∈ Icc (1/2:ℝ) 1) : 1 ≤ U1.ev x*x := by
  have h := u_mul (x:=1-x) ⟨sub_nonneg.mpr hx.2,by linarith [hx.1]⟩
  rw [u1val]
  simpa using h

def stripWeight (x y : ℝ) :=
  x*(1+(1-y)+(1-y)^2+(1-y)^3+(1-y)^4)+(1-y)^5

lemma vg_val (x y : ℝ) : VG.ev x y = density y * stripWeight x y := by
  rw [VG,Bi.eval_mk _ _ _ (by decide),Grid.times_val,Grid.val_swap,Grid.val_add,Grid.sep_val]
  norm_num [Grid.val,D,RP.make,Z.val,density,stripWeight];ring

lemma strip_bound {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    x ≤ y*stripWeight x y := by
  unfold stripWeight
  linarith only [mul_nonneg (pow_nonneg (sub_nonneg.mpr hy) 5) (sub_nonneg.mpr hxy)]

lemma core_weight (x y : ℝ) : coreWeighted.ev x y = core.ev x y ^2*V.ev y := by
  rw [coreWeighted,Bi.eval_mul,Bi.eval_mul,Bi.eval_swap,Bi.eval_row,sq]

lemma rim_weight (x y : ℝ) : rimWeighted.ev x y = rim.ev x y ^2*V1.ev y := by
  rw [rimWeighted,Bi.eval_mul,Bi.eval_mul,Bi.eval_swap,Bi.eval_row,sq]

lemma gram_weight (x y : ℝ) :
    gramWeighted.ev x y = shortened.ev y x ^2*(density y * stripWeight x y) := by
  rw [gramWeighted,Bi.eval_mul,Bi.eval_mul,Bi.eval_swap,vg_val,sq]

end Witness

end
end MaynardTaoAnalytic.Quartic

