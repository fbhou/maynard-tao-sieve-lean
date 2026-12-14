module

public import MaynardTaoAnalytic.ProjectionTest
public import MaynardTaoAnalytic.WedgeSquare

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A fixed direction in the cube and its approximation on each
triangular section. -/
open Set Certificate Grid Relative

def chosen (t : ℝ) := Test.approxK.ev (1-t)
def axis (y z : ℝ) := factor1 y*factor1 z/N
def joint (q : Binary) (y z : ℝ) := q y z * (stretch y * stretch z)
def error2 (q : Binary) (t y z : ℝ) :=
  axis y z - chosen t * channel (joint q) t y z

lemma chosen_cont : Continuous chosen := Test.approxK.cont.comp (by fun_prop : Continuous (fun t : ℝ => 1-t))

lemma joint_reg {q : Binary} (h : R2 q) : R2 (joint q) :=
  fun hy hz => (h hy hz).mul ((R1.cont stretch_cont hy).mul (R1.cont stretch_cont hz))

lemma axis_reg : R2 axis :=
  R2.cont (f:=axis) (factor1_cont.comp continuous_fst |>.mul (factor1_cont.comp continuous_snd) |>.div_const _)

lemma error_reg {q : Binary} (h : R2 q) : R3 (error2 q) :=
  fun ht hy hz => (axis_reg hy hz).sub ((R1.cont chosen_cont ht).mul
    (channel_reg (joint_reg h) ht hy hz))

lemma chosen_range {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : 0 ≤ chosen t ∧ chosen t ≤ 20 := by
  have hv : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  have hu := RP.le Test.k_high hv
  rw [RP.ev_nat] at hu
  exact ⟨RP.eval_nonneg Test.k_low hv,by simpa [chosen] using hu⟩

lemma total_cap {X : ℝ} (h : X ∈ Icc (0:ℝ) 1) :
    409/1000*((1066+184*X)/1000) ≤ ((445-175*X)/1000)*stretch X^2 := by
  have ht := RP.le Test.cap_check h
  rw [RP.ev_mul,RP.ev_frac _ (by decide),RP.make_val _ (by decide),
    RP.ev_mul,RP.make_val _ (by decide),RP.ev_pow,stretch_val] at ht
  norm_num [Z.val] at ht
  linarith only [ht]

namespace Test

lemma px_eq (y z : ℝ) : val y z px = (denX:ℝ) * axis y z := by
  rw [px,val_scale,sep_val,axis,factor1,factor1,psi_val,psi_val,numerator,
    Z.val_times,Z.val_times]
  norm_num [denX,N,Quartic.stretch,Z.val]
  ring

lemma py_eq (y z : ℝ) : val y z py = (denY:ℝ) * joint small y z := by
  rw [py,times_val,sep_val,joint,small,trial]
  norm_num [denY,digits,Quartic.stretch,Z.val]
  ring

lemma X0_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    X0.ev (1-t) = wedge (1-t) (fun y z => axis y z ^2) := by
  rw [X0,RP.ev_divide _ (by decide),radial_eval (sub_nonneg.mpr h.2) _ _ _ _ width_check.1,
    div_eq_mul_inv,← wedge_right,Nat.cast_mul]
  apply wedge_congr
  intro a b _ _ _
  have hn : (denX:ℝ) ≠ 0 := by norm_num [denX]
  simp only [weight2,pow_zero,one_mul,xx,times_val,px_eq]
  field_simp

lemma X1_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    X1.ev (1-t) = wedge (1-t) (fun y z => axis y z*channel (joint small) t y z) := by
  rw [X1,RP.ev_divide _ (by decide),radial_eval (sub_nonneg.mpr h.2) _ _ _ _ width_check.2.1,
    div_eq_mul_inv,← wedge_right,Nat.cast_mul]
  apply wedge_congr
  intro a b _ _ _
  have hn : (denX:ℝ) ≠ 0 := by norm_num [denX]
  have hm : (denY:ℝ) ≠ 0 := by norm_num [denY]
  simp only [weight2,pow_zero,one_mul,pow_one,xy,times_val,px_eq,py_eq,channel]
  field_simp

lemma X2_val {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    X2.ev (1-t) = wedge (1-t) (fun y z => channel (joint small) t y z ^2) := by
  rw [X2,RP.ev_divide _ (by decide),radial_eval (sub_nonneg.mpr h.2) _ _ _ _ width_check.2.2,
    div_eq_mul_inv,← wedge_right,Nat.cast_mul]
  apply wedge_congr
  intro a b _ _ _
  have hm : (denY:ℝ) ≠ 0 := by norm_num [denY]
  simp only [weight2,pow_zero,one_mul,yy,times_val,py_eq,channel]
  field_simp

end Test

end
end MaynardTaoAnalytic.Quartic

