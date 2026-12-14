module

public import MaynardTaoAnalytic.TiltedCube

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Near-orthogonality controls the error of the pair projection.
No bounded inverse for the lift is needed. -/
open Set Relative
namespace Cube
variable {F : Ternary} {q : Binary} {f : Unary} {η : ℝ}

lemma trace_dot (hf : S3 F) (hq : R2 q) (hr : R1 f) :
    prod3 F (liftSum q f) = 3*∫ x in Icc (0:ℝ) 1,f x*trace q F x := by
  rw [liftSum,prod_turns hf (liftRow_reg hq hr),prod3,cone]
  apply congrArg (fun a : ℝ => 3*a)
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => by
    rw [trace,← wedge_scale]
    exact wedge_congr fun _ _ _ _ _ => by unfold liftRow;ring

lemma lift_mass (hq : Profile q) (hr : R1 f) :
    square3 (liftSum q f) ≤ 45*∫ x in Icc (0:ℝ) 1,f x^2 := by
  have hh : R3 (fun x y z => liftRow q f x y z^2) :=
    fun hx hy hz => (liftRow_reg hq.reg hr hx hy hz).sq
  have hi : R1 (fun x => 5*f x^2) := fun hx => (BFn.const _).mul (hr hx).sq
  refine (turns_square (a:=liftRow q f) (liftRow_reg hq.reg hr)).trans ?_
  rw [show (45:ℝ)=9*5 by norm_num,mul_assoc,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on (hh.outInt 1) (hi.int 0 1) measurableSet_Icc ?_) (by norm_num)
  intro t ht
  simp only [liftRow,mul_pow]
  rw [wedge_scale,mul_comm 5]
  refine mul_le_mul_of_nonneg_left ((hq.section_range ht).2.trans ?_) (sq_nonneg _)
  exact mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1))

theorem trace_bound (hq : Profile q) (hf : S3 F) (hn : Normal q F η) :
    (∫ x in Icc (0:ℝ) 1,trace q F x^2) ≤ 5*η^2 := by
  have ht : R1 (trace q F) := trace_reg hq.reg hf.reg
  have hi := hn _ ht
  rw [trace_dot hf hq.reg ht] at hi
  simp only [← sq] at hi
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs,mul_pow η,length3_sq] at h
  have hh := mul_le_mul_of_nonneg_left (lift_mass hq ht) (sq_nonneg η)
  by_contra! hu
  have hp : 0 < ∫ x in Icc (0:ℝ) 1,trace q F x^2 := lt_of_le_of_lt (by positivity) hu
  linarith only [h,hh,mul_lt_mul_of_pos_right hu hp]

lemma b_bound (hq : Profile q) (hf : R3 F) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    N^2*b (tilt F) x^2 ≤
      (22+184*x)/1000*sheet (fun y z => tilt F x y z^2)+20400*trace q F x^2 := by
  let g := fun y z => tilt F x y z
  let a := wedge (1-x) (fun y z => g y z*error2 q x y z)
  have hg : R2 g := fun hy hz => tilt_reg hf (BFn.const _) hy hz
  have hh : a^2 ≤ wedge (1-x) (fun y z => g y z^2) * ((20+180*x)/1000) := by
    refine (wedge_cs hg (error_slice hq.reg x) (1-x)).trans ?_
    exact mul_le_mul_of_nonneg_left (section_loss hq hx) (wedge_nonneg fun _ _ _ _ _ => sq_nonneg _)
  have hc : (chosen x/stretch x)^2 ≤ 20^2 := by
    have hs := stretch_one hx.1
    have hu := chosen_range hx
    have h₁ : 0 ≤ chosen x/stretch x := div_nonneg hu.1 (by linarith)
    exact pow_le_pow_left₀ h₁ ((div_le_self hu.1 hs).trans hu.2) _
  rw [← mul_pow,b_decomposition hq.reg hf hx,slice_int F x _ (fun y z h => by simp [h]) hx.1]
  have hp : 0 ≤ wedge (1-x) (fun y z => g y z^2) := wedge_nonneg fun _ _ _ _ _ => sq_nonneg _
  have hl := sq_nonneg (a-50*(chosen x/stretch x*trace q F x))
  change (a+_)^2 ≤ _*wedge (1-x) (fun y z => g y z^2)+_
  linarith only [hh,mul_le_mul_of_nonneg_right hc (sq_nonneg (trace q F x)),hp,
    mul_nonneg hx.1 hp,hl]

end Cube

end
end MaynardTaoAnalytic.Quartic

