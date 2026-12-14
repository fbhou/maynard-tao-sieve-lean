module

public import MaynardTaoAnalytic.SectionSquares
public import MaynardTaoAnalytic.WedgeSquare

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Homogeneity of the scaled residual. A cancellation at radius
one takes place before squaring and integrating. -/
open Set Finset Certificate Grid Relative

def strain (p : Binary) (x y : ℝ) := (1-x-y)*(step p x y-target*p x y)
def dilated (p : Binary) (R x y : ℝ) := p (R*x) (R*y)
def displacement (R x y : ℝ) :=
  strain (dilated small R) x y - strain small (R*x) (R*y)

lemma strain_sum (p : ℕ → Binary) (q : Binary) (w : ℕ → ℝ) (c : ℝ)
    (hp : ∀ j,R2 (p j)) (h : ∀ x y,∑ j ∈ range 23,w j * p j x y = c*q x y)
    (x y : ℝ) :
    ∑ j ∈ range 23,w j * strain (p j) x y = c*strain q x y := by
  have he (a b : ℝ) :
      ∑ j ∈ range 23,w j * Grid.segment (p j) a b = c*Grid.segment q a b := by
    simp only [Grid.segment]
    simp_rw [mul_left_comm (w _) (1-a-b) _]
    rw [← mul_sum,h];ring
  have ht (a b : ℝ) :
      ∑ j ∈ range 23,w j * leg (p j) a b = c*leg q a b := by
    have hi (j : ℕ) (_ : j ∈ range 23) :
        IntegrableOn (fun t => w j*Grid.segment (p j) a (t*(1-a-b))) (Icc 0 1) := by
      apply R1.int
      exact fun ht => (BFn.const _).mul
        (segment_reg (q:=p j) (hp j) (BFn.const _) (ht.mul (BFn.const _)))
    unfold leg
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hi]
    simp_rw [he]
  unfold strain
  simp_rw [mul_left_comm (w _) (1-x-y) _,← mul_sum,mul_sub,sum_sub_distrib,
    mul_left_comm (w _) target _,← mul_sum,h]
  simp only [step,mul_add,sum_add_distrib,he,ht]
  ring

namespace Section

lemma error_eval (p : Table) (x y : ℝ) :
    val x y (errorArray p) =
      (digits:ℝ)^2 * (Grid.denom (slack p):ℝ) * strain (trial p) x y := by
  have hd := digits_pos
  rw [errorArray,slack_val,defect,val_add,val_scale,val_scale,transform_val]
  unfold strain trial target
  rw [step_div]
  push_cast
  field_simp
  ring

lemma trial_layers (x y R : ℝ) : (∑ j ∈ range 23,bern 22 R j * trial (part j coarse) x y) =
    ((22:ℕ).factorial:ℝ)*dilated small R x y := by
  unfold trial part
  simp_rw [← mul_div_assoc,← sum_div]
  rw [bern_dilate degree_pass.1,pow_zero,mul_one,mul_div_assoc]
  rfl

lemma scaled_error (R x y : ℝ) :
    (∑ j ∈ range 23,bern 22 R j * val x y (errorArray (part j coarse))) =
      (constant:ℝ)*strain (dilated small R) x y := by
  have h := strain_sum (fun j => trial (part j coarse)) (dilated small R)
    (bern 22 R) ((22:ℕ).factorial:ℝ)
    (fun j => R2.cont (f:=trial (part j coarse)) (trial_cont _))
    (fun u v => trial_layers u v R) x y
  have he (j : ℕ) : Grid.denom (slack (part j coarse)) = Grid.denom (slack coarse) := by
    simp only [Grid.denom,slack_len,part,layer_len]
  simp_rw [error_eval,he,mul_left_comm (bern 22 R _) ((digits:ℝ)^2*_) _,← mul_sum,h]
  unfold constant;push_cast;ring

theorem displacement_eq (R x y : ℝ) :
    displacement R x y = ∑ j ∈ range 23,bern 22 R j * component j x y := by
  have hc := constant_pos
  have hh : (∑ j ∈ range 23,bern 22 R j * val x y (part j (errorArray coarse))) =
      (constant:ℝ)*strain small (R*x) (R*y) := by
    unfold part
    rw [bern_dilate degree_pass.2,pow_zero,error_eval]
    unfold constant small;push_cast;ring
  simp only [component,← mul_div_assoc,← sum_div,diff,val_add,val_scale,Int.cast_neg,Int.cast_one,
    neg_one_mul,← sub_eq_add_neg,mul_sub,sum_sub_distrib]
  rw [scaled_error,hh,← mul_sub,mul_div_cancel_left₀ _ hc.ne']
  rfl

end Section

end
end MaynardTaoAnalytic.Quartic

