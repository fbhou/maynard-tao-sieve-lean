module

public import MaynardTaoAnalytic.TrialMomentBound
public import MaynardTaoAnalytic.ExactImageThree
public import MaynardTaoAnalytic.ExactMomentXX
public import MaynardTaoAnalytic.ExactMomentXY
public import MaynardTaoAnalytic.ExactMomentYY

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Common-denominator conversion of the three certified integer
pairings. All inequalities below are strict. -/
open Set Quartic Grid Certificate Relative

def scalar : ℝ := massDen 240 0 0 2
def p : Binary := fun x y => val x y powerTrial
def q : Binary := fun x y => val x y powerImage / mult

lemma q_eq : step p=q := by
  have he (x y : ℝ) : val x y (actual powerTrial) = val x y (transform powerTrial) := by
    simp only [actual,transform,val_add,val_swap,quick_val,reflect_val]
  have hm : (Grid.denom (slack powerTrial):ℝ) = mult := by exact_mod_cast denominator
  funext x y
  have hh := identical actual_eq x y
  rw [he,transform_val,hm] at hh
  have hp : (0:ℝ) < mult := by exact_mod_cast mult_pos
  rw [q,eq_div_iff hp.ne',mul_comm]
  exact hh

lemma q_reg : R2 (step p) := by
  rw [q_eq]
  intro α _ x y hx hy
  simp only [q,div_eq_mul_inv]
  exact (reg_val powerImage hx hy).mul (BFn.const _)

lemma eval_gram {P Q : Table} {z : ℤ} (hc : gramCheck P Q z=true) :
    (z:ℝ) = scalar*innerP (fun x y => val x y P) (fun x y => val x y Q) := by
  simp only [gramCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  rw [← hc.2,← code_val,Int.cast_one,mass_result (N:=240) zero_le_one _ _ _ _ hc.1,scalar]
  apply congrArg (fun t => (massDen 240 0 0 2:ℝ)*t)
  exact wedge_congr fun x y _ _ _ => by
    simp only [weight2,times_val,Grid.segment];ring

lemma xx_form : (xx:ℝ)=scalar*innerP p p := eval_gram measured_xx

lemma xy_form : (xy:ℝ)=scalar*mult*innerP p q := by
  have hh := eval_gram measured_xy
  have hd : (0:ℝ) < mult := by exact_mod_cast mult_pos
  rw [hh,mul_assoc,innerP,innerP]
  congr 1
  rw [← wedge_scale]
  exact wedge_congr fun x y _ _ _ => by
    simp only [Grid.segment,p,q];field_simp

lemma yy_form : (yy:ℝ)=scalar*mult^2*innerP q q := by
  have hh := eval_gram measured_yy
  have hd : (0:ℝ) < mult := by exact_mod_cast mult_pos
  rw [hh,mul_assoc,innerP,innerP]
  congr 1
  rw [← wedge_scale]
  exact wedge_congr fun x y _ _ _ => by
    simp only [Grid.segment,q];field_simp

def X := xx*mult^2
def Y := xy*mult
def Z := yy
def allMoments : ℝ := scalar*mult^2

lemma all_pos : 0 < allMoments := by
  have hi : 0 < (mult:ℝ) := by exact_mod_cast mult_pos
  unfold allMoments scalar massDen
  positivity

lemma X_eq : (X:ℝ)=allMoments*innerP p p := by unfold X allMoments;push_cast;rw [xx_form];ring
lemma Y_eq : (Y:ℝ)=allMoments*innerP p (step p) := by
  unfold Y allMoments;push_cast;rw [q_eq,xy_form];ring
lemma Z_eq : (Z:ℝ)=allMoments*innerP (step p) (step p) := by rw [q_eq];exact yy_form

lemma integer_test :
    3*Y < 2*Z ∧ L*Y < den*Z ∧
    (4*L-3*den)*den*Z - 2*L^2*Y + 6*(den^2*Z-2*L*den*Y+L^2*X) <
      (L+1)*den*(2*Z-3*Y) := by decide +kernel

end
end MaynardTaoAnalytic.Enclosure

