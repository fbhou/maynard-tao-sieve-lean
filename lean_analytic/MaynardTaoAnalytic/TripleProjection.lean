module

public import MaynardTaoAnalytic.CubeRemainder

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Projection identities with the exact normalization constant. -/
open Set Relative
namespace Cube
variable {F G : Ternary}

def product (F G : Ternary) := cubed (fun x y z => F x y z*G x y z)

lemma product_comm (F G : Ternary) : product F G=product G F :=
  cubed_congr fun _ _ _ _ _ _ => mul_comm _ _

lemma faces (hf : S3 F) (hg : S3 G) :
    product F (turns (face G)) = 3*N*sheet (fun x y => a F x y*a G x y) := by
  rw [product,cubed_pair hf (g:=face G) (face_reg hg.reg),mul_assoc]
  apply congrArg (fun u : ℝ => 3*u)
  rw [cubed,sheet,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  have he (z : ℝ) : F x y z*face G x y z = F x y z*factor1 z*a G x y := by unfold face;ring
  simp_rw [he]
  rw [integral_mul_const,project_int]
  unfold a;ring

lemma edges (hf : S3 F) (hg : S3 G) :
    product F (turns (edge G)) = 3*N^2*∫ x in Icc (0:ℝ) 1,b F x*b G x := by
  rw [product,cubed_pair hf (g:=edge G) (edge_reg hg.reg),mul_assoc]
  apply congrArg (fun u : ℝ => 3*u)
  rw [cubed,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have he (y : ℝ) :
      (∫ z in Icc (0:ℝ) 1,F x y z*edge G x y z) = N*b G x*(a F x y*factor1 y) := by
    have hh (z : ℝ) : F x y z*edge G x y z = F x y z * factor1 z * (b G x*factor1 y) := by
      unfold edge;ring
    simp_rw [hh]
    rw [integral_mul_const,project_int]
    unfold a;ring
  simp_rw [he]
  rw [integral_const_mul,project_int]
  unfold b;ring

lemma product_rem (hf : S3 F) (hg : S3 G) :
    product F (remainder G) = product F G-product F (turns (face G))+product F (turns (edge G)) := by
  have ha : R3 (fun x y z => F x y z*G x y z) := fun hx hy hz => (hf.reg hx hy hz).mul (hg.reg hx hy hz)
  have hb : R3 (fun x y z => F x y z*turns (face G) x y z) :=
    fun hx hy hz => (hf.reg hx hy hz).mul ((face_sym hg).reg hx hy hz)
  have hc : R3 (fun x y z => F x y z*turns (edge G) x y z) :=
    fun hx hy hz => (hf.reg hx hy hz).mul ((edge_sym hg).reg hx hy hz)
  have hd : R3 (fun x y z => F x y z*G x y z - F x y z*turns (face G) x y z) :=
    fun hx hy hz => (ha hx hy hz).sub (hb hx hy hz)
  simp only [product,remainder,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub]
  rw [cubed_add hd hc,cubed_sub ha hb]

lemma projections_equal (hf : S3 F) :
    product (remainder F) (turns (face F)) = product (remainder F) (turns (edge F)) := by
  rw [faces (rem_sym hf) hf,edges (rem_sym hf) hf,sheet]
  simp_rw [a_rem hf,b_rem hf]
  have he (x : ℝ) :
      (∫ y in Icc (0:ℝ) 1,c F*factor1 x*factor1 y*a F x y) =
      N*(c F*factor1 x*b F x) := by
    simp_rw [show ∀ y,c F*factor1 x*factor1 y*a F x y = c F*factor1 x*(a F x y*factor1 y)
      by intro y;ring]
    rw [integral_const_mul,project_int]
    unfold b;ring
  simp_rw [he]
  rw [integral_const_mul];ring

theorem projection_bound (hf : S3 F) :
    3*N*sheet (fun x y => a F x y^2) ≤
      cubed (fun x y z => F x y z^2)+3*N^2*∫ x in Icc (0:ℝ) 1,b F x^2 := by
  have hh : 0 ≤ product (remainder F) (remainder F) :=
    cubed_nn fun _ _ _ => mul_self_nonneg _
  rw [product_rem (rem_sym hf) hf,projections_equal hf,sub_add_cancel,
    product_comm,product_rem hf hf,faces hf hf,edges hf hf,product] at hh
  simp only [← sq] at hh
  linarith only [hh]

end Cube

end
end MaynardTaoAnalytic.Quartic

