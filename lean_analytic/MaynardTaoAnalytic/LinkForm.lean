module

public import MaynardTaoAnalytic.InteractionArrays

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The remaining two terms form a symmetric bilinear form on an
interval. They are evaluated jointly to preserve cancellation. -/
open Set Relative
namespace Interaction

def dyad (R : ℝ) (f g : Unary) (x y : ℝ) :=
  (R-x)*f x*((R-y)*g y)
def productTerm (R : ℝ) (f g : Unary) (x : ℝ) :=
  (target-(R-x))*(R-x)*f x*((R-x)*g x)
def link (R : ℝ) (f g : Unary) :=
  wedge R (dyad R f g) - ∫ x in Icc 0 R,productTerm R f g x

variable {f g k : Unary} {R : ℝ}

lemma reg_dyad (R : ℝ) (hf : R1 f) (hg : R1 g) : R2 (dyad R f g) :=
  fun hx hy => (((BFn.const R).sub hx).mul (hf hx)).mul (((BFn.const R).sub hy).mul (hg hy))

lemma reg_product (R : ℝ) (hf : R1 f) (hg : R1 g) : R1 (productTerm R f g) := by
  intro α _ x hx
  have hy := (BFn.const R).sub hx
  exact ((((BFn.const _).sub hy).mul hy).mul (hf hx)).mul (hy.mul (hg hx))

lemma link_comm (R : ℝ) (hf : R1 f) (hg : R1 g) : link R f g = link R g f := by
  rw [link,link,wedge_swap (reg_dyad R hf hg)]
  congr 1
  · exact wedge_congr fun x y _ _ _ => by unfold dyad;ring
  exact setIntegral_congr_fun measurableSet_Icc fun x _ => by unfold productTerm;ring

lemma link_step (R c : ℝ) (hf : R1 f) (hg : R1 g) (hk : R1 k) :
    link R f (fun x => c*g x+k x) = c * link R f g+link R f k := by
  have he : dyad R f (fun x => c*g x+k x) =
      fun x y => c*dyad R f g x y+dyad R f k x y := by funext x y;unfold dyad;ring
  have he' : productTerm R f (fun x => c*g x+k x) =
      fun x => c*productTerm R f g x+productTerm R f k x := by funext x;unfold productTerm;ring
  have hi : R2 (fun x y => c*dyad R f g x y) :=
    fun hx hy => (BFn.const c).mul (reg_dyad R hf hg hx hy)
  have hj : IntegrableOn (fun x => c*productTerm R f g x) (Icc 0 R) :=
    ((R1.int (f:=productTerm R f g) (reg_product R hf hg) 0 R).const_mul c)
  unfold link
  rw [he,he',wedge_add hi (reg_dyad R hf hk),wedge_scale,
    integral_add hj (R1.int (f:=productTerm R f k) (reg_product R hf hk) _ _),integral_const_mul]
  ring

lemma link_scale (R a b : ℝ) (f g : Unary) :
    link R (fun x => a*f x) (fun x => b*g x) = a*b*link R f g := by
  have he : dyad R (fun x => a*f x) (fun x => b*g x) =
      fun x y => a*b*dyad R f g x y := by funext x y;unfold dyad;ring
  have he' : productTerm R (fun x => a*f x) (fun x => b*g x) =
      fun x => a*b*productTerm R f g x := by funext x;unfold productTerm;ring
  rw [link,he,he',wedge_scale,integral_const_mul,link,mul_sub]

@[simp] lemma link_zero (R : ℝ) (f : Unary) : link R f (fun _ => 0) = 0 := by
  unfold link dyad productTerm;simp

lemma shared_link {q : Binary} (hq : R2 q) (s t : ℝ) :
    shared q s t - single target q s t = link (1-s-t) (q s) (q t) := by
  rw [link_comm _ (hq.section₂ s) (hq.section₂ t)]
  unfold shared single link
  congr 1
  · exact wedge_congr fun y z _ _ _ => by unfold dyad channel;ring
  exact setIntegral_congr_fun measurableSet_Icc fun z _ => by unfold productTerm channel;ring

end Interaction

end
end MaynardTaoAnalytic.Quartic

