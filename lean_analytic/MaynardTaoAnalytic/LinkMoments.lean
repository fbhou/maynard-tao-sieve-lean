module

public import MaynardTaoAnalytic.LinkForm

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Closed moments of the bilinear part of the kernel. -/
open Set Relative
namespace Interaction

def cij (i j : ℕ) : ℝ :=
  (i.factorial:ℝ)*j.factorial/(i+j+3).factorial+
    (((i+1).factorial:ℝ)*(j+1).factorial+6*(i+j).factorial)/(i+j+4).factorial
def dij (i j : ℕ) : ℝ := 2*(i+j).factorial/((i+j+3).factorial:ℝ)

lemma link_power {R : ℝ} (h : 0 ≤ R) (i j : ℕ) :
    link R (fun z => z^i) (fun z => z^j) =
      R^(i+j+3) * (R*cij i j-target*dij i j) := by
  have hd : dyad R (fun z => z^i) (fun z => z^j) =
      fun x y => R*(x^i*y^j*(R-x-y)^1)+x^(i+1)*y^(j+1)*(R-x-y)^0 := by
    funext x y;unfold dyad;ring
  have hp : productTerm R (fun z => z^i) (fun z => z^j) =
      fun x => target*(x^(i+j)*(R-x)^2)-x^(i+j)*(R-x)^3 := by
    funext x;unfold productTerm;ring
  have hf : R2 (fun x y => R*(x^i*y^j*(R-x-y)^1)) :=
    fun hx hy => (BFn.const _).mul (Grid.reg_weight R i j 1 hx hy)
  have hg : R2 (fun x y => x^(i+1)*y^(j+1)*(R-x-y)^0) :=
    fun hx hy => Grid.reg_weight R (i+1) (j+1) 0 hx hy
  have ha : IntegrableOn (fun x => target*(x^(i+j)*(R-x)^2)) (Icc 0 R) :=
    (by fun_prop : Continuous (fun x : ℝ => target*(x^(i+j)*(R-x)^2))).continuousOn.integrableOn_Icc
  have hb : IntegrableOn (fun x => x^(i+j)*(R-x)^3) (Icc 0 R) :=
    (by fun_prop : Continuous (fun x : ℝ => x^(i+j)*(R-x)^3)).continuousOn.integrableOn_Icc
  rw [link,hd,hp,wedge_add hf hg,wedge_scale,wedge_beta h,wedge_beta h,integral_sub ha hb,
    integral_const_mul,beta h,beta h,cij,dij,
    show i+1+(j+1)+0+2=i+j+4 by omega,
    show i+j+1+2=i+j+3 by omega,show i+j+2+1=i+j+3 by omega,show i+j+3+1=i+j+4 by omega]
  norm_num only [show (0:ℕ).factorial = 1 by decide,show (1:ℕ).factorial = 1 by decide,
    show (2:ℕ).factorial = 2 by decide,show (3:ℕ).factorial = 6 by decide,Nat.cast_one,Nat.cast_ofNat]
  ring

lemma cTerm_cast (i j : ℕ) (h : i+j ≤ 70) :
    (cTerm i j:ℝ) = (digits:ℝ)*sizeD*cij i j := by
  have h₁ : (i+j+3).factorial ∣ sizeD := Nat.factorial_dvd_factorial (by omega)
  have h₂ : (i+j+4).factorial ∣ sizeD := Nat.factorial_dvd_factorial (by omega)
  rw [cTerm,Int.cast_mul,Int.cast_natCast,Nat.cast_add,Nat.cast_mul,
    Nat.cast_div h₁ (by positivity),Nat.cast_mul,Nat.cast_mul,
    Nat.cast_div h₂ (by positivity),cij]
  push_cast;ring

lemma dTerm_cast (i j : ℕ) (h : i+j ≤ 70) :
    (dTerm i j:ℝ) = -(digits:ℝ)*sizeD*target*dij i j := by
  have h₁ : (i+j+3).factorial ∣ sizeD := Nat.factorial_dvd_factorial (by omega)
  have hd := digits_pos
  rw [dTerm,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Nat.cast_div h₁ (by positivity),dij,target]
  push_cast;field_simp

end Interaction

end
end MaynardTaoAnalytic.Quartic

