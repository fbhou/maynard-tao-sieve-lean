module

public import MaynardTaoAnalytic.TriangleDomain
public import MaynardTaoAnalytic.KrylovMonomials

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dirichlet moments on variable intervals, triangles and tetrahedra. -/
open Set Relative Krylov
variable {R : ℝ}

lemma beta (hR : 0 ≤ R) (i j : ℕ) :
    (∫ x in Icc 0 R,x^i*(R-x)^j) =
      (i.factorial:ℝ)*j.factorial/(i+j+1).factorial * R^(i+j+1) := by
  have hh := dp_beta j i R
  rw [intervalIntegral.integral_of_le hR,← integral_Icc_eq_integral_Ioc,add_comm j i] at hh
  simp only [dp] at hh
  simp_rw [div_mul_div_comm,mul_comm ((R-_)^j) _,integral_div] at hh
  field_simp at hh ⊢
  linarith only [hh]

lemma wedge_beta (hR : 0 ≤ R) (i j k : ℕ) :
    wedge R (fun x y => x^i*y^j*(R-x-y)^k) =
      (i.factorial:ℝ)*j.factorial*k.factorial/(i+j+k+2).factorial * R^(i+j+k+2) := by
  have he (x : ℝ) (hx : x ∈ Icc 0 R) :
      (∫ y in Icc 0 (R-x),x^i*y^j*(R-x-y)^k) =
        ((j.factorial:ℝ)*k.factorial/(j+k+1).factorial)*(x^i*(R-x)^(j+k+1)) := by
    simp_rw [mul_assoc (x^i)]
    rw [integral_const_mul,beta (sub_nonneg.mpr hx.2)]
    ring
  rw [wedge,setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,beta hR,
    show i+(j+k+1)+1 = i+j+k+2 by omega]
  field_simp

lemma cone_beta (hR : 0 ≤ R) (i j k l : ℕ) :
    cone R (fun x y z => x^i*y^j*z^k*(R-x-y-z)^l) =
      (i.factorial:ℝ)*j.factorial*k.factorial*l.factorial/(i+j+k+l+3).factorial *
        R^(i+j+k+l+3) := by
  have he (x : ℝ) (hx : x ∈ Icc 0 R) :
      wedge (R-x) (fun y z => x^i*y^j*z^k*(R-x-y-z)^l) =
        ((j.factorial:ℝ)*k.factorial*l.factorial/(j+k+l+2).factorial)*
          (x^i*(R-x)^(j+k+l+2)) := by
    simp_rw [mul_assoc (x^i)]
    rw [wedge_scale]
    rw [wedge_beta (sub_nonneg.mpr hx.2)]
    ring
  rw [cone,setIntegral_congr_fun measurableSet_Icc he,integral_const_mul,beta hR,
    show i+(j+k+l+2)+1 = i+j+k+l+3 by omega]
  field_simp

end
end MaynardTaoAnalytic.Quartic

