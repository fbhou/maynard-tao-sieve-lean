module

public import MaynardTaoAnalytic.AngularMoments

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Convert the two triangular moment computations to
three-coordinate integrals. -/
open Set Grid Certificate Relative
namespace Angular

variable {R : ℝ} {i j k : ℕ}

lemma reg_diag (R : ℝ) (i j k : ℕ) : R3 (diag R i j k) :=
  fun hx hy hz => ((bPow ((((BFn.const _).sub hx).sub hy).sub hz) k).mul
    (bPow hx (i+j))).mul (small_reg hy hz).sq

lemma reg_cross (R : ℝ) (i j k : ℕ) : R3 (cross R i j k) :=
  fun hx hy hz => ((bPow ((((BFn.const _).sub hx).sub hy).sub hz) k).mul
    ((bPow hx i).mul (small_reg hx hz))).mul ((bPow hy j).mul (small_reg hy hz))

lemma reg_S (i : ℕ) : R3 (S i) :=
  fun hx hy hz => (((bPow hx i).mul (small_reg hy hz)).add
    ((bPow hy i).mul (small_reg hx hz))).add ((bPow hz i).mul (small_reg hx hy))

lemma diag_power (hi : i+j+k ≤ 6) :
    ((coefficient i j k):ℝ) =
      unitD*((i+j).factorial:ℝ)*k.factorial/(i+j+k+1).factorial := by
  have hd : (i+j+k+1).factorial ∣ unitD := Nat.factorial_dvd_factorial (by omega)
  rw [coefficient,Nat.cast_mul,Nat.cast_div hd (by positivity)]
  push_cast;ring

lemma single_integral (hr : 0 ≤ R) (h : i+j+k ≤ 6) :
    (coefficient i j k : ℝ) * Z.val R (singleNum i j k) =
      (denG:ℝ)*unitD*capD*cone R (diag R i j k) := by
  have hn : Test.sqArray.length+width Test.sqArray ≤ cap i j k + 1 := by
    have := Test.size_sq
    unfold cap;omega
  have hd : massDen (cap i j k) 0 0 (i+j+k+1)=capD := by
    rw [massDen,cap,show 100-(i+j+k+3)+(0+0+(i+j+k+1)+2) = 100 by omega]
    rfl
  rw [singleNum,mass_result hr _ _ _ _ hn,hd,third_row (reg_diag _ _ _ _),← mul_assoc,
    ← wedge_scale,← wedge_scale]
  refine wedge_congr fun y z hy hz hs => ?_
  have hg : 0 ≤ R-y-z := by linarith
  have he (x : ℝ) : diag R i j k x y z = x^(i+j)*(R-y-z-x)^k*small y z^2 := by
    rw [diag,show R-x-y-z=R-y-z-x by ring];ring
  simp_rw [he,integral_mul_const]
  rw [beta hg,diag_power h,denG_val,small,trial,weight2,Test.sqArray,times_val]
  have hh := digits_pos
  simp only [pow_zero,one_mul]
  field_simp

lemma cross_fiber (y z : ℝ) (hz : 0 ≤ z) (hi : i+j+k ≤ 6) :
    (denG:ℝ)*unitD*(∫ x in Icc 0 z,cross R i j k x (z-x) y) =
      weight2 R 0 (i+j+1) k y z * val y z (angular i j) := by
  have he (x : ℝ) : cross R i j k x (z-x) y =
      (R-y-z)^k/(denG:ℝ) *
      ((x^i*val y x (swap coarse))*((z-x)^j*val y (z-x) (swap coarse))) := by
    have hp := digits_pos
    rw [cross]
    unfold small trial
    rw [val_swap,val_swap,denG_val,show R-x-(z-x)-y=R-y-z by ring]
    ring
  have hn : i+j+(swap coarse).length+(swap coarse).length ≤ 64 := by have := shape;omega
  have hh := (full_convolution hz y _ _ i j hn).symm
  simp_rw [he]
  rw [integral_const_mul,weight2,pow_zero,one_mul,angular]
  have h₁ : (denG:ℝ) ≠ 0 := by norm_num [denG]
  rw [show ∀ v : ℝ,(denG:ℝ)*unitD*((R-y-z)^k/denG*v) =
      (R-y-z)^k*(unitD*v) by intro v;field_simp]
  rw [hh];ring

lemma cross_integral (hr : 0 ≤ R) (h : i+j+k ≤ 6) :
    Z.val R (crossNum i j k) = (denG:ℝ)*unitD*capD*cone R (cross R i j k) := by
  have hn : (angular i j).length+width (angular i j) ≤ cap i j k + 1 := by
    have := size_angular i j
    unfold cap;omega
  have hd : massDen (cap i j k) 0 (i+j+1) k=capD := by
    rw [massDen,cap,show 100-(i+j+k+3)+(0+(i+j+1)+k+2) = 100 by omega]
    rfl
  rw [crossNum,mass_result hr _ _ _ _ hn,hd,along_sum (reg_cross _ _ _ _),
    mul_comm ((denG:ℝ)*unitD) (capD:ℝ),mul_assoc (capD:ℝ)]
  congr 1
  rw [← wedge_scale]
  exact wedge_congr fun y z _ hz _ => (cross_fiber y z hz h).symm

end Angular

end
end MaynardTaoAnalytic.Quartic

