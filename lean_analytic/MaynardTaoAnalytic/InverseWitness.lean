module

public import MaynardTaoAnalytic.CornerDual
public import MaynardTaoAnalytic.ExponentialBarrier

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact parametric elimination on the corner form. The vector G
represents a polynomial in x whose coefficients depend on the fiber
length L. Integration is performed on these polynomials before any
bound is applied. -/
open Set Low Relative
namespace Family

def resid (ψ : RP) : Poly := add [1] (scale (-1) (dilate ψ))
def image (d : RP) (G : Poly) : Poly := 0 :: add (scale d G) (antider 0 (reflect G))
def equation (d ψ H : RP) (G : Poly) :=
  zero (add (image d G) (scale (-H) (resid ψ)))
def cost (ψ : RP) (G : Poly) := average (times G (resid ψ))

lemma resid_val (ψ : RP) (L x : ℝ) :
    ev L x (resid ψ) = 1-dil ψ.ev L x := by
  rw [resid,add_val,scale_val,dilate_val,RP.ev_neg,RP.ev_one,ev,ev,RP.ev_one,dil]
  ring

lemma image_val (d : RP) (G : Poly) (L : ℝ) {x : ℝ} (hx : x ∈ I) :
    ev L x (image d G) = d.ev L*x*ev L x G+∫ y in Icc (1-x) 1,ev L y G := by
  have he : (∫ y in Icc (1-x) 1,ev L y G) = ∫ y in Icc (0:ℝ) x,ev L y (reflect G) := by
    simp_rw [reflect_val]
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_comp_sub_left
        (fun y => ev L y G) 1,sub_zero,intervalIntegral.integral_of_le (complement_mem hx).2]
  rw [image,ev,RP.ev_zero,add_val,scale_val,he,int_val _ _ hx.1]
  ring

lemma equation_correct {d ψ H : RP} {G : Poly} (h : equation d ψ H G = true)
    (L : ℝ) (x : ℝ) (hx : x ∈ I) :
    d.ev L*x*values G L x+(∫ y in Icc (1-x) 1,values G L y) =
      H.ev L*(1-dil ψ.ev L x) := by
  have hz := zero_val (p:=add (image d G) (scale (-H) (resid ψ))) h L x
  rw [add_val,image_val _ _ _ hx,scale_val,RP.ev_neg,resid_val] at hz
  unfold values;linarith only [hz]

lemma cost_val (ψ : RP) (G : Poly) (L : ℝ) :
    (cost ψ G).ev L = ∫ x in I,values G L x * (1-dil ψ.ev L x) := by
  rw [cost,average_val]
  simp_rw [times_val,resid_val];rfl

theorem covers {d ψ H m : RP} {G : Poly} {k : ℕ}
    (h₀ : (H-1).nonneg k = true) (he : equation d ψ H G = true)
    (hc : (H*(1-m)-cost ψ G).nonneg k = true)
    {L μ : ℝ} (hL : L ∈ I) (hd : 1/2 ≤ d.ev L) (hm : 0 < μ) (hm' : μ ≤ m.ev L) :
    Covers (d.ev L) μ (dil ψ.ev L) := by
  have hH := RP.le h₀ hL
  rw [RP.ev_one] at hH
  have hv := RP.le hc hL
  rw [RP.ev_mul,RP.ev_sub,RP.ev_one,cost_val] at hv
  have ht : Continuous (dil ψ.ev L) := ψ.cont.comp (by fun_prop : Continuous (fun x => L*x))
  exact continuous_dual (cont G L) ht hd (zero_lt_one.trans_le hH) hm
    (equation_correct he L) (hv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hm' _)
      (zero_le_one.trans hH)))

end Family

end
end MaynardTaoAnalytic.Certificate

