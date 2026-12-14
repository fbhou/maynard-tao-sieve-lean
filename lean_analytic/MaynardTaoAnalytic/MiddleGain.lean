module

public import MaynardTaoAnalytic.EdgeGain
public import MaynardTaoAnalytic.PairMismatch
public import MaynardTaoAnalytic.RowProduct
public import MaynardTaoAnalytic.MiddleIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Recovery of the constant from the intermediate range of radii. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D K y : ℝ} {F : Vec (n+1) → ℝ}

def midLoss (K r j : ℝ) := j+(2+K)*(2*r+j)

lemma Model.edge_profile (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) (hy : 0 ≤ y) :
    edge B F y ≤ J B F*(ell m D y/m) := by
  rw [← w_int_zero hm0 hd0 hy,← integral_const_mul]
  exact setIntegral_mono_on ((hf.toFit.resp_bdd B).intervalInt _ _)
    ((w_cont hm0 hd0 le_rfl).integrableOn_Icc.integrable.const_mul _) measurableSet_Icc
    (fun _ h => (hf.resp_le hm hd hm0 hd0 h.1).trans_eq (mul_comm _ _))

lemma Model.cross_profile (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D)
    (hk : 0 ≤ K) (hy : 0 < y) (hu : y ≤ hi m D K) :
    J B F*(ell m D y/(m^2*y)) - midLoss K (excess T D (J B F)) (J B F/m^2) ≤ cross F y := by
  have h₁ : m*y ≤ K*D := by rw [mul_comm,← le_div_iff₀ hm0];exact hu
  refine le_trans ?_ (hf.cross_estimate hm hd hm0 hd0 hy.le hk h₁)
  rw [w_product hm0 hd0 (by linarith : T = m+D) hy,midLoss,sub_div]
  have ht : 0 < T := by linarith
  have hs : ell m T y ≤ y :=
    (ell_le hm0 ht hy.le).trans ((div_le_iff₀ ht).mpr (by nlinarith))
  have hx : J B F*(ell m T y/(m^2*y)) ≤ J B F/m^2 := by
    have h := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hs (by positivity : 0 ≤ m^2*y)) (J_nonneg B F)
    exact h.trans_eq (by field_simp)
  linarith only [hx]

lemma Model.mass_lower (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) :
    m*D ≤ J B F := by
  have ht : 0 < T := by linarith
  have h := hf.excess_nonneg hm hd hm0 hd0
  rw [excess,sub_nonneg,le_div_iff₀ (by positivity)] at h
  nlinarith

theorem Model.middle_gain (hf : Model (Fin.snoc a B) T F)
    (hm : m = M_var_any a) (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D)
    (hk : 0 ≤ K) (hy : 0 < y) (hu : y ≤ hi m D K) :
    kernel m D y / m - 2*(1/(m*y))*midLoss K (excess T D (J B F)) (J B F/m^2) ≤
      2*(1/(m*y))*cross F y - (1/(m*y))^2*edge B F y := by
  have h₁ := mul_le_mul_of_nonneg_left (hf.cross_profile hm hd hm0 hd0 hk hy hu)
    (by positivity : 0 ≤ 2*(1/(m*y)))
  have h₂ := mul_le_mul_of_nonneg_left (hf.edge_profile hm hd hm0 hd0 hy.le)
    (sq_nonneg (1/(m*y)))
  have h₃ : kernel m D y/m ≤ 2*(1/(m*y))*(J B F*(ell m D y/(m^2*y))) -
      (1/(m*y))^2*(J B F*(ell m D y/m)) := by
    unfold kernel
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (hf.mass_lower hm hd hm0 hd0) (ell_nonneg hm0 hd0 hy.le)]
  linarith only [h₁,h₂,h₃]

end
end MaynardTaoAnalytic.Relative

