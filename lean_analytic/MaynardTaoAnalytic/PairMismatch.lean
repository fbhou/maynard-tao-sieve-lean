module

public import MaynardTaoAnalytic.RowMismatch

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Converting a deficit in the one-row bound into a loss in the
two-row correlation, using the square of a sum of two residuals. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D K y : ℝ} {F : Vec (n+1) → ℝ}

lemma pair_algebra {P Q X Y C J₀ f g K : ℝ} (hf : 0 < f) (hg : 0 < g)
    (h₁ : P ≤ f*X) (h₂ : Q ≤ g*Y)
    (h₃ : X ≤ f*J₀) (h₄ : Y ≤ g*J₀)
    (h₅ : 0 ≤ P+Q+((f+g)^2)*J₀+2*C-2*(f+g)*X-2*(f+g)*Y)
    (hk₁ : f+g ≤ K*f) (hk₂ : f+g ≤ K*g) :
    J₀*f*g - K*((J₀*f^2-P)+(J₀*g^2-Q)) ≤ C := by
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left ((add_pos hf hg).le.trans hk₁) hf
  linarith only [h₅, mul_le_mul_of_nonneg_right hk₁ (sub_nonneg.mpr h₃),
    mul_le_mul_of_nonneg_right hk₂ (sub_nonneg.mpr h₄),
    mul_le_mul_of_nonneg_left h₁ hk, mul_le_mul_of_nonneg_left h₂ hk,
    h₁,h₂,mul_le_mul_of_nonneg_left h₃ hf.le,mul_le_mul_of_nonneg_left h₄ hg.le]

lemma Model.pair_lower (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) (hy : 0 ≤ y) (hk : 0 ≤ K)
    (hY : m*y ≤ K*D) (t : ℝ) (ht : 0 ≤ t) :
    J B F*w m D t*w m D (t+y) -
      (2+K)*(defect m D B F t + defect m D B F (t+y)) ≤ corr F t (t+y) := by
  have hz := add_nonneg ht hy
  have h₁ := w_pos hm0 hd0 ht
  have h₂ := w_pos hm0 hd0 hz
  apply pair_algebra h₁ h₂ (hf.p_le hm hd hm0 hd0 ht) (hf.p_le hm hd hm0 hd0 hz)
    (hf.resp_le hm hd hm0 hd0 ht) (hf.resp_le hm hd hm0 hd0 hz)
  · have h := dot_three (hf.toFit.row_unit t) (hf.toFit.row_unit (t+y)) hf.toFit.marg
      ((w m D t + w m D (t+y))*B)
    unfold p J corr response;linarith only [h]
  · linarith [w_le hm0 hd0 ht (le_add_of_nonneg_right hy),mul_nonneg hk h₁.le]
  · suffices w m D t ≤ (1+K)*w m D (t+y) by linarith
    unfold w
    rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_nonneg hk (mul_nonneg hm0.le ht)]

lemma Model.cross_estimate (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) (hy : 0 ≤ y) (hk : 0 ≤ K)
    (hY : m*y ≤ K*D) :
    J B F*(∫ t in Icc (0:ℝ) 1,w m D t*w m D (t+y)) -
      (2+K)*(2*excess T D (J B F)+J B F/m^2) ≤ cross F y := by
  have h₁ : ContinuousOn (fun t => w m D (t+y)) (Icc (0:ℝ) 1) :=
    (w_cont hm0 hd0 hy (b:=1+y)).comp (f:=fun t => t+y) (by fun_prop)
      (fun _ h => ⟨le_add_of_nonneg_left h.1,add_le_add_left h.2 _⟩)
  have h₂ : IntegrableOn (fun t => w m D t*w m D (t+y)) (Icc (0:ℝ) 1) :=
    ((w_cont hm0 hd0 le_rfl).mul h₁).integrableOn_Icc
  have h₃ := hf.toFit.defect_int (y:=1) B hm0 hd0 le_rfl
  have h₄ : IntegrableOn (fun t => defect m D B F (t+y)) (Icc (0:ℝ) 1) :=
    minusInt ((h₁.pow 2).integrableOn_Icc.integrable.const_mul _)
      ((hf.toFit.p_bdd.shift y).intervalInt _ _)
  have h₅ : IntegrableOn (fun t => J B F*(w m D t*w m D (t+y))) (Icc (0:ℝ) 1) :=
    h₂.integrable.const_mul _
  have h₆ := (plusInt h₃ h₄).const_mul (2+K)
  have h := setIntegral_mono_on (minusInt h₅ h₆) ((hf.toFit.corr_shift y).intervalInt 0 1)
    measurableSet_Icc (fun t ht => by rw [← mul_assoc (J B F)];exact hf.pair_lower hm hd hm0 hd0 hy hk hY t ht.1)
  rw [integral_sub h₅ h₆,integral_const_mul,integral_const_mul,integral_add h₃ h₄,
    hf.defect_total B hm0 hd0 (by linarith)] at h
  refine le_trans (sub_le_sub_left ?_ _) h
  exact mul_le_mul_of_nonneg_left (by linarith [hf.defect_shift hm hd hm0 hd0 hy]) (by positivity)

end
end MaynardTaoAnalytic.Relative

