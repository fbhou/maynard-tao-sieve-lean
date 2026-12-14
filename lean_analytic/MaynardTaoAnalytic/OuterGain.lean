module

public import MaynardTaoAnalytic.OuterIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The outer gain includes a loss of one unit on the logarithmic
scale. The middle interval will restore this constant. -/
open Set
variable {n : ℕ} {a : Fin n → ℝ} {B T m D y : ℝ} {F : Vec (n+1) → ℝ}

lemma weighted_int (hf : Fit 1 F) (B : ℝ) (hm0 : 0 < m) (hd0 : 0 < D) :
    IntegrableOn (fun t => w m D t*response B F t) (Icc (0:ℝ) 1) := by
  refine (((shape_fn hm0 hd0).mul (hf.resp_bdd B)).intervalInt 0 1).congr_fun
    (fun t ht => ?_) measurableSet_Icc
  simp only [shape_eq ht]

theorem Model.outer_lower (hf : Model (Fin.snoc a B) T F) (hm : m = M_var_any a)
    (hd : D = T-m) (hm0 : 0 < m) (hd0 : 0 < D) (hb : 0 < B) (hy : y ∈ Icc (0:ℝ) 1) :
    (1-excess T D (J B F))/B - (1+excess T D (J B F))*(1+m*y/D)/m ≤
      ∫ z in Icc y 1,outer B F (shape m D) z := by
  have ht : T = m+D := by linarith
  let U := Icc (0:ℝ) 1
  have hh := hf.toFit.outer_fn B (shape_fn hm0 hd0)
  have hi := hh.int ((volume.restrict (Icc y 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
  have h₁ := (weighted_int hf.toFit B hm0 hd0).integrable.const_mul 2
  have hw : IntegrableOn (fun t => w m D t ^ 2) U :=
    ((w_cont hm0 hd0 le_rfl).pow _).integrableOn_Icc
  have h₂ := hw.integrable.const_mul (J B F)
  have h₃ : IntegrableOn (fun t => w m D t^2*ell m D t) U :=
    (((w_cont hm0 hd0 le_rfl).pow _).mul (ell_cont hm0 hd0 le_rfl)).integrableOn_Icc
  have h₄ := h₃.integrable.const_mul (J B F)
  have h₅ := h₂.const_mul (m*y/D)
  have hu := (minusInt h₁ h₂).div_const B
  have hv := (plusInt h₄ h₅).div_const m
  unfold outer
  rw [integral_integral_swap hi]
  unfold U at *
  refine le_trans ?_ (setIntegral_mono_on (minusInt hu hv) hi.integral_prod_right
    measurableSet_Icc (fun t h => hf.outer_column hm hd hm0 hd0 hb hy h))
  rw [integral_sub hu hv,integral_div,integral_div,integral_sub h₁ h₂,
    integral_add h₄ h₅,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const_mul,w_sq_unit hm0 hd0 ht]
  have hr := hf.weighted_response hm hd hm0 hd0
  have hl := mul_le_mul_of_nonneg_left (log_moment hm0 hd0 ht) (J_nonneg B F)
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ hb.le
    unfold excess
    simp only [div_eq_mul_inv] at *
    linarith
  · apply div_le_div_of_nonneg_right _ hm0.le
    unfold excess
    simp only [div_eq_mul_inv] at *
    linarith

end
end MaynardTaoAnalytic.Relative

