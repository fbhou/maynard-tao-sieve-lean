module

public import MaynardTaoAnalytic.SharpLine
public import MaynardTaoAnalytic.TensorComparison

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Choose the direction after the exponential change of weight.
This form separates the scalar integral from the tensor estimate. -/
open Set Relative
namespace Decay

def W (σ : ℝ) := I.indicator (fun x => exp (σ*x)-1)
def V (σ : ℝ) (φ : ℝ → ℝ) := I.indicator (fun x => exp (σ*x/2)*φ x)
def star (σ j : ℝ) (φ : ℝ → ℝ) :=
  ∫ x in I,φ x^2/(1+j*(1-exp (-(σ*x))))
def Z (σ p : ℝ) (φ : ℝ → ℝ) (x : ℝ) := V σ φ x/(1+p*W σ x)

variable {σ p : ℝ} {φ : ℝ → ℝ}

lemma w_bdd (σ : ℝ) : BFn (W σ) :=
  BFn.nice ⟨by fun_prop,by fun_prop⟩

lemma w_nn (hs : 0 ≤ σ) (x : ℝ) : 0 ≤ W σ x := by
  by_cases hx : x ∈ I
  · rw [W,indicator_of_mem hx]
    exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs hx.1))
  rw [W,indicator_of_notMem hx]

lemma v_bdd (σ : ℝ) (hf : BFn φ) : BFn (V σ φ) := by
  have h : BFn (I.indicator (fun x => exp (σ*x/2))) :=
    BFn.nice ⟨by fun_prop,by fun_prop⟩
  have he : V σ φ = fun x => I.indicator (fun y => exp (σ*y/2)) x*φ x := by
    funext x;by_cases hx : x ∈ I <;> simp [V,hx]
  rw [he];exact h.mul hf

lemma z_bdd (hs : 0 ≤ σ) (hp : 0 < p) (hf : BFn φ) :
    BFn (Z σ p φ) := by
  have hh := v_bdd σ hf
  obtain ⟨C,hC,h⟩ := hh.bounded
  refine ⟨hh.meas.div (measurable_const.add (measurable_const.mul (w_bdd σ).meas)),C,hC,?_⟩
  intro x
  have hl : 1 ≤ 1+p*W σ x := le_add_of_nonneg_right (mul_nonneg hp.le (w_nn hs x))
  rw [Z,abs_div,abs_of_pos (by linarith : 0 < 1+p*W σ x)]
  exact (div_le_self (abs_nonneg _) hl).trans (h x)

lemma star_eq (σ p : ℝ) (φ : ℝ → ℝ) :
    star σ (p-1) φ=ip (V σ φ) (Z σ p φ) := by
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hi : x ∈ I := hx
  have he : 1+(p-1)*(1-exp (-(σ*x))) = (1+p*(exp (σ*x)-1))/exp (σ*x) := by
    rw [Real.exp_neg];field_simp;ring
  rw [he,Z,V,W,indicator_of_mem hi,indicator_of_mem hi,
    ← mul_div_assoc,← sq,div_div_eq_mul_div,mul_pow,sq (exp _),← exp_add,
    show σ*x/2+σ*x/2=σ*x by ring,mul_comm (exp _)]

lemma star_nn (hs : 0 ≤ σ) (hp : 0 < p) (φ : ℝ → ℝ) : 0 ≤ star σ (p-1) φ := by
  rw [star_eq]
  refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
  rw [Z,← mul_div_assoc,← sq]
  exact div_nonneg (sq_nonneg _) (add_nonneg zero_le_one (mul_nonneg hp.le (w_nn hs x)))

lemma one_direction (hs : 0 ≤ σ) (hp : 0 < p) (hf : BFn φ) :
    ∃ u,BFn u ∧ size u=1 ∧ ∀ f,BFn f →
    ip (V σ φ) f^2 ≤ star σ (p-1) φ*(ip u f^2+p*weighted (W σ) f) := by
  have he (x) (_ : x ∈ I) : V σ φ x = (1+p*W σ x)*Z σ p φ x := by
    rw [Z,mul_div_cancel₀]
    exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hp.le (w_nn hs x))).ne'
  obtain ⟨u,hu,hU,h⟩ := direction (w_bdd σ) (fun x _ => w_nn hs x)
    (z_bdd hs hp hf) zero_lt_one hp he
  refine ⟨u,hu,hU,fun f hg => ?_⟩
  rw [star_eq]
  simpa using h f hg

end Decay

end
end MaynardTaoAnalytic.Low

