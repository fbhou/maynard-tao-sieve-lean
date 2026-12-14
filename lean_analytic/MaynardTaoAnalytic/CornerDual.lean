module

public import MaynardTaoAnalytic.ParametricPolynomial

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Dual witnesses for the first test in the tensor comparison.
The length is fixed in the analytic step. No numerical inverse is
treated as an assumption. -/
open Set Relative Low
variable {H d m : ℝ} {g ψ : ℝ → ℝ}

lemma dual_pair (hg : BFn g) (hp : BFn ψ) {f : ℝ → ℝ} (hf : BFn f)
    (h : ∀ x ∈ I,d*x*g x+(∫ y in Icc (1-x) 1,g y) = H*(1-ψ x)) :
    joint d f g = H * err ψ f := by
  have h₁ := (int_x (hf.mul hg)).integrable.const_mul d
  have h₂ := (((BFn.const 1).sub hp).mul hf).intervalInt 0 1 |>.integrable.const_mul H
  have he : P f g = H*err ψ f - d*wPair f g := by
    rw [P_formula,err,total1,wPair,← integral_const_mul,← integral_const_mul,
      ← integral_sub h₂ h₁]
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    linear_combination f x * h x hx
  unfold joint;linarith

theorem dual_covers (hg : BFn g) (hp : BFn ψ) (hd : 1/2 ≤ d) (hH : 0 < H)
    (hm : 0 < m)
    (h : ∀ x ∈ I,d*x*g x+(∫ y in Icc (1-x) 1,g y) = H*(1-ψ x))
    (hc : err ψ g ≤ H*(1-m)) : Covers d m ψ := by
  have he : form1 d g = H*err ψ g := by
    simpa only [joint,wPair,form1,W,sq] using dual_pair hg hp hg h
  have hu : m ≤ 1 := by
    have h₁ := form_nonneg hg hd
    rw [he] at h₁
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((nonneg_of_mul_nonneg_right h₁ hH).trans hc) hH)
  apply cover_of_error hm hu hd hp
  intro f hf
  have hx := form_cs hf hg hd
  rw [dual_pair hg hp hf h,he] at hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hH)
  linarith only [hx,mul_le_mul_of_nonneg_left hc (mul_nonneg (form_nonneg hf hd) hH.le)]

lemma nice_cut {f : ℝ → ℝ} (hf : Continuous f) : BFn (I.indicator f) :=
  BFn.nice ⟨hf.measurable,hf.continuousOn⟩

theorem continuous_dual (hg : Continuous g) (hp : Continuous ψ)
    (hd : 1/2 ≤ d) (hH : 0 < H) (hm : 0 < m)
    (h : ∀ x ∈ I,d*x*g x+(∫ y in Icc (1-x) 1,g y) = H*(1-ψ x))
    (hc : (∫ x in I,g x*(1-ψ x)) ≤ H*(1-m)) : Covers d m ψ := by
  have he : Covers d m (I.indicator ψ) := by
    refine dual_covers (nice_cut hg) (nice_cut hp) hd hH hm ?_ ?_
    · intro x hx
      have ht : (∫ y in Icc (1-x) 1,I.indicator g y) = ∫ y in Icc (1-x) 1,g y := by
        refine setIntegral_congr_fun measurableSet_Icc fun y hy => indicator_of_mem ?_ _
        exact ⟨(complement_mem hx).1.trans hy.1,hy.2⟩
      rw [indicator_of_mem hx,ht,indicator_of_mem hx]
      exact h x hx
    · refine le_trans (le_of_eq ?_) hc
      refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
      rw [indicator_of_mem hx,indicator_of_mem hx,mul_comm]
  intro f hf
  have hh : ip ψ f = ip (I.indicator ψ) f := by
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    rw [indicator_of_mem hx]
  rw [hh];exact he f hf

end
end MaynardTaoAnalytic.Certificate

