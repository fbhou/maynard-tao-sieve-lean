module

public import MaynardTaoAnalytic.CenteredError
public import MaynardTaoAnalytic.KernelCaps

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A bound for the centered approximation error, uniform in the
two variables after division by the square roots of the weights. -/
open Set Relative

variable {q : Binary} {s t : ℝ}

lemma cost_lower (hs : s ∈ Icc (0:ℝ) 1) :
    s*(1-s)^4 ≤ cost s := by
  rw [cost,le_div_iff₀ (density_pos hs)]
  exact mul_le_of_le_one_right (mul_nonneg hs.1 (by positivity))
    (by linarith [density_range hs])

lemma Profile.var_square (hq : Profile q) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    centered (variation q) s t^2 ≤ (2/100)^2*cost s*cost t := by
  have he (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : t ≤ s) :
      centered (variation q) s t^2 ≤ (2/100)^2*cost s*cost t := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hq.var_small hs ht h) 2
    rw [sq_abs] at hh
    unfold tol at hh
    have h₁ := mul_le_mul (cost_lower hs) (cost_lower ht)
      (mul_nonneg ht.1 (pow_nonneg (sub_nonneg.mpr ht.2) _)) (cost_nn hs)
    have h₂ := mul_le_mul_of_nonneg_right h (mul_nonneg ht.1
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.2) 4) (pow_nonneg (sub_nonneg.mpr ht.2) 4)))
    linarith only [hh,h₁,h₂]
  rcases le_total t s with h|h
  · exact he _ _ hs ht h
  rw [centered_swap hq.swap_var s t,mul_right_comm]
  exact he _ _ ht hs h

lemma sheet_const (a : ℝ) : sheet (fun _ _ => a) = a := by
  simp [sheet,Measure.real]

lemma sheet_open {h g : Binary} (hr : R2 h) (hg : R2 g)
    (ha : ∀ s ∈ Ioo (0:ℝ) 1,∀ t ∈ Ioo (0:ℝ) 1,h s t ≤ g s t) :
    sheet h ≤ sheet g :=
  open_bound (inner_int hr _ _ _ _) (inner_int hg _ _ _ _) fun s hs =>
    open_bound (R1.int (hr.section₂ s) _ _) (R1.int (hg.section₂ s) _ _) (ha s hs)

lemma centered_reg {K : Binary} (h : R2 K) : R2 (centered K) := by
  intro α _ x y hx hy
  have h₀ : BFn (fun _ : α => (0:ℝ)) := BFn.const 0
  exact ((h hx hy).sub ((center_reg hy).mul (h hx h₀))).sub ((center_reg hx).mul
    ((h hy h₀).sub ((center_reg hy).mul (h h₀ h₀))))

lemma Profile.var_test (hq : Profile q) : UpperTest (centered (variation q)) ((2/100)^2) := by
  intro h hr _ hm
  rw [← sheet_const ((2/100)^2)]
  refine sheet_open hr (r2_const _) ?_
  intro x hx y hy
  apply le_of_mul_le_mul_right _ (cost_pos hy)
  apply le_of_mul_le_mul_right _ (cost_pos hx)
  rw [mul_right_comm (h x y),mul_right_comm ((2/100:ℝ)^2)]
  exact (hm x hx y hy).trans (hq.var_square (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy))

theorem Profile.var_pair (hq : Profile q) {f : Unary} (hf : R1 f) :
    |pairing (centered (variation q)) f| ≤ 2/100*work f :=
  hq.var_test.pair (by norm_num) (centered_reg (K:=variation q)
    (fun hx hy => (kernel_reg hq.reg _ hx hy).sub (kernel_reg small_reg _ hx hy)))
    (centered_swap hq.swap_var) hf

end
end MaynardTaoAnalytic.Quartic

