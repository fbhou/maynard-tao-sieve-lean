module

public import Adjacent
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import WindowRate

@[expose] public section

/-! Simultaneous restriction of a finite orthogonal family of upper eigenvectors.
The cost of each level is charged against a single unit vector on the face. -/
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap
open scoped Classical RealInnerProductSpace
noncomputable section

variable {ι : Type*} {n : ℕ}

theorem all_upper_levels
    (s : Finset ι)
    (f : ι → L2Simplex (n+3)) (lam : ι → ℝ)
    (hf : ∀ i, f i ≠ 0)
    (ho : ∀ i j, i ≠ j → ⟪f i, f j⟫ = 0)
    (hl : ∀ i, Mk_val (n+2) < lam i)
    (he : ∀ i, A_u (units (n+3)) (f i) = lam i • f i) :
    let x := fun i => lam i - Mk_val (n+2)
    let N : ℝ := ↑(n+3:ℕ)
    (∑ i ∈ s, max 0 (x i*(N*(x i+gap n)-1))) ≤ gap n := by
  intro x N
  choose F hF using fun i => Low.continuous_eigen (units_pos (n+3))
    ((boundary (n+1)).trans_lt (hl i)) (he i)
  let h := fun i => toL2 (integrated (F i))
  let v := Fhat (units_pos (n+2))
  have hc (i) : h i ≠ 0 ∧
      x i*(N*(x i+gap n)-1) ≤ gap n * (⟪h i,v⟫^2 / ‖h i‖^2) := by
    have ha : toL2 (F i) ≠ 0 := by rw [hF];exact hf i
    exact marginal_above ha (hl i) (by rw [hF];exact he i)
  have horth (i j : ι) (hij : i ≠ j) : ⟪h i,h j⟫ = 0 := by
    unfold h
    rw [inner_integrated,hF,hF]
    have hs := Low.sum_line_pair
      (eigenspace_above_Mk_prev_symmetric (hl i) (he i))
      (eigenspace_above_Mk_prev_symmetric (hl j) (he j))
    rw [he,real_inner_smul_left,ho i j hij,mul_zero] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (by positivity)
  let W := fun i => ‖h i‖⁻¹ • h i
  have hw : Orthonormal ℝ W := by
    constructor
    · intro i
      unfold W
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hc i).1)]
    · intro i j hij
      simp only [W,real_inner_smul_left,real_inner_smul_right,horth i j hij,mul_zero]
  have hp : 0 ≤ gap n := (spectralGap_Mk_lt_inv n).1.le
  have hv : ‖v‖ = 1 := (Fhat_spec _).1
  have hb := hw.sum_inner_products_le (s := s) v
  rw [hv,one_pow] at hb
  calc
    _ ≤ ∑ i ∈ s, gap n * ‖⟪W i,v⟫‖^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply max_le (mul_nonneg hp (sq_nonneg _))
      refine (hc i).2.trans_eq ?_
      rw [Real.norm_eq_abs,sq_abs]
      unfold W
      rw [real_inner_smul_left]
      ring
    _ ≤ gap n := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right hp hb

end
end XorOpenProblems.Face

