module

public import KyPositions

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Variational bound for a pair of contracted vectors with the
identity as comparison Gram matrix. -/
variable {n : ℕ}

lemma prev_pair (f k : L2Simplex (n+2)) :
    (mid n-Mk_val (n+2))*(⟪f,f⟫+⟪k,k⟫) +
      gap n*(⟪f,f⟫+⟪k,k⟫-(gram f k).top) ≤
      formVal (mid n) f f+formVal (mid n) k k := by
  let G : Block := ⟨1,0,1⟩
  have hg : G.iso := by norm_num [G,Block.iso,Block.det]
  have hr : 0 ≤ (gram f k).top := by
    rw [Block.top,gram]
    exact add_nonneg ((show 0 ≤ ⟪f,f⟫ by rw [real_inner_self_eq_norm_sq];positivity).trans
      (le_max_left _ _)) (abs_nonneg _)
  have hv (x y : ℝ) : (gram f k).act x y ≤ (gram f k).top*G.act x y := by
    rw [show G.act x y=x^2+y^2 by simp [Block.act,G]]
    exact ((gram f k).envelope x y).2
  have h := ky_lower hg hr hv (mid n)
  rw [show G.tr (gram f k)=⟪f,f⟫+⟪k,k⟫ by simp [G,gram,Block.tr],
    show G.det=1 by norm_num [G,Block.det],mul_one,
    show G.tr (law (mid n) f k) =
      formVal (mid n) f f+formVal (mid n) k k by simp [G,Block.tr,Ky.law]] at h
  exact h

lemma next_floor (f : L2Simplex (n+4)) :
    -⟪f,f⟫ ≤ dim n*formVal (mid n) f f := by
  have h := inner_A_u_le_M_var (units _) f
  have h₀ : ⟪f,A_u (units _) f⟫ ≤ Mk_val (n+4)*⟪f,f⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact h
  have hn : 0 ≤ ⟪f,f⟫ := by rw [real_inner_self_eq_norm_sq];positivity
  rw [formVal]
  linarith only [mul_le_mul_of_nonneg_left h₀ (dim_pos n).le,
    mul_le_mul_of_nonneg_right (step_sizes n).2.2 hn]

end
end XorOpenProblems.Transition
