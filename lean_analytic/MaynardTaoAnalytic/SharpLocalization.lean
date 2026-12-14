module

public import MaynardTaoAnalytic.UniformMoments

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The localization cost of any coordinate sum is controlled by
the fourth moment. The spherical partition can be avoided by polarizing
two affine shifts of this sum. -/
open Finset
variable {n : ℕ} {u : Fin (n+1) → ℝ} {f : L2Simplex (n+1)} {q H : ℝ}

def X (S : Finset (Fin n)) (x : Vec n) := ∑ i ∈ S,x i

lemma X_test (S : Finset (Fin n)) : Test (X S) := by
  refine ⟨by unfold X;fun_prop,fun x hx => ⟨sum_nonneg fun i _ => hx.1 i,?_⟩⟩
  exact (sum_le_univ_sum_of_nonneg hx.1).trans hx.2

lemma X_eq (S : Finset (Fin n)) (f : L2Simplex n) : (X_test S).act f = groupAxis S f :=
  Lp.ext (((X_test S).ae f).trans (groupAxis_ae S f).symm)

lemma X_fixed (S : Finset (Fin (n+1))) (i : Fin (n+1)) : Fixed i (X (S.erase i)) := by
  intro x t; exact sum_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _

def localized (u : Fin (n+1) → ℝ) (q : ℝ) (g : L2Simplex (n+1)) :=
  q*‖g‖^2 - ⟪g,A_u u g⟫

lemma local_cost (he : A_u u f = q • f) (hu : ∀ i,0 ≤ u i) (S : Finset (Fin (n+1))) :
    localized u q (groupAxis S f) ≤ ∑ i, u i*ab f (A_op i f) (fun x => x i^2) := by
  have h := eigen_localize he hu (X_test S) (fun i => (coord_test i).pow 2)
    (B:=1) (fun i => ⟨X (S.erase i),X_test _,X_fixed S i,by
      intro x _
      unfold X
      by_cases hi : i ∈ S
      · rw [sum_erase_eq_sub hi,sub_sub_cancel,one_mul]
      · rw [Finset.erase_eq_of_notMem hi,sub_self,zero_pow (by norm_num),one_mul]
        exact sq_nonneg _⟩)
  rw [← (X_test S).norm f,X_eq,one_mul] at h
  exact h

lemma local_young (hu : ∀ i,0 ≤ u i) (hu1 : ∀ i,u i ≤ 1)
    (f : L2Simplex (n+1)) (t : ℝ) :
    2*t*(∑ i,u i*ab f (A_op i f) (fun x => x i^2)) ≤
      t^2*E f (axisSum 4) + fiberEnergy u f := by
  have h₀ : ∑ i,E f (fun x => x i^4) = E f (axisSum 4) := by
    unfold E
    rw [← integral_finsetSum _ (fun i _ => ((coord_test i).pow 4).ev_int f)]
    simp only [← sum_mul,axisSum]
  rw [← h₀,Finset.mul_sum,Finset.mul_sum,fiberEnergy,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let g := A_op i f
  have ha := ((coord_test i).pow 2).ab_int f g
  have hb := ((coord_test i).pow 4).ev_int f
  have hc := (Lp.memLp g).integrable_sq
  have hn : ‖A_op i f‖^2 = ∫ x,(g x)^2 ∂μSimplex (n+1) := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,g,sq]
  rw [hn,ab,E,← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add (hb.const_mul _) (hc.const_mul _)]
  refine integral_mono_ae ((ha.const_mul _).const_mul _) ((hb.const_mul _).add (hc.const_mul _)) ?_
  refine Eventually.of_forall fun x => ?_
  have h := mul_nonneg (hu i) (sq_nonneg (t * (x i)^2 * |f x| - |g x|))
  simp only [sub_sq,mul_pow,sq_abs] at h
  have hh := mul_le_of_le_one_left (show 0 ≤ t^2*x i^4*(f x)^2 by positivity) (hu1 i)
  change 2*t*(u i*(x i^2 * |f x*g x|)) ≤ t^2*(x i^4*(f x)^2) + u i*(g x)^2
  rw [abs_mul]
  linarith

lemma output_zero (h : EigenWindow H u f q) (ht : limitSize H 1 ≤ M_var u) :
    fiberEnergy u f ≤ 1+2*momentConstant H 1 := by
  have h₁ := output_bound h.nonneg h.eigen h.le 0
  have h₂ := slack_young 0 (M_var u) f
  have h₃ := cost_young h.nonneg h.upper 0 1 f
  have h₄ := joint_moment h 1 ht
  have he : output 0 u f = fiberEnergy u f := by simp only [output,moment_zero,fiberEnergy]
  rw [he,lip] at h₁
  rw [he] at h₃
  rw [moment_zero,h.unit] at h₂
  norm_num at h₁ h₂ h₃ h₄
  have hx : 1 ≤ M_var u^2 := one_le_pow₀ (by linarith [h.threshold])
  linarith [mul_le_mul_of_nonneg_right hx (moment_pos 1 f)]

theorem sharp_localization (h : EigenWindow H u f q) (ht : limitSize H 2 ≤ M_var u)
    (S : Finset (Fin (n+1))) :
    M_var u^2 * localized u q (groupAxis S f) ≤
    momentConstant H 2 + 1 + 2 * momentConstant H 1 := by
  have h₁ := local_cost h.eigen h.nonneg S
  have h₂ := local_young h.nonneg h.upper f (M_var u^2)
  have h₄ := joint_moment h 2 ht
  have hx : E f (axisSum 4) ≤ moment 2 f := by
    apply (axisSum_test (by norm_num : 2 ≤ 4)).mono f (W_test.pow 2)
    intro x hx
    refine (axis_power (by norm_num : 2 ≤ 4) hx).trans_eq ?_
    rw [show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt (W_test.range x hx).1]
  have ho := output_zero h (le_trans (le_max_left _ _) ht)
  have hp := momentConstant_pos h.size 2
  have hp' := momentConstant_pos h.size 1
  norm_num at h₄
  linarith [mul_le_mul_of_nonneg_left hx (pow_nonneg (M_var_nonneg u) 4),
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg (M_var u))]

end
end MaynardTaoAnalytic.Moments

