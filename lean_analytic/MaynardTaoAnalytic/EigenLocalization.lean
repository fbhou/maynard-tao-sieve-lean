module

public import MaynardTaoAnalytic.FiberMoments

@[expose] public section

/-! Second moment and localization bounds independent of the dimension,
the set of coordinates and the smallest weight. -/
namespace MaynardTaoAnalytic
open Real Set Filter MeasureTheory Finset
open scoped Classical RealInnerProductSpace
noncomputable section
variable {n : ℕ} {u : Fin (n+1) → ℝ}

def secondMoment (f : L2Simplex (n+1)) := ∑ i, ‖axis i f‖^2
def fiberEnergy (u : Fin (n+1) → ℝ) (f : L2Simplex (n+1)) := ∑ i, u i * ‖A_op i f‖^2

lemma eigen_energy {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) (hf : ‖f‖ = 1) :
    ⟪f,A_u u f⟫ = q := by
  rw [he,inner_smul_right,real_inner_self_eq_norm_sq,hf];ring

private lemma cross_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) {m : ℝ} (hm : 0 ≤ m) : 2*m*⟪x,y⟫ ≤ m^2*‖x‖^2 + ‖y‖^2 := by
  have h := sq_nonneg ‖m • x - y‖
  rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hm] at h
  linarith

lemma fiberEnergy_identity {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) :
    fiberEnergy u f = q * slackMass f + ∑ i, u i * ⟪axis i f,A_op i f⟫ := by
  have h : ⟪slackVector f,A_u u f⟫ = q * slackMass f := by
    rw [he,inner_smul_right,slack_form]
  rw [← h]
  simp only [fiberEnergy,fiber_norm_identity,mul_add,sum_add_distrib,A_u,
    sum_apply,smul_apply,inner_sum,inner_smul_right]

theorem eigen_second_moment (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) (hf : ‖f‖ = 1)
    (hq : 2 ≤ q) (hd : M_var u - q ≤ 1) (hm : ∑ i, weightMass (q+1) (u i) ≤ 100) :
    fiberEnergy u f ≤ 38 ∧ (M_var u)^2 * secondMoment f ≤ 2 * M_var u * (M_var u - q) + 38 := by
  let m := M_var u
  let C := ∑ i, u i * ⟪axis i f,A_op i f⟫
  have hm0 : 0 ≤ m := M_var_nonneg _
  have hqm : q ≤ m := by simpa [eigen_energy he hf,hf] using inner_A_u_le_M_var u f
  have hsl := slack_near_threshold hq hu hu1 hm f (by rw [hf,eigen_energy he hf]; simp)
  rw [hf,one_pow,mul_one] at hsl
  have hid : fiberEnergy u f = q * slackMass f + C := fiberEnergy_identity he
  have hz : m * secondMoment f ≤ (m-q) + C := by
    have h := sum_le_sum (s := univ) (fun i _ => eigen_axis_loss hu i f he)
    rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum] at h
    have ht : ∑ i, coordMass f i ≤ 1 := by
      have hsum := coord_add_slack f
      rw [hf] at hsum
      linarith [slackMass_nonneg f]
    exact h.trans (add_le_add_left (mul_le_of_le_one_right (sub_nonneg.mpr hqm) ht) C)
  have hC : 2*m*C ≤ m^2*secondMoment f + fiberEnergy u f := by
    unfold C secondMoment fiberEnergy
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (cross_bound (axis i f) (A_op i f) hm0) (hu i)
    have h' := mul_le_of_le_one_left (mul_nonneg (sq_nonneg m) (sq_nonneg ‖axis i f‖)) (hu1 i)
    linarith
  have ht : m * fiberEnergy u f ≤ m * 19 + fiberEnergy u f := by
    change m - q ≤ 1 at hd
    linarith [mul_le_mul_of_nonneg_left hz hm0,mul_le_mul_of_nonneg_left hsl hm0,
      mul_le_mul_of_nonneg_left hd hm0,congrArg (m * ·) hid]
  have hD : fiberEnergy u f ≤ 38 := by
    by_contra! h
    nlinarith [mul_pos (show 0 < m-1 by linarith) (sub_pos.mpr h)]
  refine ⟨hD, ?_⟩
  change m^2 * _ ≤ 2*m*(m-q)+38
  linarith [mul_le_mul_of_nonneg_left hz hm0]

private lemma loc_diff (i : Fin (n+1)) (S : Finset (Fin (n+1))) (f : L2Simplex (n+1)) :
    ⟪groupAxis S (groupAxis S f),A_op i f⟫ - ⟪groupAxis S f,A_op i (groupAxis S f)⟫ =
    if i ∈ S then ⟪axis i (axis i f),A_op i f⟫ - J_func i (axis i f) else 0 := by
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,← inner_A_op_self]
    let Y := groupAxis (S.erase i)
    have he : groupAxis S = axis i + Y := (add_sum_erase S axis hi).symm
    have hc (g) : A_op i (Y g) = Y (A_op i g) := groupAxis_comm (notMem_erase i S) g
    have hy (g h) : ⟪Y g,h⟫ = ⟪g,Y h⟫ := groupAxis_symm _ g h
    have h₁ : ⟪Y f,A_op i (axis i f)⟫ = ⟪axis i f,Y (A_op i f)⟫ := by
      rw [real_inner_comm,show ⟪A_op i (axis i f),Y f⟫ = ⟪axis i f,A_op i (Y f)⟫ from
        A_op_isSymmetric i _ _,hc]
    have h₂ : Y (axis i f) = axis i (Y f) := by
      apply Lp.ext
      filter_upwards [groupAxis_ae (S.erase i) (axis i f),axis_ae i f,axis_ae i (Y f),
        groupAxis_ae (S.erase i) f] with x h₁ h₂ h₃ h₄
      unfold Y at *
      rw [h₁,h₃,h₂,h₄]; ring
    rw [he,LinearMap.add_apply,LinearMap.add_apply,map_add,map_add,map_add,hc,h₂]
    simp only [inner_add_left,inner_add_right]
    have h₃ : ⟪axis i (Y f),A_op i f⟫ = ⟪axis i f,Y (A_op i f)⟫ := by
      rw [← h₂,hy]
    rw [h₃,hy (Y f),h₁]; ring
  · rw [ite_eq_right hi,groupAxis_comm hi,groupAxis_symm,sub_self]

/-- A localization by any coordinate sum costs at most the original
deficit plus a dimension-free inverse-norm error. -/
theorem groupAxis_localization (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {f : L2Simplex (n+1)} {q : ℝ} (he : A_u u f = q • f) (hf : ‖f‖ = 1)
    (hq : 2 ≤ q) (hd : M_var u - q ≤ 1) (hm : ∑ i, weightMass (q+1) (u i) ≤ 100)
    (S : Finset (Fin (n+1))) : q*‖groupAxis S f‖^2 - ⟪groupAxis S f,A_u u (groupAxis S f)⟫ ≤
      (M_var u-q) + 38/M_var u := by
  let m := M_var u
  have hqm : q ≤ m := by simpa [eigen_energy he hf,hf] using inner_A_u_le_M_var u f
  have hm0 : 0 < m := by linarith
  have h := eigen_second_moment hu hu1 he hf hq hd hm
  have ht : 2*m*(q*‖groupAxis S f‖^2 - ⟪groupAxis S f,A_u u (groupAxis S f)⟫) ≤
      m^2 * secondMoment f + fiberEnergy u f := by
    have hqf : q*‖groupAxis S f‖^2 = ⟪groupAxis S (groupAxis S f),A_u u f⟫ := by
      rw [he,inner_smul_right,groupAxis_symm,real_inner_self_eq_norm_sq]
    rw [hqf]
    simp only [A_u,sum_apply,smul_apply,inner_sum,inner_smul_right,
      ← sum_sub_distrib,← mul_sub,loc_diff,secondMoment,fiberEnergy]
    rw [Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    split
    · have hx := mul_le_mul_of_nonneg_left (cross_bound (axis i (axis i f)) (A_op i f) hm0.le) (hu i)
      have hnorm : ‖axis i (axis i f)‖ ≤ ‖axis i f‖ := by
        simpa [groupAxis] using groupAxis_norm {i} (axis i f)
      have hb := (mul_le_of_le_one_left (sq_nonneg ‖axis i (axis i f)‖) (hu1 i)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      have hj : 0 ≤ J_func i (axis i f) := integral_nonneg fun _ => sq_nonneg _
      linarith [mul_le_mul_of_nonneg_left hb (sq_nonneg m),mul_nonneg hm0.le (mul_nonneg (hu i) hj)]
    · simp only [mul_zero]; exact add_nonneg (by positivity) (mul_nonneg (hu i) (sq_nonneg _))
  change _ ≤ m-q + 38/m
  apply le_of_mul_le_mul_left _ (show 0 < 2*m by positivity)
  have hc : m * (38/m) = 38 := mul_div_cancel₀ _ hm0.ne'
  have h₂ : m^2 * secondMoment f ≤ 2*m*(m-q)+38 := h.2
  linarith [h.1]

end
end MaynardTaoAnalytic
