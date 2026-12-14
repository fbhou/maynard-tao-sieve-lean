module

public import MaynardTaoAnalytic.LowerTable
public import MaynardTaoAnalytic.UpperTable

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A second-moment upper enclosure for the top norm, using the
certified upper bound on the rest of the spectrum. -/
open Gap

lemma lower_spectral_form {n : ℕ} {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    (f : L2Simplex (n+2)) {b : ℝ} (hb : lambda2 hu ≤ b) (hm : b ≤ M_var u) :
    M_var u * (⟪f,A_u u f⟫ - b*‖f‖^2) ≤ ‖A_u u f‖^2 - b*⟪f,A_u u f⟫ := by
  let h := (Q_perp hu f).1
  have he : ⟪h,A_u u h⟫ ≤ b*‖h‖^2 := by
    refine (Gap.inner_le _ _).trans ?_
    have hv : ‖A_u u h‖ ≤ lambda2 hu * ‖h‖ :=
      ContinuousLinearMap.le_opNorm (A_u_perp hu) (Q_perp hu f)
    linarith only [mul_le_mul_of_nonneg_left hv (norm_nonneg h),
      mul_le_mul_of_nonneg_right hb (sq_nonneg ‖h‖)]
  have h₁ : M_var u*(⟪h,A_u u h⟫-b*‖h‖^2) ≤ ‖A_u u h‖^2-b*⟪h,A_u u h⟫ := by
    have hz := norm_sub_sq_real (A_u u h) (b • h)
    rw [real_inner_smul_right,real_inner_comm h (A_u u h),norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs] at hz
    linarith only [hz,sq_nonneg ‖A_u u h-b • h‖,mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr he)]
  have hh : ⟪A_u u f,Fhat hu⟫ = M_var u*⟪f,Fhat hu⟫ := by
    rw [show ⟪A_u u f,Fhat hu⟫ = ⟪f,A_u u (Fhat hu)⟫ from A_u_isSymmetric _ _ _,
      (Fhat_spec hu).2.2,inner_smul_right]
  unfold h at h₁
  rw [Q_perp_coe,map_sub,map_smul,(Fhat_spec hu).2.2,smul_smul,norm_sub_sq_real,norm_sub_sq_real,
    inner_sub_left,inner_sub_right,inner_sub_right] at h₁
  simp only [inner_smul_right,real_inner_smul_left,real_inner_self_eq_norm_sq,norm_smul,
    Real.norm_eq_abs,(Fhat_spec hu).1,one_pow,mul_one,mul_pow,sq_abs,
    show ⟪Fhat hu,A_u u f⟫ = ⟪A_u u f,Fhat hu⟫ from real_inner_comm _ _,hh] at h₁
  linarith only [h₁]

lemma temple {n : ℕ} {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) (f : L2Simplex (n+2))
    {b T : ℝ} (hb : lambda2 hu ≤ b) (hbT : b ≤ T)
    (h₀ : b*‖f‖^2 < ⟪f,A_u u f⟫)
    (hq : ‖A_u u f‖^2-b*⟪f,A_u u f⟫ < T*(⟪f,A_u u f⟫-b*‖f‖^2)) :
    M_var u < T := by
  by_contra! ht
  have hh := lower_spectral_form hu f hb (hbT.trans ht)
  exact (hh.trans_lt hq).not_ge (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h₀.le))

end
end MaynardTaoAnalytic.Certificate

