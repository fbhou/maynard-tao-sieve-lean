module

public import MarkedKernel

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Slice estimates for a positive core, without any equality assumption
on its first gap. -/
variable {n : ℕ} {u : Fin (n+2) → ℝ} {F : Vec (n+2) → ℝ}

lemma raw_form {d : ℕ} {f : Vec (d+1) → ℝ} (hf : Trial f)
    (a : Fin (d+1) → ℝ) : qForm a f = ⟪hf.lift,A_u a hf.lift⟫ := by
  simp only [qForm,hf.energy_eq,A_u,FunLike.coe_sum,Finset.sum_apply,
    inner_sum,smul_apply,real_inner_smul_right]

lemma dot_lift {d : ℕ} {f : Vec d → ℝ} (hf : Trial f) (h : CSimplex d) :
    Relative.dot f (extSimplex h) = ⟪hf.lift,toL2 h⟫ := by
  rw [L2Simplex.inner_eq_integral_onSimplex]
  exact (integral_congr_ae ((Count.trial_raw_ae hf).mul (ext_ae h))).symm

lemma mass_lift {d : ℕ} {f : Vec d → ℝ} (hf : Trial f) :
    mass f = ‖hf.lift‖^2 := hf.norm.symm

lemma cost_pos (hu : ∀ i, 0 < u i) : 0 < M_var u :=
  lt_of_le_of_lt (B_const_nonneg _) ((B_const_le_lambda2 hu).trans_lt (lambda2_lt_M_var hu))

lemma gap_le (hu : ∀ i, 0 < u i) : spectralGap hu ≤ M_var u :=
  (spectralGap_pos hu).2.trans (sub_le_self _ (B_const_nonneg _))

lemma loss_perp (hu : ∀ i, 0 < u i) (f : L2Simplex (n+2)) :
    spectralGap hu * (‖f‖^2-⟪f,Fhat hu⟫^2) ≤ M_var u * ‖f‖^2 - ⟪f,A_u u f⟫ := by
  let x := Q_perp hu f
  have hl : ‖A_u u x.1‖ ≤ lambda2 hu * ‖x.1‖ :=
    (A_u_perp hu).le_opNorm x
  have he : ⟪x.1,A_u u x.1⟫ ≤ lambda2 hu * ‖x.1‖^2 := by
    calc
      _ ≤ ‖x.1‖ * ‖A_u u x.1‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      _ ≤ ‖x.1‖ * (lambda2 hu * ‖x.1‖) := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      _ = _ := by ring
  have hv := Fhat_spec hu
  have hc : ⟪Fhat hu,A_u u f⟫ = M_var u * ⟪f,Fhat hu⟫ := by
    have hs : ⟪A_u u (Fhat hu),f⟫ = ⟪Fhat hu,A_u u f⟫ := A_u_isSymmetric u _ _
    rw [← hs,hv.2.2,real_inner_smul_left,real_inner_comm f]
  have hz : x.1 = f-⟪f,Fhat hu⟫ • Fhat hu := Q_perp_coe _ _
  simp only [hz,norm_sub_sq_real,inner_sub_left,map_sub,map_smul,hv.2.2,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,hc,real_inner_self_eq_norm_sq,hv.1,norm_smul,
    Real.norm_eq_abs,mul_one,sq_abs] at he
  unfold spectralGap
  linarith only [he]

lemma row_price (hu : ∀ i, 0 < u i) (h : CSimplex (n+2))
    (ho : ⟪toL2 h,Fhat hu⟫ = 0) (q : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (hf : Fit (1-t) F) :
    qForm u F + 2*q*Relative.dot F (extSimplex h) ≤
      M_var u * mass F + q^2*‖toL2 h‖^2*reciprocal (M_var u) (spectralGap hu) t := by
  have hx := (hf.widen (sub_le_self _ ht.1.le)).trial
  have hsum := qForm_bound hf (sub_pos.mpr ht.2) u
  change qForm u F ≤ (1-t) * M_var u * mass F at hsum
  rw [raw_form hx,mass_lift hx] at hsum
  rw [raw_form hx,mass_lift hx,dot_lift hx,reciprocal]
  rcases le_total (M_var u*t) (spectralGap hu) with ha | ha
  · rw [max_eq_left ha]
    have h₁ := projected_square hx.lift (Fhat hu) (toL2 h) (Fhat_spec hu).1 ho
      (spectralGap_pos hu).1 q
    linarith only [h₁,loss_perp hu hx.lift]
  · rw [max_eq_right ha]
    have h₁ := dual_square hx.lift (toL2 h) (mul_pos (cost_pos hu) ht.1) q
    linarith only [h₁,hsum]

end
end XorOpenProblems.Marked

