module

public import MarkedRows

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A projected form estimate with a marked last position. -/

variable {n : ℕ} {u : Fin (n+2) → ℝ} {q : ℝ}

def charge (hu : ∀ i, 0 < u i) :=
  (1+Real.log (M_var u / spectralGap hu))/M_var u

lemma integral_price (hu : ∀ i, 0 < u i) (q : ℝ)
    (h : CSimplex (n+2)) (ho : ⟪toL2 h,Fhat hu⟫ = 0)
    {F : Vec (n+3) → ℝ} (hf : Fit 1 F) :
    qForm (Fin.snoc u q) F - q*mass (Relative.marginal F) +
      2*q*Relative.dot (Relative.marginal F) (extSimplex h) ≤
    M_var u*mass F + q^2*‖toL2 h‖^2*charge hu := by
  have hg := (spectralGap_pos hu).1
  have hp := reciprocal_cont (M_var u) hg
  have he : charge hu =
      ∫ t in Icc (0:ℝ) 1, reciprocal (M_var u) (spectralGap hu) t :=
    (reciprocal_integral hg (gap_le hu)).symm
  have hi := (hf.q_int u).integrableOn (s:=Icc (0:ℝ) 1)
  have hj := ((hf.dot_int (ext_fit h)).intervalInt 0 1).integrable.const_mul (2*q)
  have hk := (hf.mass_int.integrableOn (s:=Icc (0:ℝ) 1)).integrable.const_mul (M_var u)
  have hl := (hp.continuousOn.integrableOn_Icc (a:=0) (b:=1)
    (μ:=(volume : Measure ℝ))).integrable.const_mul (q^2*‖toL2 h‖^2)
  rw [he,hf.q_rows,hf.energy_last,add_sub_cancel_right,hf.dot_marg (ext_fit h),hf.mass_rows,
    ← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add hi hj,← integral_add hk hl,integral_Icc_eq_integral_Ioo,
    integral_Icc_eq_integral_Ioo]
  apply setIntegral_mono_on
  · exact IntegrableOn.mono_set (s:=Ioo (0:ℝ) 1) (t:=Icc (0:ℝ) 1)
      (hi.integrable.add hj) Ioo_subset_Icc_self
  · exact IntegrableOn.mono_set (s:=Ioo (0:ℝ) 1) (t:=Icc (0:ℝ) 1)
      (hk.add hl) Ioo_subset_Icc_self
  · exact measurableSet_Ioo
  exact fun t ht => row_price hu h ho q ht (hf.row t)

lemma integrated_marginal (f : CSimplex (n+3)) :
    Relative.marginal (extSimplex f) = extSimplex (integrated f) := by
  rw [ext_integrated]
  funext y
  simp only [Relative.marginal,row,slice,T_op,onSimplex_extSimplex]

lemma dual_price (hu : ∀ i,0 < u i) (hq : 0 < q) (hcost : q*charge hu ≤ 1)
    (f : CSimplex (n+3)) (h : CSimplex (n+2)) (ho : ⟪toL2 h,Fhat hu⟫ = 0) :
    ⟪toL2 f,A_u (Fin.snoc u q) (toL2 f)⟫ ≤
      M_var u*‖toL2 f‖^2+q*‖toL2 (integrated f)-toL2 h‖^2 := by
  have h₁ := integral_price hu q h ho (ext_fit f)
  rw [raw_form (ext_fit f).trial,mass_lift (ext_fit f).trial,ext_lift,integrated_marginal,
      dot_lift (ext_fit (integrated f)).trial,mass_lift (ext_fit (integrated f)).trial,
      ext_lift] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hcost (mul_nonneg hq.le (sq_nonneg ‖toL2 h‖))
  rw [norm_sub_sq_real]
  linarith only [h₁,h₂]

theorem price_test (hu : ∀ i,0 < u i) (hq : 0 < q) (hcost : q*charge hu ≤ 1)
    (v : CSimplex (n+2)) (hv : toL2 v = Fhat hu) (f : CSimplex (n+3)) :
    ⟪toL2 f,A_u (Fin.snoc u q) (toL2 f)⟫ ≤
      M_var u*‖toL2 f‖^2+q*⟪toL2 (Charge.column v),toL2 f⟫^2 := by
  let a := ⟪toL2 (integrated f),Fhat hu⟫
  let h := integrated f - a • v
  have h₀ : toL2 h = toL2 (integrated f)-a • Fhat hu := by
    rw [show h=integrated f-a • v from rfl,map_sub,map_smul,hv]
  have ho : ⟪toL2 h,Fhat hu⟫ = 0 := by
    rw [h₀,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,(Fhat_spec hu).1]
    unfold a
    ring
  have hb := dual_price hu hq hcost f h ho
  rw [h₀,sub_sub_cancel,norm_smul,Real.norm_eq_abs,(Fhat_spec hu).1,mul_one,sq_abs] at hb
  rw [Charge.column_pair,hv,real_inner_comm (toL2 (integrated f)) (Fhat hu)]
  exact hb

end
end XorOpenProblems.Marked

