module

public import MarkedTest

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A small positive new weight over any positive core. -/
variable {n : ℕ}

theorem dense_tests (d : ℕ) : DenseRange (fun f : CSimplex d => toL2 f) := by
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ (μSimplex d) ℝ
    (p:=2) ENNReal.ofNat_ne_top
  refine hd.mono ?_
  rintro _ ⟨g,rfl⟩
  let f : CSimplex d := g.compContinuous ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨f,?_⟩
  apply Lp.ext
  filter_upwards [toL2_ae_eq f,BoundedContinuousFunction.coeFn_toLp
    (p:=2) (μ:=μSimplex d) (𝕜:=ℝ) g,ae_restrict_mem (simplex_measurableSet d)] with x hx hy hm
  rw [hx,hy,extSimplex_of_mem f hm]
  rfl

theorem extend_bound {u : Fin (n+2) → ℝ} (V : L2Simplex (n+2)) (m q : ℝ)
    (h : ∀ f : CSimplex (n+2), ⟪toL2 f,A_u u (toL2 f)⟫ ≤
       m*‖toL2 f‖^2+q*⟪V,toL2 f⟫^2) (f : L2Simplex (n+2)) :
    ⟪f,A_u u f⟫ ≤ m*‖f‖^2+q*⟪V,f⟫^2 := by
  refine (dense_tests _).induction_on (p:=fun y =>
    ⟪y,A_u u y⟫ ≤ m*‖y‖^2+q*⟪V,y⟫^2) f ?_ h
  exact isClosed_le (continuous_id.inner (A_u u).continuous)
    ((continuous_const.mul (continuous_id.norm.pow 2)).add
    (continuous_const.mul ((continuous_const.inner continuous_id).pow 2)))

lemma erase_estimate {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    {V : L2Simplex (n+2)} {m q : ℝ} (hm : m < M_var u)
    (h : ∀ f : L2Simplex (n+2), ⟪f,A_u u f⟫ ≤ m*‖f‖^2+q*⟪V,f⟫^2)
    (x : L2Simplex (n+2)) (ho : ⟪x,Fhat hu⟫=0) :
    ⟪x,A_u u x⟫ ≤ m*‖x‖^2 := by
  let a := ⟪V,Fhat hu⟫
  let b := ⟪V,x⟫
  have hn := (Fhat_spec hu).1
  have he := (Fhat_spec hu).2.2
  have ha : a ≠ 0 := by
    intro hz
    have hx := h (Fhat hu)
    unfold a at hz
    rw [hz,he,real_inner_smul_right,real_inner_self_eq_norm_sq,hn] at hx
    linarith only [hx,hm]
  have hz : ⟪V,a • x-b • Fhat hu⟫=0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hc : ⟪Fhat hu,A_u u x⟫ = 0 := by
    have hs : ⟪A_u u (Fhat hu),x⟫ = ⟪Fhat hu,A_u u x⟫ := A_u_isSymmetric u _ _
    rw [← hs,he,real_inner_smul_left,real_inner_comm x,ho,mul_zero]
  have hx := h (a • x - b • Fhat hu)
  rw [hz] at hx
  simp only [map_sub,map_smul,he,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_right,hc,ho,real_inner_self_eq_norm_sq,hn,norm_sub_sq_real,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs] at hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero ha)
  linarith only [hx,mul_le_mul_of_nonneg_left hm.le (sq_nonneg b)]

theorem isolated_bound {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    {V : L2Simplex (n+2)} {m q : ℝ} (hm0 : 0 ≤ m) (hm : m < M_var u)
    (h : ∀ f : L2Simplex (n+2), ⟪f,A_u u f⟫ ≤ m*‖f‖^2+q*⟪V,f⟫^2) :
    lambda2 hu ≤ m := by
  refine opNorm_le_of_symm_inner_le (T:=A_u_perp hu)
    (fun x y => A_u_perp_isSymmetric hu x y) hm0 (fun x => ?_)
  change |⟪x.1,A_u u x.1⟫| ≤ m * ‖x.1‖^2
  rw [abs_of_nonneg (inner_A_u_nonneg (fun i => (hu i).le) _)]
  exact erase_estimate hu hm h _ ((mem_H_perp_iff hu x.1).mp x.2)

variable {u : Fin (n+2) → ℝ} {q : ℝ}

theorem snoc_positive (hu : ∀ i, 0 < u i) (hq : 0 < q) :
    ∀ i,0 < (Fin.snoc u q : Fin (n+3) → ℝ) i :=
  Fin.lastCases (by simpa using hq) (fun i => by simpa using hu i)

lemma marked_lower (u : Fin (n+2) → ℝ) (q : ℝ) :
    M_var u ≤ B_const (Fin.snoc u q) := by
  have he : delWeight (Fin.snoc u q) (Fin.last _) = u := by
    funext x
    simp [delWeight,Fin.succAbove_last_apply]
  have h := M_var_delWeight_le_B_const (Fin.snoc u q) (Fin.last _)
  rwa [he] at h

theorem small_second (hu : ∀ i,0 < u i) (hq : 0 < q) (hcost : q*charge hu ≤ 1) :
    lambda2 (snoc_positive hu hq) = M_var u := by
  have hm := marked_lower u q
  have ht := B_const_le_lambda2 (snoc_positive hu hq)
  refine le_antisymm ?_ (hm.trans ht)
  obtain ⟨v,hv⟩ := Low.continuous_eigen hu
    ((B_const_le_lambda2 hu).trans_lt (lambda2_lt_M_var hu)) (Fhat_spec hu).2.2
  exact isolated_bound (snoc_positive hu hq) (M_var_nonneg _)
    ((hm.trans ht).trans_lt (lambda2_lt_M_var _))
    (extend_bound _ _ _ (price_test hu hq hcost v hv))

theorem small_spectrum (hu : ∀ i,0 < u i) (hq : 0 < q)
    (hcost : q*(1+Real.log (M_var u / spectralGap hu)) ≤ M_var u) :
    spectrum ℝ (A_u (Fin.snoc u q)) ∩ Ioi (M_var u) = {M_var (Fin.snoc u q)} ∧
    spectralGap (snoc_positive hu hq) = M_var (Fin.snoc u q) - M_var u := by
  have hc : q*charge hu ≤ 1 := by
    rw [charge,←mul_div_assoc,div_le_one (cost_pos hu)]
    exact hcost
  have hb := small_second hu hq hc
  refine ⟨?_,by rw [spectralGap,hb]⟩
  ext t
  rw [mem_inter_iff,mem_Ioi,mem_singleton_iff]
  constructor
  · exact fun h => (Low.spectrum_upper (snoc_positive hu hq) (hb.le.trans_lt h.2)).mp h.1
  rintro rfl
  have he := lambda2_lt_M_var (snoc_positive hu hq)
  exact ⟨(Low.spectrum_upper (snoc_positive hu hq) he).mpr rfl,hb.symm.le.trans_lt he⟩

end
end XorOpenProblems.Marked

