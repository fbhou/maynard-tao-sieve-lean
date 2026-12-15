module

public import MarkedQuotient

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The critical-weight bound tested on raw, bounded sections. -/
variable {n : ℕ} {q : ℝ}

lemma column_form (v : CSimplex n) {F : Vec (n+1) → ℝ} (hf : Fit 1 F) :
    ⟪toL2 (Charge.column v),hf.trial.lift⟫ = Relative.dot (marginal F) (extSimplex v) := by
  rw [real_inner_comm,←dot_lift hf.trial,hf.dot_rows (ext_fit _).toBFn,hf.dot_marg (ext_fit _)]
  apply integral_congr_ae
  filter_upwards with t
  unfold Relative.dot
  apply integral_congr_ae
  filter_upwards with y
  by_cases hz : row F t y = 0
  · simp [hz]
  have hx : Fin.snoc y t ∈ simplex (n+1) := hf.supp _ (by rwa [←row_snoc F t y])
  have hy : y ∈ simplex n := by
    have hd := (Charge.down n ⟨_,hx⟩).2
    have hb : (Charge.down n ⟨_,hx⟩).1 = y := by
      ext i
      change Fin.snoc (α:=fun _ => ℝ) y t i.castSucc = y i
      simp
    rwa [hb] at hd
  rw [row_snoc (extSimplex _),extSimplex_of_mem _ hx,extSimplex_of_mem v hy]
  have he : Charge.down n ⟨_,hx⟩=⟨y,hy⟩ := by
    apply Subtype.ext
    ext i
    change Fin.snoc (α:=fun _ => ℝ) y t i.castSucc = y i
    simp
  change _ * v (Charge.down n ⟨_,hx⟩) = _
  rw [he]

section Pair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma orthogonal_budget {x y z : E} (hy : ‖y‖=1) (hz : ‖z‖=1)
    (ho : ⟪y,z⟫=0) (hq : 0 < q) :
    2*⟪x,z⟫ ≤ q*(‖x‖^2-⟪x,y⟫^2) + 1/q := by
  have h := sq_nonneg ‖q • (x-⟪x,y⟫ • y)-z‖
  rw [norm_sub_sq_real,norm_smul,Real.norm_of_nonneg hq.le,mul_pow,norm_sub_sq_real,
      norm_smul,Real.norm_eq_abs,hy,mul_one,sq_abs,real_inner_smul_right,real_inner_smul_left,
      inner_sub_left,real_inner_smul_left,ho,hz] at h
  apply le_of_mul_le_mul_left _ hq
  linarith only [h, mul_one_div_cancel hq.ne']

end Pair

theorem dual_bound {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) (hq : 0 < q)
    (ht : lambda2 (snoc_positive hu hq) = M_var u)
    {g : CSimplex (n+2)} (hg : ‖toL2 g‖=1) (ho : ⟪Fhat hu,toL2 g⟫=0)
    {F : Vec (n+3) → ℝ} (hf : Fit 1 F) :
    2 * Relative.dot (marginal F) (extSimplex g) -
      (M_var u * mass F - qForm (Fin.snoc u 0) F) ≤ 1/q := by
  obtain ⟨v,hv⟩ := top_trial hu
  have h := extend_bound _ _ _ ((test_iff hu hq hv).mpr ht) hf.trial.lift
  rw [← raw_form hf.trial,qForm,Fin.sum_univ_castSucc,Fin.snoc_last,hf.energy_last,
    column_form v hf,← mass_lift hf.trial] at h
  simp only [Fin.snoc_castSucc] at h
  have hk := orthogonal_budget (x:=hf.marg.trial.lift) (Fhat_spec hu).1 hg ho hq
  rw [←hv,←dot_lift hf.marg.trial,←dot_lift hf.marg.trial,←mass_lift hf.marg.trial] at hk
  rw [qForm,Fin.sum_univ_castSucc,Fin.snoc_last,zero_mul,add_zero]
  simp only [Fin.snoc_castSucc]
  linarith only [h,hk]

end
end XorOpenProblems.Bridge
