module

public import MaynardTaoAnalytic.DimensionFour

@[expose] public section

namespace MaynardTaoAnalytic.MinMax
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The variational definition of the second spectral value used
in Paper IV. One algebraic constraint is allowed, without any
continuity assumption on the defining functional. -/
open Set
variable {n : ℕ} {u : Fin (n+2) → ℝ}

abbrev TestLinear (n : ℕ) := L2Simplex (n+2) →ₗ[ℝ] ℝ

def scores (u : Fin (n+2) → ℝ) (l : TestLinear n) :=
  {v : ℝ | ∃ f : L2Simplex (n+2), ‖f‖=1 ∧ l f=0 ∧ ⟪f,A_u u f⟫=v}

def ceiling (u : Fin (n+2) → ℝ) (l : TestLinear n) := sSup (scores u l)

lemma score_bounded (u : Fin (n+2) → ℝ) (l : TestLinear n) :
    BddAbove (scores u l) := by
  refine ⟨M_var u,?_⟩
  rintro _ ⟨f,hf,_,rfl⟩
  simpa [hf] using inner_A_u_le_M_var u f

lemma ceiling_nn (hu : ∀ i,0<u i) (l : TestLinear n) : 0 ≤ ceiling u l := by
  by_cases h : (scores u l).Nonempty
  · obtain ⟨v,hv⟩ := h
    refine le_trans ?_ (le_csSup (score_bounded u l) hv)
    obtain ⟨f,_,_,rfl⟩ := hv
    exact inner_A_u_nonneg (fun i => (hu i).le) f
  rw [ceiling,not_nonempty_iff_eq_empty.mp h,Real.sSup_empty]

lemma ceiling_bound (u : Fin (n+2) → ℝ) (l : TestLinear n) (f : L2Simplex (n+2)) (hf : l f=0) :
    ⟪f,A_u u f⟫ ≤ ceiling u l*‖f‖^2 := by
  by_cases h : f=0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  let g := ‖f‖⁻¹ • f
  have hg : ‖g‖=1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne']
  have he : l g=0 := by rw [map_smul,hf,smul_zero]
  have hi : ⟪g,A_u u g⟫ ≤ ceiling u l := le_csSup (score_bounded u l) ⟨g,hg,he,rfl⟩
  unfold g at hi
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at hi
  field_simp at hi
  linarith only [hi]

lemma perpendicular_upper (hu : ∀ i,0<u i) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ g ∈ H_perp hu, ⟪g,A_u u g⟫ ≤ C*‖g‖^2) : lambda2 hu ≤ C := by
  rw [lambda2,(A_u_perp hu).norm_eq_iSup_rayleighQuotient (A_u_perp_isSymmetric hu)]
  refine ciSup_le fun f => ?_
  by_cases hf : f=0
  · simp [hf,hc]
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hf)
  have hh : (A_u_perp hu).rayleighQuotient f = ⟪f.val,A_u u f.val⟫/‖f‖^2 := by
    simp only [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,
      RCLike.re_to_real]
    rw [real_inner_comm];rfl
  rw [hh,abs_of_nonneg (div_nonneg (inner_A_u_nonneg (fun i => (hu i).le) _) hp.le),
    div_le_iff₀ hp]
  exact h _ f.property

theorem every_constraint (hu : ∀ i,0<u i) (l : TestLinear n) : lambda2 hu ≤ ceiling u l := by
  rcases le_or_gt (M_var u) (ceiling u l) with ht|ht
  · exact (lambda2_lt_M_var hu).le.trans ht
  have hf := Fhat_spec hu
  have h₀ : l (Fhat hu) ≠ 0 := by
    intro he
    have hb := ceiling_bound u l _ he
    rw [hf.2.2,real_inner_smul_right,real_inner_self_eq_norm_sq,hf.1,one_pow,mul_one,mul_one] at hb
    exact ht.not_ge hb
  apply perpendicular_upper hu (ceiling_nn hu l)
  intro g hg
  let c := -l g/l (Fhat hu)
  have hc : l (g+c • Fhat hu)=0 := by
    rw [map_add,map_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ h₀,add_neg_cancel]
  have he := ceiling_bound u l _ hc
  have hv := (mem_H_perp_iff hu g).mp hg
  have hk : ⟪Fhat hu,A_u u g⟫=0 := by
    rw [← show ⟪A_u u (Fhat hu),g⟫ = ⟪Fhat hu,A_u u g⟫ from A_u_isSymmetric _ _ _,
      hf.2.2,real_inner_smul_left,real_inner_comm,hv,mul_zero]
  rw [map_add,map_smul,hf.2.2,norm_add_sq_real] at he
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,hv,hk,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_self_eq_norm_sq,hf.1] at he
  linarith only [he,mul_le_mul_of_nonneg_left ht.le (sq_nonneg c)]

end
end MaynardTaoAnalytic.MinMax

