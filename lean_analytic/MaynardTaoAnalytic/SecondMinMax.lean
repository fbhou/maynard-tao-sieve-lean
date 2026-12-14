module

public import MaynardTaoAnalytic.AllHyperplanes

@[expose] public section

namespace MaynardTaoAnalytic.MinMax
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The infimum over all codimension-one subspaces equals the
norm of the restriction to the orthogonal complement of the top
eigenfunction. Codimension one is expressed as maximal properness. -/
open Set
variable {n : ℕ} {u : Fin (n+2) → ℝ}

def direction (hu : ∀ i,0<u i) : TestLinear n where
  toFun f := ⟪f,Fhat hu⟫
  map_add' _ _ := inner_add_left _ _ _
  map_smul' _ _ := real_inner_smul_left _ _ _

lemma direction_ne (hu : ∀ i,0<u i) : direction hu ≠ 0 := by
  intro h
  have he := DFunLike.congr_fun h (Fhat hu)
  change ⟪Fhat hu,Fhat hu⟫ = 0 at he
  rw [real_inner_self_eq_norm_sq,(Fhat_spec hu).1] at he;norm_num at he

theorem ker_isCoatom {l : TestLinear n} (hl : l ≠ 0) : IsCoatom (LinearMap.ker l) := by
  refine ⟨fun h => hl (LinearMap.ker_eq_top.mp h),?_⟩
  intro H hH
  obtain ⟨x,hx,hk⟩ := IsConcreteLE.exists_of_lt hH
  have hn : l x ≠ 0 := hk
  apply top_unique
  intro y _
  have hy : y - (l y/l x) • x ∈ LinearMap.ker l := by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  simpa using H.add_mem (hH.le hy) (H.smul_mem (l y/l x) hx)

theorem best_constraint (hu : ∀ i,0<u i) : ceiling u (direction hu) = lambda2 hu := by
  refine le_antisymm ?_ (every_constraint hu _)
  by_cases hn : (scores u (direction hu)).Nonempty
  · refine csSup_le hn ?_
    rintro _ ⟨f,hf,hg,rfl⟩
    have hp : f ∈ H_perp hu := (mem_H_perp_iff hu f).mpr hg
    have hv : ‖A_u u f‖ ≤ lambda2 hu * ‖f‖ :=
      ContinuousLinearMap.le_opNorm (A_u_perp hu) ⟨f,hp⟩
    exact (Gap.inner_le _ _).trans (by rw [hf,one_mul];simpa [hf] using hv)
  rw [ceiling,not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
  exact norm_nonneg (A_u_perp hu)

def hyperplaneValues (u : Fin (n+2) → ℝ) :=
  {s : ℝ | ∃ H : Submodule ℝ (L2Simplex (n+2)),IsCoatom H ∧
    s = sSup {v : ℝ | ∃ f ∈ H, ‖f‖=1 ∧ ⟪f,A_u u f⟫=v}}

lemma ker_scores (u : Fin (n+2) → ℝ) (l : TestLinear n) :
    {v : ℝ | ∃ f ∈ LinearMap.ker l, ‖f‖=1 ∧ ⟪f,A_u u f⟫=v} = scores u l := by
  ext v
  exact ⟨fun ⟨f,h,hf,hv⟩ => ⟨f,hf,h,hv⟩,fun ⟨f,hf,h,hv⟩ => ⟨f,h,hf,hv⟩⟩

theorem variational_identity (hu : ∀ i,0<u i) :
    IsLeast (hyperplaneValues u) (lambda2 hu) := by
  constructor
  · refine ⟨LinearMap.ker (direction hu),ker_isCoatom (direction_ne hu),?_⟩
    rw [ker_scores,← best_constraint hu];rfl
  rintro t ⟨H,hH,rfl⟩
  obtain ⟨l,hl,hle⟩ := H.exists_le_ker_of_lt_top hH.lt_top
  have he : H = LinearMap.ker l := by
    rcases hle.eq_or_lt with h|h
    · exact h
    exact False.elim (hl (LinearMap.ker_eq_top.mp (hH.2 _ h)))
  rw [he,ker_scores]
  exact every_constraint hu l

theorem lambda2_eq_infimum (hu : ∀ i,0<u i) :
    lambda2 hu = sInf (hyperplaneValues u) := (variational_identity hu).csInf_eq.symm

end
end MaynardTaoAnalytic.MinMax

