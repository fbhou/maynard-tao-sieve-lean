module

public import MaynardTaoAnalytic.CoordinateMultipliers

@[expose] public section

/-! Weighted eigenvectors. Freezing one coordinate gives the second
moment. Integrating a fiber twice also controls the localization error. -/
namespace MaynardTaoAnalytic
open Real Set Filter MeasureTheory Finset
open scoped Classical RealInnerProductSpace
noncomputable section
variable {n : ℕ} {u : Fin (n+1) → ℝ}

def slackVector (f : L2Simplex (n+1)) := f - groupAxis univ f

lemma slack_form (f : L2Simplex (n+1)) : ⟪slackVector f,f⟫ = slackMass f := by
  rw [slackVector,inner_sub_left,real_inner_self_eq_norm_sq,groupAxis_form]
  linarith [coord_add_slack f]

theorem fiber_twice (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    A_op i (A_op i f) = slackVector (A_op i f) + axis i (A_op i f) := by
  let g := A_op i f
  apply Lp.ext
  filter_upwards [A_op_ae_eq i g, A_raw_ae_congr i (A_op_ae_eq i f),
    Lp.coeFn_add (slackVector g) (axis i g), Lp.coeFn_sub g (groupAxis univ g),
    groupAxis_ae univ g, axis_ae i g,A_op_ae_eq i f,
    ae_restrict_mem (simplex_measurableSet (n+1))] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ hx
  change g x = _ at h₇
  change A_op i g x = (slackVector g + axis i g : L2Simplex (n+1)) x
  change A_raw i g x = _ at h₂
  rw [h₁,h₂,h₃,Pi.add_apply,slackVector,h₄,Pi.sub_apply,h₅,h₆,h₇]
  let y : Fin n → ℝ := fun j => x (i.succAbove j)
  let L := 1-∑ j, y j
  have hsum : ∑ j, x j = x i + ∑ j, y j := Fin.sum_univ_succAbove x i
  have hy : y ∈ simplex n := ⟨fun j => hx.1 _,by linarith [hx.2,hx.1 i]⟩
  have hl : 0 ≤ L := sub_nonneg.mpr hy.2
  have hev : A_raw i (A_raw i f) x = L * A_raw i f x := by
    change (∫ s : ℝ, onSimplex (n+1) (A_raw i f) (i.insertNth s y)) = _
    have he (s : ℝ) : onSimplex (n+1) (A_raw i f) (i.insertNth s y) =
        (Icc (0:ℝ) L).indicator (fun _ => A_raw i f x) s := by
      have hiff : i.insertNth s y ∈ simplex (n+1) ↔ s ∈ Icc (0:ℝ) L := by
        rw [mem_simplex_insertNth]; exact and_iff_right hy
      by_cases hs : s ∈ Icc (0:ℝ) L
      · rw [onSimplex,indicator_of_mem (hiff.mpr hs),indicator_of_mem hs]
        simp only [A_raw,Fin.insertNth_apply_succAbove]; rfl
      · rw [onSimplex,indicator_of_notMem (mt hiff.mp hs),indicator_of_notMem hs]
    simp_rw [he]
    rw [integral_indicator measurableSet_Icc,setIntegral_const,Measure.real,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal hl,smul_eq_mul]
  rw [hev,hsum]
  unfold L; ring

lemma fiber_norm_identity (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    ‖A_op i f‖^2 = ⟪slackVector f,A_op i f⟫ + ⟪axis i f,A_op i f⟫ := by
  have he : ⟪A_op i f,A_op i f⟫ = ⟪f,A_op i (A_op i f)⟫ := A_op_isSymmetric i _ _
  rw [← real_inner_self_eq_norm_sq,he,fiber_twice,inner_add_right,axis_symm]
  simp only [slackVector,inner_sub_left,inner_sub_right,groupAxis_symm]

lemma coordMass_perm (σ : Equiv.Perm (Fin (n+1))) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    coordMass (permL2 σ f) i = coordMass f (σ.symm i) := by
  unfold coordMass
  change (∫ x, x i * (permL2 σ f x)^2 ∂μSimplex (n+1)) =
    ∫ x, x (σ.symm i) * (f x)^2 ∂μSimplex (n+1)
  have he : MeasurableEmbedding (fun v : Fin (n+1) → ℝ => v ∘ σ) := by
    have heq : (fun v : Fin (n+1) → ℝ => v ∘ σ) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) := by
      ext; simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
    rw [heq]; exact MeasurableEquiv.measurableEmbedding _
  rw [← (permL2_measurePreserving σ).integral_comp he (fun x => x (σ.symm i) * (f x)^2)]
  apply integral_congr_ae
  filter_upwards [permL2_ae_eq σ f] with x h
  simp only [h,Function.comp_apply,Equiv.apply_symm_apply]

theorem slice_away (hu : ∀ j, 0 ≤ u j) (i : Fin (n+1)) (g : L2Simplex (n+1)) :
    ⟪g,A_u u g⟫ - u i * J_func i g ≤ M_var u * (‖g‖^2 - coordMass g i) := by
  let σ := Equiv.swap i (Fin.last n)
  let v : Fin n → ℝ := fun j => u (σ.symm j.castSucc)
  have hv (j) : 0 ≤ v j := hu _
  have hσ : σ.symm (Fin.last n) = i := Equiv.swap_apply_right _ _
  have hm : M_var_any v ≤ M_var u := by
    rw [← M_var_any_snoc_zero hv,← M_var_perm hu σ.symm]
    apply M_var_any_mono
    · exact Fin.lastCases (by simp) fun j => by simpa using hv j
    · exact Fin.lastCases (by simp [hu]) fun j => by simp [v]
  have hs := (slicing_loss hv (permL2 σ g)).trans (mul_le_mul_of_nonneg_right hm
    (sub_nonneg.mpr (coordMass_le _ _)))
  rw [permL2_norm,coordMass_perm,hσ] at hs
  have he : ⟪g,A_u u g⟫ = ∑ j, u (σ.symm j) * J_func j (permL2 σ g) := by
    rw [inner_A_u_self]
    exact Fintype.sum_equiv σ _ _ fun j => by rw [J_func_permL2, Equiv.symm_apply_apply]
  rw [he,Fin.sum_univ_castSucc,J_func_permL2,hσ,add_sub_cancel_right]
  exact hs

theorem eigen_axis_loss (hu : ∀ j, 0 ≤ u j) (i : Fin (n+1)) (f : L2Simplex (n+1))
    {q : ℝ} (he : A_u u f = q • f) :
    M_var u * ‖axis i f‖^2 ≤ (M_var u-q) * coordMass f i + u i * ⟪axis i f,A_op i f⟫ := by
  have h := slice_away hu i (rootAxis i f)
  have hh : ⟪rootAxis i f,A_u u (rootAxis i f)⟫ - u i * J_func i (rootAxis i f) =
      ⟪axis i f,A_u u f⟫ - u i * ⟪axis i f,A_op i f⟫ := by
    rw [inner_A_u_self]
    simp only [A_u, sum_apply,smul_apply,inner_sum,
      inner_smul_right]
    rw [← sum_erase_eq_sub (mem_univ i), ← sum_erase_eq_sub (mem_univ i)]
    refine sum_congr rfl fun j hj => ?_
    rw [← inner_A_op_self,rootAxis_comm (mem_erase.mp hj).1.symm,rootAxis_form]
  rw [hh,he,inner_smul_right,axis_form,coord_rootAxis,← real_inner_self_eq_norm_sq,
    rootAxis_form,axis_form] at h
  linarith

end
end MaynardTaoAnalytic
