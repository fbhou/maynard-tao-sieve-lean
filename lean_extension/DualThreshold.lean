module

public import JoinScores

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Converse to the dual test. Here the test vector orthogonal to
the top line is chosen after projecting the actual marginal. -/
variable {n : ℕ} {A : ℝ}

lemma continuous_score (f : CSimplex (n+4)) (h : CSimplex (n+3)) (c : ℝ) :
    score (mid n) (extSimplex h) (c • extSimplex f) =
      2*c*⟪toL2 (integrated f),toL2 h⟫-c^2*Marked.coreCost (units (n+3)) f := by
  have he : marginal (c • extSimplex f) = fun X => c*marginal (extSimplex f) X := by
    ext X
    simp only [marginal,row,slice,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [score,he,dot_scale]
  rw [Marked.integrated_marginal f,dot,←inner_ext]
  have hx : c • extSimplex f = fun X => c*extSimplex f X := rfl
  rw [hx,mass_scale,qForm_scale,Marked.raw_form (ext_fit f).trial,
    Marked.mass_lift (ext_fit f).trial,ext_lift,Marked.coreCost]
  rw [show M_var (units (n+3))=mid n from rfl]
  ring

lemma scalar_test {p E : ℝ} (ha : 0 < A) (hp : 0 < p)
    (hh : 2*(A/p)*p-(A/p)^2*E ≤ A) : 1/A*p^2 ≤ E := by
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne',div_pow] at hh
  have h₁ : A ≤ A^2/p^2*E := by linarith only [hh]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h₁
  rw [one_div,inv_mul_le_iff₀ ha]
  exact (mul_le_mul_iff_right₀ ha).mp (by linarith only [h₁])

def bounded (n : ℕ) (A : ℝ) :=
  ∀ h : Vec (n+3) → ℝ,Perp h → ∀ F : Vec (n+4) → ℝ,Fit 1 F → score (mid n) h F ≤ A

lemma pay_quotient (ha : 0 < A) (hb : bounded n A)
    (v : CSimplex (n+3)) (hv : toL2 v=topVec n)
    (f : CSimplex (n+4)) (hp : 0 < Marked.marginalCost v f) :
    1/A*Marked.marginalCost v f ≤ Marked.coreCost (units (n+3)) f := by
  let z := integrated f-⟪toL2 (integrated f),toL2 v⟫ • v
  let p := ‖toL2 z‖
  have hh : ‖toL2 v‖=1 := by rw [hv];exact (Fhat_spec _).1
  have he : Marked.marginalCost v f=p^2 := by simp only [Marked.marginalCost,p,z,map_sub,map_smul]
  have hp' : 0 < p := by rw [he] at hp;exact lt_of_le_of_ne (norm_nonneg _) (fun h => by rw [←h] at hp;norm_num at hp)
  have ho : ⟪toL2 z,toL2 v⟫=0 := by
    simp only [z,map_sub,map_smul,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hh,one_pow,mul_one,sub_self]
  let h := p⁻¹ • z
  have hh' : Perp (extSimplex h) := by
    refine ⟨ext_fit _,?_,?_⟩
    · rw [←vector_mass (ext_fit _),vector_ext,show h=p⁻¹ • z from rfl,map_smul,norm_smul,
        Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp'),show ‖toL2 z‖=p from rfl,
        inv_mul_cancel₀ hp'.ne',one_pow]
    rw [vector_ext,←hv,show h=p⁻¹ • z from rfl,map_smul,real_inner_smul_left,ho,mul_zero]
  have ht : ⟪toL2 (integrated f),toL2 h⟫=p := by
    have he : ⟪toL2 (integrated f),toL2 z⟫=p^2 := by
      have h₀ : toL2 (integrated f) = toL2 z+⟪toL2 (integrated f),toL2 v⟫ • toL2 v := by
        simp only [z,map_sub,map_smul,sub_add_cancel]
      rw [h₀,inner_add_left,real_inner_smul_left,real_inner_comm (toL2 z) (toL2 v),
        ho,real_inner_self_eq_norm_sq,mul_zero,add_zero]
    rw [show h=p⁻¹ • z from rfl,map_smul,real_inner_smul_right,he]
    field_simp
  have hr := hb _ hh' _ (show Fit 1 ((A/p) • extSimplex f) from (ext_fit f).scale _)
  rw [continuous_score,ht] at hr
  rw [he]
  exact scalar_test ha hp' hr

lemma bound_critical (ha : 0 < A) (hb : bounded n A) :
    1/Bridge.critical (n+1) ≤ A := by
  obtain ⟨v,hv⟩ := Marked.top_trial (units_pos (n+3))
  have hu : ‖toL2 v‖=1 := by rw [hv];exact (Fhat_spec _).1
  have hp : 0 < 1/A := by positivity
  have ht := Bridge.at_threshold (n+1)
  obtain ⟨hq,he⟩ := ht
  have hy := (Marked.test_line _ _ hu).mp
    ((Marked.test_iff (units_pos (n+3)) hq hv).mpr he)
  have hs : Bridge.Stable (n+1) (1/A) := by
    refine ⟨hp,(Marked.test_iff (units_pos (n+3)) hp hv).mp
      ((Marked.test_line _ _ hu).mpr fun f => ?_)⟩
    by_cases hf : 0 < Marked.marginalCost v f
    · exact pay_quotient ha hb v hv f hf
    have hz : Marked.marginalCost v f=0 := le_antisymm (le_of_not_gt hf) (sq_nonneg _)
    have hh := hy f
    rw [hz,mul_zero] at hh ⊢
    exact hh
  have hh := ((Bridge.critical_spec (n+1)).2.2.2 _ |>.mp hs).2
  rw [div_le_iff₀ hq,mul_comm]
  exact (div_le_iff₀ ha).mp hh

end
end XorOpenProblems.Transition
