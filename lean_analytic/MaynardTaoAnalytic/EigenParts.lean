module

public import MaynardTaoAnalytic.SecondEigen

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A hypothetical second eigenvalue above the threshold gives two
orthogonal positive unit trials satisfying the subeigenvector inequality. -/
variable {n : ℕ} {lam : ℝ}

structure Branch (lam : ℝ) (f : L2Simplex (n+1)) : Prop where
  unit : ‖f‖ = 1
  pos : 0 ≤ᵐ[μSimplex (n+1)] (f : Vec (n+1) → ℝ)
  subeig : ∀ᵐ x ∂μSimplex (n+1), lam*f x ≤ A_u (units (n+1)) f x
  sym : ∀ σ,permL2 σ f = f

lemma positive_part_ne {F g : L2Simplex n} (hf : ∀ᵐ x ∂μSimplex n,0 < F x)
    (hg : g ≠ 0) (ho : ⟪g,F⟫ = 0) : Lp.posPart g ≠ 0 := by
  intro h
  have hx := Lp.coeFn_posPart g
  rw [h] at hx
  have hn : ∀ᵐ x ∂μSimplex n,g x ≤ 0 := by
    filter_upwards [hx,Lp.coeFn_zero ℝ 2 (μSimplex n)] with x h₁ h₂
    exact (le_max_left _ _).trans (h₁.symm.trans h₂).le
  have hp : 0 ≤ᵐ[μSimplex n] fun x => -(g x*F x) := by
    filter_upwards [hn,hf] with x h₁ h₂
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h₁ h₂.le)
  have hne : (∫ x,-(g x*F x) ∂μSimplex n) = 0 := by
    rw [integral_neg,neg_eq_zero,← ho,L2.inner_def];simp only [Real.inner_apply]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hp
    ((Lp.memLp g).integrable_mul (Lp.memLp F)).neg).mp hne
  apply hg
  apply Lp.ext
  filter_upwards [hz,hf,Lp.coeFn_zero ℝ 2 (μSimplex n)] with x h₁ h₂ h₃
  change -(g x*F x) = 0 at h₁
  rw [h₃]
  exact (mul_eq_zero.mp (neg_eq_zero.mp h₁)).resolve_right h₂.ne'

lemma positive_part_sym {g : L2Simplex (n+1)} (hs : ∀ σ,permL2 σ g = g)
    (σ : Equiv.Perm (Fin (n+1))) : permL2 σ (Lp.posPart g) = Lp.posPart g := by
  have h := permL2_ae_eq σ g
  rw [hs] at h
  apply Lp.ext
  filter_upwards [h,permL2_ae_eq σ (Lp.posPart g),Lp.coeFn_posPart g,
    (permL2_measurePreserving σ).quasiMeasurePreserving.ae (Lp.coeFn_posPart g)]
    with x h₁ h₂ h₃ h₄
  rw [h₂,h₃,h₁];exact h₄

lemma positive_part_ineq {g : L2Simplex (n+1)}
    (he : A_u (units (n+1)) g = lam • g) :
    ∀ᵐ x ∂μSimplex (n+1), lam*Lp.posPart g x ≤ A_u (units (n+1)) (Lp.posPart g) x := by
  let u := units (n+1)
  have hu := fun i => (units_pos (n+1) i).le
  have h₁ : 0 ≤ᵐ[μSimplex (n+1)] (Lp.posPart g : Vec (n+1) → ℝ) := by
    filter_upwards [Lp.coeFn_posPart g] with x h;rw [h];exact le_max_right _ _
  have h₂ : 0 ≤ᵐ[μSimplex (n+1)] (Lp.posPart g-g : L2Simplex (n+1)) := by
    filter_upwards [Lp.coeFn_posPart g,Lp.coeFn_sub (Lp.posPart g) g] with x h h'
    simp only [h',Pi.sub_apply,h,Pi.zero_apply];exact sub_nonneg.mpr (le_max_left _ _)
  have h₃ := A_u_nonneg_of_nonneg hu h₂
  rw [map_sub,he] at h₃
  filter_upwards [A_u_nonneg_of_nonneg hu h₁,h₃,Lp.coeFn_sub (A_u u (Lp.posPart g)) (lam • g),
    Lp.coeFn_smul lam g,Lp.coeFn_posPart g] with x h₀ hx hs ht hp
  simp only [u,hs,Pi.sub_apply,ht,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at *
  rw [hp]
  rcases le_total 0 (g x) with h|h
  · rw [max_eq_left h];exact sub_nonneg.mp hx
  rw [max_eq_right h,mul_zero];exact h₀

def branchOf (g : L2Simplex n) := ‖Lp.posPart g‖⁻¹ • Lp.posPart g

lemma branch_spec {g : L2Simplex (n+1)} (hg : Lp.posPart g ≠ 0)
    (he : A_u (units (n+1)) g = lam • g) (hs : ∀ σ,permL2 σ g = g) :
    Branch lam (branchOf g) := by
  let c := ‖Lp.posPart g‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hg)
  refine ⟨?_,?_,?_,fun σ => by rw [branchOf,permL2_smul,positive_part_sym hs]⟩
  · rw [branchOf,norm_smul,Real.norm_of_nonneg hc.le,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)]
  · unfold branchOf
    filter_upwards [Lp.coeFn_smul c (Lp.posPart g),Lp.coeFn_posPart g] with x hs' hx
    change 0 ≤ (c • Lp.posPart g : L2Simplex (n+1)) x
    rw [hs',Pi.smul_apply,smul_eq_mul,hx];exact mul_nonneg hc.le (le_max_right _ _)
  change ∀ᵐ x ∂μSimplex (n+1),lam*(c • Lp.posPart g : L2Simplex (n+1)) x ≤
    A_u (units (n+1)) (c • Lp.posPart g) x
  rw [map_smul]
  filter_upwards [Lp.coeFn_smul c (Lp.posPart g),positive_part_ineq he,
    Lp.coeFn_smul c (A_u (units (n+1)) (Lp.posPart g))] with x hs' hx ht
  simp only [hs',ht,Pi.smul_apply,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hx hc.le]

theorem two_branches (h : Mk_val (n+1) < second n) :
    ∃ f g : L2Simplex (n+2), Branch (second n) f ∧ Branch (second n) g ∧ ⟪f,g⟫ = 0 := by
  obtain ⟨g,hg,ho,he,hs⟩ := second_symmetric h
  have hf := Fhat_spec (units_pos (n+2))
  have hp := maximizer_ae_pos (units_pos (n+2))
    (norm_ne_zero_iff.mp (by rw [hf.1];norm_num)) hf.2.1 hf.2.2
  refine ⟨branchOf g,branchOf (-g),branch_spec (positive_part_ne hp hg ho) he hs,
    branch_spec (positive_part_ne hp (neg_ne_zero.mpr hg) (by rw [inner_neg_left,ho,neg_zero]))
      (by rw [map_neg,he,smul_neg]) (fun σ => by rw [permL2_neg,hs]),?_⟩
  rw [branchOf,branchOf,real_inner_smul_left,inner_smul_right,L2.inner_def]
  suffices (∫ x,⟪Lp.posPart g x,Lp.posPart (-g) x⟫ ∂μSimplex (n+2)) = 0 by rw [this,mul_zero,mul_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_posPart g,Lp.coeFn_posPart (-g),Lp.coeFn_neg g] with x h₁ h₂ h₃
  simp only [Real.inner_apply,h₁,h₂,h₃,Pi.neg_apply]
  rcases le_total (g x) 0 with h'|h'
  · simp [max_eq_right h']
  simp [max_eq_right (neg_nonpos.mpr h')]

end
end MaynardTaoAnalytic.Gap

