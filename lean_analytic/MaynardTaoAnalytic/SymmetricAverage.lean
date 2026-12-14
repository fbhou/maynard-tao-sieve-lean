module

public import MaynardTaoAnalytic.BranchOverlap
public import MaynardTaoAnalytic.WeightedGround

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Symmetrization preserves both the order inequalities and the
distance bound to a symmetric vector. -/
open Finset
variable {n : ℕ} {F : Vec n → ℝ}

lemma regular_perm (hF : Rates.Regular F) (σ : Equiv.Perm (Fin n)) :
    Rates.Regular (fun x => F (x ∘ σ)) := by
  obtain ⟨B,hB,hb⟩ := hF.bdd
  exact ⟨hF.meas.comp (by fun_prop),
    fun x h => (simplex_perm_mem σ x).mp (hF.supp _ h),fun x => hF.pos _,
    B,hB,fun x => hb _⟩

def sym (F : Vec n → ℝ) (x : Vec n) :=
  (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n),F (x ∘ σ)

lemma sym_regular (hF : Rates.Regular F) : Rates.Regular (sym F) :=
  (Rates.Regular.finite_sum univ (f:=fun σ : Equiv.Perm (Fin n) => fun x => F (x ∘ σ))
    (fun σ _ => regular_perm hF σ)).scale (by positivity)

lemma sym_down (hF : Rates.Regular F)
    (hdec : ∀ x y,(∀ i,0 ≤ x i) → (∀ i,x i ≤ y i) → F y ≤ F x) :
    Down (sym F) := by
  refine ⟨(sym_regular hF).trial,(sym_regular hF).pos,?_,?_⟩
  · intro x y hx hxy
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ =>
      hdec _ _ (fun _ => hx _) (fun _ => hxy _)) (by positivity)
  intro x σ
  unfold sym
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ => rfl

lemma sym_lift (hF : Rates.Regular F) :
    (sym_regular hF).trial.lift =
      (Fintype.card (Equiv.Perm (Fin n)):ℝ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n),permL2 σ hF.trial.lift := by
  let P := Equiv.Perm (Fin n)
  let g := fun σ : P => permL2 σ hF.trial.lift
  let c := (Fintype.card P:ℝ)⁻¹
  have he (σ : P) : (g σ : Vec n → ℝ) =ᵐ[μSimplex n] fun x => F (x ∘ σ) :=
    (permL2_ae_eq σ hF.trial.lift).trans
      ((permL2_measurePreserving σ).quasiMeasurePreserving.ae hF.trial.ae)
  apply Lp.ext
  filter_upwards [(sym_regular hF).trial.ae,Lp.coeFn_smul c (∑ σ,g σ),
    Lp.coeFn_fun_finsetSum univ g,eventually_all.mpr he] with x h₁ h₂ h₃ h₄
  change _ = (c • ∑ σ,g σ : L2Simplex n) x
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul,h₃]
  exact congrArg (c * ·) (sum_congr rfl fun σ _ => (h₄ σ).symm)

lemma sym_dist (hF : Rates.Regular F) {f : L2Simplex n} (hf : ∀ σ,permL2 σ f = f) :
    ‖f-(sym_regular hF).trial.lift‖ ≤ ‖f-hF.trial.lift‖ := by
  let P := Equiv.Perm (Fin n)
  let c : ℝ := Fintype.card P
  have hc : 0 < c := by unfold c;positivity
  have he : f-(sym_regular hF).trial.lift =
      c⁻¹ • ∑ σ : P,permL2 σ (f-hF.trial.lift) := by
    rw [sym_lift hF]
    simp only [permL2_sub,hf,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
      smul_sub]
    rw [inv_smul_smul₀ hc.ne']
  rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)).trans_eq ?_
  simp only [permL2_norm,sum_const,card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ hc.ne' _

lemma sym_approx {f : L2Simplex n} (hf : ∀ σ,permL2 σ f = f)
    (g : CSimplex n) (hp : ∀ x y : simplex n,(∀ i,x.1 i ≤ y.1 i) → 0 ≤ g y ∧ g y ≤ g x) :
    ∃ G : Vec n → ℝ,∃ hG : Down G, ‖f-hG.toTrial.lift‖ ≤ ‖f-toL2 g‖ := by
  have h := Relative.ext_fit g
  have hg : Rates.Regular (extSimplex g) := by
    refine ⟨h.meas,h.supp,fun x => ?_,‖g‖,norm_nonneg _,fun x =>
      (le_abs_self _).trans (extSimplex_abs_le g x)⟩
    by_cases hx : x ∈ simplex n
    · rw [extSimplex_of_mem _ hx];exact (hp _ _ (fun _ => le_rfl)).1
    rw [extSimplex_of_notMem _ hx]
  have hd : ∀ x y,(∀ i,0 ≤ x i) → (∀ i,x i ≤ y i) → extSimplex g y ≤ extSimplex g x := by
    intro x y hx hxy
    by_cases hy : y ∈ simplex n
    · have he : x ∈ simplex n := ⟨hx,(sum_le_sum fun i _ => hxy i).trans hy.2⟩
      rw [extSimplex_of_mem _ hy,extSimplex_of_mem _ he]
      exact (hp _ _ hxy).2
    rw [extSimplex_of_notMem _ hy];exact hg.pos _
  refine ⟨sym _,sym_down hg hd,(sym_dist hg hf).trans_eq ?_⟩
  rw [← Relative.ext_lift]

end
end MaynardTaoAnalytic.Gap

