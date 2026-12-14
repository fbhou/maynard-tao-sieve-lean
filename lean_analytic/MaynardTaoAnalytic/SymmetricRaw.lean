module

public import MaynardTaoAnalytic.UpperIsolate

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded signed representatives and their last-coordinate marginals. -/
open Relative Gap
variable {n : ℕ} {F G : Vec n → ℝ}

structure Symmetric (F : Vec n → ℝ) : Prop extends Fit 1 F where
  sym : Rates.Sym F

lemma Symmetric.perm (hF : Symmetric F) (σ : Equiv.Perm (Fin n)) :
    permL2 σ hF.toFit.trial.lift = hF.toFit.trial.lift := by
  apply Lp.ext
  filter_upwards [permL2_ae_eq σ hF.toFit.trial.lift,hF.toFit.trial.ae,
    (permL2_measurePreserving σ).quasiMeasurePreserving.ae hF.toFit.trial.ae] with x h₁ h₂ h₃
  rw [h₁,h₃,h₂,hF.sym]

lemma Symmetric.marg {F : Vec (n+1) → ℝ} (hF : Symmetric F) : Symmetric (marginal F) := by
  refine ⟨hF.toFit.marg,fun x σ => ?_⟩
  apply integral_congr_ae
  filter_upwards with t
  simp only [row,slice,hF.sym.insert,hF.sym.extend]

lemma Symmetric.mix (hF : Symmetric F) (hG : Symmetric G) (c d : ℝ) :
    Symmetric (fun x => c*F x+d*G x) := by
  refine ⟨⟨(hF.toFit.scale c).toBFn.add (hG.toFit.scale d).toBFn,fun x hx => ?_⟩,?_⟩
  · by_contra h
    simp [not_ne_iff.mp (mt (hF.supp x) h),not_ne_iff.mp (mt (hG.supp x) h)] at hx
  · intro x σ;simp only [hF.sym x σ,hG.sym x σ]

lemma mix_lift (hF : Symmetric F) (hG : Symmetric G) (c d : ℝ) :
    (hF.mix hG c d).toFit.trial.lift =
    c • hF.toFit.trial.lift + d • hG.toFit.trial.lift := by
  apply Lp.ext
  filter_upwards [(hF.mix hG c d).toFit.trial.ae,Lp.coeFn_add (c • hF.toFit.trial.lift)
    (d • hG.toFit.trial.lift),Lp.coeFn_smul c hF.toFit.trial.lift,
    Lp.coeFn_smul d hG.toFit.trial.lift,hF.toFit.trial.ae,hG.toFit.trial.ae]
    with x h₁ h₂ h₃ h₄ h₅ h₆
  simp only [h₁,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,smul_eq_mul,h₅,h₆]

lemma mix_marg {F G : Vec (n+1) → ℝ} (hF : Symmetric F) (hG : Symmetric G) (c d : ℝ) :
    marginal (fun x => c*F x+d*G x) = fun y => c*marginal F y + d*marginal G y := by
  ext y
  rw [(hF.mix hG c d).toFit.marg_eq,hF.toFit.marg_eq,hG.toFit.marg_eq]
  have hi (F) (hv : Fit 1 F) : IntegrableOn (fun t => row F t y) (Set.Icc (0:ℝ) 1) :=
    (hv.toBFn.rows measurable_id measurable_const).intervalInt _ _
  change (∫ t in Set.Icc (0:ℝ) 1, c*row F t y+d*row G t y) = _
  rw [integral_add ((hi F hF.toFit).integrable.const_mul c) ((hi G hG.toFit).integrable.const_mul d),
    integral_const_mul,integral_const_mul]

lemma sym_C {g : CSimplex n} (hs : ∀ σ,permL2 σ (toL2 g) = toL2 g) :
    Symmetric (extSimplex g) := by
  refine ⟨ext_fit g,fun x σ => ?_⟩
  let e : simplex n → simplex n := fun y => ⟨y.val ∘ σ,(simplex_perm_mem σ y.val).mpr y.property⟩
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact continuous_pi fun j => (continuous_apply (σ j)).comp continuous_subtype_val
  let G : CSimplex n := BoundedContinuousFunction.mkOfBound
    ⟨fun y => g (e y),g.continuous.comp he⟩ (2*‖g‖) (fun y z => by
      change dist (g (e y)) (g (e z)) ≤ _
      rw [dist_eq_norm]
      have h₁ := BoundedContinuousFunction.norm_coe_le_norm g (e y)
      have h₂ := BoundedContinuousFunction.norm_coe_le_norm g (e z)
      linarith [norm_sub_le (g (e y)) (g (e z))])
  have hz : ∀ x,extSimplex G x = extSimplex g (x ∘ σ) := by
    intro z
    by_cases hx : z ∈ simplex n
    · rw [extSimplex_of_mem _ hx,extSimplex_of_mem _ ((simplex_perm_mem _ _).mpr hx)];rfl
    rw [extSimplex_of_notMem _ hx,extSimplex_of_notMem _ (mt (simplex_perm_mem _ _).mp hx)]
  have hd : toL2 G = permL2 σ (toL2 g) := by
    apply Lp.ext
    filter_upwards [toL2_ae_eq G,permL2_ae_eq σ (toL2 g),
      (permL2_measurePreserving σ).quasiMeasurePreserving.ae (toL2_ae_eq g)] with z h₁ h₂ h₃
    rw [h₁,h₂,h₃,hz]
  have hh := toL2_injective (hd.trans (hs σ))
  exact (hz x).symm.trans (by rw [hh])

theorem raw_eigen {t : ℝ} (ht : Mk_val (n+1) < t) {f : L2Simplex (n+2)}
    (he : A_u (units (n+2)) f = t • f) :
    ∃ F : Vec (n+2) → ℝ,∃ hF : Symmetric F,hF.toFit.trial.lift = f := by
  obtain ⟨g,rfl⟩ := continuous_eigen (units_pos (n+2)) ((boundary n).trans_lt ht) he
  exact ⟨_,sym_C (g:=g) (eigenspace_above_Mk_prev_symmetric ht he),ext_lift g⟩

end
end MaynardTaoAnalytic.Low

