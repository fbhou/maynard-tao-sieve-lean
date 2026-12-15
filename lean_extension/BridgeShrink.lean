module

public import BridgeDual
public import MaynardTaoAnalytic.PowerControl

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Unnormalized dilations are contractions. We keep the power of the radius
in the mass, avoiding any singularity in the trial at the far endpoint. -/
variable {n : ℕ} {R : ℝ}

def inward (R : ℝ) (F : Vec n → ℝ) (x : Vec n) := F (R⁻¹ • x)

lemma inward_fit {F : Vec n → ℝ} (hF : Fit 1 F) (hR : 0 < R) :
    Fit R (inward R F) := by
  refine ⟨hF.toBFn.comp (by fun_prop),fun x h => ?_⟩
  have hs := (mem_scaledSimplex_smul hR (R⁻¹ • x)).mpr (hF.supp _ h)
  rwa [smul_inv_smul₀ hR.ne'] at hs

lemma inward_mass (F : Vec n → ℝ) (hR : 0 < R) :
    mass (inward R F) = R^n * mass F := by
  rw [mass,scale_integral hR]
  simp only [inward,inv_smul_smul₀ hR.ne',mass]

lemma inward_energy (F : Vec n → ℝ) (hR : 0 < R) (i : Fin n) :
    energy i (inward R F) = R^n * (R*energy i F) := by
  have h : inward R F ∘ shift 0 R = F := by
    ext x
    rw [Function.comp_apply,show shift 0 R x = R • x by ext; simp [shift],
        inward, inv_smul_smul₀ hR.ne']
  rw [energy,shift_integral 0 hR,energy]
  apply congrArg (R^n * ·)
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [line_shift 0 hR,h,show inward R F (shift 0 R x)=F x from congrFun h x]
  ring

lemma inward_form (F : Vec n → ℝ) (hR : 0 < R) (u : Fin n → ℝ) :
    qForm u (inward R F) = R^n*(R*qForm u F) := by
  simp only [qForm,Finset.mul_sum,inward_energy F hR]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def shrink (hR : 0 < R) (h₁ : R ≤ 1) (f : CSimplex n) : L2Simplex n :=
  ((inward_fit (ext_fit f) hR).widen h₁).trial.lift

lemma shrink_mass (hR : 0 < R) (h₁ : R ≤ 1) (f : CSimplex n) :
    ‖shrink hR h₁ f‖^2 = R^n*‖toL2 f‖^2 := by
  unfold shrink
  rw [←mass_lift,inward_mass _ hR,mass_lift (ext_fit f).trial,ext_lift]

lemma shrink_sub (hR : 0 < R) (h₁ : R ≤ 1) (f g : CSimplex n) :
    shrink hR h₁ (f-g) = shrink hR h₁ f - shrink hR h₁ g := by
  let h (f : CSimplex n) : Trial (inward R (extSimplex f)) := ((inward_fit (ext_fit f) hR).widen h₁).trial
  apply Lp.ext
  filter_upwards [(h (f-g)).ae,(h f).ae,(h g).ae,
    Lp.coeFn_sub (shrink hR h₁ f) (shrink hR h₁ g)] with x hs hf hg he
  rw [he,Pi.sub_apply]
  unfold shrink
  rw [hs,hf,hg]
  unfold inward
  by_cases hx : R⁻¹ • x ∈ simplex n
  · simp only [extSimplex_of_mem _ hx,sub_apply]
  simp [extSimplex_of_notMem _ hx]

lemma shrink_dist (hR : 0 < R) (h₁ : R ≤ 1) (f g : CSimplex n) :
    ‖shrink hR h₁ f-shrink hR h₁ g‖ ≤ ‖toL2 f-toL2 g‖ := by
  rw [←shrink_sub,←map_sub,←sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),shrink_mass]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hR.le h₁)

def Ordered (f : CSimplex n) :=
  ∀ x y : simplex n, (∀ i,x.1 i ≤ y.1 i) → 0 ≤ f y ∧ f y ≤ f x

lemma ordered_step (hR : 0 < R) (h₁ : R ≤ 1) {f : CSimplex n} (hf : Ordered f)
    (x : simplex n) : 0 ≤ inward R (extSimplex f) x.1 ∧ inward R (extSimplex f) x.1 ≤ f x := by
  unfold inward
  by_cases h : R⁻¹ • x.1 ∈ simplex n
  · rw [extSimplex_of_mem _ h]
    refine hf x ⟨_,h⟩ (fun i => ?_)
    change x.1 i ≤ R⁻¹ * x.1 i
    rw [le_inv_mul_iff₀ hR]
    exact mul_le_of_le_one_left (x.2.1 i) h₁
  rw [extSimplex_of_notMem _ h]
  exact ⟨le_rfl,(hf x x (fun _ => le_rfl)).1⟩

lemma ordered_change (hR : 0 < R) (h₁ : R ≤ 1) {f : CSimplex n} (hf : Ordered f) :
    ‖toL2 f-shrink hR h₁ f‖^2 ≤ (1-R^n)*‖toL2 f‖^2 := by
  let v := shrink hR h₁ f
  have hv := ((inward_fit (ext_fit f) hR).widen h₁).trial
  have hx : ‖v‖^2 ≤ ⟪toL2 f,v⟫ := by
    rw [←real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def]
    refine integral_mono_ae (L2.integrable_inner _ _) (L2.integrable_inner _ _) ?_
    filter_upwards [hv.ae,toL2_ae_eq f,ae_restrict_mem (simplex_measurableSet _)] with x hx hy hm
    have h := ordered_step hR h₁ hf ⟨x,hm⟩
    change v x * v x ≤ v x * toL2 f x
    rw [show v x = _ from hx,hy,extSimplex_of_mem _ hm]
    exact mul_le_mul_of_nonneg_left h.2 h.1
  unfold v at hx
  rw [norm_sub_sq_real,shrink_mass]
  rw [shrink_mass] at hx
  linarith only [hx]

end
end XorOpenProblems.Bridge
