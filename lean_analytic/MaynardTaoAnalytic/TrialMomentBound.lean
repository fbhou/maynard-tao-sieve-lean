module

public import MaynardTaoAnalytic.SymmetricTrialForms

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Turn the residual of the two-variable polynomial into a
residual for the actual operator, with an explicit factor of nine. -/
open Set Relative Quartic Quartic.Grid Gap

variable {p : Binary}

lemma residual_square (hp : R2 p) (hs : ∀ x y,p x y=p y x) (hq : R2 (step p)) (d : ℝ) :
    square3 (liftP (step p)-multiple d (liftP p)) ≤
      9*(innerP (step p) (step p)-2*d*innerP p (step p)+d^2*innerP p p) := by
  let v := fun x y => step p x y-d*p x y
  have hv : R2 v := fun hx hy => (hq hx hy).sub ((BFn.const _).mul (hp hx hy))
  have hvs (x y) : v x y=v y x := by unfold v;rw [step_sym hs x y,hs x y]
  have he : liftP (step p)-multiple d (liftP p)=liftP v := by
    funext x y z;simp only [liftP,Pi.sub_apply,multiple,synthesized,Grid.segment,v];ring
  rw [he]
  refine (lift_bound hv hvs).trans_eq ?_
  have hi : R2 (Grid.segment (step p)) := segment_reg hq
  have hj : R2 (Grid.segment p) := segment_reg hp
  have hm : innerP p (step p) =
      wedge 1 (fun x y => Grid.segment (step p) x y*Grid.segment p x y) :=
    wedge_congr fun _ _ _ _ _ => mul_comm _ _
  rw [hm]
  have hk (q : Binary) : innerP q q = wedge 1 (fun x y => Grid.segment q x y^2) := by
    simp only [innerP,sq]
  rw [hk,hk,hk,← wedge_quad hi hj d]
  congr 1
  exact wedge_congr fun _ _ _ _ _ => by unfold v Grid.segment;ring

theorem trial_residual (hp : Continuous (fun t : ℝ × ℝ => p t.1 t.2))
    (hs : ∀ x y,p x y=p y x) (hq : R2 (step p)) (d : ℝ) :
    ∃ f : L2Simplex 3,
      ‖f‖^2 = 3*innerP p (step p) ∧
      ⟪f,A_u (units 3) f⟫ = 3*innerP (step p) (step p) ∧
      ‖A_u (units 3) f-d • f‖^2 ≤
        9*(innerP (step p) (step p)-2*d*innerP p (step p)+d^2*innerP p p) := by
  obtain ⟨g,hg⟩ := lift_representation (p:=p) hp
  have hf : R2 p := R2.cont hp
  have hr : OnSimplex3 (A_u_C (units 3) g) (liftP (step p)) := by
    intro x y z h
    exact (image_on hg (lift_sym hf hs) x y z h).trans (lift_step hf h)
  refine ⟨toL2 g,?_,?_,?_⟩
  · rw [norm_on hg,← prod3_self,lifted_pair hf hs hf hs]
  · rw [← toL2_A_u_C,inner_on hg hr,lifted_pair hf hs hq (step_sym hs)]
  rw [← toL2_A_u_C,← map_smul,← map_sub,norm_on (residual_on hg hr d)]
  exact residual_square hf hs hq d

theorem from_moments (hp : Continuous (fun t : ℝ × ℝ => p t.1 t.2))
    (hs : ∀ x y,p x y=p y x) (hq : R2 (step p))
    {A B C d z : ℝ} (ha : innerP p p=A) (hb : innerP p (step p)=B)
    (hc : innerP (step p) (step p)=C) (h₁ : 3/2*B<C) (h₂ : d*B<C)
    (h₃ : (2*d-3/2)*C-d^2*B+3*(C-2*d*B+d^2*A)<z*(C-3/2*B)) :
    d<Mk_val 3 ∧ Mk_val 3<z := by
  obtain ⟨f,hf,hg,hr⟩ := trial_residual hp hs hq d
  rw [hb] at hf
  rw [hc] at hg
  rw [ha,hb,hc,norm_sub_sq_real,real_inner_smul_right,real_inner_comm f _,hg,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hf] at hr
  have hx : 0 ≤ B := by linarith only [hf,sq_nonneg ‖f‖]
  have hu : ⟪f,A_u (units 3) f⟫ ≤ Mk_val 3 * ‖f‖^2 := inner_A_u_le_M_var _ _
  rw [hf,hg] at hu
  constructor
  · by_contra! h
    linarith only [hu,h₂,mul_le_mul_of_nonneg_right h hx]
  have ht := Certificate.lower_spectral_form (units_pos 3) f Certificate.upper3
    (show (15000:ℝ)/10000 ≤ Mk_val 3 by linarith [three_range.1])
  change Mk_val 3 * (_-_) ≤ _ at ht
  rw [hf,hg] at ht
  by_contra! h
  linarith only [ht,hr,h₃,mul_le_mul_of_nonneg_right h (sub_nonneg.mpr h₁.le)]

end
end MaynardTaoAnalytic.Enclosure

