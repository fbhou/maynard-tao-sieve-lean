module

public import MaynardTaoAnalytic.FitIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Off-diagonal estimate between the lift and a vector with
small projection on the space of lifts. -/
open Set Relative

def Normal (q : Binary) (h : Ternary) (η : ℝ) :=
  ∀ f : Unary,R1 f → |prod3 h (liftSum q f)| ≤ η*length3 (liftSum q f)

variable {q : Binary} {f : Unary} {h : Ternary} {η : ℝ}

lemma sweep_end (hq : R2 q) (hf : R1 f) (hc : cancel f=0) :
    sweep (truncated q) f = sweep (rest q) f+liftSum q (fitIntegral f) := by
  rw [← integral_fitted q hf]
  funext x y z
  have he (t : ℝ) : f t*rest q t x y z =
      f t*truncated q t x y z -
        (centerWeight t*f t*wave q 0 x y z+f t*refit q t x y z) := by
    unfold rest subtractor refit;ring
  have hi (g : ℝ → Ternary) (hh : R4 g) :
      IntegrableOn (fun t => f t*g t x y z) (Icc 0 1) := by
    apply R1.int
    exact fun ht => (hf ht).mul (hh ht (BFn.const _) (BFn.const _) (BFn.const _))
  have ha : IntegrableOn (fun t => centerWeight t*f t*wave q 0 x y z) (Icc 0 1) := by
    apply R1.int
    exact fun ht => ((center_reg ht).mul (hf ht)).mul (BFn.const _)
  have hb := hi (refit q) (refit_reg hq)
  have hj : IntegrableOn (fun t => centerWeight t*f t*wave q 0 x y z+f t*refit q t x y z)
      (Icc 0 1) := ha.add hb
  simp only [sweep,Pi.add_apply,he]
  rw [integral_sub (hi (truncated q) (truncated_reg hq)) hj,integral_add ha hb,integral_mul_const]
  unfold cancel at hc
  rw [hc];ring

lemma deficit_split (hq : Profile q) (hf : R1 f) (hc : cancel f=0) (hh : R3 h) :
    deficit h (liftSum q f) =
       prod3 h (liftSum q (scaled f)) + prod3 h (errorLift q f) -
       (prod3 h (sweep (rest q) f) + prod3 h (liftSum q (fitIntegral f))) := by
  have h₁ : R3 (liftSum q (scaled f)) :=
    fun hx hy hz => liftSum_reg (f:=scaled f) hq.reg (scaled_reg hf) hx hy hz
  have h₂ : R3 (errorLift q f) := fun hx hy hz => errorLift_reg hq.reg hf hx hy hz
  have h₃ : R3 (sweep (rest q) f) :=
    fun hx hy hz => sweep_reg (v:=rest q) (rest_reg hq.reg) hf hx hy hz
  have h₄ : R3 (liftSum q (fitIntegral f)) :=
    fun hx hy hz => liftSum_reg (f:=fitIntegral f) hq.reg (fitIntegral_reg hf) hx hy hz
  have he : prod3 h (boundaryOp (liftSum q f)) =
      prod3 h (turns (flow q f)-sweep (truncated q) f) :=
    prod3_unique _ fun _ _ _ ht => lift_action hq hf ht
  rw [deficit,he,flow_split,sweep_end hq.reg hf hc,prod3_sub hh
    (regular_add h₁ h₂) (regular_add h₃ h₄),prod3_add hh h₁ h₂,prod3_add hh h₃ h₄]

theorem Profile.mixed (hq : Profile q) (hf : R1 f) (hc : cancel f=0)
    (hh : R3 h) (he : 0 ≤ η) (hn : Normal q h η) :
    |deficit h (liftSum q f)| ≤
      645/1000*length1 f*length3 h + 2115*η*length1 f := by
  have h₁ := hn (scaled f) (scaled_reg hf)
  have h₂ := prod3_cs (g:=errorLift q f) hh (errorLift_reg hq.reg hf)
  have h₃ := hq.wave_pair hf hh
  have h₄ := hn (fitIntegral f) (fitIntegral_reg hf)
  rw [deficit_split hq hf hc hh]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans ?_)
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left (hq.large_lift hf) he,
    mul_le_mul_of_nonneg_left (hq.small_lift hf) (length3_nn h),
    mul_le_mul_of_nonneg_left (hq.refit_size hf) he]

end
end MaynardTaoAnalytic.Quartic

