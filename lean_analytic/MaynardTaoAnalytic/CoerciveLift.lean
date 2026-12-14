module

public import MaynardTaoAnalytic.ApproximateProjection
public import MaynardTaoAnalytic.RemainderBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Close the quadratic form estimate. The constants allow
a strict surplus after completing the two scalar squares. -/
open Relative
variable {F G : Ternary} {q : Binary} {f : Unary} {η : ℝ}

lemma reserve (x y ε : ℝ) :
    -30000000*ε^2 ≤
      1/5*y^2-130000*ε^2-2*(645/1000*x*y+2115*ε*x)+9/4*x^2 := by
  linarith only [sq_nonneg (y-129/40*x),sq_nonneg (2/5*x-10575/2*ε),
    sq_nonneg x,sq_nonneg ε]

lemma Profile.close_form (hq : Profile q) (hF : S3 F) (hf : R1 f) (hc : cancel f=0)
    (he : 0 ≤ η) (hn : Normal q (F-liftSum q f) η) :
    -30000000*η^2 ≤ deficit F F := by
  have hl := liftSym hq.reg hq.sym hf
  have hh : S3 (F-liftSum q f) := hF.sub hl
  have h₀ := deficit_sum hh hl
  rw [sub_add_cancel] at h₀
  have h₁ := Cube.remainder_coercive hq hh hn
  have h₂ := (abs_le.mp (hq.mixed hf hc hh.reg he hn)).1
  have h₃ := hq.lift_lower hf hc
  linarith only [h₀,h₁,h₂,h₃,reserve (length1 f) (length3 (F-liftSum q f)) η]

lemma normalized_pair (u v : ℝ) :
    ∃ a b : ℝ, |a|+|b|=1 ∧ a*u+b*v=0 := by
  by_cases h : |u|+|v|=0
  · have hh : u=0 := abs_eq_zero.mp (by linarith [abs_nonneg u,abs_nonneg v])
    exact ⟨1,0,by norm_num,by simp [hh]⟩
  let r := |u|+|v|
  have hp : 0 < r := lt_of_le_of_ne (add_nonneg (abs_nonneg _) (abs_nonneg _)) (Ne.symm h)
  exact ⟨v/r,-u/r,by rw [abs_div,abs_div,abs_neg,abs_of_pos hp,← add_div,add_comm,
    div_self hp.ne'],by ring⟩

theorem approximate_rank (hq : Profile q) (hF : S3 F) (hG : S3 G) (he : 0 < η) :
    ∃ a b : ℝ,|a|+|b|=1 ∧
      -30000000*η^2 ≤ deficit (mix3 a b F G) (mix3 a b F G) := by
  obtain ⟨f,hf,h₁⟩ := near_normal hq hF he
  obtain ⟨g,hg,h₂⟩ := near_normal hq hG he
  obtain ⟨a,b,hab,hc⟩ := normalized_pair (cancel f) (cancel g)
  have hr : R3 (F-liftSum q f) := regular_lift hq.reg hf hF.reg
  have hs : R3 (G-liftSum q g) := regular_lift hq.reg hg hG.reg
  have hn := Normal.mix hr hs hq.reg h₁ h₂ hab
  have hu : cancel (mix1 a b f g)=0 := by rw [cancel_mix hf hg,hc]
  refine ⟨a,b,hab,hq.close_form (mix3_sym hF hG a b) (mix1_reg hf hg a b) hu he.le ?_⟩
  rw [lift_mix,show mix3 a b F G-mix3 a b (liftSum q f) (liftSum q g) =
      mix3 a b (F-liftSum q f) (G-liftSum q g) by
    funext x y z;simp only [mix3,multiple,Pi.add_apply,Pi.sub_apply];ring]
  exact hn

end
end MaynardTaoAnalytic.Quartic

