module

public import MaynardTaoAnalytic.NormalMix

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Approximate projection onto the range of the lift. An
arbitrarily small error in distance gives a uniform bound on
all inner products. No inverse is used. -/
open Set Relative

def mix1 (a b : ℝ) (f g : Unary) (x : ℝ) := a*f x+b*g x
def mix3 (a b : ℝ) (F G : Ternary) := multiple a F+multiple b G

variable {q : Binary} {F G : Ternary} {f g : Unary} {η : ℝ}

lemma mix1_reg (hf : R1 f) (hg : R1 g) (a b : ℝ) : R1 (mix1 a b f g) :=
  fun hx => ((BFn.const a).mul (hf hx)).add ((BFn.const b).mul (hg hx))
lemma mix3_sym (hf : S3 F) (hg : S3 G) (a b : ℝ) : S3 (mix3 a b F G) :=
  (hf.scale a).plus (hg.scale b)

lemma cancel_mix (hf : R1 f) (hg : R1 g) (a b : ℝ) :
    cancel (mix1 a b f g) = a*cancel f+b*cancel g := by
  have hi (u : Unary) (hu : R1 u) (c : ℝ) :
      IntegrableOn (fun t => c*(centerWeight t*u t)) (Icc 0 1) := by
    apply R1.int
    exact fun hx => (BFn.const c).mul ((center_reg hx).mul (hu hx))
  unfold cancel
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hi _ hf a) (hi _ hg b)]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by unfold mix1;ring

lemma lift_mix (q : Binary) (a b : ℝ) (f g : Unary) :
    liftSum q (mix1 a b f g) = mix3 a b (liftSum q f) (liftSum q g) := by
  funext x y z
  simp only [liftSum,turns,liftRow,mix1,mix3,multiple,Pi.add_apply];ring

lemma regular_lift (hq : R2 q) (hf : R1 f) (hF : R3 F) : R3 (F-liftSum q f) :=
  fun hx hy hz => (hF hx hy hz).sub (liftSum_reg hq hf hx hy hz)

lemma near_normal (hq : Profile q) (hF : S3 F) (hη : 0 < η) :
    ∃ f : Unary,R1 f ∧ Normal q (F-liftSum q f) η := by
  let A := {v : ℝ | ∃ f : Unary,R1 f ∧ square3 (F-liftSum q f)=v}
  have hm : A.Nonempty := ⟨_,(fun _ => 0),fun _ => BFn.const _,rfl⟩
  have hb : BddBelow A := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,_,rfl⟩
    exact square3_nn _
  obtain ⟨_,⟨f,hf,rfl⟩,hl⟩ := exists_lt_of_csInf_lt hm
    (lt_add_of_pos_right (sInf A) (sq_pos_of_pos hη))
  refine ⟨f,hf,fun g hg => ?_⟩
  have hh : R3 (F-liftSum q f) := regular_lift hq.reg hf hF.reg
  have hk : R3 (liftSum q g) := (liftSym hq.reg hq.sym hg).reg
  apply quad_arg hη.le (length3_nn _)
  intro a
  have he : square3 (F-liftSum q f-multiple a (liftSum q g)) ∈ A := by
    refine ⟨mix1 1 a f g,mix1_reg hf hg _ _,?_⟩
    rw [lift_mix,show mix3 1 a (liftSum q f) (liftSum q g) =
      liftSum q f+multiple a (liftSum q g) by
        funext x y z;simp only [mix3,multiple,Pi.add_apply,one_mul],sub_add_eq_sub_sub]
  have ho := csInf_le hb he
  rw [square3_distance hh hk] at ho
  rw [length3_sq]
  linarith only [hl,ho]

lemma Normal.mix (hF : R3 F) (hG : R3 G) (hq : R2 q)
    (hn : Normal q F η) (hm : Normal q G η) {a b : ℝ} (h : |a|+|b|=1) :
    Normal q (mix3 a b F G) η := by
  intro u hu
  have hv : R3 (liftSum q u) := fun hx hy hz => liftSum_reg hq hu hx hy hz
  have hf : R3 (multiple a F) := regular_mul hF _
  have hg : R3 (multiple b G) := regular_mul hG _
  rw [mix3,prod3_comm,prod3_add hv hf hg,prod3_smul,prod3_smul,prod3_comm _ F,prod3_comm _ G]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn _ hu) (abs_nonneg a))
    (mul_le_mul_of_nonneg_left (hm _ hu) (abs_nonneg b))).trans_eq ?_
  rw [← add_mul,h,one_mul]

end
end MaynardTaoAnalytic.Quartic

