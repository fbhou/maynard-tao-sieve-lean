module

public import MaynardTaoAnalytic.ThirdCube
public import MaynardTaoAnalytic.NormContact

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A comparison over the common cube gives a uniform bound on
the oscillation of the ratio of exact and polynomial maximizers. -/
open Set

variable {F G : Ternary} {a b : ℝ}

lemma int3 (hf : R3 F) (x y : ℝ) : IntegrableOn (F x y) third :=
  R1.int (R3.section₃ (f:=F) hf x y) 0 (1/3)

lemma int2 (hf : R3 F) (x : ℝ) :
    IntegrableOn (fun y => ∫ z in third,F x y z) third :=
  R1.int (R2.section₂ (f:=fun x y => ∫ z in third,F x y z)
    (R3.int (f:=F) hf 0 (1/3)) x) 0 (1/3)

lemma int1 (hf : R3 F) :
    IntegrableOn (fun x => ∫ y in third,∫ z in third,F x y z) third :=
  R1.int (R2.int (f:=fun x y => ∫ z in third,F x y z)
    (R3.int (f:=F) hf 0 (1/3)) 0 (1/3)) 0 (1/3)

lemma third_lower {g : Unary} {c : ℝ}
    (hi : IntegrableOn g third) (hg : ∀ t ∈ third,c ≤ g t) :
    c/3 ≤ ∫ t in third,g t := by
  have he : (∫ _t in third,c) = c/3 := by
    rw [third,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc]
    norm_num;ring
  rw [← he]
  exact setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne) hi
    measurableSet_Icc hg

lemma box_pair (hf : S3 F) (hg : S3 G) (c : ℝ)
    (h : ∀ x y z,solid x y z → c ≤ F x y z+G x y z) :
    c/3/3/3 ≤ box F+box G := by
  have hv := hf.plus hg
  have he : box (fun x y z => F x y z+G x y z) = box F+box G := by
    unfold box
    simp_rw [integral_add (int3 hf.reg _ _) (int3 hg.reg _ _),
      integral_add (int2 hf.reg _) (int2 hg.reg _),integral_add (int1 hf.reg) (int1 hg.reg)]
  rw [← he]
  refine third_lower (int1 (F:=fun x y z => F x y z+G x y z) hv.reg) fun x hx => third_lower (int2 (F:=fun x y z => F x y z+G x y z) hv.reg x) fun y hy =>
    third_lower (int3 (F:=fun x y z => F x y z+G x y z) hv.reg x y) fun z hz => h x y z ?_
  exact ⟨hx.1,hy.1,hz.1,by linarith [hx.2,hy.2,hz.2]⟩

lemma Contact.tight (h : Ground F) (c : Contact F a b) :
    (1-1/10000000)*b ≤ a := by
  let A := fun x y z => F x y z-a*model x y z
  let B := fun x y z => b*model x y z-F x y z
  have hA : S3 A := h.toS3.sub (model_sym.scale _)
  have hB : S3 B := (model_sym.scale _).sub h.toS3
  have hp (x y z) (hs : solid x y z) : 0 ≤ A x y z := sub_nonneg.mpr (c.bounds _ _ _ hs).1
  have hp' (x y z) (hs : solid x y z) : 0 ≤ B x y z := sub_nonneg.mpr (c.bounds _ _ _ hs).2
  have ha := c.positive
  have hb := ha.trans_le c.order
  have ho := c.order
  have hr := c.top_bound h
  have hm : Mk_val 3 ≤ 2 := by linarith [three_range.2]
  have he : 0 ≤ err := by norm_num [err]
  let e := 42*err*b
  have he' : 0 ≤ e := by unfold e;positivity
  have h₀ (x y z : ℝ) (hs : solid x y z) :
      opThree A x y z ≤ 2*A x y z+e := by
    have hu := mul_le_mul_of_nonneg_left hm (hp _ _ _ hs)
    unfold A at *
    rw [opThree_sub h.reg (model_sym.scale _).reg,h.eqn _ _ _ hs,opThree_scale]
    unfold e
    linarith only [hu,mul_le_mul_of_nonneg_left (model_residual hs).1 ha.le,
      mul_le_mul_of_nonneg_left hr.2 (mul_nonneg ha.le (model_pos hs).le),
      mul_le_mul_of_nonneg_left (model_range hs).2 (mul_nonneg ha.le he),
      mul_le_mul_of_nonneg_left ho he]
  have h₁ (x y z : ℝ) (hs : solid x y z) :
      opThree B x y z ≤ 2*B x y z+e := by
    have hu := mul_le_mul_of_nonneg_left hm (hp' _ _ _ hs)
    unfold B at *
    rw [opThree_sub (model_sym.scale _).reg h.reg,h.eqn _ _ _ hs,opThree_scale]
    unfold e
    linarith only [hu,mul_le_mul_of_nonneg_left (model_residual hs).2 hb.le,
      mul_le_mul_of_nonneg_left hr.1 (mul_nonneg hb.le (model_pos hs).le),
      mul_le_mul_of_nonneg_left (model_range hs).2 (mul_nonneg hb.le he)]
  obtain ⟨x,y,z,hs,hz⟩ := c.lower
  obtain ⟨u,v,w,ht,hw⟩ := c.upper
  have h₂ := box_control hA hp he' h₀ hs (sub_eq_zero.mpr hz)
  have h₃ := box_control hB hp' he' h₁ ht (sub_eq_zero.mpr hw.symm)
  have h₄ := box_pair hA hB (b-a) fun x y z hs => by
    unfold A B
    linarith only [mul_le_mul_of_nonneg_left (model_range hs).1 (sub_nonneg.mpr ho)]
  unfold e err at h₂ h₃
  linarith only [h₂,h₃,h₄,hb]

end
end MaynardTaoAnalytic.Quartic

