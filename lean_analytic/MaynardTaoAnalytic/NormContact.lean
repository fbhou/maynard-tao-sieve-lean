module

public import MaynardTaoAnalytic.ModelThree

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Compare a genuine maximizer and the trial by their pointwise ratio. -/
open Set

lemma model_pos {x y z : ℝ} (h : solid x y z) : 0 < model x y z :=
  zero_lt_one.trans_le (model_range h).1

structure Contact (F : Ternary) (a b : ℝ) : Prop where
  positive : 0 < a
  order : a ≤ b
  bounds : ∀ x y z,solid x y z → a*model x y z ≤ F x y z ∧ F x y z ≤ b*model x y z
  lower : ∃ x y z,solid x y z ∧ F x y z=a*model x y z
  upper : ∃ x y z,solid x y z ∧ F x y z=b*model x y z

variable {F : Ternary} {a b : ℝ}

lemma contact (h : Ground F) : ∃ a b,Contact F a b := by
  let ratio := fun p => gather F p / gather model p
  have hc : ContinuousOn ratio (simplex 3) :=
    h.cont.div model_cont.continuousOn (fun _ hp => (model_pos (solid_of_mem hp)).ne')
  have hn : (simplex 3).Nonempty := ⟨point 0 0 0,(point_mem _ _ _).mpr (by norm_num [solid])⟩
  obtain ⟨p,hp,hmin⟩ := (simplex_isCompact 3).exists_isMinOn hn hc
  obtain ⟨q,hq,hmax⟩ := (simplex_isCompact 3).exists_isMaxOn hn hc
  have bound (x y z : ℝ) (hs : solid x y z) :
      ratio p*model x y z ≤ F x y z ∧ F x y z ≤ ratio q*model x y z := by
    have hm := (point_mem x y z).mpr hs
    exact ⟨(le_div_iff₀ (model_pos hs)).mp (hmin hm),(div_le_iff₀ (model_pos hs)).mp (hmax hm)⟩
  have he (p : Vec 3) (hp : p ∈ simplex 3) : ∃ x y z,solid x y z ∧ F x y z = ratio p*model x y z :=
    ⟨_,_,_,solid_of_mem hp,(div_mul_cancel₀ _ (model_pos (solid_of_mem hp)).ne').symm⟩
  exact ⟨ratio p,ratio q,⟨div_pos (h.pos _ _ _ (solid_of_mem hp)) (model_pos (solid_of_mem hp)),
    hmin hq,bound,he p hp,he q hq⟩⟩

lemma Contact.top_bound (h : Ground F) (c : Contact F a b) :
    target-err ≤ Mk_val 3 ∧ Mk_val 3 ≤ target+err := by
  have ha := c.positive
  have hb := ha.trans_le c.order
  constructor
  · obtain ⟨x,y,z,hs,hz⟩ := c.lower
    have hn := opThree_nonneg (F:=fun x y z => F x y z-a*model x y z)
      (fun x y z ht => sub_nonneg.mpr (c.bounds _ _ _ ht).1) hs
    rw [opThree_sub h.reg (model_sym.scale a).reg,opThree_scale,h.eqn _ _ _ hs,hz] at hn
    apply le_of_mul_le_mul_right _ (mul_pos ha (model_pos hs))
    linarith only [hn,mul_le_mul_of_nonneg_left (model_residual hs).1 ha.le]
  obtain ⟨x,y,z,hs,hz⟩ := c.upper
  have hn := opThree_nonneg (F:=fun x y z => b*model x y z-F x y z)
    (fun x y z ht => sub_nonneg.mpr (c.bounds _ _ _ ht).2) hs
  rw [opThree_sub (model_sym.scale b).reg h.reg,opThree_scale,h.eqn _ _ _ hs,hz] at hn
  apply le_of_mul_le_mul_right _ (mul_pos hb (model_pos hs))
  linarith only [hn,mul_le_mul_of_nonneg_left (model_residual hs).2 hb.le]

theorem norm_three : |Mk_val 3-target| ≤ 1/250000000000 := by
  obtain ⟨F,h⟩ := ground_exists
  obtain ⟨a,b,c⟩ := contact h
  have hb := c.top_bound h
  unfold err at hb
  rw [abs_le];constructor <;> linarith

theorem three_range : 1.64644 ≤ Mk_val 3 ∧ Mk_val 3 ≤ 1.64645 := by
  have hh := abs_le.mp norm_three
  norm_num [target,digits,guess] at hh
  constructor <;> linarith

end
end MaynardTaoAnalytic.Quartic

