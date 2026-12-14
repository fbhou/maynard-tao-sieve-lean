module

public import MaynardTaoAnalytic.LiftAction
public import MaynardTaoAnalytic.InteractionLink

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Separate the diagonal and crossed terms in the lifted
quadratic form. -/
open Set Relative

variable {q : Binary} {f : Unary}

def normalPart (q : Binary) (s : ℝ) :=
  wedge (1-s) (fun y z => channel q s y z*flux (Mk_val 3) q s y z)
def mainForm (q : Binary) (f : Unary) :=
  ∫ s in Icc (0:ℝ) 1,f s^2 * normalPart q s

lemma normal_reg (hq : R2 q) : R1 (normalPart q) := by
  intro α _ x hx
  unfold normalPart
  refine bWedge ((BFn.const _).sub hx) fun hy hz => ?_
  exact (channel_reg hq ((hx.comp measurable_fst).comp measurable_fst) hy hz).mul
    (flux_reg hq _ ((hx.comp measurable_fst).comp measurable_fst) hy hz)

lemma main_lower (hq : Profile q) (hf : R1 f) : work f ≤ mainForm q f := by
  have h₁ : R1 (fun s => tariff s*f s^2) := fun hs => (R1.cont tariff_cont hs).mul (hf hs).sq
  have h₂ : R1 (fun s => f s^2*normalPart q s) := fun hs => (hf hs).sq.mul (normal_reg hq.reg hs)
  refine setIntegral_mono_on (h₁.int _ _) (h₂.int _ _) measurableSet_Icc ?_
  intro t ht;rw [tariff_eq ht,mul_comm]
  exact mul_le_mul_of_nonneg_left (hq.diagonal ht) (sq_nonneg _)

lemma mixed_regular (m : ℝ) (hq : R2 q) : R2 (recoil m q) := by
  intro α _ s t hs ht
  refine bMoving (((BFn.const _).sub hs).sub ht) fun hz => ?_
  exact (channel_reg hq (hs.comp measurable_fst) (ht.comp measurable_fst) hz).mul
    (flux_reg hq m (ht.comp measurable_fst) (hs.comp measurable_fst) hz)

lemma full_row (q : Binary) (f : Unary) :
    prod3 (liftRow q f) (flow q f) = mainForm q f := by
  unfold prod3 cone mainForm normalPart
  refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
  rw [← wedge_scale]
  exact wedge_congr fun _ _ _ _ _ => by unfold liftRow flow;ring

lemma mixed_row (q : Binary) (f : Unary) :
    cone 1 (fun x y z => liftRow q f x y z*flow q f y x z) =
      pairing (recoil (Mk_val 3) q) f := by
  unfold cone wedge pairing sheet
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  refine Eq.trans ?_ (keep_self (fun t => recoil (Mk_val 3) q s t*f s*f t) (sub_le_self _ hs.1)
    (fun t ht => by simp [recoil,Icc_eq_empty_of_lt (sub_neg.mpr ht)])).symm
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [recoil,← integral_mul_const,← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by unfold liftRow flow;ring

theorem lifted_flow (hq : Profile q) (hf : R1 f) :
    prod3 (liftSum q f) (turns (flow q f)) =
      3*mainForm q f+6*pairing (recoil (Mk_val 3) q) f := by
  have hr : RowSym (liftRow q f) :=
    ⟨liftRow_reg hq.reg hf,fun x y z => by unfold liftRow;rw [channel_flip hq.sym x y z]⟩
  rw [← full_row,← mixed_row]
  exact cone_turns_both hr (flow_row hq hf) 1

lemma wave_sym (hq : Profile q) (s : ℝ) : S3 (wave q s) := by
  refine ⟨fun hx hy hz => wave_reg hq.reg (BFn.const s) hx hy hz,?_,?_⟩
  · intro x y z;rw [wave,wave,channel_flip hq.sym s x y];ring
  intro x y z
  rw [wave,wave,channel_flip hq.sym s z x,channel_flip hq.sym s y x];ring

lemma truncated_sym (hq : Profile q) (t : ℝ) : S3 (truncated q t) := by
  refine ⟨fun hx hy hz => truncated_reg hq.reg (BFn.const t) hx hy hz,?_,?_⟩
  · intro x y z;rw [truncated,truncated,add_comm x y,(wave_sym hq t).flip x y z]
  intro x y z
  rw [truncated,truncated,show x+y+z=y+z+x by ring,(wave_sym hq t).cycle x y z]

end
end MaynardTaoAnalytic.Quartic

