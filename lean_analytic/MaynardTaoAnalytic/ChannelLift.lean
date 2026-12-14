module

public import MaynardTaoAnalytic.GramSums

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lifting a one-dimensional function to three symmetric
sections. The subtraction from the integrated kernel consists of
a fixed section and one such lift. -/
open Set Relative Certificate

def liftRow (q : Binary) (f : Unary) (x y z : ℝ) := f x*channel q x y z
def liftSum (q : Binary) (f : Unary) := turns (liftRow q f)

def wave (q : Binary) (t x y z : ℝ) :=
  channel q t y z+channel q t x z+channel q t x y

def truncated (q : Binary) (t x y z : ℝ) :=
  if x+y+z ≤ 1-t then wave q t x y z else 0

def fitted (t x : ℝ) :=
  (Gram.g 0).ev t+(Gram.g 1).ev t*x+(Gram.g 2).ev t*x^2

def subtractor (q : Binary) (t x y z : ℝ) :=
  centerWeight t*wave q 0 x y z+liftSum q (fitted t) x y z
def rest (q : Binary) (t x y z : ℝ) := truncated q t x y z - subtractor q t x y z

def measurePair (q : Binary) (s t : ℝ) :=
  cone 1 (fun x y z => rest q s x y z*rest q t x y z)

lemma fitted_reg : R2 fitted := by
  have h (i : ℕ) : R1 (Gram.g i).ev := R1.cont (Gram.g i).cont
  intro α _ t x ht hx
  exact ((h 0 ht).add ((h 1 ht).mul hx)).add ((h 2 ht).mul hx.sq)

variable {q : Binary} {f : Unary}

lemma liftRow_reg (hq : R2 q) (hf : R1 f) : R3 (liftRow q f) :=
  fun hx hy hz => (hf hx).mul (channel_reg hq hx hy hz)
lemma liftSum_reg (hq : R2 q) (hf : R1 f) : R3 (liftSum q f) :=
  fun hx hy hz => turns_reg (f:=liftRow q f) (liftRow_reg hq hf) hx hy hz

lemma liftSym (hq : R2 q) (hs : ∀ x y,q x y=q y x) (hf : R1 f) : S3 (liftSum q f) :=
  RowSym.sym (f:=liftRow q f) ⟨liftRow_reg hq hf,fun x y z => by
    unfold liftRow;rw [channel_flip hs x y z]⟩

lemma wave_reg (hq : R2 q) : R4 (wave q) :=
  fun ht hx hy hz => ((channel_reg hq ht hy hz).add (channel_reg hq ht hx hz)).add
    (channel_reg hq ht hx hy)

lemma truncated_reg (hq : R2 q) : R4 (truncated q) :=
  fun ht hx hy hz => bIf (wave_reg hq ht hx hy hz) (BFn.const 0)
    (measurableSet_le ((hx.meas.add hy.meas).add hz.meas) (measurable_const.sub ht.meas))

lemma subtractor_reg (hq : R2 q) : R4 (subtractor q) := by
  intro α _ t x y z ht hx hy hz
  refine ((center_reg ht).mul (wave_reg hq (BFn.const 0) hx hy hz)).add ?_
  exact (((fitted_reg ht hx).mul (channel_reg hq hx hy hz)).add
    ((fitted_reg ht hy).mul (channel_reg hq hy hz hx))).add
    ((fitted_reg ht hz).mul (channel_reg hq hz hx hy))

lemma rest_reg (hq : R2 q) : R4 (rest q) :=
  fun ht hx hy hz => (truncated_reg hq ht hx hy hz).sub (subtractor_reg hq ht hx hy hz)

lemma slice_rest (hq : R2 q) (t : ℝ) : R3 (rest q t) :=
  fun hx hy hz => rest_reg hq (BFn.const t) hx hy hz

lemma measurePair_reg (hq : R2 q) : R2 (measurePair q) := by
  intro α _ s t hs ht
  unfold measurePair
  refine bCone (BFn.const 1) (fun hx hy hz => ?_)
  exact (rest_reg hq (((hs.comp measurable_fst).comp measurable_fst).comp measurable_fst)
    hx hy hz).mul
    (rest_reg hq (((ht.comp measurable_fst).comp measurable_fst).comp measurable_fst)
      hx hy hz)

lemma measurePair_sym (q : Binary) (s t : ℝ) :
    measurePair q s t=measurePair q t s :=
  cone_congr fun _ _ _ _ _ _ _ => mul_comm _ _

end
end MaynardTaoAnalytic.Quartic

