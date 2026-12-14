module

public import MaynardTaoAnalytic.ContinuousMoment

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An a posteriori bound for the norm in dimension three.
The only inputs are three ordinary triangular moments. -/
open Set Relative Quartic Quartic.Grid Gap

def liftP (p : Binary) := synthesized (Grid.segment p)
def innerP (p q : Binary) :=
  wedge 1 (fun x y => Grid.segment p x y*Grid.segment q x y)

variable {p q r : Binary}

lemma lift_sym (hp : R2 p) (hs : ∀ x y,p x y=p y x) : S3 (liftP p) :=
  synth_sym (segment_reg hp) (segment_flip hs)

lemma lift_representation (hp : Continuous (fun t : ℝ × ℝ => p t.1 t.2)) :
    ∃ f,OnSimplex3 f (liftP p) := by
  have hv (i j : Fin 3) : Continuous (fun t : Vec 3 => p (t i) (t j)) :=
    hp.comp (by fun_prop : Continuous (fun t : Vec 3 => (t i,t j)))
  have hc : Continuous (gather (liftP p)) := by
    unfold gather liftP synthesized Grid.segment
    fun_prop
  have : CompactSpace (simplex 3) := isCompact_iff_compactSpace.mp (simplex_isCompact _)
  let f : CSimplex 3 := BoundedContinuousFunction.mkOfCompact
    ⟨fun u : simplex 3 => gather (liftP p) u.val,hc.comp continuous_subtype_val⟩
  refine ⟨f,fun x y z h => ?_⟩
  rw [triple,extSimplex_of_mem _ ((point_mem _ _ _).mpr h)]
  rfl

lemma lifted_pair (hp : R2 p) (hs : ∀ x y,p x y=p y x) (hq : R2 q)
    (ht : ∀ x y,q x y=q y x) :
    prod3 (liftP p) (liftP q) = 3*innerP q (step p) := by
  let W : Ternary := fun _ y z => Grid.segment q y z
  have hw : R3 W := fun _ hy hz => segment_reg hq hy hz
  have he : liftP q=turns W := by
    funext x y z;unfold liftP turns W synthesized;rw [segment_flip ht z x];ring
  have hi : R3 (fun x y z => liftP p x y z * W x y z) :=
    fun hx hy hz => ((lift_sym hp hs).reg hx hy hz).mul (hw hx hy hz)
  rw [he,prod_turns (lift_sym hp hs) hw,prod3,third_row hi]
  congr 1
  refine wedge_congr fun y z hy hz h => ?_
  have hh := synthesized_row hp (show tri y z from ⟨hy,hz,h⟩)
  have hh' : (∫ x in Icc 0 (1-y-z),liftP p x y z) = Grid.segment (step p) y z := by
    refine Eq.trans ?_ hh
    exact setIntegral_congr_fun measurableSet_Icc fun x _ => (lift_sym hp hs).cycle x y z
  unfold W
  rw [integral_mul_const,hh',mul_comm]

lemma step_sym (hs : ∀ x y,p x y=p y x) (x y : ℝ) :
    step p x y = step p y x := by
  rw [step,step,segment_flip hs x y];ring

lemma lift_step (hp : R2 p) {x y z : ℝ} (h : solid x y z) :
    opThree (liftP p) x y z=liftP (step p) x y z := by
  rw [opThree,liftP,synthesized_row hp h.xy,synthesized_row hp h.xz,synthesized_row hp h.yz]
  rfl

lemma lift_bound (hp : R2 p) (hs : ∀ x y,p x y=p y x) :
    square3 (liftP p) ≤ 9*innerP p p := by
  let W : Ternary := fun _ y z => Grid.segment p y z
  have hw : R3 W := fun _ hy hz => segment_reg hp hy hz
  have he : liftP p=turns W := by
    funext x y z;unfold liftP turns W synthesized;rw [segment_flip hs z x];ring
  have hi : R3 (fun x y z => W x y z^2) := fun hx hy hz => (hw hx hy hz).sq
  rw [he]
  refine (turns_square hw).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [square3,third_row hi]
  refine wedge_mono (f:=fun y z => ∫ x in Icc (0:ℝ) (1-y-z),W x y z^2)
    (g:=fun y z => Grid.segment p y z * Grid.segment p y z)
    (fun hy hz => bMoving (((BFn.const _).sub hy).sub hz) fun hx =>
      (hw hx (hy.comp measurable_fst) (hz.comp measurable_fst)).sq)
    (fun hy hz => (segment_reg hp hy hz).mul (segment_reg hp hy hz)) ?_
  intro y z hy hz hh
  unfold W
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal (by linarith),← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)

end
end MaynardTaoAnalytic.Enclosure

