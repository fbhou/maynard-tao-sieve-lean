module

public import MaynardTaoAnalytic.TiltedCube

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The symmetric marginal deficit is the constant form minus
the three equal one-coordinate gains. -/
open Set Relative

def position (F : Ternary) (x y z : ℝ) := x*F x y z^2
def radiusCost (F : Ternary) (x y z : ℝ) := (x+y+z)*F x y z^2
def lineGain (F : Ternary) (x y z : ℝ) :=
  F x y z*front F x y z-position F x y z

variable {F : Ternary}
lemma position_reg (hf : R3 F) : R3 (position F) :=
  fun hx hy hz => hx.mul (hf hx hy hz).sq
lemma radius_reg (hf : R3 F) : R3 (radiusCost F) :=
  fun hx hy hz => ((hx.add hy).add hz).mul (hf hx hy hz).sq
lemma gain_reg (hf : R3 F) : R3 (lineGain F) :=
  fun hx hy hz => ((hf hx hy hz).mul (front_reg hf hx hy hz)).sub (position_reg hf hx hy hz)

lemma radius_eq (hf : S3 F) (x y z : ℝ) :
    radiusCost F x y z=turns (position F) x y z := by
  simp only [radiusCost,turns,position]
  rw [← hf.cycle x y z,hf.cycle z x y];ring

lemma radius_three (hf : S3 F) :
    cone 1 (radiusCost F)=3*cone 1 (position F) := by
  rw [← cone_turns (f:=position F) (position_reg hf.reg)]
  exact cone_congr fun x y z _ _ _ _ => radius_eq hf x y z

lemma gain_eq (hf : R3 F) :
    cone 1 (lineGain F) = prod3 F (front F)-cone 1 (position F) := by
  have hh : R3 (fun x y z => F x y z*front F x y z) :=
    fun hx hy hz => (hf hx hy hz).mul (front_reg hf hx hy hz)
  exact cone_sub hh (position_reg hf) _

lemma deficit_value (hf : S3 F) :
    deficit F F = (Mk_val 3-1)*square3 F - 3*cone 1 (lineGain F) := by
  have hu : R3 (fun x y z => (Mk_val 3-1)*F x y z^2) :=
    fun hx hy hz => (BFn.const _).mul (hf.reg hx hy hz).sq
  have he : prod3 F (mult3 F) = (Mk_val 3-1)*square3 F + cone 1 (radiusCost F) := by
    rw [square3,← cone_scale,← cone_add hu (radius_reg hf.reg)]
    exact cone_congr fun _ _ _ _ _ _ _ => by unfold mult3 radiusCost;ring
  rw [deficit_eq hf hf.reg,gain_eq hf.reg,he,radius_three hf];ring

lemma one_gain (hf : S3 F) (y z : ℝ) :
    (∫ x in Icc 0 (1-y-z),lineGain F x y z) = Low.gain (1-y-z) (F y z) := by
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  have he : front F x y z = ∫ u in Icc 0 (1-y-z-x),F y z u := by
    rw [front,show 1-x-y-z=1-y-z-x by ring]
    exact setIntegral_congr_fun measurableSet_Icc fun _ _ => hf.cycle _ _ _
  simp only [lineGain,position,hf.cycle x y z,he]

lemma one_pos (hf : S3 F) (y z : ℝ) :
    (∫ x in Icc 0 (1-y-z),position F x y z) = Low.lineMoment (1-y-z) (F y z) :=
  setIntegral_congr_fun measurableSet_Icc fun x _ => by rw [position,hf.cycle x y z]

end
end MaynardTaoAnalytic.Quartic

