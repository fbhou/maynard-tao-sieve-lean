module

public import MaynardTaoAnalytic.WaveBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The symmetric three-coordinate marginal form at the
threshold of the four-dimensional problem. -/
open Set Relative

def mult3 (F : Ternary) (x y z : ℝ) := (Mk_val 3-(1-x-y-z))*F x y z
def front (F : Ternary) (x y z : ℝ) := ∫ u in Icc 0 (1-x-y-z),F u y z
def boundaryOp (F : Ternary) := mult3 F-turns (front F)
def deficit (F G : Ternary) := prod3 F (boundaryOp G)

variable {F G H : Ternary}

lemma mult3_reg (h : R3 F) : R3 (mult3 F) :=
  fun hx hy hz => ((BFn.const _).sub ((((BFn.const _).sub hx).sub hy).sub hz)).mul (h hx hy hz)

lemma front_reg (h : R3 F) : R3 (front F) := by
  intro α _ x y z hx hy hz
  exact bMoving ((((BFn.const _).sub hx).sub hy).sub hz) fun hu =>
    h hu (hy.comp measurable_fst) (hz.comp measurable_fst)

lemma back_reg (h : R3 F) : R3 (turns (front F)) :=
  fun hx hy hz => turns_reg (f:=front F) (front_reg h) hx hy hz

lemma op_reg (h : R3 F) : R3 (boundaryOp F) :=
  fun hx hy hz => (mult3_reg h hx hy hz).sub (back_reg h hx hy hz)

lemma front_pair (hf : R3 F) (hg : R3 G) :
    prod3 F (front G) = wedge 1 (fun y z => wedge (1-y-z) (fun x u => F x y z*G u y z)) := by
  have hi : R3 (fun x y z => F x y z*front G x y z) :=
    fun hx hy hz => (hf hx hy hz).mul (front_reg hg hx hy hz)
  rw [prod3,third_row hi]
  refine wedge_congr fun y z _ _ _ => setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  rw [front,← integral_const_mul,show 1-x-y-z=1-y-z-x by ring]

lemma front_symmetric (hf : R3 F) (hg : R3 G) :
    prod3 F (front G) = prod3 G (front F) := by
  rw [front_pair hf hg,front_pair hg hf]
  refine wedge_congr fun y z _ _ _ => ?_
  have hh : R2 (fun x u => F x y z*G u y z) :=
    fun hx hu => (hf hx (BFn.const _) (BFn.const _)).mul (hg hu (BFn.const _) (BFn.const _))
  rw [wedge_swap hh]
  exact wedge_congr fun _ _ _ _ _ => mul_comm _ _

lemma prod_turns (hf : S3 F) (hg : R3 G) : prod3 F (turns G) = 3*prod3 F G := by
  rw [prod3_comm,prod3_comm F G]
  exact cone_turns_pair hg hf 1

lemma deficit_eq (hf : S3 F) (hg : R3 G) :
    deficit F G = prod3 F (mult3 G)-3*prod3 F (front G) := by
  rw [deficit,boundaryOp,prod3_sub (g:=mult3 G) (h:=turns (front G)) hf.reg
    (mult3_reg hg) (back_reg hg),prod_turns hf (front_reg hg)]

lemma deficit_sym (hf : S3 F) (hg : S3 G) : deficit F G=deficit G F := by
  rw [deficit_eq hf hg.reg,deficit_eq hg hf.reg,front_symmetric hf.reg hg.reg]
  congr 1
  exact cone_congr fun x y z _ _ _ _ => by unfold mult3;ring

lemma deficit_add (hf : R3 F) (hg : R3 G) (H : Ternary) (hh : R3 H) :
    deficit (F+G) H = deficit F H + deficit G H := by
  unfold deficit
  rw [prod3_comm,prod3_add (f:=boundaryOp H) (op_reg hh) hf hg,prod3_comm _ F,prod3_comm _ G]

lemma deficit_scale (F G : Ternary) (c : ℝ) :
    deficit (multiple c F) G = c*deficit F G := by
  rw [deficit,prod3_comm,prod3_smul,prod3_comm,deficit]

lemma deficit_sub (hf : R3 F) (hg : R3 G) (hh : R3 H) :
    deficit (F-G) H = deficit F H - deficit G H := by
  unfold deficit
  rw [prod3_comm,prod3_sub (f:=boundaryOp H) (op_reg hh) hf hg,prod3_comm _ F,prod3_comm _ G]

lemma deficit_sum (hf : S3 F) (hg : S3 G) :
    deficit (F+G) (F+G) = deficit F F+2*deficit F G+deficit G G := by
  have hs : S3 (F+G) := hf.plus hg
  rw [deficit_add hf.reg hg.reg _ hs.reg,deficit_sym hf hs,deficit_sym hg hs,
    deficit_add hf.reg hg.reg _ hf.reg,deficit_add hf.reg hg.reg _ hg.reg,deficit_sym hg hf]
  ring

end
end MaynardTaoAnalytic.Quartic

