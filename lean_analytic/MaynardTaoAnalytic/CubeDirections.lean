module

public import MaynardTaoAnalytic.CubeTriples

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! One- and two-coordinate components for a general symmetric
function on the cube. The line measure is normalized in the direction
factor1, with squared norm N. -/
open Set Relative
namespace Cube

def project (u : Unary) := (∫ z in Icc (0:ℝ) 1,u z*factor1 z)/N
def a (F : Ternary) (x y : ℝ) := project (F x y)
def b (F : Ternary) (x : ℝ) := project (a F x)
def c (F : Ternary) := project (b F)

def face (F : Ternary) (x y z : ℝ) := a F x y * factor1 z
def edge (F : Ternary) (x y z : ℝ) := b F x * factor1 y * factor1 z
def remainder (F : Ternary) := F - turns (face F) + turns (edge F)

lemma v_reg : R1 factor1 := R1.cont factor1_cont

variable {f g : Unary} {F G : Ternary}
lemma project_add (hf : R1 f) (hg : R1 g) :
    project (fun x => f x+g x) = project f+project g := by
  have hi {u : Unary} (hu : R1 u) : IntegrableOn (fun t => u t * factor1 t) (Icc 0 1) := by
    apply R1.int
    exact fun ht => (hu ht).mul (v_reg ht)
  simp only [project,add_mul]
  rw [integral_add (hi hf) (hi hg),add_div]

lemma project_scale (u : Unary) (k : ℝ) :
    project (fun x => k*u x) = k*project u := by
  simp only [project,mul_assoc,integral_const_mul,mul_div_assoc]

lemma project_self : project factor1 = 1 := by
  simp only [project,← sq,factor1_mass,div_self N_pos.ne']

lemma project_int (u : Unary) : (∫ t in Icc (0:ℝ) 1,u t*factor1 t) = N*project u :=
  (mul_div_cancel₀ _ N_pos.ne').symm

lemma a_reg (hf : R3 F) : R2 (a F) := by
  intro α _ x y hx hy
  simp only [a,project,div_eq_mul_inv]
  refine BFn.mul ?_ (BFn.const _)
  exact bInt 0 1 fun hz => (hf (hx.comp measurable_fst) (hy.comp measurable_fst) hz).mul (v_reg hz)

lemma a_sym (hf : S3 F) (x y : ℝ) : a F x y=a F y x := by
  rw [a,a,show F x y=F y x by funext;exact hf.flip _ _ _]

lemma b_reg (hf : R3 F) : R1 (b F) := by
  intro α _ x hx
  simp only [b,project,div_eq_mul_inv]
  refine BFn.mul ?_ (BFn.const _)
  exact bInt 0 1 fun hy => (a_reg hf (hx.comp measurable_fst) hy).mul (v_reg hy)

lemma face_reg (hf : R3 F) : R3 (face F) :=
  fun hx hy hz => (a_reg hf hx hy).mul (v_reg hz)
lemma edge_reg (hf : R3 F) : R3 (edge F) :=
  fun hx hy hz => ((b_reg hf hx).mul (v_reg hy)).mul (v_reg hz)

lemma face_sym (hf : S3 F) : S3 (turns (face F)) := by
  refine ⟨turns_reg (f:=face F) (face_reg hf.reg),?_,?_⟩
  · intro x y z
    unfold turns face
    rw [a_sym hf x y,a_sym hf y z,a_sym hf z x];ring
  intro x y z;unfold turns;ring

lemma edge_sym (hf : S3 F) : S3 (turns (edge F)) := by
  have h : RowSym (edge F) :=
    ⟨edge_reg hf.reg,fun x y z => by unfold edge;ring⟩
  exact h.sym

lemma rem_sym (hf : S3 F) : S3 (remainder F) :=
  (hf.sub (face_sym hf)).plus (edge_sym hf)

lemma a_add (hf : R3 F) (hg : R3 G) (x y : ℝ) :
    a (F+G) x y = a F x y+a G x y :=
  project_add (f:=F x y) (g:=G x y) (hf.section₃ x y) (hg.section₃ x y)

lemma a_sub (hf : R3 F) (hg : R3 G) (x y : ℝ) :
    a (F-G) x y = a F x y-a G x y := by
  have hh : R3 (F-G) := regular_sub hf hg
  have he := a_add hh hg x y
  rw [sub_add_cancel] at he
  exact eq_sub_of_add_eq he.symm

end Cube

end
end MaynardTaoAnalytic.Quartic

