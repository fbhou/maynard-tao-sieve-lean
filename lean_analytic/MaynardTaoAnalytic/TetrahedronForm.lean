module

public import MaynardTaoAnalytic.WaveTransfer

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Real quadratic forms on the unit tetrahedron. We work with
bounded measurable representatives on every compact box. -/
open Set Relative

def prod3 (f g : Ternary) := cone 1 (fun x y z => f x y z*g x y z)
def square3 (f : Ternary) := cone 1 (fun x y z => f x y z^2)
def length3 (f : Ternary) := √(square3 f)
def length1 (f : Unary) := √(work f)
def multiple (a : ℝ) (f : Ternary) : Ternary := fun x y z => a*f x y z

variable {f g h : Ternary}
lemma square3_nn (f : Ternary) : 0 ≤ square3 f :=
  cone_nonneg fun _ _ _ _ _ _ _ => sq_nonneg _
lemma length3_nn (f : Ternary) : 0 ≤ length3 f := Real.sqrt_nonneg _
lemma length3_sq (f : Ternary) : length3 f^2=square3 f := Real.sq_sqrt (square3_nn _)
lemma length1_nn (f : Unary) : 0 ≤ length1 f := Real.sqrt_nonneg _
lemma length1_sq (f : Unary) : length1 f^2=work f := Real.sq_sqrt (work_nn _)

lemma prod3_comm (f g : Ternary) : prod3 f g=prod3 g f :=
  cone_congr fun _ _ _ _ _ _ _ => mul_comm _ _
lemma prod3_self (f : Ternary) : prod3 f f=square3 f := by simp only [prod3,square3,sq]

lemma prod3_unique (f : Ternary) (he : ∀ x y z,solid x y z → g x y z=h x y z) :
    prod3 f g=prod3 f h :=
  cone_congr fun x y z hx hy hz hs => by rw [he x y z ⟨hx,hy,hz,hs⟩]

lemma prod3_mul (a : ℝ) (f g : Ternary) :
    prod3 f (fun x y z => a*g x y z) = a*prod3 f g := by
  rw [prod3,prod3,← cone_scale]
  exact cone_congr fun _ _ _ _ _ _ _ => mul_left_comm _ _ _

lemma prod3_smul (a : ℝ) (f g : Ternary) :
    prod3 f (multiple a g) = a*prod3 f g := prod3_mul _ _ _

lemma prod3_add (hf : R3 f) (hg : R3 g) (hh : R3 h) :
    prod3 f (g+h) = prod3 f g + prod3 f h := by
  have ha : R3 (fun x y z => f x y z*g x y z) := fun hx hy hz => (hf hx hy hz).mul (hg hx hy hz)
  have hb : R3 (fun x y z => f x y z*h x y z) := fun hx hy hz => (hf hx hy hz).mul (hh hx hy hz)
  simp only [prod3,Pi.add_apply,mul_add]
  exact cone_add ha hb _

lemma prod3_sub (hf : R3 f) (hg : R3 g) (hh : R3 h) :
    prod3 f (g-h) = prod3 f g - prod3 f h := by
  have ha : R3 (fun x y z => f x y z*g x y z) := fun hx hy hz => (hf hx hy hz).mul (hg hx hy hz)
  have hb : R3 (fun x y z => f x y z*h x y z) := fun hx hy hz => (hf hx hy hz).mul (hh hx hy hz)
  simp only [prod3,Pi.sub_apply,mul_sub]
  exact cone_sub ha hb _

lemma regular_mul (hf : R3 f) (a : ℝ) : R3 (multiple a f) :=
  fun hx hy hz => (BFn.const _).mul (hf hx hy hz)
lemma regular_add (hf : R3 f) (hg : R3 g) : R3 (f+g) :=
  fun hx hy hz => (hf hx hy hz).add (hg hx hy hz)
lemma regular_sub (hf : R3 f) (hg : R3 g) : R3 (f-g) :=
  fun hx hy hz => (hf hx hy hz).sub (hg hx hy hz)

lemma square3_distance (hf : R3 f) (hg : R3 g) (c : ℝ) :
    square3 (f-multiple c g) = square3 f-2*c*prod3 f g+c^2*square3 g := by
  have hh : R3 (multiple c g) := regular_mul hg _
  have hr : R3 (f-multiple c g) := regular_sub hf hh
  rw [← prod3_self,prod3_sub hr hf hh,prod3_comm _ f,prod3_sub hf hf hh,
    prod3_smul,prod3_smul,prod3_comm (f-multiple c g) g,prod3_sub hg hf hh,prod3_smul,
    prod3_comm g f,prod3_self,prod3_self]
  ring

theorem prod3_cs (hf : R3 f) (hg : R3 g) : |prod3 f g| ≤ length3 f*length3 g := by
  apply quad_arg (length3_nn _) (length3_nn _)
  intro u
  rw [length3_sq,length3_sq]
  have hh := square3_nn (f-multiple u g)
  rw [square3_distance hf hg] at hh
  linarith only [hh]

lemma len3_bound {b : ℝ} (hb : 0 ≤ b) (h : square3 f ≤ b^2) : length3 f ≤ b :=
  le_of_sq_le_sq ((length3_sq f).le.trans h) hb

end
end MaynardTaoAnalytic.Quartic

