module

public import MaynardTaoAnalytic.CertifiedProfile

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrals with a moving endpoint and iterated integration
in the closed coordinate triangles and tetrahedra. -/
open Relative Set

def wedge (R : ℝ) (f : Binary) := ∫ x in Icc 0 R,∫ y in Icc 0 (R-x),f x y
def cone (R : ℝ) (f : Ternary) := ∫ x in Icc 0 R,wedge (R-x) (f x)

lemma to_unit (f : Unary) (r : ℝ) :
    (∫ t in Icc 0 r,f t) = max 0 r * ∫ t in Icc (0:ℝ) 1,f (r*t) := by
  rcases le_or_gt 0 r with h|h
  · rw [max_eq_right h];exact Low.scale_unit f h
  rw [max_eq_left h.le,Icc_eq_empty_of_lt h]
  simp

variable {α : Type} [MeasurableSpace α]

lemma bMoving {f : α → Unary} {r : α → ℝ} (hr : BFn r)
    (hf : ∀ {x : α × ℝ → ℝ},BFn x → BFn (fun u : α × ℝ => f u.1 (x u))) :
    BFn (fun a => ∫ t in Icc 0 (r a),f a t) := by
  rw [funext (fun a => to_unit (f a) (r a))]
  refine (R1.cont (f:=fun t => max 0 t) (by fun_prop) hr).mul ?_
  exact bInt 0 1 fun ht => hf ((hr.comp measurable_fst).mul ht)

lemma bIf {f g : α → ℝ} (hf : BFn f) (hg : BFn g) {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) :
    BFn (fun x => if p x then f x else g x) := by
  convert hf.piece hg hp using 1
  funext a;by_cases ha : p a <;> simp [ha]

lemma bPow {f : α → ℝ} (hf : BFn f) (n : ℕ) : BFn (fun x => f x^n) :=
  R1.cont (f:=fun t => t^n) (by fun_prop) hf

lemma bWedge {f : α → Binary} {r : α → ℝ} (hr : BFn r)
    (hf : ∀ {x y : (α × ℝ) × ℝ → ℝ},BFn x → BFn y →
      BFn (fun u : (α × ℝ) × ℝ => f u.1.1 (x u) (y u))) :
    BFn (fun a => wedge (r a) (f a)) := by
  unfold wedge
  refine bMoving hr fun hx => ?_
  exact bMoving ((hr.comp measurable_fst).sub hx) fun hy => hf (hx.comp measurable_fst) hy

lemma bCone {f : α → Ternary} {r : α → ℝ} (hr : BFn r)
    (hf : ∀ {x y z : ((α × ℝ) × ℝ) × ℝ → ℝ},BFn x → BFn y → BFn z →
      BFn (fun u : ((α × ℝ) × ℝ) × ℝ => f u.1.1.1 (x u) (y u) (z u))) :
    BFn (fun a => cone (r a) (f a)) := by
  unfold cone
  refine bMoving hr fun hx => ?_
  exact bWedge ((hr.comp measurable_fst).sub hx) fun hy hz =>
    hf ((hx.comp measurable_fst).comp measurable_fst) hy hz

lemma R2.flip {f : Binary} (hf : R2 f) : R2 (fun x y => f y x) := fun hx hy => hf hy hx
lemma R3.slice {f : Ternary} (hf : R3 f) (x : ℝ) : R2 (f x) :=
  fun hy hz => hf (BFn.const x) hy hz

lemma R2.moving {f : Binary} (hf : R2 f) (R : ℝ) :
    R1 (fun x => ∫ y in Icc 0 (R-x),f x y) :=
  fun hx => bMoving ((BFn.const R).sub hx) fun hy => hf (hx.comp measurable_fst) hy

lemma R3.moving {f : Ternary} (hf : R3 f) (R : ℝ) :
    R2 (fun x y => ∫ z in Icc 0 (R-x-y),f x y z) :=
  fun hx hy => bMoving (((BFn.const R).sub hx).sub hy) fun hz =>
    hf (hx.comp measurable_fst) (hy.comp measurable_fst) hz

lemma R3.reg_wedge {f : Ternary} (hf : R3 f) (R : ℝ) :
    R1 (fun x => wedge (R-x) (f x)) :=
  fun hx => bWedge ((BFn.const R).sub hx) fun hy hz =>
    hf ((hx.comp measurable_fst).comp measurable_fst) hy hz

lemma R2.outInt {f : Binary} (hf : R2 f) (R : ℝ) :
    IntegrableOn (fun x => ∫ y in Icc 0 (R-x),f x y) (Icc 0 R) :=
  R1.int (f:=fun x => ∫ y in Icc 0 (R-x),f x y) (hf.moving R) 0 R

lemma R3.outInt {f : Ternary} (hf : R3 f) (R : ℝ) :
    IntegrableOn (fun x => wedge (R-x) (f x)) (Icc 0 R) :=
  R1.int (f:=fun x => wedge (R-x) (f x)) (hf.reg_wedge R) 0 R

end
end MaynardTaoAnalytic.Quartic

