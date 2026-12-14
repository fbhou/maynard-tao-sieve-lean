module

public import MaynardTaoAnalytic.Tetrahedron

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum over the three distinguished coordinates. Each row is
symmetric in the other two coordinates. -/
open Relative
def turns (f : Ternary) (x y z : ℝ) := f x y z+f y z x+f z x y

structure RowSym (f : Ternary) : Prop where
  reg : R3 f
  flip : ∀ x y z,f x y z = f x z y

variable {f g : Ternary}

lemma rotate (h : R3 f) : R3 (fun x y z => f y z x) := fun hx hy hz => h hy hz hx

lemma turns_reg (h : R3 f) : R3 (turns f) :=
  fun hx hy hz => ((h hx hy hz).add (h hy hz hx)).add (h hz hx hy)

lemma RowSym.sym (h : RowSym f) : S3 (turns f) := by
  refine ⟨turns_reg h.reg,?_,?_⟩
  · intro x y z
    unfold turns
    rw [h.flip x y z,h.flip y z x,h.flip z x y]
    ring
  intro x y z;unfold turns;ring

lemma cone_turns (h : R3 f) (R : ℝ) : cone R (turns f) = 3*cone R f := by
  have ha : R3 (fun x y z => f y z x) := fun hx hy hz => h hy hz hx
  have hb : R3 (fun x y z => f z x y) := fun hx hy hz => h hz hx hy
  have hc : R3 (fun x y z => f x y z+f y z x) := fun hx hy hz => (h hx hy hz).add (ha hx hy hz)
  change cone R (fun x y z => f x y z+f y z x+f z x y) = _
  rw [cone_add hc hb,cone_add h ha,← cone_cycle (f:=fun x y z => f y z x) ha,← cone_cycle h]
  ring

lemma cone_turns_pair (hf : R3 f) (hg : S3 g) (R : ℝ) :
    cone R (fun x y z => turns f x y z*g x y z) =
    3*cone R (fun x y z => f x y z*g x y z) := by
  have hi : R3 (fun x y z => f x y z*g x y z) := fun hx hy hz => (hf hx hy hz).mul (hg.reg hx hy hz)
  rw [← cone_turns hi]
  apply cone_congr
  intro x y z _ _ _ _
  simp only [turns]
  rw [← hg.cycle x y z,hg.cycle z x y];ring

lemma cone_turns_both (hf : RowSym f) (hg : RowSym g) (R : ℝ) :
    cone R (fun x y z => turns f x y z*turns g x y z) =
    3*cone R (fun x y z => f x y z*g x y z)+
    6*cone R (fun x y z => f x y z*g y x z) := by
  have h₁ : R3 (fun x y z => f x y z*g x y z) :=
    fun hx hy hz => (hf.reg hx hy hz).mul (hg.reg hx hy hz)
  have h₂ : R3 (fun x y z => f x y z*g y x z) :=
    fun hx hy hz => (hf.reg hx hy hz).mul (hg.reg hy hx hz)
  have h₃ : R3 (fun x y z => f x z y*g z x y) :=
    fun hx hy hz => (hf.reg hx hz hy).mul (hg.reg hz hx hy)
  have h₄ : R3 (fun x y z => f x y z*g x y z+f x y z*g y x z) :=
    fun hx hy hz => (h₁ hx hy hz).add (h₂ hx hy hz)
  rw [cone_turns_pair hf.reg hg.sym]
  have he : (fun x y z => f x y z*turns g x y z) =
      fun x y z => f x y z*g x y z+f x y z*g y x z+f x z y*g z x y := by
    funext x y z
    rw [turns,hg.flip y z x,← hf.flip x y z];ring
  rw [he,cone_add h₄ h₃,cone_add h₁ h₂,← cone_tail (f:=fun x y z => f x y z*g y x z) h₂]
  ring

end
end MaynardTaoAnalytic.Quartic

