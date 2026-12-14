module

public import MaynardTaoAnalytic.Tetrahedron

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Algebra of bounded sections and quadratic forms on a triangle. -/
open Set Relative

lemma r1_const (a : ℝ) : R1 (fun _ => a) := fun _ => BFn.const _
lemma r2_const (a : ℝ) : R2 (fun _ _ => a) := fun _ _ => BFn.const _
lemma r3_const (a : ℝ) : R3 (fun _ _ _ => a) := fun _ _ _ => BFn.const _

namespace R2
variable {f g : Binary}
lemma add (hf : R2 f) (hg : R2 g) : R2 (fun x y => f x y+g x y) :=
  fun hx hy => (hf hx hy).add (hg hx hy)
lemma sub (hf : R2 f) (hg : R2 g) : R2 (fun x y => f x y-g x y) :=
  fun hx hy => (hf hx hy).sub (hg hx hy)
lemma mul (hf : R2 f) (hg : R2 g) : R2 (fun x y => f x y*g x y) :=
  fun hx hy => (hf hx hy).mul (hg hx hy)
lemma scale (hf : R2 f) (a : ℝ) : R2 (fun x y => a*f x y) :=
  fun hx hy => (BFn.const _).mul (hf hx hy)
lemma sq (hf : R2 f) : R2 (fun x y => f x y^2) := fun hx hy => (hf hx hy).sq

end R2
namespace R3
variable {f g : Ternary}
lemma add (hf : R3 f) (hg : R3 g) : R3 (fun x y z => f x y z+g x y z) :=
  fun hx hy hz => (hf hx hy hz).add (hg hx hy hz)
lemma sub (hf : R3 f) (hg : R3 g) : R3 (fun x y z => f x y z-g x y z) :=
  fun hx hy hz => (hf hx hy hz).sub (hg hx hy hz)
lemma mul (hf : R3 f) (hg : R3 g) : R3 (fun x y z => f x y z*g x y z) :=
  fun hx hy hz => (hf hx hy hz).mul (hg hx hy hz)
lemma scale (hf : R3 f) (a : ℝ) : R3 (fun x y z => a*f x y z) :=
  fun hx hy hz => (BFn.const _).mul (hf hx hy hz)
lemma sq (hf : R3 f) : R3 (fun x y z => f x y z^2) := fun hx hy hz => (hf hx hy hz).sq

end R3

lemma wedge_quad {f g : Binary} (hf : R2 f) (hg : R2 g) (c R : ℝ) :
    wedge R (fun x y => (f x y-c*g x y)^2) =
      wedge R (fun x y => f x y^2) - 2*c*wedge R (fun x y => f x y*g x y) +
        c^2*wedge R (fun x y => g x y^2) := by
  have h1 : R2 (fun x y => f x y^2) := hf.sq
  have h2 : R2 (fun x y => 2*c*(f x y*g x y)) :=
    fun hx hy => (BFn.const _).mul ((hf hx hy).mul (hg hx hy))
  have h3 : R2 (fun x y => c^2*g x y^2) := fun hx hy => (BFn.const _).mul (hg hx hy).sq
  have h4 : R2 (fun x y => f x y^2-2*c*(f x y*g x y)) := fun hx hy => (h1 hx hy).sub (h2 hx hy)
  rw [← wedge_scale _ _ (2*c),← wedge_scale _ _ (c^2),← wedge_sub h1 h2,← wedge_add h4 h3]
  exact wedge_congr fun x y _ _ _ => by ring

lemma wedge_cs {f g : Binary} (hf : R2 f) (hg : R2 g) (R : ℝ) :
    wedge R (fun x y => f x y*g x y)^2 ≤
      wedge R (fun x y => f x y^2)*wedge R (fun x y => g x y^2) := by
  have hn (c : ℝ) :
      0 ≤ wedge R (fun x y => f x y^2) - 2*c*wedge R (fun x y => f x y*g x y) +
        c^2*wedge R (fun x y => g x y^2) :=
    by rw [← wedge_quad hf hg c];exact wedge_nonneg fun _ _ _ _ _ => sq_nonneg _
  let a := wedge R (fun x y => f x y^2)
  let b := wedge R (fun x y => f x y*g x y)
  let d := wedge R (fun x y => g x y^2)
  have hd : 0 ≤ d := wedge_nonneg fun _ _ _ _ _ => sq_nonneg _
  change b^2 ≤ a*d
  change ∀ c : ℝ, 0 ≤ a-2*c*b+c^2*d at hn
  rcases hd.eq_or_lt with hz|hp
  · rw [← hz] at hn ⊢
    by_cases hb : b = 0
    · simp [hb]
    have hh := hn ((a+1)/2/b)
    rw [mul_zero,add_zero,mul_assoc,div_mul_cancel₀ _ hb] at hh
    linarith only [hh]
  have hh := hn (b/d)
  field_simp at hh
  linarith

end
end MaynardTaoAnalytic.Quartic

