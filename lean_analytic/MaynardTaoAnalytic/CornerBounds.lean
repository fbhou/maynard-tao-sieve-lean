module

public import MaynardTaoAnalytic.CornerForm

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The corner pairing is bounded below by minus one half of the
weighted square integral. The proof uses the three barycentric
coordinates of a triangle. -/
open Relative
variable {f g : ℝ → ℝ}

def W (f : ℝ → ℝ) := ∫ x in I,x*f x^2
def P (f g : ℝ → ℝ) := corner (fun p => f p.1*g p.2)
def D (f : ℝ → ℝ) := W f + P f f

lemma W_nonneg (f) : 0 ≤ W f :=
  setIntegral_nonneg measurableSet_Icc fun _ h => mul_nonneg h.1 (sq_nonneg _)

lemma P_symm (hf : BFn f) (hg : BFn g) : P f g = P g f := by
  have h := corner_sym ((hf.comp (α:=ℝ) (β:=ℝ × ℝ) measurable_fst).mul
    (hg.comp measurable_snd))
  exact h.symm.trans (by simp only [P,mul_comm])

lemma P_formula (f g) : P f g = ∫ x in I,f x*(∫ y in Set.Icc (1-x) 1,g y) := by
  simp only [P,corner,integral_const_mul]

lemma corner_positive {F : ℝ × ℝ → ℝ} (h : ∀ p,0 ≤ F p) :
    0 ≤ corner F := integral_nonneg fun _ => integral_nonneg fun _ => h _

lemma corner_diff (hf : BFn f) :
    corner (fun p => (f p.1-f p.2)^2) = 2*W f - 2*P f f := by
  have h₁ := hf.comp (β:=ℝ × ℝ) measurable_fst
  have h₂ := hf.comp (β:=ℝ × ℝ) measurable_snd
  have he : (fun p : ℝ × ℝ => (f p.1-f p.2)^2) =
      fun p => (f p.1^2+f p.2^2)+(-2:ℝ)*(f p.1*f p.2) := by ext;ring
  have hs : corner (fun p => f p.2^2) = W f :=
    (corner_sym h₁.sq).trans (corner_diag (fun x => f x^2))
  rw [he,corner_add (h₁.sq.add h₂.sq) ((BFn.const _).mul (h₁.mul h₂)),
    corner_add h₁.sq h₂.sq,hs,corner_diag (fun x => f x^2),corner_scale]
  unfold W P;ring

lemma corner_triple (hf : BFn f) :
    corner (fun p => (f p.1 + f p.2 + f (2-p.1-p.2))^2) = 3*W f + 6*P f f := by
  let X := fun p : ℝ × ℝ => f p.1
  let Y := fun p : ℝ × ℝ => f p.2
  let Z := fun p : ℝ × ℝ => f (2-p.1-p.2)
  have hx : BFn X := hf.comp measurable_fst
  have hy : BFn Y := hf.comp measurable_snd
  have hz : BFn Z := hf.comp (u:=fun p : ℝ × ℝ => 2-p.1-p.2) (by fun_prop)
  have hxx : corner (fun p => X p^2) = W f := corner_diag (fun x => f x^2)
  have hyy : corner (fun p => Y p^2) = W f := (corner_sym hx.sq).trans hxx
  have hzz : corner (fun p => Z p^2) = W f := (corner_reflect (fun p => Y p^2)).trans hyy
  have hxz : corner (fun p => X p * Z p) = P f f :=
    corner_reflect (fun p => X p*Y p)
  have hyz : corner (fun p => Y p * Z p) = P f f := by
    refine (congrArg corner (show (fun p => Y p * Z p) =
      (fun p : ℝ × ℝ => X (p.2,p.1) * Z (p.2,p.1)) by
        ext p;unfold X Y Z;dsimp only;rw [show 2-p.1-p.2 = 2-p.2-p.1 by ring])).trans ?_
    exact (corner_sym (hx.mul hz)).trans hxz
  have he : (fun p : ℝ × ℝ => (f p.1+f p.2+f (2-p.1-p.2))^2) =
      fun p => ((X p^2 + Y p^2) + Z p^2)+
        2*((X p*Y p+X p*Z p)+Y p*Z p) := by ext;unfold X Y Z;ring
  rw [he,corner_add ((hx.sq.add hy.sq).add hz.sq)
    ((BFn.const 2).mul (((hx.mul hy).add (hx.mul hz)).add (hy.mul hz))),
    corner_add (hx.sq.add hy.sq) hz.sq,corner_add hx.sq hy.sq,
    corner_scale,corner_add ((hx.mul hy).add (hx.mul hz)) (hy.mul hz),
    corner_add (hx.mul hy) (hx.mul hz),hxx,hyy,hzz,hxz,hyz]
  change W f+W f+W f+2*((P f f+P f f)+P f f) = _
  ring

theorem D_bounds (hf : BFn f) : W f/2 ≤ D f ∧ D f ≤ 2*W f := by
  have h₁ := (corner_positive (F:=fun p => (f p.1-f p.2)^2) (fun _ => sq_nonneg _))
  have h₂ := (corner_positive (F:=fun p => (f p.1+f p.2+f (2-p.1-p.2))^2)
    (fun _ => sq_nonneg _))
  rw [corner_diff hf] at h₁
  rw [corner_triple hf] at h₂
  unfold D;constructor <;>linarith

end
end MaynardTaoAnalytic.Low

