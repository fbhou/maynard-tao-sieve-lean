module

public import MaynardTaoAnalytic.CubeDirections

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The residual of the first two projection levels has the same
one-coordinate projection as the full product component. -/
open Relative Set
namespace Cube

variable {F G : Ternary}

lemma project_right (u : Unary) (k : ℝ) :
    project (fun x => u x*k) = k*project u := by
  rw [← project_scale]
  congr 1;funext;ring

lemma a_turn (hg : R3 G) (x y : ℝ) :
    a (turns G) x y = project (G x y)+project (fun z => G y z x)+project (fun z => G z x y) := by
  have h₁ : R1 (G x y) := fun hz => hg (BFn.const _) (BFn.const _) hz
  have h₂ : R1 (fun z => G y z x) := fun hz => hg (BFn.const _) hz (BFn.const _)
  have h₃ : R1 (fun z => G z x y) := fun hz => hg hz (BFn.const _) (BFn.const _)
  have hh : R1 (fun z => G x y z+G y z x) := fun hz => (h₁ hz).add (h₂ hz)
  rw [← project_add h₁ h₂,← project_add hh h₃]
  rfl

lemma a_face (hf : S3 F) (x y : ℝ) :
    a (turns (face F)) x y = a F x y+factor1 x*b F y+factor1 y*b F x := by
  rw [a_turn (G:=face F) (face_reg hf.reg)]
  change project (fun z => a F x y*factor1 z)+project (fun z => a F y z*factor1 x)+
    project (fun z => a F z x*factor1 y) = _
  have he : (fun z => a F z x*factor1 y) = fun z => a F x z*factor1 y := by
    funext z;rw [a_sym hf z x]
  rw [he,project_scale,project_right,project_right,project_self,mul_one]
  rfl

lemma a_edge (hf : S3 F) (x y : ℝ) :
    a (turns (edge F)) x y =
      b F x*factor1 y + factor1 x*b F y + factor1 y*(factor1 x*c F) := by
  rw [a_turn (G:=edge F) (edge_reg hf.reg)]
  change project (fun z => b F x*factor1 y*factor1 z)+project (fun z => b F y*factor1 z*factor1 x)+
    project (fun z => b F z*factor1 x*factor1 y) = _
  rw [project_scale,project_right,project_scale,project_right,project_right,project_self,c]
  ring

lemma a_rem (hf : S3 F) (x y : ℝ) :
    a (remainder F) x y = c F*factor1 x*factor1 y := by
  have h₁ := face_sym hf
  have h₂ := edge_sym hf
  have hr : R3 (F-turns (face F)) := regular_sub hf.reg h₁.reg
  rw [remainder,a_add hr h₂.reg,a_sub hf.reg h₁.reg,a_face hf,a_edge hf]
  ring

lemma b_rem (hf : S3 F) (x : ℝ) : b (remainder F) x = c F*factor1 x := by
  rw [b,show a (remainder F) x = (fun y => c F*factor1 x*factor1 y) by
    funext y;exact a_rem hf x y,project_scale,project_self,mul_one]

end Cube

end
end MaynardTaoAnalytic.Quartic

