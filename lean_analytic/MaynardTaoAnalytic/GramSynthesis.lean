module

public import MaynardTaoAnalytic.ChannelLift

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two expressions for the elementary functions in the Gram
calculation, before the section cutoff. -/
open Set Finset Certificate Angular
namespace Gram

lemma zero_val (s : ℝ) : zeroP.ev s = 0 := by
  rw [zeroP,RP.make_val _ (by decide)];simp [Z.val]
lemma one_val (s : ℝ) : oneP.ev s = 1 := by
  rw [oneP,RP.make_val _ (by decide)];norm_num [Z.val]

lemma vector_three (p : Family) (s x y z : ℝ) :
    vector p s x y z =
      term p s 0 x y z+term p s 1 x y z+term p s 2 x y z := by
  simp [vector,Finset.sum_range_succ]

lemma lead_eq (s x y z : ℝ) :
    vector lead s x y z = wave small s x y z := by
  have h₀ : (lead.a 0).ev s = -s := by
    change (RP.make [0,-1000] 1000).ev s = _
    rw [RP.make_val _ (by decide)];norm_num [Z.val];ring
  have h₁ : lead.a 1=oneP := rfl
  have h₂ : lead.a 2=zeroP := rfl
  have h₃ : lead.b 0=oneP := rfl
  have h₄ : lead.b 1=zeroP := rfl
  have h₅ : lead.b 2=zeroP := rfl
  simp only [vector_three,term,h₀,h₁,h₂,h₃,h₄,h₅,zero_val,one_val,wave,channel,S]
  ring

lemma remove_eq (s x y z : ℝ) :
    vector remove s x y z = subtractor small s x y z := by
  have h₀ : remove.a 0=zeroP := rfl
  have h₁ : remove.a 1=Witness.W := rfl
  have h₂ : remove.a 2=zeroP := rfl
  have h₃ : remove.b 0=Witness.W+g 0 := rfl
  have h₄ : remove.b 1=g 1 := rfl
  have h₅ : remove.b 2=g 2 := rfl
  simp only [vector_three,term,h₀,h₁,h₂,h₃,h₄,h₅,zero_val,RP.ev_add,
    subtractor,wave,channel,S,liftSum,turns,liftRow,fitted,centerWeight]
  rw [small_flip z x]
  ring

end Gram

end
end MaynardTaoAnalytic.Quartic

