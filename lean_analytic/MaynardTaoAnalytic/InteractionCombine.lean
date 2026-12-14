module

public import MaynardTaoAnalytic.InteractionPieces

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact checks of the joint and mixed moments, and of their
sum with the bilinear moment. -/
namespace Interaction
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

lemma reflected_mix : (fastMixed-Witness.mixedPart).zero = true := by decide +kernel
lemma reflected_joint : (fastJoined-Witness.jointData).zero = true := by decide +kernel
lemma assembled : (gathered-Witness.inside).zero = true := by decide +kernel

lemma combined_test (s t : ℝ) : combined.ev s t = Witness.inside.ev s t := by
  have hu (a b : ℝ) : mixed.ev a b = Witness.mixedPart.ev a b := by
    have he := Bi.equal a b reflected_mix
    simpa only [fastMixed,mixed,Bi.eval_add,Bi.eval_mul,Bi.reflectY_val] using he
  have hv : joined.ev s t = Witness.jointData.ev s t := by
    have he := Bi.equal s t reflected_joint
    simpa only [fastJoined,rapid,joined,base,Bi.eval_add,Bi.eval_mul,Bi.reflectY_val] using he
  rw [← Bi.equal s t assembled]
  simp only [gathered,combined,Bi.eval_add,Bi.eval_mul,Bi.eval_swap,hu,hv]

end Interaction

end
end MaynardTaoAnalytic.Quartic

