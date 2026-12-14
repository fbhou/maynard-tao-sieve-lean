module

public import MaynardTaoAnalytic.KernelWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The interior part of the interaction kernel. -/
open Certificate
namespace Witness
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

theorem left_test :
    (coreWeighted.from0 oneHalf - aLeft).zero = true := by decide +kernel
theorem right_test :
    (coreWeighted.from0 (1-RP.X) - (1-RP.X)^4*aRight).zero = true := by decide +kernel

end Witness

end
end MaynardTaoAnalytic.Quartic

