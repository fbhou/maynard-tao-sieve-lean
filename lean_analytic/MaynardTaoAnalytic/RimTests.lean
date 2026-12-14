module

public import MaynardTaoAnalytic.KernelWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact inner integrals of the exterior kernel. -/
open Certificate
namespace Witness
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

theorem rim_top :
    (rimWeighted.from0 1 - bTop).zero = true := by decide +kernel
theorem rim_right :
    (rimWeighted.from0 oneHalf - (bTop - bRight)).zero = true := by decide +kernel
theorem rim_left :
    (rimWeighted.from0 (1-RP.X) - (bTop - RP.X*bLeft)).zero = true := by decide +kernel

end Witness

end
end MaynardTaoAnalytic.Quartic

