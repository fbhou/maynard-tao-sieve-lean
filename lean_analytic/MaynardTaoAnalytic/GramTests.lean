module

public import MaynardTaoAnalytic.KernelWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact inner integrals of the centered Gram kernel. -/
open Certificate
namespace Witness
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

theorem gram_top :
    (gramWeighted.from0 1 - gTop).zero = true := by decide +kernel
theorem gram_base :
    (gramWeighted.from0 RP.X - (gTop - (1-RP.X)^4*gArea)).zero = true := by decide +kernel
end Witness

end
end MaynardTaoAnalytic.Quartic

