module

public import MaynardTaoAnalytic.HalfIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact outer integrals. Each integer on the right represents
an upper bound in millionths. -/
open Set Certificate
namespace Witness

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem small_core : cuts (aLeft*V) 0 1 20612 = true := by decide +kernel
theorem long_core : cuts (aRight*RP.X*D) 1 2 7693 = true := by decide +kernel
theorem low_rim : cuts (bLeft*D) 0 1 4106 = true := by decide +kernel
theorem high_rim : cuts (bRight*V1) 1 2 2495 = true := by decide +kernel
theorem gram_triangle : cuts (gArea*D) 0 2 45982 = true := by decide +kernel

end Witness

end
end MaynardTaoAnalytic.Quartic

