module

public import MaynardTaoAnalytic.InteractionArrays

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer identity for the piece0 calculation. -/
namespace Interaction
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem piece0_test : (piece 0 - Witness.piece0).zero = true := by decide +kernel

end Interaction

end
end MaynardTaoAnalytic.Quartic

