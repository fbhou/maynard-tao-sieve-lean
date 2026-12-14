module

public import MaynardTaoAnalytic.InteractionArrays

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer identity for the piece1 calculation. -/
namespace Interaction
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000

theorem piece1_test : (piece 1 - Witness.piece1).zero = true := by decide +kernel

end Interaction

end
end MaynardTaoAnalytic.Quartic

