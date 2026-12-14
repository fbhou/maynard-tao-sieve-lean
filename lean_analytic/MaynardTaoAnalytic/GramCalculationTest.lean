module

public import MaynardTaoAnalytic.GramCalculation

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Recompute the bivariate Gram polynomial from the radial moments. -/
namespace Gram
set_option maxRecDepth 32000
set_option maxHeartbeats 30000000

lemma check : (gram-Witness.gram).zero = true := by decide +kernel

end Gram

end
end MaynardTaoAnalytic.Quartic

