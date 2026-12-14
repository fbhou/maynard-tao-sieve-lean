module

public import MaynardTaoAnalytic.ExactTrialThree

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A kernel check for the degree-56 trial. -/
open Quartic
set_option maxRecDepth 26000
set_option maxHeartbeats 30000000

lemma measured_xy : gramCheck powerTrial powerImage xy = true := by decide +kernel

end
end MaynardTaoAnalytic.Enclosure

