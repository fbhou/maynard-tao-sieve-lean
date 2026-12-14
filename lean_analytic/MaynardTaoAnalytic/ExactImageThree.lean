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

lemma symmetry : Grid.zero (Grid.add powerTrial
    (Grid.scale (-1) (Grid.swap powerTrial))) = true := by decide +kernel

lemma denominator : (Grid.denom (Grid.slack powerTrial):ℤ) = mult := by decide +kernel

lemma actual_eq : Grid.zero (Grid.add (actual powerTrial)
    (Grid.scale (-1) powerImage)) = true := by decide +kernel

end
end MaynardTaoAnalytic.Enclosure

