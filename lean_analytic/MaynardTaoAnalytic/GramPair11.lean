module

public import MaynardTaoAnalytic.AngularMoments
public import MaynardTaoAnalytic.AngularData

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Certified entries for powers 1 and 1. -/
namespace Angular
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem checked11 (k : ℕ) (h : k ≤ 2) :
    (combined 1 1 k - data 1 1 k).zero = true := by
  interval_cases k <;> decide +kernel

end Angular

end
end MaynardTaoAnalytic.Quartic

