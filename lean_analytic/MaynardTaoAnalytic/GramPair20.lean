module

public import MaynardTaoAnalytic.AngularMoments
public import MaynardTaoAnalytic.AngularData

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Certified entries for powers 2 and 0. -/
namespace Angular
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem checked20 (k : ℕ) (h : k ≤ 2) :
    (combined 2 0 k - data 2 0 k).zero = true := by
  interval_cases k <;> decide +kernel

end Angular

end
end MaynardTaoAnalytic.Quartic

