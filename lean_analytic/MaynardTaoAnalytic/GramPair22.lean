module

public import MaynardTaoAnalytic.AngularMoments
public import MaynardTaoAnalytic.AngularData

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Certified entries for powers 2 and 2. -/
namespace Angular
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

theorem checked22 (k : ℕ) (h : k ≤ 2) :
    (combined 2 2 k - data 2 2 k).zero = true := by
  interval_cases k <;> decide +kernel

end Angular

end
end MaynardTaoAnalytic.Quartic

