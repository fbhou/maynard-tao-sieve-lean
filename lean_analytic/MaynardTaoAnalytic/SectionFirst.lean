module

public import MaynardTaoAnalytic.SectionCheck

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The first radius coefficient. -/
namespace Section
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem level0 : check 0 = true := by decide +kernel
end Section

end
end MaynardTaoAnalytic.Quartic

