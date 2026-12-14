module

public import MaynardTaoAnalytic.SectionCheck

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer triangular moments of the Bernstein sections. -/
namespace Section
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

theorem level1 : check 1 = true := by decide +kernel

theorem level2 : check 2 = true := by decide +kernel

theorem level3 : check 3 = true := by decide +kernel

theorem level4 : check 4 = true := by decide +kernel

theorem level5 : check 5 = true := by decide +kernel

theorem level6 : check 6 = true := by decide +kernel
end Section

end
end MaynardTaoAnalytic.Quartic

