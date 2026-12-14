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

theorem level19 : check 19 = true := by decide +kernel

theorem level20 : check 20 = true := by decide +kernel

theorem level21 : check 21 = true := by decide +kernel

theorem level22 : check 22 = true := by decide +kernel
end Section

end
end MaynardTaoAnalytic.Quartic

