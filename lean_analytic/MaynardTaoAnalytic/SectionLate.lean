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

theorem level13 : check 13 = true := by decide +kernel

theorem level14 : check 14 = true := by decide +kernel

theorem level15 : check 15 = true := by decide +kernel

theorem level16 : check 16 = true := by decide +kernel

theorem level17 : check 17 = true := by decide +kernel

theorem level18 : check 18 = true := by decide +kernel
end Section

end
end MaynardTaoAnalytic.Quartic

