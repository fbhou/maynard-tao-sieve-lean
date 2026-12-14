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

theorem level7 : check 7 = true := by decide +kernel

theorem level8 : check 8 = true := by decide +kernel

theorem level9 : check 9 = true := by decide +kernel

theorem level10 : check 10 = true := by decide +kernel

theorem level11 : check 11 = true := by decide +kernel

theorem level12 : check 12 = true := by decide +kernel
end Section

end
end MaynardTaoAnalytic.Quartic

