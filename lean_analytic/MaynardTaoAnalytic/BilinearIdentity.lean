module

public import MaynardTaoAnalytic.PackedLink

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Check the bilinear array with the exact signed row representation. -/
namespace Interaction
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

theorem check_packed : verified (2^1024) Witness.bilinearData = true := by decide +kernel

theorem link_identity (s t : ℝ) :
    bilinear.ev s t=Witness.bilinearData.ev s t :=
  verified_eq _ check_packed _ _

end Interaction

end
end MaynardTaoAnalytic.Quartic

