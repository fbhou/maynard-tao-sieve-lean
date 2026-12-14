module

public import MaynardTaoAnalytic.KernelTables

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Centering and polynomial divisibility at the endpoints. The
three factorizations avoid division by zero in the kernel estimates. -/
open Set Certificate
namespace Witness

def coeffW : RP := RP.make [1000,-5442,16854,-23664,11160] 1000
def W := (1-RP.X)^2*coeffW
def K0 := inside.atZero
def origin : RP := ⟨[Grid.encode 0 K0.num],K0.pred⟩
def correction := Bi.sep (W*origin) W - Bi.sep W K0 - Bi.sep K0 W

set_option maxRecDepth 24000
set_option maxHeartbeats 20000000

lemma centered_core :
    ((inside+correction)-Bi.sep RP.X RP.X*core).zero = true := by decide +kernel
lemma centered_rim :
    (correction-Bi.sep ((1-RP.X)^2) ((1-RP.X)^2)*rim).zero = true := by decide +kernel
lemma gram_edge :
    (gram-Bi.sep ((1-RP.X)^2) RP.X*shortened).zero = true := by decide +kernel

lemma w_hi : (1-coeffW).nonneg 5 = true := by decide +kernel
lemma w_lo : (coeffW-(-1)).nonneg 5 = true := by decide +kernel
lemma w_lip : (W-(1-8*RP.X)).nonneg 5 = true := by decide +kernel

end Witness

end
end MaynardTaoAnalytic.Quartic

