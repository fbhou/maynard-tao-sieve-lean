module

public import MaynardTaoAnalytic.RationalLine
public import MaynardTaoAnalytic.SectionMass

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Projection loss on a two-dimensional section. The independent
variable of edgePoly is the remaining length, not the removed coordinate. -/
open Certificate
namespace Test
open Grid

def numerator := Z.times psiNum [100,39]
def px : Table := Grid.scale 315 (sep numerator numerator)
def py : Table := times coarse (sep [100,39] [100,39])
def denX : ℕ := 588020379967
def denY : ℕ := 10000000000000000000

def approxK := RP.make [18277,-79068,148616,-129622,42711] 1000

def xx := times px px
def xy := times px py
def yy := times py py
def X0 := (radial 110 0 0 0 xx).divide (denX*denX)
def X1 := (radial 110 0 0 1 xy).divide (denX*denY)
def X2 := (radial 110 0 0 2 yy).divide (denY*denY)
def edgePoly := X0-2*approxK*X1+approxK^2*X2
def targetEdge := RP.make [198,-180] 1000

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

lemma width_check : xx.length+width xx ≤ 111 ∧ xy.length+width xy ≤ 111 ∧
    yy.length+width yy ≤ 111 := by decide +kernel

theorem edge_check : (targetEdge-edgePoly).nonneg 8 = true := by decide +kernel
lemma k_low : approxK.nonneg 8 = true := by decide +kernel
lemma k_high : ((20:RP)-approxK).nonneg 8 = true := by decide +kernel

def capTest : RP :=
  (RP.make [445,-175] 1000)*stretch^2-RP.frac 409 1000 * RP.make [1066,184] 1000

lemma cap_check : capTest.nonneg 0 = true := by decide +kernel
end Test

end
end MaynardTaoAnalytic.Quartic

