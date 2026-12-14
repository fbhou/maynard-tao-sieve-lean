module

public import MaynardTaoAnalytic.AreaTables

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Polynomial upper bounds for the reciprocal factors on each
piece of the domain. -/
open Certificate
namespace Witness

def oneHalf := RP.frac 1 2
def D := RP.make [617,-455] 1000
def U := RP.make [1,1,1,1,1,2] 1
def U1 := RP.make [7,-20,30,-25,11,-2] 1
def V := U^4*RP.X*D
def V1 := U1*D
def VG : Bi :=
  Bi.mkD (Grid.times (Grid.swap [D.num])
    (Grid.add (Grid.sep [0,1] [5,-10,10,-5,1]) [[1],[-5],[10],[-10],[5],[-1]])) 1000

def coreWeighted := (core*core)*(Bi.row V).swap
def rimWeighted := (rim*rim)*(Bi.row V1).swap
def gramWeighted := (shortened.swap*shortened.swap)*VG

end Witness

end
end MaynardTaoAnalytic.Quartic

