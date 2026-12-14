module

public import MaynardTaoAnalytic.TriangleTransform
public import MaynardTaoAnalytic.TriangleTrials

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! All sign and accuracy tests in this file reduce in the Lean kernel.
No floating-point computation enters the statements. -/
open Grid
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

def defect (p : Table) :=
  add (scale digits (transform p)) (scale (-guess*(denom (slack p):ℤ)) p)

def good (p : Table) (B : ℤ) :=
  within (defect p) (denom (slack p)*digits*digits) B

theorem coarse_swap : zero (add coarse (scale (-1) (swap coarse))) = true := by
  decide +kernel

theorem fine_swap : zero (add fine (scale (-1) (swap fine))) = true := by
  decide +kernel

theorem coarse_max : within coarse (69*digits) 10 = true := by decide +kernel

theorem fine_min : within (add (scale 40 fine) (scale (-digits) baseline))
    (40*digits) 1 = true := by decide +kernel

theorem coarse_slope : within (derivY coarse) (34*digits) 1 = true := by decide +kernel

theorem adjacent : within (add coarse (scale (-1) fine)) (3*digits) 1000000 = true := by
  decide +kernel

theorem coarse_defect : good coarse 1000000 = true := by decide +kernel

theorem fine_defect : good fine 250000000000 = true := by decide +kernel

end
end MaynardTaoAnalytic.Quartic

