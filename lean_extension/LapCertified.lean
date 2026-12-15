module

public import LapData

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! No native evaluation is used for either computation. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_certificate : checkTo endAt 145 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem floor_certificate : 0 < floorSum coeffAt endAt 73 := by decide +kernel

theorem real_lower : -(2648/10000) < sieveConstant :=
  lower_test (k:=73) coeffAt endAt endpoint_certificate floor_certificate

theorem beta_real_lower : 2548/10000 < Ladder.beta := by
  have p : Ladder.Support (419/1000) (8954/10000)
      (9600753/10000000) (8954266/10000000) :=
    by constructor <;> norm_num
  have h := Ladder.beta_dual p (by norm_num) (by norm_num)
  unfold Ladder.face at h
  linarith only [h,Ladder.log8954,real_lower]

end
end XorOpenProblems.Laplace
