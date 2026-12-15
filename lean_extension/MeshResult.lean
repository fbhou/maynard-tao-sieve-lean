module

public import MeshAll
public import MeshFee
public import LapCertified

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two decimal places and the asymptotic formula, on the original
unweighted simplex norm. The mesh has no dimension parameter. -/
theorem real_upper : sieveConstant ≤ -(25501/100000) :=
  upper_of_checked nodal_checks

theorem constant_interval :
    -(2648/10000) < sieveConstant ∧ sieveConstant ≤ -(25501/100000) :=
  ⟨Laplace.real_lower,real_upper⟩

theorem two_decimals :
    |sieveConstant+26/100| < 1/200 ∧ 2548/10000 < Ladder.beta ∧
    (fun n : ℕ => Mk_val n-log n-sieveConstant-Ladder.beta/log n)
      =o[atTop] (fun n : ℕ => (log n)⁻¹) := by
  refine ⟨abs_lt.mpr ⟨?_,?_⟩,Laplace.beta_real_lower,Ladder.expansion⟩
  · linarith only [constant_interval.1]
  · linarith only [constant_interval.2]

end
end XorOpenProblems.PriceTable

