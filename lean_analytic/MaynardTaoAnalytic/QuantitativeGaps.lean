module

public import MaynardTaoAnalytic.TopTable
public import MaynardTaoAnalytic.HighDimensionalGap

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Explicit lower gaps. Dimensions are indexed as in the paper. -/
open Gap

theorem gap3 : 14644048/100000000 < gamma 3 := by
  change _ < Mk_val 3-second 1
  linarith only [lower3,upper3]

theorem gap4 : 15540787/100000000 < gamma 4 := by
  change _ < Mk_val 4-second 2
  linarith only [lower4,upper4.2]

theorem gap5 : 11714469/100000000 < gamma 5 := by
  change _ < Mk_val 5-second 3
  linarith only [lower5,upper5.2]

theorem gap6 : 8874003/100000000 < gamma 6 := by
  change _ < Mk_val 6-second 4
  linarith only [lower6,upper6.2]

theorem gap7 : 6214079/100000000 < gamma 7 := by
  change _ < Mk_val 7-second 5
  linarith only [lower7,upper7.2]

theorem gap8 : 4172567/100000000 < gamma 8 := by
  change _ < Mk_val 8-second 6
  linarith only [lower8,upper8.2]

theorem gap9 : 2543886/100000000 < gamma 9 := by
  change _ < Mk_val 9-second 7
  linarith only [lower9,upper9.2]

theorem gap10 : 1035721/100000000 < gamma 10 := by
  change _ < Mk_val 10-second 8
  linarith only [lower10,upper10.2]

theorem gap11 : 700033/100000000 < gamma 11 := by
  change _ < Mk_val 11-second 9
  linarith only [lower11,upper11.2]

theorem gap12 : 101181/100000000 < gamma 12 := by
  change _ < Mk_val 12-second 10
  linarith only [lower12,upper12.2]

theorem quantitative_gaps :
    87/1000 < gamma 5 ∧ 43/1000 < gamma 6 ∧ 22/1000 < gamma 7 ∧
    16/1000 < gamma 8 ∧ 10/1000 < gamma 9 ∧ 5/1000 < gamma 10 ∧
    7/1000 < gamma 11 ∧ 1/1000 < gamma 12 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [gap5]
  · linarith only [gap6]
  · linarith only [gap7]
  · linarith only [gap8]
  · linarith only [gap9]
  · linarith only [gap10]
  · linarith only [gap11]
  · linarith only [gap12]

end
end MaynardTaoAnalytic.Certificate

