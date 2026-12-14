module

public import MaynardTaoAnalytic.SectionFirst
public import MaynardTaoAnalytic.SectionEarly
public import MaynardTaoAnalytic.SectionMiddle
public import MaynardTaoAnalytic.SectionLate
public import MaynardTaoAnalytic.SectionLast

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! All twenty-three Bernstein coefficients. -/
namespace Section

theorem all_pass (j : ℕ) (hj : j ≤ 22) : check j = true := by
  interval_cases j
  · exact level0
  · exact level1
  · exact level2
  · exact level3
  · exact level4
  · exact level5
  · exact level6
  · exact level7
  · exact level8
  · exact level9
  · exact level10
  · exact level11
  · exact level12
  · exact level13
  · exact level14
  · exact level15
  · exact level16
  · exact level17
  · exact level18
  · exact level19
  · exact level20
  · exact level21
  · exact level22

end Section

end
end MaynardTaoAnalytic.Quartic

