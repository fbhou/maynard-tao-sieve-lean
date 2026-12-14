module

public import MaynardTaoAnalytic.TensorCertificate
public import MaynardTaoAnalytic.SpectralRow4
public import MaynardTaoAnalytic.SpectralRow5
public import MaynardTaoAnalytic.SpectralRow6
public import MaynardTaoAnalytic.SpectralRow7
public import MaynardTaoAnalytic.SpectralRow8
public import MaynardTaoAnalytic.SpectralRow9
public import MaynardTaoAnalytic.SpectralRow10
public import MaynardTaoAnalytic.SpectralRow11
public import MaynardTaoAnalytic.SpectralRow12

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact rational upper bounds. As in Gap.second, the index is two
less than the actual dimension. -/

theorem upper4 :
    Mk_val 3 ≤ 16900/10000 ∧ Gap.second 2 ≤ 16900/10000 := by
  have h := Row.apply_row (n:=1) valid4 rfl
  rw [show 1+real row4.T = 16900/10000 by
    change 1+real 690000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper5 :
    Mk_val 4 ≤ 18900/10000 ∧ Gap.second 3 ≤ 18900/10000 := by
  have h := Row.apply_row (n:=2) valid5 rfl
  rw [show 1+real row5.T = 18900/10000 by
    change 1+real 890000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper6 :
    Mk_val 5 ≤ 20550/10000 ∧ Gap.second 4 ≤ 20550/10000 := by
  have h := Row.apply_row (n:=3) valid6 rfl
  rw [show 1+real row6.T = 20550/10000 by
    change 1+real 1055000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper7 :
    Mk_val 6 ≤ 22000/10000 ∧ Gap.second 5 ≤ 22000/10000 := by
  have h := Row.apply_row (n:=4) valid7 rfl
  rw [show 1+real row7.T = 22000/10000 by
    change 1+real 1200000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper8 :
    Mk_val 7 ≤ 23250/10000 ∧ Gap.second 6 ≤ 23250/10000 := by
  have h := Row.apply_row (n:=5) valid8 rfl
  rw [show 1+real row8.T = 23250/10000 by
    change 1+real 1325000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper9 :
    Mk_val 8 ≤ 24350/10000 ∧ Gap.second 7 ≤ 24350/10000 := by
  have h := Row.apply_row (n:=6) valid9 rfl
  rw [show 1+real row9.T = 24350/10000 by
    change 1+real 1435000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper10 :
    Mk_val 9 ≤ 25350/10000 ∧ Gap.second 8 ≤ 25350/10000 := by
  have h := Row.apply_row (n:=7) valid10 rfl
  rw [show 1+real row10.T = 25350/10000 by
    change 1+real 1535000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper11 :
    Mk_val 10 ≤ 26160/10000 ∧ Gap.second 9 ≤ 26160/10000 := by
  have h := Row.apply_row (n:=8) valid11 rfl
  rw [show 1+real row11.T = 26160/10000 by
    change 1+real 1616000 = _
    norm_num [real,scale]] at h
  exact h

theorem upper12 :
    Mk_val 11 ≤ 26935/10000 ∧ Gap.second 10 ≤ 26935/10000 := by
  have h := Row.apply_row (n:=9) valid12 rfl
  rw [show 1+real row12.T = 26935/10000 by
    change 1+real 1693500 = _
    norm_num [real,scale]] at h
  exact h

end
end MaynardTaoAnalytic.Certificate

