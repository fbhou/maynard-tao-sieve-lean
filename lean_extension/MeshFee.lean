module

public import MeshRows

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Passage from the checked integer bills to all the required node
inequalities. The max with zero is implicit in natural subtraction. -/
variable {i j : ℕ}

lemma loss_bound (x y : ℕ) : decode x-decode y ≤ ((x-y:ℕ):ℝ)/100000000 := by
  have hh : (x:ℝ) ≤ ((x-y:ℕ):ℝ)+y := by
    exact_mod_cast (show x ≤ x-y+y by omega)
  unfold decode
  linarith only [hh]

def over (i j : ℕ) := max (hx i (j-1)-hx i j) (hx i j-hx i (j+1))

lemma over_bound (hi : i ≤ 400) (j : ℕ) :
    decrease H i j ≤ (over i j:ℝ)/100000000 := by
  rw [decrease,H,H,H,min_eq_left hi]
  refine max_le (by positivity) (max_le ?_ ?_)
  · exact (loss_bound _ _).trans (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (le_max_left _ _)) (by norm_num))
  exact (loss_bound _ _).trans (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (le_max_right _ _)) (by norm_num))

lemma fee_real (i : ℕ) (hj : j ≤ 400) :
    (fee (book.h[i]?.getD 0) j:ℝ) = (4*j*((hx i j:ℝ)-U)+over i j)*Q := by
  rw [fee,over,hx,hx,hx,min_eq_left hj,min_eq_left (show j-1 ≤ 400 by omega),
    min_comm (j+1) 400]
  push_cast
  rfl

lemma bill_checked (hi : i ≤ 400) (hj : j ≤ 400) (hv : verify book i j=true) :
    bill H i j ≤ (lowerInt i:ℝ)/Q + (rowCost book i j:ℝ)/Q := by
  simp only [verify,decide_eq_true_eq] at hv
  have h := Int.cast_le (R:=ℝ) |>.mpr hv
  rw [fee_real i hj] at h
  push_cast at h
  change _ ≤ 320*(U:ℝ)*((lowerInt i:ℝ)+(rowCost book i j:ℝ)) at h
  have hd := over_bound hi j
  rw [bill,H,min_eq_left hi,decode,nodeP]
  norm_num only [U,Q,Nat.cast_ofNat] at h ⊢
  linarith only [hd,h]

lemma nodes_of_checked (h : ∀ i j,i ≤ 400 → j ≤ 400 → verify book i j=true) :
    Nodes H C lower := by
  intro i hi j hj
  rw [lower]
  linarith only [bill_checked hi hj (h i j hi hj),row_bound hi j]

theorem upper_of_checked (h : ∀ i j,i ≤ 400 → j ≤ 400 → verify book i j=true) :
    sieveConstant ≤ -(25501/100000) :=
  tables_upper regular_table tangent_check (nodes_of_checked h)

end
end XorOpenProblems.PriceTable
