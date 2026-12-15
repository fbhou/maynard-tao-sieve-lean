module

public import MeshPack

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reversed storage matches the left translation i−k. -/
variable {i j k m : ℕ}

lemma rows_bound (hi : i ≤ 400) (j : ℕ) (hk : k+m ≤ i) :
    (rows j m (book.c.drop (400-(i-k))) (book.kernels.drop k):ℝ)/Q ≤
      ∑ l ∈ Finset.range m,strip C i j (k+l) := by
  induction m generalizing k with
  | zero => simp [rows]
  | succ m ih =>
    rw [rows,List.headD_eq_head?_getD,List.headD_eq_head?_getD,List.head?_drop,List.head?_drop,
      List.tail_drop,List.tail_drop,Nat.cast_add,add_div,Finset.sum_range_succ',Nat.add_zero,
      add_comm (∑ _ ∈ _,_),show 400-(i-k)+1=400-(i-(k+1)) by omega]
    refine add_le_add (pack_full hi (show k < i by omega) j) ?_
    have hv := ih (k:=k+1) (by omega)
    refine hv.trans_eq (Finset.sum_congr rfl fun l _ => ?_)
    rw [show k+1+l=k+(l+1) by omega]

lemma row_bound (hi : i ≤ 400) (j : ℕ) :
    (rowCost book i j:ℝ)/Q ≤ 2*√(nodeS i)+2*total C (nodeS i) (nodeP j) := by
  refine le_trans ?_ (total_bound regular_table hi j)
  have hh := rows_bound hi j (k:=0) (m:=i) (by omega)
  simp only [Nat.zero_add,Nat.sub_zero,List.drop_zero] at hh
  have he := pack_last hi j
  rw [lineC,Nat.sub_self,Nat.sub_zero] at he
  rw [rowCost,Nat.cast_add,add_div,Finset.sum_range_succ]
  exact add_le_add hh he

end
end XorOpenProblems.PriceTable
