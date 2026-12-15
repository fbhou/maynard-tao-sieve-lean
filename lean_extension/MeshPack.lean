module

public import MeshRule
public import MeshTileCheck

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lower the whole contribution of a row. The increasing column test
prevents duplicate payments, including in the saturated column. -/
variable {i j k d cap : ℕ} {rs : List Rule} {ps : List Parcel}

def lineC (i k : ℕ) := book.c[400-(i-k)]?.getD 0

lemma line_value (hi : i ≤ 400) (j k l : ℕ) :
    decode (digit (lineC i k) (min (j+l) 400)) = C (i-k) (j+l) := by
  rw [C,min_eq_left (show i-k ≤ 400 by omega)]
  rfl

lemma rule_paid (hi : i ≤ 400) (hc : cap ≤ i) (j : ℕ)
    {r : Rule} {p : Parcel} (h : ruleCheck k cap r p=true) :
    r.col ≤ 400 ∧ (pay r (digit (lineC i k) (min (j+r.col) 400)):ℝ)/Q ≤ elem C i j k r.col := by
  have hx := regular_table.low (i-k) (j+r.col)
  obtain ⟨hl,ht,hv⟩ := rule_lower hi hc hx h
  rw [←line_value hi j k r.col] at ht hx
  have hpay := pay_le ht hx
  rw [line_value hi j k r.col] at hpay
  exact ⟨hl,hpay.trans hv⟩

lemma pack_paid (hi : i ≤ 400) (hc : cap ≤ i) (j : ℕ) (h : packCheck k cap d rs ps=true) :
    (group (lineC i k) j rs:ℝ)/Q ≤ ∑ l ∈ Finset.Ico d 401,elem C i j k l := by
  have hn := elem_nn regular_table.low hi j k
  induction rs generalizing d ps with
  | nil =>
    rw [group,Nat.cast_zero,zero_div]
    exact Finset.sum_nonneg (fun l _ => hn l)
  | cons r rs ih =>
    cases ps with
    | nil => simp [packCheck] at h
    | cons p ps =>
      simp only [packCheck,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hd,hr⟩,hs⟩ := h
      obtain ⟨hl,hpaid⟩ := rule_paid hi hc j hr
      rw [group,Nat.cast_add,add_div]
      refine (add_le_add hpaid (ih hs)).trans ?_
      have h₁ : r.col ∉ Finset.Ico (r.col+1) 401 := by simp
      rw [←Finset.sum_insert h₁]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun l _ _ => hn l)
      intro l h'
      simp only [Finset.mem_insert,Finset.mem_Ico] at h' ⊢
      omega

lemma pack_bound (hi : i ≤ 400) (hc : cap ≤ i) (j : ℕ) (h : packCheck k cap 0 rs ps=true) :
    (group (lineC i k) j rs:ℝ)/Q ≤ strip C i j k := by
  rw [strip,←Nat.Ico_zero_eq_range]
  exact pack_paid hi hc j h

lemma pack_full (hi : i ≤ 400) (hk : k < i) (j : ℕ) :
    (group (lineC i k) j (fullSet k):ℝ)/Q ≤ strip C i j k := by
  have h := pieces_ok k (by omega) (by omega)
  rw [tileCheck,rowChecks,Bool.and_eq_true] at h
  exact pack_bound hi hk j h.1

lemma pack_last (hi : i ≤ 400) (j : ℕ) :
    (group (lineC i i) j (lastSet i):ℝ)/Q ≤ strip C i j i := by
  have h := pieces_ok i (by omega) (by omega)
  rw [tileCheck,rowChecks,Bool.and_eq_true] at h
  exact pack_bound hi le_rfl j h.2

end
end XorOpenProblems.PriceTable
