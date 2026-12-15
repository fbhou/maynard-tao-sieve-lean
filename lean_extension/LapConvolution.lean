module

public import LapNode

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

/-! Collect the pairs of rates with the same sum. This identity is
independent of the numerical coefficients. -/
open Finset

def sumInt (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => sumInt F n+F n

lemma sumInt_eq (F : ℕ → ℤ) (n : ℕ) :
    (sumInt F n:ℝ) = ∑ i ∈ range n,(F i:ℝ) := by
  induction n with
  | zero => simp [sumInt]
  | succ n ih => rw [sumInt,Int.cast_add,ih,sum_range_succ]

def pairWeight (w : ℕ → ℤ) (k m : ℕ) :=
  sumInt (fun i => if i ≤ m ∧ m-i < k then w i*w (m-i) else 0) k

def rate (i : ℕ) := (1:ℝ)/2+i/4
lemma rate_add (i j : ℕ) : rate i+rate j = node (i+j+4) := by
  unfold rate node
  push_cast;ring
lemma rate_pos (i : ℕ) : 0 < rate i := by unfold rate;positivity

lemma split_pair (w : ℕ → ℤ) (k m i : ℕ) (f : ℝ → ℝ) :
    ((if i ≤ m ∧ m-i < k then w i*w (m-i) else 0 : ℤ):ℝ)*f (node (m+4)) =
      ∑ j ∈ range k, if i+j=m then (w i:ℝ)*w j*f (node (m+4)) else 0 := by
  by_cases h : i ≤ m ∧ m-i < k
  · rw [ite_eq_left h,sum_eq_single_of_mem (m-i) (Finset.mem_range.mpr h.2),
      ite_eq_left (Nat.add_sub_of_le h.1),Int.cast_mul]
    intro l _ hne
    exact ite_eq_right (by omega)
  rw [ite_eq_right h,Int.cast_zero,zero_mul]
  exact (sum_eq_zero fun j hj => ite_eq_right (by rw [Finset.mem_range] at hj;omega)).symm

theorem mix_eq (w : ℕ → ℤ) (k : ℕ) (f : ℝ → ℝ) :
    mix (fun i : Fin k => (w i:ℝ)) (fun i => rate i) f =
       ∑ m ∈ range (2*k-1),(pairWeight w k m:ℝ)*f (node (m+4)) := by
  have h₁ (m : ℕ) : (pairWeight w k m:ℝ)*f (node (m+4)) =
      ∑ i ∈ range k,∑ j ∈ range k,
      if i+j=m then (w i:ℝ)*w j*f (node (m+4)) else 0 := by
    rw [pairWeight,sumInt_eq,sum_mul]
    exact sum_congr rfl fun i _ => split_pair w k m i f
  have ht (i : ℕ) : (∑ j : Fin k,(w i:ℝ)*w j*f (rate i+rate j)) =
      ∑ j ∈ range k,(w i:ℝ)*w j*f (rate i+rate j) :=
    Fin.sum_univ_eq_sum_range (fun j => (w i:ℝ)*w j*f (rate i+rate j)) _
  simp only [mix,ht,h₁]
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range k,(w i:ℝ)*w j*f (rate i+rate j)) k,
    sum_comm (s:=range (2*k-1)) (t:=range k)]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm (s:=range (2*k-1)) (t:=range k)]
  refine sum_congr rfl fun j hj => ?_
  have h : i+j ∈ range (2*k-1) := by
    rw [Finset.mem_range] at hi hj ⊢
    omega
  rw [sum_ite_eq,ite_eq_left h,rate_add]

end
end XorOpenProblems.Laplace
