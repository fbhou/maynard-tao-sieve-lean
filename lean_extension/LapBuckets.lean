module

public import LapMark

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

/-! The only power sum needed in the test is the sum of squares.
Its second moment accounts for equal as well as unequal positions. -/
variable {a z : ℝ} {p : ℕ}
open Finset

def higher (a z : ℝ) (k : ℕ) := mu a z (k+2)
def L (u : ℕ → ℝ) (p : ℕ) :=
  if p=0 then 1 else if p=1 then u 0 else u 0 ^ 2 + u 2
def drag (u : ℕ → ℝ) (p : ℕ) :=
  if p=0 then 0 else if p=1 then u 1 else 2*u 0*u 1+u 3

lemma zero_shift {f : ℕ → ℝ} {y : ℝ} (hf : f 0 = 0) (h : HasSum (fun j => f (j+1)) y) :
    HasSum f y := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [hf] using h

lemma bucket_nil (a z : ℝ) (p : ℕ) : bucket a z (p+1) 0 = 0 := by
  simp [bucket,vol,feature]

lemma first_bucket (ha : 0 < a) (hz : 0 < z) :
    HasSum (bucket a z 1) (mu a z 2*exp (mu a z 0)) := by
  apply zero_shift (bucket_nil a z 0)
  exact ((bucket_root ha hz).mul_left (mu a z 2)).congr_fun fun j => by
    rw [bucket_succ ha hz 0]
    simp [markSum]

lemma second_bucket (ha : 0 < a) (hz : 0 < z) :
    HasSum (bucket a z 2) ((mu a z 2^2+mu a z 4)*exp (mu a z 0)) := by
  apply zero_shift (bucket_nil a z 1)
  have h := ((first_bucket ha hz).mul_left (mu a z 2)).add
    ((bucket_root ha hz).mul_left (mu a z 4))
  rw [show (mu a z 2^2+mu a z 4)*exp (mu a z 0) =
    mu a z 2*(mu a z 2*exp (mu a z 0))+mu a z 4*exp (mu a z 0) by ring]
  refine h.congr_fun fun j => ?_
  rw [bucket_succ ha hz 1]
  norm_num [markSum,sum_range_succ]

theorem bucket_sum (ha : 0 < a) (hz : 0 < z) (hp : p ≤ 2) :
    HasSum (bucket a z p) (L (higher a z) p * exp (mu a z 0)) := by
  interval_cases p
  · simpa [L] using bucket_root ha hz
  · exact first_bucket ha hz
  exact second_bucket ha hz

theorem cost_sum (ha : 0 < a) (hz : 0 < z) (hp : p ≤ 2) :
    HasSum (cost a z p) ((mu a z 1*L (higher a z) p + drag (higher a z) p)*exp (mu a z 0)) := by
  apply zero_shift (by simp [cost,feature])
  have h (k : ℕ) (_ : k ∈ range (p+1)) :=
    (bucket_sum ha hz ((Nat.sub_le p k).trans hp)).mul_left
      ((p.choose k:ℝ)*mu a z (1+2*k))
  have ht := hasSum_sum h
  have he : (∑ k ∈ range (p+1),(p.choose k:ℝ)*mu a z (1+2*k)*
      (L (higher a z) (p-k)*exp (mu a z 0))) =
    (mu a z 1*L (higher a z) p + drag (higher a z) p)*exp (mu a z 0) := by
    interval_cases p <;> norm_num [sum_range_succ,L,drag,higher,Nat.choose] <;> ring
  rw [←he]
  exact ht.congr_fun fun j => cost_succ ha hz p j

end
end XorOpenProblems.Laplace
