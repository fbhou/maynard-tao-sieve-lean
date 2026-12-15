module

public import LapBound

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

/-! Evaluation of the sector sums at a general positive Laplace rate. -/
open Finset
variable {a z : ℝ} {i j : Key}

def gramEntry (z : ℝ) (h : ℕ → ℝ) (i j : Key) :=
  moment z (i.1+j.1)*L h (i.2+j.2)

def radiusEntry (z : ℝ) (h : ℕ → ℝ) (i j : Key) :=
  moment z (i.1+j.1+1)*L h (i.2+j.2) + moment z (i.1+j.1)*drag h (i.2+j.2)

def edgeEntry (z : ℝ) (h : ℕ → ℝ) (i j : Key) :=
  (i.2:ℝ)*moment z (i.1+j.1)*L h j.2*h 1 +
  ∑ k ∈ range j.1, (j.1.choose (k+1):ℝ)*(moment z (i.1+(j.1-(k+1)))*
    (L h (i.2+j.2)*h k+(i.2:ℝ)*(L h j.2*h (k+2))))

lemma mass_sum (ha : 0 < a) (hz : 0 < z) (hi : i.2 ≤ 1) (hj : j.2 ≤ 1) :
    HasSum (massVal z a i j) (gramEntry z (higher a z) i j*exp (mu a z 0)) := by
  rw [gramEntry,mul_assoc]
  exact (bucket_sum ha hz (show i.2+j.2 ≤ 2 by omega)).mul_left _

lemma radius_sum (ha : 0 < a) (hz : 0 < z) (hi : i.2 ≤ 1) (hj : j.2 ≤ 1) :
    HasSum (radiusVal z a i j)
      ((radiusEntry z (higher a z) i j+mu a z 1*gramEntry z (higher a z) i j)*exp (mu a z 0)) := by
  have hp : i.2+j.2 ≤ 2 := by omega
  have h := ((bucket_sum ha hz hp).mul_left (moment z (i.1+j.1+1))).add
    ((cost_sum ha hz hp).mul_left (moment z (i.1+j.1)))
  unfold radiusEntry gramEntry
  convert h using 1 <;> first | rfl | ring

def edgeHead (a z : ℝ) (i j : Key) (k : ℕ) :=
  (j.1.choose k:ℝ)*(moment z (i.1+(j.1-k))*
    (L (higher a z) (i.2+j.2)*mu a z (k+1)+
      (i.2:ℝ)*(L (higher a z) j.2*mu a z (k+3))))

lemma edge_sum (ha : 0 < a) (hz : 0 < z) (hi : i.2 ≤ 1) (hj : j.2 ≤ 1) (k : ℕ) :
    HasSum (fun n => edgeValue a z i j n k) (edgeHead a z i j k*exp (mu a z 0)) := by
  have h₁ := (bucket_sum ha hz (show i.2+j.2 ≤ 2 by omega)).mul_right (mu a z (k+1))
  have h₂ := ((bucket_sum ha hz (show j.2 ≤ 2 by omega)).mul_right
    (mu a z (k+3))).mul_left (i.2:ℝ)
  have h := ((h₁.add h₂).mul_left (moment z (i.1+(j.1-k)))).mul_left (j.1.choose k:ℝ)
  unfold edgeHead
  convert h using 1 <;> first | rfl | ring

lemma edge_total (ha : 0 < a) (hz : 0 < z) (hi : i.2 ≤ 1) (hj : j.2 ≤ 1) :
    HasSum (mixedVal z a i j)
      ((edgeEntry z (higher a z) i j+mu a z 1*gramEntry z (higher a z) i j)*exp (mu a z 0)) := by
  have hh := hasSum_sum (s:=range (j.1+1)) (fun k _ => edge_sum ha hz hi hj k)
  rw [← Finset.sum_mul,Finset.sum_range_succ'] at hh
  have he : edgeHead a z i j 0 =
      (i.2:ℝ)*moment z (i.1+j.1)*L (higher a z) j.2*higher a z 1+
      mu a z 1*gramEntry z (higher a z) i j := by
    simp only [edgeHead,gramEntry,higher,Nat.choose_zero_right,Nat.cast_one,Nat.sub_zero]
    ring
  rw [he,←add_assoc,add_comm (∑ k ∈ range j.1,edgeHead a z i j (k+1))] at hh
  exact hh

end
end XorOpenProblems.Laplace
