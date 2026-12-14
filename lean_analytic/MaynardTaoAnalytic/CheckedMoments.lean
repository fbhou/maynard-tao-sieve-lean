module

public import MaynardTaoAnalytic.ExtraMomentTables
public import MaynardTaoAnalytic.LowDimensionTrials
public import MaynardTaoAnalytic.TensorCertificate

@[expose] public section

namespace MaynardTaoAnalytic.Certificate
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integer forms on the Krylov subspace. The dimension hypotheses
include 11 and 12 and all moments are still computed by the original
operator recurrence. -/
open Krylov Finset
variable {n : ℕ}

private lemma extract {f : ℕ → ℕ} {D : ℕ} (hf : ∀ j < D, f j < B) {i : ℕ} (hi : i < D) :
    (∑ j ∈ range D, B^j*f j) / B^i % B = f i := by
  induction D generalizing i f with
  | zero => omega
  | succ D ih =>
    have h0 := hf 0 (by omega)
    rw [sum_range_succ', pow_zero, one_mul, add_comm]
    simp_rw [pow_succ', mul_assoc, ← Finset.mul_sum]
    cases i with
    | zero => rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ i =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (show 0 < B by unfold B; positivity),
        Nat.div_eq_of_lt h0, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf (j+1) (by omega)) (by omega)


def exactCount (n d : ℕ) := extendedTable n / B^d % B

lemma table_eq (h : 3 ≤ n) (h' : n ≤ 12) : momentTable n = extendedTable n := by
  by_cases ht : n ≤ 10
  · have he : extendedTable n = allWitnesses n := by
      unfold extendedTable;split <;> first | rfl | omega
    rw [he];exact small_moment_tables h ht
  rcases (show n = 11 ∨ n = 12 by omega) with rfl|rfl
  · exact eleven_table
  exact twelve_table

lemma count_eq (h : 3 ≤ n) (h' : n ≤ 12) {d : ℕ} (hd : d ≤ 23) :
    count d 0 (fun _ : Fin n => 0) = exactCount n d := by
  have h46 : n ≤ 46 := by omega
  have henc : 64*n = encode 0 (fun _ : Fin n => 0) := by simp [encode,hist]
  rw [exactCount,← table_eq h h',momentTable,henc,ways_packed h46 _ _ _ (by simp [degree])]
  symm
  apply extract (f:=fun j => count j 0 (fun _ : Fin n => 0)) _ (by omega : d < 22+2)
  intro j hj
  exact (count_bound h46 _ _ _ (by simp [degree];omega)).trans_lt
    ((Nat.pow_le_pow_right (by decide : 0 < 1200) (show j ≤ 23 by omega)).trans_lt
      (by decide +kernel : 1200^23 < B))

def M (k d : ℕ) := exactCount k d * ((k+23).factorial / (k+d).factorial)
def matrix (k d shift : ℕ) (c : ℕ → ℤ) : ℤ :=
  isum (fun i => isum (fun j => c i * c j * M k (i+j+shift)) d) d
def vector (n d : ℕ) (c : ℕ → ℤ) := ∑ i ∈ range d,(c i:ℝ) • (op n ^ i) (ones (n+1))

lemma M_eq (h : 3 ≤ n+1) (h' : n+1 ≤ 12) {d : ℕ} (hd : d ≤ 23) :
    (M (n+1) d:ℝ) = ((n+1+23).factorial:ℝ) *
      ⟪ones (n+1),(op n ^ d) (ones (n+1))⟫ := by
  have he : ⟪ones (n+1),(op n ^ d) (ones (n+1))⟫ =
      (exactCount (n+1) d:ℝ) / ((n+1+d).factorial:ℝ) := by
    simpa [count_eq h h' hd,degree,ones] using moment_recurrence (n:=n) d 0 (fun _ => 0)
  rw [he,M,Nat.cast_mul,Nat.cast_div (Nat.factorial_dvd_factorial (by omega))]
  · ring
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

theorem matrix_eq (h : 3 ≤ n+1) (h' : n+1 ≤ 12) {d s : ℕ} (hd : d+d+s ≤ 25)
    (c : ℕ → ℤ) :
    (matrix (n+1) d s c:ℝ) = (↑(n+1+23).factorial:ℝ) *
      ⟪vector n d c,(op n ^ s) (vector n d c)⟫ := by
  unfold vector matrix
  simp only [isum_real,Int.cast_mul,Int.cast_natCast,map_sum,map_smul,sum_inner,inner_sum,
    real_inner_smul_left,inner_smul_right,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hij : i+j+s ≤ 23 := by have := mem_range.mp hi; have := mem_range.mp hj;omega
  rw [M_eq h h' hij]
  have he : ⟪(op n ^ j) (ones (n+1)),(op n ^ s) ((op n ^ i) (ones (n+1)))⟫ =
      ⟪ones (n+1),(op n ^ (i+j+s)) (ones (n+1))⟫ := by
    rw [show i+j+s = j+(s+i) by omega,pow_add,pow_add,mul_apply_eq_comp,mul_apply_eq_comp]
    exact symm_op_pow_isSymmetric (A_u_isSymmetric (fun _ => 1)) j _ _
  rw [he];ring

lemma lower_exact (h : 3 ≤ n+1) (h' : n+1 ≤ 12) (c : ℕ → ℤ) (L S : ℕ)
    (hs : 0 < S)
    (hg : (L:ℤ) * matrix (n+1) 12 0 c < (S:ℤ)*matrix (n+1) 12 1 c) :
    (L:ℝ)/S < Mk_val (n+1) := by
  have hc : (L:ℝ) * (matrix (n+1) 12 0 c:ℝ) < (S:ℝ)*(matrix (n+1) 12 1 c:ℝ) := by
    exact_mod_cast hg
  rw [matrix_eq h h' (by decide),matrix_eq h h' (by decide),pow_zero,pow_one,one_apply_eq_self,
    real_inner_self_eq_norm_sq] at hc
  have hm : ⟪vector n 12 c,op n (vector n 12 c)⟫ ≤
      Mk_val (n+1)*‖vector n 12 c‖^2 := inner_A_u_le_M_var _ _
  have hp : 0 < (↑(n+1+23).factorial:ℝ) := by positivity
  by_contra! hle
  rw [le_div_iff₀ (by positivity)] at hle
  linarith only [hc,mul_le_mul_of_nonneg_left hm (mul_nonneg hp.le (Nat.cast_nonneg (α:=ℝ) S)),
    mul_le_mul_of_nonneg_left hle (mul_nonneg hp.le (sq_nonneg ‖vector n 12 c‖))]

end
end MaynardTaoAnalytic.Certificate

