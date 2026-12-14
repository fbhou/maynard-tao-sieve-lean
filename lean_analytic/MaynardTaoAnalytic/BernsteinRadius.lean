module

public import MaynardTaoAnalytic.SectionCheck

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Moment identities in the Bernstein basis. -/
open Finset Set Certificate
namespace Grid

def bern (n : ℕ) (t : ℝ) (j : ℕ) := t^j*(1-t)^(n-j)*n.choose j

lemma bern_nn {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (n j : ℕ) : 0 ≤ bern n t j :=
  mul_nonneg (mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)) (Nat.cast_nonneg _)

lemma bern_sum (n : ℕ) (t : ℝ) : ∑ j ∈ range (n+1),bern n t j = 1 := by
  unfold bern
  rw [← add_pow,add_sub_cancel,one_pow]

lemma bern_single {n i : ℕ} (hi : i ≤ n) (t : ℝ) (j : ℕ) :
    bern n t (i+j)*(cutWeight n (i+j) i:ℝ) =
      (n.factorial:ℝ)*t^i*bern (n-i) t j := by
  have h : n.choose (i+j)*(i.factorial*(n-i).factorial*(i+j).choose i) =
      n.factorial*(n-i).choose j := by
    rw [← Nat.choose_mul_factorial_mul_factorial hi]
    have hh := Nat.choose_mul (n:=n) (Nat.le_add_right i j)
    rw [Nat.add_sub_cancel_left] at hh
    linear_combination i.factorial*(n-i).factorial * hh
  rw [bern,bern,cutWeight,Int.cast_natCast,show n-(i+j)=n-i-j by omega,pow_add,
    mul_assoc (t^i*t^j*(1-t)^(n-i-j))]
  rw [← Nat.cast_mul,h];push_cast;ring

lemma bern_identity {n i : ℕ} (hi : i ≤ n) (t : ℝ) :
    (∑ j ∈ range (n+1),bern n t j*(cutWeight n j i:ℝ)) =
      (n.factorial:ℝ)*t^i := by
  rw [show n+1=i+(n-i+1) by omega,sum_range_add]
  have h : (∑ j ∈ range i,bern n t j*(cutWeight n j i:ℝ))=0 := by
    apply sum_eq_zero;intro j hj
    simp [cutWeight,Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
  rw [h,zero_add]
  simp_rw [bern_single hi t]
  rw [← mul_sum,bern_sum,mul_one]

lemma bern_row {n k i : ℕ} {p : Z.Poly} (h : lowRow n (i+k) p = true) (t x : ℝ) :
    (∑ j ∈ range (n+1),bern n t j *
      Z.val x (adjust (fun l => cutWeight n j (l+k)) i p)) =
    (n.factorial:ℝ) * t^(i+k) * Z.val (t*x) p := by
  induction p generalizing i with
  | nil => simp [Z.val,adjust]
  | cons a p ih =>
    rw [lowRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq] at h
    have hp := ih (i:=i+1) (by rw [show i+1+k=i+k+1 by omega];exact h.2)
    simp only [adjust,Z.val,Int.cast_mul,mul_add]
    simp_rw [mul_left_comm (bern n t _) (a:ℝ),mul_left_comm (bern n t _) x]
    rw [sum_add_distrib,← mul_sum,← mul_sum,hp,show i+1+k=i+k+1 by omega,pow_succ]
    rcases h.1 with h|h
    · rw [bern_identity h];ring
    rw [h,Int.cast_zero];ring

theorem bern_dilate {n k : ℕ} {p : Table} (h : lowDeg n k p = true) (t x y : ℝ) :
    (∑ j ∈ range (n+1),bern n t j * val x y (layer n j k p)) =
      (n.factorial:ℝ) * t^k * val (t*x) (t*y) p := by
  induction p generalizing k with
  | nil => simp [val,layer]
  | cons a p ih =>
    rw [lowDeg,Bool.and_eq_true] at h
    have h₁ := bern_row (i:=0) (n:=n) (k:=k) (p:=a) (by simpa using h.1) t x
    simp only [layer,val,mul_add]
    simp_rw [mul_left_comm (bern n t _) y]
    rw [sum_add_distrib,← mul_sum,h₁,ih h.2,zero_add,pow_succ];ring

end Grid

end
end MaynardTaoAnalytic.Quartic

