module

public import MaynardTaoAnalytic.MeshTransfer

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum over dimensions n+1 through n+k with weights 1/N. The same
weights control changes in the unperturbed norm. -/
open Finset
variable {n k l : ℕ} {f g : ℕ → ℝ} {x : ℝ}

def integral (n k : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range k,(1/(↑(n+i+1:ℕ):ℝ))*f (n+i+1)
def span (n k : ℕ) := integral n k (fun _ => 1)

lemma integral_zero (n : ℕ) (f : ℕ → ℝ) : integral n 0 f = 0 := by simp [integral]

lemma integral_succ (n k : ℕ) (f : ℕ → ℝ) :
    integral n (k+1) f=integral n k f+(1/(↑(n+k+1:ℕ):ℝ))*f (n+k+1) := by
  rw [integral,sum_range_succ];rfl

lemma integral_mono (hf : ∀ N,n < N → N ≤ n+k → f N ≤ g N) :
    integral n k f ≤ integral n k g := by
  apply sum_le_sum
  intro i hi
  have h := mem_range.mp hi
  exact mul_le_mul_of_nonneg_left (hf _ (by omega) (by omega)) (by positivity)

lemma integral_const (n k : ℕ) (x : ℝ) : integral n k (fun _ => x)=span n k*x := by
  simp only [span,integral,mul_one,sum_mul]

lemma integral_le (hf : ∀ N,n < N → N ≤ n+k → f N ≤ x) :
    integral n k f ≤ span n k*x :=
  (integral_mono (g:=fun _ => x) hf).trans_eq (integral_const _ _ _)

lemma integral_add (n k : ℕ) (f g : ℕ → ℝ) :
    integral n k (fun N => f N+g N) = integral n k f + integral n k g := by
  simp only [integral,mul_add,sum_add_distrib]

lemma integral_mul (n k : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    integral n k (fun N => x*f N) = x*integral n k f := by
  rw [integral,integral,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma span_zero (n : ℕ) : span n 0=0 := integral_zero _ _

lemma span_succ (n k : ℕ) :
    span n (k+1)=span n k+1/(↑(n+k+1:ℕ):ℝ) := by
  rw [span,integral_succ,mul_one];rfl

lemma span_mono (n : ℕ) (hl : l ≤ k) : span n l ≤ span n k := by
  induction k, hl using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [span_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

lemma span_nn (n k : ℕ) : 0 ≤ span n k := (span_zero _).symm.le.trans (span_mono n (Nat.zero_le k))

lemma norm_span (n k : ℕ) : Mk_val (n+k) ≤ Mk_val n + span n k := by
  induction k with
  | zero => simp [span_zero]
  | succ k ih =>
    rw [span_succ,← Nat.add_assoc]
    linarith only [ih,Mk_val_increment_le_inv (n+k)]

theorem span_choice (hn : 1 ≤ n) (ht : x ≤ span n l) (hx : 1/(n:ℝ) ≤ x) :
    ∃ k : ℕ,k ≤ l ∧ x ≤ span n k ∧ span n k ≤ 2*x := by
  have h : ∃ k : ℕ,x ≤ span n k := ⟨l,ht⟩
  refine ⟨Nat.find h,Nat.find_min' h ht,Nat.find_spec h,?_⟩
  have hp : 0 < (n:ℝ) := by positivity
  have hx' : 0 < x := (by positivity : 0 < 1/(n:ℝ)).trans_le hx
  cases he : Nat.find h with
  | zero => rw [span_zero];positivity
  | succ k =>
    have hl := lt_of_not_ge (Nat.find_min h (show k < Nat.find h by omega))
    have hu := one_div_le_one_div_of_le hp
      (Nat.cast_le (α:=ℝ) |>.mpr (by omega : n ≤ n+k+1))
    rw [span_succ]
    linarith only [hl,hu,hx]

end
end MaynardTaoAnalytic.Relative.Adapt

