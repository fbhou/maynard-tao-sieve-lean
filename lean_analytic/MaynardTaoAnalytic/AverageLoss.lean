module

public import MaynardTaoAnalytic.BaseDrift

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Average the two unit-step losses over all neighboring prefixes.
Telescoping is performed separately for every possible tail. -/
open Finset
open MaynardTaoAnalytic.Append (step total)
variable {n r k h : ℕ} {b : Fin h → ℝ}

lemma loss_expr (z : ℝ) (j : ℕ) (b : Fin h → ℝ) :
    loss z j b = (1-z*(Mk_val (j+1)-Mk_val j)) -
      z*(extra (j+1) b-extra j b) := by
  unfold loss step extra;ring

lemma RegularBase.loss_sum (hr : RegularBase n k) (hb : ∀ i,0 < b i)
    (hr₁ : n ≤ r+1) (hr₂ : r ≤ n) :
    ∑ i ∈ range (k+1),loss n (r+i) b ≤
      ((k:ℝ)+1)*drift n k + (n:ℝ)*extra r b := by
  have h₁ : ∑ i ∈ range (k+1), (1-(n:ℝ)*(Mk_val (r+i+1)-Mk_val (r+i))) ≤
      ((k:ℝ)+1)*drift n k := by
    refine (sum_le_sum (s:=range (k+1)) (g:=fun _ => drift n k)
      (fun i hi => hr.shift (by omega : n ≤ r+i+1) (by have := mem_range.mp hi;omega))).trans_eq ?_
    simp [nsmul_eq_mul]
  have h₂ : ∑ i ∈ range (k+1), (extra (r+i+1) b-extra (r+i) b) =
      extra (r+(k+1)) b-extra r b := by
    simpa only [← Nat.add_assoc,Nat.add_zero] using
      sum_range_sub (fun i => extra (r+i) b) (k+1)
  simp_rw [loss_expr]
  rw [sum_sub_distrib,← mul_sum,h₂]
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (extra_nonneg (r+(k+1)) hb)]

lemma RegularBase.pair_sum (hr : RegularBase n k) (hb : ∀ i,0 < b i)
    (hn : n = r+1) :
    ∑ i ∈ range (k+1),pairLoss n (r+i) b ≤
      2*(((k:ℝ)+1)*drift n k) + (n:ℝ)*(extra r b+extra n b) := by
  simp only [pairLoss,sum_add_distrib]
  have he (i : ℕ) : r+i+1 = n+i := by omega
  simp_rw [he]
  linarith only [hr.loss_sum (r:=r) hb (by omega) (by omega),
    hr.loss_sum (r:=n) hb (by omega) le_rfl]

lemma total_shift (hn : 0 < n) (hb : ∀ i,0 < b i) (i : ℕ) :
    total (n+i) b ≤ total n b+(i:ℝ)/n := by
  have hn' : 0 < (n:ℝ) := by positivity
  have h₁ (j : ℕ) (hj : n ≤ j) (_ : j < n+i) :
      total (j+1) b-total j b ≤ 1/(n:ℝ) :=
    (Append.step_bound j (fun l => (hb l).le)).2.trans
      (one_div_le_one_div_of_le hn' ((Nat.cast_le.mpr hj).trans (by linarith)))
  have h := Rates.telescope_bound (g:=fun j => total j b) (Nat.le_add_right n i) h₁
  rw [Nat.add_sub_cancel_left,mul_one_div] at h
  linarith

end
end MaynardTaoAnalytic.Relative

