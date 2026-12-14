module

public import MaynardTaoAnalytic.RelativeAsymptotics

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Jensen's inequality at a deterministic rounding threshold.
The induction does not introduce a probability space. -/
open Finset Topology
variable {n r h : ℕ} {b : Fin h → ℝ}

lemma log_mix {x p : ℝ} (hx : 0 < x) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    (1-p)*log x + p*log (x+1) ≤ log (x+p) := by
  have hu := add_pos_of_pos_of_nonneg hx hp
  have h₁ := log_le_sub_one_of_pos (div_pos hx hu)
  have h₂ := log_le_sub_one_of_pos (div_pos (by positivity : 0 < x+1) hu)
  rw [log_div hx.ne' hu.ne'] at h₁
  rw [log_div (by positivity) hu.ne'] at h₂
  have he : (1-p)*(x/(x+p)-1)+p*((x+1)/(x+p)-1) = 0 := by field_simp;ring
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp1),
    mul_le_mul_of_nonneg_left h₂ hp]

lemma base_log (hn : 1 ≤ n) (hr : n ≤ r) : Mk_val r-Mk_val n ≤ log r-log n := by
  induction r,hr using Nat.le_induction with
  | base => simp
  | succ r h ih =>
    have hr : 0 < (r:ℝ) := Nat.cast_pos.mpr (by omega)
    have hz := log_le_sub_one_of_pos (div_pos hr (add_pos hr zero_lt_one))
    rw [log_div hr.ne' (by positivity),show (r:ℝ)/(r+1)-1 = -(1/(r+1)) by field_simp;ring] at hz
    have hx := Mk_val_increment_le_inv r
    rw [Nat.cast_succ] at hx ⊢
    linarith

theorem log_round (hn : 1 ≤ n) (hr : n ≤ r) (hb : ∀ i,0 ≤ b i) (hb1 : ∀ i,b i ≤ 1) :
    max 0 (Append.total r b - Mk_val n) ≤ log (r+Append.price n b)-log n := by
  induction h generalizing r with
  | zero =>
    have he : b = fun _ => 0 := funext fun i => i.elim0
    rw [he,Append.total,Append.list,M_var_any_append_zero (fun _ => zero_le_one),M_var_any_ones,
      max_eq_right (sub_nonneg.mpr (Mk_val_mono hr))]
    simpa [Append.price] using base_log hn hr
  | succ h ih =>
    let v := fun i : Fin h => b i.castSucc
    let x := b (Fin.last h)
    have hv : ∀ i,0 ≤ v i := fun i => hb _
    have hv1 : ∀ i,v i ≤ 1 := fun i => hb1 _
    have he : b = Fin.snoc v x := by ext i;refine Fin.lastCases ?_ ?_ i <;> simp [x,v]
    have ht := Mk_val_nonneg n
    have hq := threshold_interpolation_any (a:=Fin.append (fun _ : Fin r => (1:ℝ)) v)
      (Append.list_nonneg _ hv) (show 0 ≤ x from hb _) (hb1 _) ht
    rw [snoc_unit_prefix r hv,← Fin.append_snoc,← he] at hq
    have hl := ih hr hv hv1
    have hu := ih (hr.trans (Nat.le_succ _)) hv hv1
    have hp := qThresh_nonneg (Mk_val n) x
    have hp1 : qThresh (Mk_val n) x ≤ 1 := qThresh_le_one ht (hb1 _)
    have hrp : 0 < (r:ℝ)+Append.price n v :=
      add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (by omega)) (sum_nonneg fun _ _ => qThresh_nonneg _ _)
    have hw := log_mix hrp hp hp1
    have hprice : Append.price n b = Append.price n v+qThresh (Mk_val n) x :=
      Fin.sum_univ_castSucc _
    refine hq.trans ((add_le_add (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left hu hp)).trans ?_)
    rw [Nat.cast_succ,hprice,← add_assoc,show (r:ℝ)+1+Append.price n v = (r:ℝ)+Append.price n v+1 by ring]
    linarith

lemma log_bound_light (hn : 1 ≤ n) (hb : ∀ i,0 < b i) (hb1 : ∀ i,b i ≤ 1) :
    extra n b ≤ log (1+exp (Mk_val n-log n)*Q n b) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have he : Append.price n b = exp (Mk_val n)*Q n b := by
    rw [Append.price,Q,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [qThresh,ite_eq_left (hb i),← exp_add];congr 1;ring
  have h := log_round hn le_rfl (fun i => (hb i).le) hb1
  have hp := Q_nonneg n b
  refine le_trans (le_max_right _ _) (h.trans_eq ?_)
  rw [he,← Real.log_div (by positivity) hn'.ne',exp_sub,exp_log hn']
  congr 1;field_simp

theorem light_log_eventually :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),(∀ i,0 < b i) → (∀ i,b i ≤ 1) →
      extra n b ≤ log (1+2*Q n b) := by
  have hc : exp sieveConstant < 2 :=
    lt_of_le_of_lt (exp_le_one_iff.mpr sieveConstant_spec.1.2) (by norm_num)
  filter_upwards [eventually_ge_atTop 1,sieveConstant_spec.2.1.rexp.eventually (Iio_mem_nhds hc)]
    with n hn he h b hb hb1
  have hp := Q_nonneg n b
  exact (log_bound_light hn hb hb1).trans (log_le_log (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_of_lt he) hp)))

end
end MaynardTaoAnalytic.Relative

