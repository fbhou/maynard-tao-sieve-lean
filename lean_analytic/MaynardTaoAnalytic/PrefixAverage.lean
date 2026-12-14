module

public import MaynardTaoAnalytic.PrefixAccuracy
public import MaynardTaoAnalytic.AverageLoss
public import MaynardTaoAnalytic.TailShift

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! From pointwise saturation to a uniform lower bound on the
average cost of adding one coefficient. -/
open MaynardTaoAnalytic.Append (step total)
open Finset
variable {n r k h : ℕ} {b : Fin h → ℝ} {t ε δ x V R : ℝ}

def Accurate (ε δ : ℝ) : Prop :=
  ∀ {j l : ℕ} (v : Fin l → ℝ) {t z : ℝ},(∀ i,0 < v i) → 0 < t →
    1 ≤ Mk_val j → 1/Mk_val j ≤ δ → z ≤ j+1 → total (j+1) v*pairLoss z j v ≤ δ →
    (1-3*ε)*qThresh (total (j+1) v) t ≤ ((j:ℝ)+1)*addGain (j+1) v t

def prospective (n : ℕ) (V t : ℝ) := exp sieveConstant*exp (-(Mk_val n+V)/t)

lemma cost_ge (hb : ∀ i,0 < b i) (ht : 0 < t) {j : ℕ}
    (hu : total (j+1) b ≤ Mk_val n+V) :
    ((j:ℝ)+1)*prospective n V t ≤ qThresh (total (j+1) b) t := by
  have hlo : log (↑(j+1:ℕ):ℝ)+sieveConstant ≤ total (j+1) b :=
    (sieveConstant_spec.2.2 (j+1) (Nat.succ_pos _)).trans (prefix_Mk_le (fun i => (hb i).le))
  have hq := div_le_div_of_nonneg_right (neg_le_neg hu) ht.le
  rw [prospective,qThresh,ite_eq_left ht,← Nat.cast_succ]
  conv_lhs => lhs;rw [← exp_log (by positivity : 0 < (↑(j+1:ℕ):ℝ))]
  rw [← exp_add,← exp_add,exp_le_exp]
  simp only [div_eq_mul_inv] at *
  linarith

lemma lower_one (hc : Accurate ε δ) (hε : 0 < ε) (he : ε ≤ 1/8) (hδ : 0 < δ)
    (hb : ∀ i,0 < b i) (ht : 0 < t) {j : ℕ}
    (hm : 1 ≤ Mk_val j) (hm' : 1/Mk_val j ≤ δ) (hn : (n:ℝ) ≤ j+1)
    (hu : total (j+1) b ≤ Mk_val n+V) (hV : Mk_val n+V ≤ x) :
    δ*((1-3*ε)*prospective n V t) ≤ δ*addGain (j+1) b t +
      x*pairLoss n j b*prospective n V t := by
  have h₁ := pairLoss_nonneg hb hn
  have h₂ : 0 ≤ prospective n V t := by unfold prospective;positivity
  by_cases h : total (j+1) b*pairLoss n j b ≤ δ
  · have hz := hc b hb ht hm hm' hn h
    have hq := mul_le_mul_of_nonneg_left (cost_ge hb ht hu) (by linarith : 0 ≤ 1-3*ε)
    have hr : (1-3*ε)*prospective n V t ≤ addGain (j+1) b t := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ)+1)
      linarith only [hz,hq]
    have hx : 0 ≤ x := (M_var_any_nonneg _).trans (hu.trans hV)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left hr hδ.le) (by positivity)
  have hz := (le_of_not_ge h).trans (mul_le_mul_of_nonneg_right (hu.trans hV) h₁)
  refine le_add_of_nonneg_of_le (mul_nonneg hδ.le (addGain_nonneg _ hb ht)) ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h₂ (by linarith : 1-3*ε ≤ 1))
    hδ.le).trans (mul_le_mul_of_nonneg_right hz h₂)

lemma lower_average (hc : Accurate ε δ) (hε : 0 < ε) (he : ε ≤ 1/8) (hδ : 0 < δ)
    (hr : RegularBase n k) (hn : n = r+1)
    (hm : 1 ≤ Mk_val r) (hm' : 1/Mk_val r ≤ δ)
    (hb : ∀ i,0 < b i) (ht : 0 < t)
    (hV : extra n b + (k:ℝ)/n ≤ V) (hx : Mk_val n+V ≤ x) (hx' : 0 ≤ x)
    (hR : extra r b + extra n b ≤ R)
    (hs : x*(2*(((k:ℝ)+1)*drift n k)+(n:ℝ)*R) ≤ ε*δ*((k:ℝ)+1)) :
    ((k:ℝ)+1)*((1-4*ε)*prospective n V t) ≤
      ∑ i ∈ range (k+1),addGain (n+i) b t := by
  have h₁ (i : ℕ) (hi : i ∈ range (k+1)) :
      δ*((1-3*ε)*prospective n V t) ≤ δ*addGain (n+i) b t +
        x*pairLoss n (r+i) b*prospective n V t := by
    have hstep := Mk_val_mono (Nat.le_add_right r i)
    have hne : n+i = r+i+1 := by omega
    have hni : (n:ℝ) ≤ (↑(r+i:ℕ):ℝ)+1 := by
      rw [← Nat.cast_succ]; exact Nat.cast_le.mpr (by omega)
    rw [hne]
    apply lower_one hc hε he hδ hb ht (hm.trans hstep)
      ((one_div_le_one_div_of_le (by linarith) hstep).trans hm') hni _ hx
    rw [← hne]
    have hl := div_le_div_of_nonneg_right
      (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))
      (Nat.cast_nonneg (α:=ℝ) n)
    unfold extra at hV
    linarith [total_shift hr.1 hb i]
  have hh := sum_le_sum h₁
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum] at hh
  have hp := (hr.pair_sum hb hn).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg (α:=ℝ) n)))
  have hq := (mul_le_mul_of_nonneg_left hp hx').trans hs
  apply le_of_mul_le_mul_left _ hδ
  linarith only [hh,mul_le_mul_of_nonneg_right hq (show 0 ≤ prospective n V t by unfold prospective;positivity)]

end
end MaynardTaoAnalytic.Relative

