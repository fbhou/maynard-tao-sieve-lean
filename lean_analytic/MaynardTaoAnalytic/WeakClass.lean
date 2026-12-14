module

public import MaynardTaoAnalytic.GrowingList
public import MaynardTaoAnalytic.EnergyRate

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A constant class with fixed exponential mass at one threshold
has arbitrarily small mass at any higher threshold. This is the source
of two nonuniformity results for very long lists. -/
open Topology

lemma repeated_threshold (n h : ℕ) {T b : ℝ} (ht : Mk_val n ≤ T) (hb : 0 < b)
    (hb1 : b ≤ 1) :
    max 0 (twoClassM b n h-T) ≤ h * qThresh T b / ((n:ℝ)+1) := by
  induction h with
  | zero =>
    rw [twoClassM_no_tail,max_eq_left (sub_nonpos.mpr ht)];simp
  | succ h ih =>
    let v := fun _ : Fin h => b
    let u := Append.list n v
    have hv : ∀ i,0 ≤ v i := fun _ => hb.le
    have hp := threshold_interpolation_any (a:=u) (Append.list_nonneg n hv) hb.le hb1
      ((Mk_val_nonneg _).trans ht)
    have he : M_var_any (Fin.snoc u b) = twoClassM b n (h+1) := by
      unfold u Append.list twoClassM
      rw [← Fin.append_snoc]
      congr 2;ext i;refine Fin.lastCases ?_ ?_ i <;> simp [v]
    have hs : M_var_any u = twoClassM b n h := rfl
    have hstep := prefix_unit_step (r:=n) hv
    have hh : max 0 (M_var_any (Fin.snoc u 1)-T) ≤ max 0 (M_var_any u-T)+1/((n:ℝ)+1) := by
      refine max_le (by have := le_max_left (0:ℝ) (M_var_any u-T);positivity) ?_
      change M_var_any (Fin.snoc u 1)-M_var_any u ≤ _ at hstep
      linarith [le_max_right (0:ℝ) (M_var_any u-T)]
    rw [he] at hp
    rw [← hs] at ih
    refine hp.trans ?_
    rw [Nat.cast_succ]
    have hz := mul_le_mul_of_nonneg_left hh (qThresh_nonneg T b)
    simp only [div_eq_mul_inv] at *
    linarith only [hz,ih]

lemma class_threshold (n h : ℕ) {T b : ℝ} (ht : Mk_val n ≤ T) (hb : 0 < b)
    (hb1 : b ≤ 1) :
    twoClassM b n h-T ≤ exp T*((h:ℝ)*exp (-T/b)) := by
  have h := (le_max_right _ _).trans (repeated_threshold n h ht hb hb1)
  refine h.trans ((div_le_self (mul_nonneg (Nat.cast_nonneg _) (qThresh_nonneg _ _))
    (by linarith [Nat.cast_nonneg (α:=ℝ) n])).trans_eq ?_)
  rw [qThresh,ite_eq_left hb,mul_left_comm (exp T),← exp_add]
  congr 2;ring

def weakWeight (T q : ℝ) (h : ℕ) := T/log ((h:ℝ)/q)

lemma weak_scale {T q : ℝ} (ht : 0 < T) (hq : 0 < q) :
    Tendsto (weakWeight T q) atTop (𝓝 0) ∧
    ∀ᶠ h : ℕ in atTop,0 < weakWeight T q h ∧
      (h:ℝ)*exp (-T/weakWeight T q h) = q := by
  have hh := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const hq)
  refine ⟨tendsto_const_nhds.div_atTop hh,?_⟩
  filter_upwards [hh.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with h hl hn
  change 0 < log ((h:ℝ)/q) at hl
  unfold weakWeight
  refine ⟨by positivity,?_⟩
  have h₁ : 0 < (h:ℝ) := by positivity
  rw [neg_div,div_div_cancel₀ ht.ne',Real.exp_neg,Real.exp_log (div_pos h₁ hq)]
  field_simp

lemma weak_decay {T q s : ℝ} (ht : 0 < T) (hq : 0 < q) (hs : T < s) :
    Tendsto (fun h : ℕ => (h:ℝ)*exp (-s/weakWeight T q h)) atTop (𝓝 0) := by
  have hh := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const hq)
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hh.atTop_mul_const (div_pos (sub_pos.mpr hs) ht))
  have h' := h.const_mul q
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [(weak_scale ht hq).2] with k hk
  change q*exp (-(log ((k:ℝ)/q)*((s-T)/T))) = _
  conv_lhs => lhs;rw [← hk.2]
  rw [mul_assoc,← exp_add]
  congr 2
  unfold weakWeight
  have hT : 0 < log ((k:ℝ)/q) := by
    by_contra! hx
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos ht.le hx)) hk.1
  field_simp;ring

end
end MaynardTaoAnalytic.Relative

