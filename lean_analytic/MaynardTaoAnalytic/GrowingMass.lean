module

public import MaynardTaoAnalytic.LightLog

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reducing the total exponential mass by adding a common constant
to the reciprocal weights. This works regardless of the list length. -/
open Finset Topology
variable {n h : ℕ} {b : Fin h → ℝ} {H a q : ℝ}

lemma reduce_mass (hm : 0 < Mk_val n) (hb : ∀ i,0 < b i)
    (hq : 0 < q) (hl : q ≤ Q n b) :
    ∃ v : Fin h → ℝ, (∀ i,0 < v i) ∧ (∀ i,v i ≤ b i) ∧ Q n v = q := by
  let t := log (Q n b/q)
  have hh := hq.trans_le hl
  have ht : 0 ≤ t := log_nonneg ((one_le_div hq).mpr hl)
  let v := fun i => Mk_val n/(Mk_val n/b i+t)
  have hp (i) := add_pos_of_pos_of_nonneg (div_pos hm (hb i)) ht
  refine ⟨v,fun i => div_pos hm (hp i),fun i => ?_,?_⟩
  · unfold v
    exact (div_le_div_of_nonneg_left hm.le (div_pos hm (hb i))
      (le_add_of_nonneg_right ht)).trans_eq (by field_simp)
  have he (i) : exp (-Mk_val n/v i) = exp (-Mk_val n/b i)/exp t := by
    rw [← exp_sub];congr 1
    unfold v
    have hi := hb i
    field_simp;ring
  unfold Q
  simp only [he]
  rw [← sum_div]
  change Q n b/exp t = q
  unfold t;rw [exp_log (div_pos hh hq)];field_simp

lemma extra_mono {v : Fin h → ℝ} (n : ℕ) (hv : ∀ i,0 < v i) (hb : ∀ i,v i ≤ b i) :
    extra n v ≤ extra n b := by
  unfold extra Append.total
  exact sub_le_sub (M_var_any_mono (Append.list_nonneg n (fun i => (hv i).le))
    (show ∀ i,Append.list n v i ≤ Append.list n b i from fun i => by
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [Append.list,hb])) le_rfl

theorem medium_mass (H A : ℝ) :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → (h:ℝ) ≤ (n:ℝ)^A →
      min (Q n b) (smallTail n) / 6 ≤ extra n b := by
  filter_upwards [relative_lower H A (1/2) (by norm_num),
    Mk_val_tendsto_atTop.eventually (eventually_gt_atTop 0),
    log_grows.eventually (eventually_gt_atTop 0)] with n h₁ hm hn k b hb hb' hk
  have hs : 0 < smallTail n := by change 0 < log n at hn;unfold smallTail;positivity
  by_cases hh : 0 < Q n b
  · let q := min (Q n b) (smallTail n)
    have hq : 0 < q := lt_min hh hs
    obtain ⟨v,hv,hv',he⟩ := reduce_mass hm hb hq (min_le_left _ _)
    have hc := h₁ v hv (fun i => (hv' i).trans (hb' i)) hk (he.le.trans (min_le_right _ _))
    rw [he] at hc
    refine le_trans ?_ (hc.trans (extra_mono n hv hv'))
    change q/6 ≤ _
    linarith [mul_le_mul_of_nonneg_right constant_third hq.le]
  exact (div_nonpos_of_nonpos_of_nonneg ((min_le_left _ _).trans (le_of_not_gt hh))
    (by norm_num)).trans (extra_nonneg n hb)

lemma count_bound (ha : 0 < a) (hM : Mk_val n ≤ log n + 1)
    (hn : 0 < n) (hL : 2*H+1 ≤ log n) (hb : ∀ i,a ≤ b i)
    (hQ : Q n b ≤ exp (2*H/a)) : (h:ℝ) ≤ (n:ℝ)^(2/a) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hx : (h:ℝ)*exp (-Mk_val n/a) ≤ Q n b := by
    rw [show (h:ℝ)*exp (-Mk_val n/a) = ∑ _i : Fin h,exp (-Mk_val n/a) by
      simp [nsmul_eq_mul]]
    refine sum_le_sum fun i _ => exp_le_exp.mpr ?_
    rw [neg_div,neg_div];exact neg_le_neg (div_le_div_of_nonneg_left (Mk_val_nonneg _) ha (hb i))
  have he := (le_div_iff₀ (exp_pos _)).mpr (hx.trans hQ)
  rw [← exp_sub] at he
  rw [Real.rpow_def_of_pos hn']
  refine he.trans (exp_le_exp.mpr ?_)
  field_simp;linarith

end
end MaynardTaoAnalytic.Relative

