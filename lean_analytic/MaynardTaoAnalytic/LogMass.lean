module

public import MaynardTaoAnalytic.WeightedRadius

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Radius lower and slack upper bounds for lists of arbitrary length.
The lower estimate retains Euler's constant. -/
open Finset
variable {n h : ℕ} {u : Fin n → ℝ} {b : Fin h → ℝ} {a H T : ℝ}

lemma mass_lower (hu : ∀ i,0 < u i) (huH : ∀ i,u i ≤ H)
    (ht : 1 ≤ sumAt T u) : T-eulerMascheroniConstant*H ≤ M_var_any u := by
  cases n with
  | zero => norm_num [sumAt] at ht
  | succ n => exact Radial.radius_from_mass hu huH ht

lemma mass_upper (hu : ∀ i,0 < u i) (huH : ∀ i,u i ≤ H)
    (hH : 0 < H) (ht : 2*H ≤ T) (hs : sumAt T u ≤ 100) :
    M_var_any u ≤ T+9*H := by
  cases n with
  | zero => change 0 ≤ T+9*H;linarith
  | succ n =>
    let v := H⁻¹ • u
    have hv : ∀ i,0 < v i := fun i => mul_pos (inv_pos.mpr hH) (hu i)
    have hv' (i) : v i ≤ 1 := by
      simp only [v,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div]
      exact (div_le_one hH).mpr (huH i)
    have hh : 2 ≤ T/H := (le_div_iff₀ hH).mpr ht
    have hq : (∑ i,weightMass (T/H+1) (v i)) ≤ 100 := by
      refine le_trans (sum_le_sum (fun i _ =>
        weightMass_antitone (le_add_of_nonneg_right zero_le_one) (v i))) ?_
      unfold sumAt at hs
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hs
      intro i _
      rw [weightMass,ite_eq_left (hv i)]
      congr 1
      simp only [v,Pi.smul_apply,smul_eq_mul]
      field_simp
    have hl : M_var v ≤ T/H+9 := by
      apply M_var_le_of_bound (fun i => (hv i).le) (by linarith)
      intro f
      exact (slack_upper hh (fun i => (hv i).le) hv' hq f).trans
        (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg (slackMass_nonneg _) (by norm_num))) (by linarith))
    change M_var_any (H⁻¹ • u) ≤ T/H+9 at hl
    rw [M_var_any_smul (inv_pos.mpr hH).le,inv_mul_eq_div,div_le_iff₀ hH,add_mul,
      div_mul_cancel₀ _ hH.ne'] at hl
    exact hl

lemma mass_split (n : ℕ) (b : Fin h → ℝ) (t : ℝ) :
    sumAt t (Append.list n b) = n*exp (-t)+sumAt t b := by
  rw [sumAt,Append.list,Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,div_one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,sumAt]

theorem large_mass_lower (n : ℕ) (hb : ∀ i,0 < b i)
    (hlo : ∀ i,a ≤ b i) (hhi : ∀ i,b i ≤ H) (hH : 1 ≤ H) (hQ : 1 ≤ Q n b) :
    a*log (Q n b)-eulerMascheroniConstant*H ≤ extra n b := by
  let T := Mk_val n + a*log (Q n b)
  have hp : 0 < Q n b := zero_lt_one.trans_le hQ
  have hu : 1 ≤ sumAt T (Append.list n b) := by
    rw [mass_split]
    apply le_add_of_nonneg_of_le (by positivity)
    have he := @div_self ℝ _ (Q n b) hp.ne'
    conv_lhs => rw [← he]
    conv_lhs => lhs;unfold Q
    rw [sum_div,sumAt]
    apply sum_le_sum
    intro i _
    conv_lhs => rhs;rw [← Real.exp_log hp]
    rw [← Real.exp_sub,exp_le_exp]
    unfold T
    have h := mul_le_mul_of_nonneg_right (hlo i) (log_nonneg hQ)
    have hi := hb i
    field_simp;linarith
  have h := mass_lower (list_pos n hb) (list_le n hH hhi) hu
  unfold extra Append.total T at *
  linarith

lemma shifted_append_le (hn : 1 ≤ n) (hb : ∀ i,0 < b i)
    (hhi : ∀ i,b i ≤ H) (hH : 1 ≤ H) (hm : 2*H ≤ Mk_val n) :
    extra n b ≤ H*log (1+Q n b)+9*H := by
  let t := log (1+Q n b)
  have hQ := Q_nonneg n b
  have ht : 0 ≤ t := log_nonneg (by linarith)
  have hH0 : 0 < H := by linarith
  let T := Mk_val n + H*t
  have hT : Mk_val n ≤ T := le_add_of_nonneg_right (mul_nonneg hH0.le ht)
  have hu : sumAt T b ≤ 1 := by
    have h₁ : sumAt T b ≤ Q n b/exp t := by
      rw [sumAt];conv_rhs => lhs;unfold Q
      rw [sum_div]
      refine sum_le_sum fun i _ => ?_
      rw [← Real.exp_sub,exp_le_exp]
      have h := mul_le_mul_of_nonneg_right (hhi i) ht
      have hi := hb i
      unfold T;field_simp;linarith
    exact h₁.trans ((div_le_one (exp_pos _)).mpr (by unfold t;rw [exp_log (by positivity)];linarith))
  have hv : sumAt T (Append.list n b) ≤ 100 := by
    rw [mass_split]
    have h := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hT))
      (Nat.cast_nonneg n)).trans (units_mass hn)
    linarith
  have h := mass_upper (list_pos n hb) (list_le n hH hhi) hH0 (hm.trans hT) hv
  change M_var_any (Append.list n b) - Mk_val n ≤ H*t+9*H
  unfold T at h;linarith

end
end MaynardTaoAnalytic.Relative

