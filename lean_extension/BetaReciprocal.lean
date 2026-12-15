module

public import BetaWeight

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The reciprocal integral with the corrected affine arrival term.
A positive lower endpoint is all that is required at each cutoff. -/
variable {a b s v : ℝ}

lemma small_tangent (hs : 0 ≤ s) (hv : v ∈ Icc (0:ℝ) 1) :
    base s*small s v ≤ tangent s v := by
  have hp : 0 < v*base s+(1-v)*(17/2) := lt_of_lt_of_le (by norm_num) (small_den hs hv)
  rw [small,tangent,← mul_div_assoc,div_le_iff₀ hp]
  linarith only [mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr hv.2)) (sq_nonneg (base s-17/2))]

lemma small_low (hs : 0 ≤ s) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ v in a..b,small s v) ≤ 1 := by
  refine (intervalIntegral.integral_mono_on hab (small_int hs ha.le hb hab)
    (intervalIntegrable_const (c:=(1:ℝ))) ?_).trans ?_
  · intro v hv
    have hd := small_den hs (Icc_subset_Icc ha.le hb hv)
    exact (div_le_one (by linarith : 0 < v*base s+(1-v)*(17/2))).mpr (by linarith only [hd])
  rw [intervalIntegral.integral_const,smul_eq_mul]
  linarith

lemma small_high (hs : 0 ≤ s) (ha : 0 < a) (hb : a ≤ 1) :
    base s*(∫ v in a..1,small s v) ≤ 3+(3/17)*(base s-17/2) := by
  have hl := small_int hs (a:=0) le_rfl le_rfl zero_le_one
  have hr := small_int hs (a:=0) le_rfl hb ha.le
  have ht : 0 ≤ ∫ v in (0:ℝ)..a,small s v := by
    refine intervalIntegral.integral_nonneg ha.le (fun v hv => ?_)
    have hd := small_den hs (Icc_subset_Icc le_rfl hb hv)
    exact div_nonneg (by norm_num) (by linarith only [hd])
  have hc : (∫ v in a..1,small s v) ≤ ∫ v in (0:ℝ)..1,small s v := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hr (small_int hs ha.le le_rfl hb)]
    linarith
  refine (mul_le_mul_of_nonneg_left hc (by unfold base; positivity)).trans ?_
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on zero_le_one (hl.const_mul _)
    ((show Continuous (tangent s) by unfold tangent;fun_prop).intervalIntegrable _ _)
    (fun _ hv => small_tangent hs hv)).trans_eq ?_
  have ht' : tangent s = fun v => 3+((3*(base s-17/2))/(17/2))*(1-v) := by
    ext v;unfold tangent;ring
  have hb : IntervalIntegrable (fun v : ℝ => ((3*(base s-17/2))/(17/2))*(1-v))
      volume 0 1 := (by fun_prop : Continuous (fun v : ℝ => ((3*(base s-17/2))/(17/2))*(1-v))).intervalIntegrable _ _
  rw [ht',intervalIntegral.integral_add intervalIntegrable_const hb,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id'.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,integral_id]
  ring

lemma root_exists (ha : 0 < a) (hle : a ≤ cut) :
    ∃ v : ℝ,0 < v ∧ v ≤ 1 ∧ cut*v^3=a := by
  have h := cut_pos
  have hx := div_pos ha h
  refine ⟨(a/cut)^((↑(3:ℕ):ℝ)⁻¹),by positivity,?_,?_⟩
  · exact Real.rpow_le_one hx.le ((div_le_one h).mpr hle) (by positivity)
  rw [Real.rpow_inv_natCast_pow hx.le (by decide : (3:ℕ) ≠ 0),mul_div_cancel₀ _ h.ne']

lemma lower_part (ha : 0 < a) (has : a ≤ s) (hs : s ≤ cut) :
    (∫ x in a..s,row s x) ≤ 1 := by
  obtain ⟨v,hv,_,he⟩ := root_exists ha (has.trans hs)
  obtain ⟨u,hu,hu',he'⟩ := root_exists (ha.trans_le has) hs
  have h : v ≤ u := by
    have hh : v^3 ≤ u^3 := le_of_mul_le_mul_left (by rw [he,he'];exact has) cut_pos
    exact le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) hu.le hh
  have hl := small_substitution (ha.le.trans has) hv hu' h
  rw [he,he'] at hl
  exact hl.trans_le (small_low (ha.le.trans has) hv h hu')

lemma upper_part (hs : cut ≤ s) :
    base s*(∫ x in cut..s,row s x) = log s+11/2 := by
  have h := cut_pos
  have ht : 0 < s := h.trans_le hs
  have hv : (0:ℝ) ∉ uIcc cut s := by
    rw [uIcc_of_le hs]
    exact fun hx => h.not_ge hx.1
  have he : (∫ x in cut..s,base s*row s x) = ∫ x in cut..s,1/x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    intro x hx
    have hp := h.trans_le hx.1
    have hh : (cut/x)^((1:ℝ)/3) ≤ 1 :=
      Real.rpow_le_one (by positivity) ((div_le_one hp).mpr hx.1) (by norm_num)
    have hb : 0 < base s := by unfold base;positivity
    change base s*row s x=1/x
    rw [row,price,extra,max_eq_left hh,sub_self,mul_zero,add_zero]
    field_simp
  rw [← intervalIntegral.integral_const_mul,he,integral_one_div hv,
      Real.log_div ht.ne' h.ne',cut,Real.log_exp]
  ring

lemma both_parts (ha : 0 < a) (hle : a ≤ cut) (hs : cut ≤ s) :
    (∫ x in a..s,row s x) ≤ 1 := by
  have hb := cut_pos
  have ht := hb.trans_le hs
  obtain ⟨v,hv,hu,he⟩ := root_exists ha hle
  have hl := small_substitution (b:=1) ht.le hv le_rfl hu
  rw [he,one_pow,mul_one] at hl
  apply le_of_mul_le_mul_left _ (show 0 < base s by unfold base;positivity)
  rw [←intervalIntegral.integral_add_adjacent_intervals (row_int ht.le ha hb)
    (row_int ht.le hb ht),mul_add,upper_part hs,hl,mul_one]
  have h₁ := small_high ht.le hv hu
  unfold base at h₁ ⊢
  linarith only [h₁,Real.log_le_sub_one_of_pos ht]

theorem reciprocal_budget (ha : 0 < a) (has : a ≤ s) :
    (∫ x in a..s,row s x) ≤ 1 := by
  rcases le_total s cut with h | h
  · exact lower_part ha has h
  rcases le_total a cut with h₁ | h₁
  · exact both_parts ha h₁ h
  have hb := cut_pos
  have hs := ha.trans_le has
  have hl := both_parts hb le_rfl h
  rw [←intervalIntegral.integral_add_adjacent_intervals (row_int hs.le hb ha)
    (row_int hs.le ha hs)] at hl
  have ht : 0 ≤ ∫ x in cut..a,row s x := intervalIntegral.integral_nonneg h₁
    (fun _ hx => (row_pos hs.le (hb.trans_le hx.1)).le)
  linarith only [hl,ht]

end
end XorOpenProblems.Coefficient
