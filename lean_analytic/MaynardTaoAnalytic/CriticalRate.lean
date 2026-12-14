module

public import MaynardTaoAnalytic.ImplicitRate

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Quantitative critical transition including integer rounding.
The implicit root in shifted log coordinates is stable under flooring
the appended multiplicity. -/
open Topology Asymptotics Finset

private lemma root_drift {b D d z y : ℝ} (hb : 0 < b) (hd : 0 ≤ d) (hd' : d ≤ D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    (hy : transitionMass b d y = exp (-sieveConstant)) :
    sieveConstant ≤ y ∧ y ≤ z ∧ z-y ≤ (D-d) * exp (z-z/b) := by
  unfold transitionMass at *
  have hlow : sieveConstant ≤ y := by
    have h : exp (-y) ≤ exp (-sieveConstant) := by linarith [mul_nonneg hd (exp_pos (-y/b)).le]
    linarith [exp_le_exp.mp h]
  have hle : y ≤ z := by
    by_contra! h
    have he := exp_lt_exp.mpr (neg_lt_neg h)
    have hb' := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h.le) hb.le)
    linarith [mul_le_mul hd' hb' (exp_pos _).le (hd.trans hd')]
  have h₁ := exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hle) hb.le)
  have h₂ : exp (-z)*exp (z-y) = exp (-y) := by rw [← exp_add];ring_nf
  refine ⟨hlow,hle,?_⟩
  apply le_of_mul_le_mul_left _ (exp_pos (-z))
  rw [mul_left_comm,← exp_add,show -z+(z-z/b) = -z/b by ring]
  linarith [mul_le_mul_of_nonneg_left h₁ hd,
    mul_le_mul_of_nonneg_left (add_one_le_exp (z-y)) (exp_pos (-z)).le]

def criticalCount (b D : ℝ) (n : ℕ) := ⌊D*(n:ℝ)^b⁻¹⌋₊

lemma root_rounding {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant))
    {n : ℕ} (hn : 0 < n) :
    ∃ τ, log n + sieveConstant ≤ τ ∧ τ ≤ log n + z ∧ log n + z - τ ≤ exp (z-z/b)/n ∧
      (∑ i, exp (-τ/(Fin.append (ones n)
        (fun _ : Fin (criticalCount b D n) => b) i))) = exp (-sieveConstant) := by
  let h := criticalCount b D n
  let N := (n:ℝ)^b⁻¹
  let d := (h:ℝ)/N
  have hn0 : 0 < (n:ℝ) := by positivity
  have hN : 0 < N := by unfold N; positivity
  have hN' : (n:ℝ) ≤ N := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast hn) (one_le_inv₀ hb |>.mpr hb1)
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) hN.le
  have hd' : d ≤ D := (div_le_iff₀ hN).mpr (Nat.floor_le (show 0 ≤ D*N by positivity))
  obtain ⟨y,hy⟩ : ∃ y, transitionMass b d y = exp (-sieveConstant) := by
    rcases hd.eq_or_lt with h|h
    · exact ⟨sieveConstant,by rw [transitionMass,← h,zero_mul,add_zero]⟩
    · exact (critical_root_exists_unique hb h sieveConstant).exists
  obtain ⟨h₁,h₂,h₃⟩ := root_drift hb hd hd' hz hy
  refine ⟨log n+y,by linarith,by linarith,?_,?_⟩
  · have h₄ : D-d ≤ 1/(n:ℝ) := by
      refine le_trans ?_ (one_div_le_one_div_of_le hn0 hN')
      apply le_of_mul_le_mul_right _ hN
      rw [sub_mul,one_div_mul_cancel hN.ne',show d*N = h by unfold d;field_simp]
      linarith [show D*N < h+1 from Nat.lt_floor_add_one _]
    have hx := mul_le_mul_of_nonneg_right h₄ (exp_pos (z-z/b)).le
    rw [one_div,inv_mul_eq_div] at hx;linarith
  rw [Fin.sum_univ_add]
  simp only [ones,Fin.append_left,Fin.append_right,div_one,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have e₁ : exp (-(log n+y)) = exp (-y)/n := by
    rw [show -(log n+y) = -y-log n by ring,exp_sub,exp_log hn0]
  have e₂ : exp (-(log n+y)/b) = exp (-y/b)/N := by
    rw [show -(log n+y)/b = -y/b-log n*b⁻¹ by ring,exp_sub]
    unfold N;rw [rpow_def_of_pos hn0]
  rw [e₁,e₂,mul_div_cancel₀ _ hn0.ne']
  unfold transitionMass d at hy
  change exp (-y)+(h:ℝ)*(exp (-y/b)/N) = _
  rw [← hy];ring

theorem critical_location_rate {b D z : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hD : 0 < D)
    (hz : transitionMass b D z = exp (-sieveConstant)) :
    (fun n : ℕ => twoClassM b n (criticalCount b D n) - log n - z) =O[atTop]
      (fun n : ℕ => log (log n)/log n) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 uniform_absolute_rate
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine IsBigO.of_bound (2816024 + exp (z-z/b)) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_ge_atTop (10^6:ℝ)),
    ht.eventually (eventually_ge_atTop (A-sieveConstant)),ht.eventually (eventually_ge_atTop z)]
    with n hn0 hL hn hz'
  simp only [Function.comp_apply] at hL hn hz'
  obtain ⟨τ,h₁,h₂,h₃,h₄⟩ := root_rounding hb hb1 hD hz hn0
  have ht0 : 0 < log n := by linarith
  have hlog := (log_small hL).1
  have hcomp := remainder_compare hlog ht0 (show log n/2 ≤ τ by
    linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds]) (by linarith)
  let u := Fin.append (ones n) (fun _ : Fin (criticalCount b D n) => b)
  have hpos (i) : 0 < u i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [u,ones,hb]
  have hu (i) : u i ≤ 1 := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [u,ones,hb1]
  have he : |twoClassM b n (criticalCount b D n) - τ| ≤ 704006 * remainder τ :=
    hA τ (by linarith) _ u hpos hu h₄
  have hc : 1/(n:ℝ) ≤ remainder (log n) :=
    div_le_div₀ (by linarith) hlog ht0 (log_le_self (Nat.cast_nonneg _))
  have h₅ := mul_le_mul_of_nonneg_left hc (exp_pos (z-z/b)).le
  rw [← mul_div_assoc,mul_one] at h₅
  rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ log (log n)/log n by
    exact div_nonneg (by linarith) ht0.le)]
  change |twoClassM b n (criticalCount b D n) - log n - z| ≤ _ * remainder (log n)
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp he).1,(abs_le.mp he).2,exp_pos (z-z/b),
    div_nonneg (exp_pos (z-z/b)).le (Nat.cast_nonneg n)]

end
end MaynardTaoAnalytic.Rates
