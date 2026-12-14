module

public import MaynardTaoAnalytic.EnergyScale

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform error for general fixed bounds on the weights. -/

open Topology
variable {a B : ℝ}

def energyConstant (a B : ℝ) :=
  (64/(a/B)^2) * (1/B + 12800000/(a/B))

theorem energy_marginal_rate (ha : 0 < a) (hB : 0 < B) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ B) →
    ∀ {t},root u t → ∀ f : L2Simplex (n+1), ‖f‖ = 1 →
      let Q := ⟪f,A_u u f⟫
      let ε := M_var u-Q
      ε ≤ 1 → 0 < Q ∧
        (∑ i,|u i*J_func i f/Q-target u t i|)^2 ≤ energyConstant a B*(remainder (sizeLog n)+ε) := by
  let b := a/B
  have hb : 0 < b := div_pos ha hB
  filter_upwards [range_eventually hb (eventually_ge_atTop (256:ℝ)),
    range_eventually hb (eventually_ge_atTop (2+2/B)),energy_box hb,
    sizeLog_top.eventually (eventually_ge_atTop 2)] with n ht ht' he hL
  intro u hl hu t hr f hf Q ε hd
  let v := B⁻¹ • u
  let s := t/B
  obtain ⟨hlo,hup⟩ := scaled_interval hB hl hu
  have hroot := scaled_root hB hr
  have hs : 256 ≤ s := ht hlo hup hroot
  have hs' : 2+2/B ≤ s := ht' hlo hup hroot
  have hq : ⟪f,A_u v f⟫ = Q/B := scaled_energy B u f
  have hm : M_var v = M_var u/B := by
    unfold v;rw [M_var_smul (inv_pos.mpr hB).le,inv_mul_eq_div]
  have hdef : M_var v - ⟪f,A_u v f⟫ = ε/B := by rw [hm,hq,← sub_div]
  have hh : s/2 ≤ ⟪f,A_u v f⟫ := by
    have hlow : s-exp (-s/4) ≤ M_var v :=
      (implicit_two_sided (fun i => hb.trans_le (hlo i)) hup hs hroot).1
    have he' := exp_le_one_iff.mpr (show -s/4 ≤ 0 by linarith)
    have he₁ := div_le_div_of_nonneg_right hd hB.le
    rw [show (2:ℝ)/B = 2*(1/B) by ring] at hs'
    linarith
  have hpos : 0 < Q := by
    have h' : 0 < Q/B := by linarith
    simpa using (lt_div_iff₀ hB).mp h'
  refine ⟨hpos,?_⟩
  have hsum : (∑ i,|u i * J_func i f/Q - target u t i|) =
      ∑ i,|v i * J_func i f/⟪f,A_u v f⟫ - target v s i| := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hq,show target v s i = _ from target_scale hB u t i]
    unfold v
    rw [Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,div_mul_eq_mul_div,div_div_div_cancel_right₀ hB.ne']
  rw [hsum]
  have h := energy_marginal_bound hb hlo hup hs hroot hf hh
  change (∑ i,|v i * J_func i f/⟪f,A_u v f⟫ - target v s i|)^2 ≤
    64/b^2*(M_var v - ⟪f,A_u v f⟫ + energyError s) at h
  rw [hdef] at h
  have hnn : 0 ≤ ε := by
    have h₀ := inner_A_u_le_M_var u f
    rw [hf,one_pow,mul_one] at h₀
    exact sub_nonneg.mpr h₀
  have hr' : 0 ≤ remainder (sizeLog n) :=
    div_nonneg (log_nonneg (by linarith)) (by linarith)
  refine h.trans ?_
  change 64/b^2 * (ε/B+energyError s) ≤ 64/b^2 * (1/B + 12800000/b) * _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu' : energyError s ≤ (12800000/b)*remainder (sizeLog n) := he hlo hup hroot
  rw [div_eq_mul_inv ε,one_div]
  linarith [mul_nonneg (inv_nonneg.mpr hB.le) hr',
    mul_nonneg (show 0 ≤ 12800000/b by positivity) hnn]

end
end MaynardTaoAnalytic.Rates
