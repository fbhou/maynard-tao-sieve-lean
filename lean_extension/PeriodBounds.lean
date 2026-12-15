module

public import BetaMoment

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Periodization of the lower trial uses period 256. This file
verifies the tail majorants, separate from the finite Fourier sum. -/

lemma half_bound : exp (1/2) < 165/100 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=7) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

lemma alias_coefficient {ρ : ℝ} (h : ρ ≤ 1/2) :
    exp ρ+27*exp (3*ρ) ≤ 128 := by
  have h₁ := (Real.exp_monotone h).trans half_bound.le
  have h₂ : exp (3*ρ) ≤ exp (1/2) * exp 1 := by
    rw [←exp_add]
    exact exp_monotone (by linarith)
  have h₃ := h₂.trans (mul_le_mul half_bound.le Real.exp_one_lt_d9.le
    (exp_pos _).le (by norm_num))
  linarith only [h₁,h₃]

lemma exp_256 : (2700:ℝ)^32 < exp 256 := by
  have h₀ : (27/10:ℝ) < exp 1 := by linarith only [Real.exp_one_gt_d9]
  have h₁ : 2700 < exp 8 := by
    have hx := pow_lt_pow_left₀ h₀ (by norm_num) (by decide : (8:ℕ) ≠ 0)
    rw [←exp_nat_mul] at hx
    norm_num at hx
    linarith only [hx]
  have h₂ := pow_lt_pow_left₀ h₁ (by norm_num) (by decide : (32:ℕ) ≠ 0)
  rw [←exp_nat_mul] at h₂
  norm_num at h₂ ⊢
  exact h₂

lemma alias_tail {ρ : ℝ} (h : ρ ≤ 1/2) :
    (exp ρ+27*exp (3*ρ))/(exp 256-1) < 1/(10:ℝ)^106 := by
  have hd := exp_256
  norm_num at hd
  rw [div_lt_div_iff₀ (by linarith : 0 < exp 256-1) (by positivity)]
  linarith only [hd,alias_coefficient h]

lemma aliases {ρ : ℝ} (h : ρ ≤ 1/2) :
    (∑' k : ℕ,(exp ρ+27*exp (3*ρ))*exp (-256*((k:ℝ)+1))) < 1/(10:ℝ)^106 := by
  have hr := Real.exp_lt_one_iff.mpr (by norm_num : (-256:ℝ)<0)
  have ht := (hasSum_geometric_of_lt_one (exp_pos (-256)).le hr).mul_left
    ((exp ρ+27*exp (3*ρ))*exp (-256))
  refine lt_of_eq_of_lt ?_ (alias_tail h)
  refine Eq.trans ?_ (ht.tsum_eq.trans ?_)
  · apply tsum_congr
    intro k
    rw [← Real.exp_nat_mul, mul_assoc,←exp_add]
    congr 2
    ring
  have he := exp_pos 256
  have hh := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<256))
  rw [exp_neg]
  field_simp

lemma fourier_factor {t : ℝ} (ht : 192 ≤ t) :
    4+t^2 ≤ exp (t/8) := by
  have hp : 0 < t := by linarith
  refine le_trans (b:=2*t^2) (by nlinarith) ?_
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_mul (by norm_num) (by positivity),log_pow]
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < t/128)
  rw [Real.log_div hp.ne' (by norm_num),show (128:ℝ) = 2^7 by norm_num,Real.log_pow] at h
  norm_num at h ⊢
  linarith only [h,ht,Real.log_two_lt_d9]

lemma fourier_term {ρ : ℝ} (h : ρ ≤ 1/2) (k : ℕ) :
    let t := π*(8193+k)/128
    (4+t^2)*exp (2*ρ+2-π*t/2) ≤ exp (-261)*(exp (-(33/1024)))^k := by
  intro t
  have hπ := Real.pi_gt_three
  have ht : 192+3*k/128 ≤ t := by
    unfold t
    nlinarith only [hπ,Nat.cast_nonneg (α:=ℝ) k,
      mul_le_mul_of_nonneg_right hπ.le (Nat.cast_nonneg (α:=ℝ) k)]
  have hp : 192 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine (mul_le_mul_of_nonneg_right (fourier_factor hp) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,←exp_add,←exp_add]
  have hq := mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ t by linarith only [hp])
  exact exp_monotone (by linarith only [ht,h,hq])

lemma fourier_tail :
    1/128 * (∑' k : ℕ,exp (-261)*(exp (-(33/1024)))^k) < 1/(10:ℝ)^106 := by
  let r : ℝ := exp (-(33/1024))
  have h₀ : r ≤ 1024/1057 := by
    unfold r
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [add_one_le_exp (33/1024)]
  have h₁ := (hasSum_geometric_of_lt_one (exp_pos _).le (show r<1 by linarith)).mul_left (exp (-261))
  have h₂ : (2700:ℝ)^32 < exp 261 := exp_256.trans_le (exp_monotone (by norm_num))
  rw [h₁.tsum_eq,exp_neg]
  change 1/128 * ((exp 261)⁻¹ * (1-r)⁻¹) < _
  have h₃ : 0 < 1-r := by linarith
  have h₄ := exp_pos 261
  have hx := mul_lt_mul_of_pos_right h₂ h₃
  norm_num at h₂ hx
  field_simp
  linarith only [hx,h₀,h₂]

end
end XorOpenProblems.Coefficient
