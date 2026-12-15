module

public import PeriodBounds

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Tail majorants for the independent sampling on Re z = 3 with
half-integral Fourier frequencies. The signs of the translated terms
are irrelevant to these bounds. -/

lemma shift_coefficient {ρ : ℝ} (h : ρ ≤ 1/2) :
    4*exp (2*ρ)+256*exp (4*ρ) ≤ 2048 := by
  have ht := (Real.exp_monotone (show 2*ρ ≤ 1 by linarith)).trans Real.exp_one_lt_d9.le
  have hs : exp (4*ρ) ≤ (2.72:ℝ)^2 := by
    rw [show 4*ρ = 2*ρ+2*ρ by ring,exp_add,←sq]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith) _
  linarith only [ht,hs]

lemma shift_tail {ρ : ℝ} (h : ρ ≤ 1/2) :
    (4*exp (2*ρ)+256*exp (4*ρ))/(exp 256-1) < 1/(10:ℝ)^100 := by
  have hd := exp_256
  norm_num at hd
  rw [div_lt_div_iff₀ (by linarith : 0 < exp 256-1) (by positivity)]
  linarith only [hd,shift_coefficient h]

lemma shift_factor {t : ℝ} (ht : 192 ≤ t) :
    (9+t^2)*√(9+t^2) ≤ exp (t/8) := by
  have hp : 0 < t := by linarith
  have h₁ : 9+t^2 ≤ (2*t)^2 := by nlinarith
  have h₂ := (Real.sqrt_le_iff.mpr ⟨by positivity,h₁⟩)
  refine (mul_le_mul h₁ h₂ (sqrt_nonneg _) (sq_nonneg _)).trans ?_
  rw [←pow_succ,←Real.log_le_iff_le_exp (by positivity),log_pow,
    Real.log_mul (by norm_num) hp.ne']
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < t/128)
  rw [Real.log_div hp.ne' (by norm_num),show (128:ℝ) = 2^7 by norm_num,Real.log_pow] at h
  norm_num at h ⊢
  linarith only [h,ht,Real.log_two_lt_d9]

lemma shift_term {ρ : ℝ} (h : ρ ≤ 1/2) (k : ℕ) :
    let t := π*(8192+1/2+k)/128
    (9+t^2)*√(9+t^2)*exp (3*ρ+3-π*t/2) ≤ exp (-259)*(exp (-(33/1024)))^k := by
  intro t
  have hπ := Real.pi_gt_three
  have ht : 192+3*k/128 ≤ t := by
    unfold t
    nlinarith only [hπ,Nat.cast_nonneg (α:=ℝ) k,
      mul_le_mul_of_nonneg_right hπ.le (Nat.cast_nonneg (α:=ℝ) k)]
  have hp : 192 ≤ t := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  refine (mul_le_mul_of_nonneg_right (shift_factor hp) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,←exp_add,←exp_add]
  have hq := mul_le_mul_of_nonneg_right hπ.le (show 0 ≤ t by linarith only [hp])
  exact exp_monotone (by linarith only [ht,h,hq])

lemma shift_series :
    1/128 * (∑' k : ℕ,exp (-259)*(exp (-(33/1024)))^k) < 1/(10:ℝ)^100 := by
  have h : exp (-259) = exp 2 * exp (-261) := by rw [← exp_add];norm_num
  rw [h]
  simp_rw [mul_assoc (exp 2),tsum_mul_left]
  rw [mul_left_comm]
  have hu : exp 2 ≤ 9 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add,←sq]
    nlinarith only [Real.exp_one_lt_d9,exp_pos 1]
  have he := mul_lt_mul_of_pos_left fourier_tail (exp_pos 2)
  rw [tsum_mul_left] at he
  refine he.trans_le ?_
  linarith only [hu]

end
end XorOpenProblems.Coefficient
