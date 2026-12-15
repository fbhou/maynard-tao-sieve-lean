module

public import BetaMoment

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A rational separation for the square-root observable. The two
exponential supports are taken at q=221/1000. -/

lemma half_exp : 895386/1000000 ≤ exp (-(221/2000)) := by
  have h := Real.exp_bound (x:=-(221/2000)) (by norm_num) (n:=7) (by norm_num)
  have hl := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl
  linarith only [hl]

lemma full_exp : 801716/1000000 ≤ exp (-(221/1000)) := by
  have h := Real.exp_bound (x:=-(221/1000)) (by norm_num) (n:=8) (by norm_num)
  have hl := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl
  linarith only [hl]

lemma exp_line {C x y : ℝ} (hc : C ≤ exp x) (hy : 0 ≤ 1+y-x) :
    C*(1+y-x) ≤ exp y := by
  calc
    _ ≤ exp x*(1+y-x) := mul_le_mul_of_nonneg_right hc hy
    _ ≤ exp x*exp (y-x) := mul_le_mul_of_nonneg_left
      (by linarith only [Real.add_one_le_exp (y-x)]) (exp_pos _).le
    _ = exp y := by rw [←exp_add];ring_nf

lemma sq_support {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    √x ≤ (x+a^2)/(2*a) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (√x-a),Real.sq_sqrt hx]

lemma separation {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q ≤ 26095/100000) :
    √(227412/1000000*p)+√(104/100*(1-exp (-q))) <
      613705/1000000*exp (-q/2) := by
  have h₁ := exp_line (y:=-q/2) half_exp (by linarith only [h,hp])
  have h₂ := exp_line (y:=-q) full_exp (by linarith only [h,hp])
  have h₃ := sq_support (by positivity : 0 ≤ 227412/1000000*p)
    (by norm_num : (0:ℝ)<9533/100000)
  have h₄ := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))
  have h₅ := sq_support (by positivity : 0 ≤ 104/100*(1-exp (-q)))
    (by norm_num : (0:ℝ)<45411/100000)
  rw [le_div_iff₀ (by norm_num)] at h₃ h₅
  linarith only [h₁,h₂,h₃,h₅,h,hp,hq]

theorem lower_limit {p q β : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p+q ≤ 26095/100000)
    (hs : 2*√(β*(1-exp (-q))) ≥ (2-2*log 2)*exp (-q/2) -
      √(p*(2*(2-2*log 2)-1))) : 26/100 < β := by
  by_contra! hb
  have he : 0 ≤ 1-exp (-q) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))
  have h₁ : 2*√(β*(1-exp (-q))) ≤ √(104/100*(1-exp (-q))) := by
    refine (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hb he)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2),←Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  have h₂ : √(p*(2*(2-2*log 2)-1)) ≤ √(227412/1000000*p) := by
    rw [mul_comm (227412/1000000:ℝ)]
    exact sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_gt_d9]) hp)
  have h₃ := mul_le_mul_of_nonneg_right
    (show (613705/1000000:ℝ) ≤ 2-2*log 2 by linarith only [Real.log_two_lt_d9])
    (exp_pos (-q/2)).le
  linarith only [separation hp hq h,hs,h₁,h₂,h₃]

end
end XorOpenProblems.Coefficient
