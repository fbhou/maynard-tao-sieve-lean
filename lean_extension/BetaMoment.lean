module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Tilt

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The slack moment calculation. Here p is the squared error, q is
the expected potential at the arrival slack and m is its first moment.
The mixed integral e L has limit 1-m. The p terms cancel. -/

def V (s : ℝ) := s-1-log s

lemma tangent_log (s : ℝ) (hs : 0 < s) :
    log s ≤ s/2+log 2-1 := by
  have h := log_le_sub_one_of_pos (by positivity : 0 < s/2)
  rw [Real.log_div hs.ne' (by norm_num)] at h
  linarith only [h]

lemma V_nonneg (s : ℝ) (hs : 0 < s) : 0 ≤ V s :=
  sub_nonneg.mpr (log_le_sub_one_of_pos hs)

lemma second_moment_point (s : ℝ) (hs : 0 < s) :
    1/2*s^2-log 2*s ≤ s*V s := by
  unfold V
  linarith only [mul_le_mul_of_nonneg_left (tangent_log s hs) hs.le]

lemma cross_cancel {m p q c l : ℝ} (hc : p+q = -c) (hl : l=m-1-q) :
    p+c-l=1-m := by linarith only [hc,hl]

lemma edge_square (x b e L H : ℝ) (he : e = L-H) :
    b*L*H ≤ b*H^2+x*e*H+e^2+(b-x)^2*H^2/4 := by
  rw [sub_eq_iff_eq_add'.mp he.symm]
  linarith only [sq_nonneg (e-(b-x)*H/2)]

lemma exp_small : 203/100 * exp (-(11/3)) < 52/1000 := by
  have hl := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (11:ℝ)/3) 14
  rw [exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl
  linarith only [hl]

lemma cutoff_constant : 3/4 * (2*π^2)^((1:ℝ)/3) < 203/100 := by
  have h₁ : 0 < 2*π^2 := by positivity
  have h₂ : ((2*π^2)^((1:ℝ)/3))^3 = 2*π^2 := by
    rw [← Real.rpow_mul_natCast h₁.le]
    norm_num
  have hp := Real.pi_lt_d4
  have h₃ : 2*π^2 < ((203/100:ℝ)/(3/4))^3 := by nlinarith only [hp,Real.pi_pos]
  rw [←h₂] at h₃
  have hv : (2*π^2)^((1:ℝ)/3) < (203/100:ℝ)/(3/4) :=
    lt_of_pow_lt_pow_left₀ 3 (by norm_num) h₃
  linarith only [hv]

lemma small_weight : 3/4 * (2*π^2)^((1:ℝ)/3) * exp (-(11/3)) < 52/1000 :=
  (mul_lt_mul_of_pos_right cutoff_constant (exp_pos _)).trans exp_small

/-- The scalar expression after the field and the two mixed terms
have been estimated. Both moments are limits along a subsequence. -/
def upper (p m : ℝ) :=
  51/7*p+261/1000*(17/14)*m+52/1000*(17/2)+1645/1000+p+
    (2405/1000-1045/1000*m)/4-(m-1+p)^2

lemma upper_corner {p m : ℝ} (hp' : p ≤ 261/1000) (hm : 1 ≤ m) :
    upper p m < 484/100 := by
  unfold upper
  linarith only [sq_nonneg (m-1+p-261/1000),hp',hm]

/-- The reduced scalar identities are stated separately to expose the
sign assumptions. a and b are the two limits of weighted mixed integrals. -/
theorem upper_limit {β c p q m m₂ e a b v z W J l : ℝ}
    (hc : p+q = -c) (hc' : -c ≤ 261/1000) (hq : 0 ≤ q)
    (hl : l=m-1-q) (he : e=p+c-l) (he' : e ≤ 0)
    (ha : a ≤ 0) (hb : b ≤ 0) (hv : 0 ≤ v) (hv' : v ≤ (-c)*m+a)
    (hm₂ : 1/2*m₂-log 2*m ≤ v)
    (hz : z ≤ (-c)*m-v+b)
    (hw : W ≤ 51/7*p+17/14*z+17/2*(52/1000))
    (hj : J ≤ 1645/1000 + a+p+(2405/1000-2*m+m₂/2)/4)
    (hβ : β ≤ W+J-(l-c)^2) : β < 484/100 := by
  have ht : 1 ≤ m := by linarith only [he,he',cross_cancel hc hl]
  have ht' : 0 ≤ m := by linarith
  have hm' := mul_le_mul_of_nonneg_right hc' ht'
  have hm₂' : m₂/2 ≤ 955/1000*m := by
    linarith only [ht',hm₂,hv',ha,hm',mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le ht']
  have h : l-c=m-1+p := by linarith only [hc,hl]
  rw [h] at hβ
  refine lt_of_le_of_lt ?_ (upper_corner (p:=p) (by linarith only [hc,hc',hq]) ht)
  unfold upper
  linarith only [hβ,hz,hw,hj,ha,hb,hv,hm',hm₂']

end
end XorOpenProblems.Coefficient
