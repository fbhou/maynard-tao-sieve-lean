module

public import BetaMoment

@[expose] public section

namespace XorOpenProblems.Coefficient
open Real Filter MeasureTheory Set Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact constants and the change of variables x=b v^3 for the
small part of the Cauchy--Schwarz denominator. -/

def cut : ℝ := exp (-(11/2))
def base (s : ℝ) := 51/7+17/14*s
def extra (x : ℝ) := 17/2*(max 1 ((cut/x)^((1:ℝ)/3))-1)
def price (s x : ℝ) := base s+extra x
def row (s x : ℝ) := 1/(x*price s x)
def small (s v : ℝ) := 3/(v*base s+(1-v)*(17/2))
def tangent (s v : ℝ) := 3+3*(1-v)*(base s-17/2)/(17/2)

lemma cut_pos : 0 < cut := exp_pos _

lemma extra_nn (x : ℝ) : 0 ≤ extra x :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (le_max_left _ _))

lemma price_pos {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : 0 < price s x := by
  have := extra_nn x
  unfold price base
  positivity

lemma row_pos {s x : ℝ} (hs : 0 ≤ s) (hx : 0 < x) : 0 < row s x :=
  one_div_pos.mpr (mul_pos hx (price_pos hs _))

lemma row_cont {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (row s) (Ioi 0) := by
  have hc : ContinuousOn (fun x : ℝ => cut/x) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun x hx => ne_of_gt hx
  have hw : ContinuousOn extra (Ioi 0) := by
    unfold extra
    fun_prop (disch := intro x hx; exact ne_of_gt hx)
  exact continuousOn_const.div (continuousOn_id.mul (continuousOn_const.add hw))
    (fun x hx => (mul_pos hx (price_pos hs x)).ne')

lemma row_int {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (row s) volume a b :=
  ((row_cont hs).mono (show uIcc a b ⊆ Ioi 0 from fun _ hx =>
    lt_of_lt_of_le (lt_min ha hb) hx.1)).intervalIntegrable

lemma small_den {s v : ℝ} (hs : 0 ≤ s) (hv : v ∈ Icc (0:ℝ) 1) :
    51/7 ≤ v*base s+(1-v)*(17/2) := by
  unfold base
  nlinarith only [hv.2,mul_nonneg hv.1 hs]

lemma small_int {s a b : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable (small s) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  refine continuousOn_const.div (by unfold base;fun_prop) (fun x hx => ?_)
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ)<51/7)
    (small_den hs (Icc_subset_Icc ha hb hx))).ne'

lemma power_cut {v : ℝ} (hv : 0 < v) :
    (cut/(cut*v^3))^((1:ℝ)/3) = v⁻¹ := by
  have hc := cut_pos
  rw [show cut/(cut*v^3) = (v⁻¹)^3 by field_simp,one_div]
  exact Real.pow_rpow_inv_natCast (by positivity) (n:=3) (by decide)

lemma small_eval {s v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    row s (cut*v^3)*(cut*(3*v^2)) = small s v := by
  have hc := cut_pos
  have hi : 1 ≤ v⁻¹ := one_le_inv₀ hv |>.mpr hv'
  rw [row,price,extra,power_cut hv,max_eq_right hi]
  have he : cut*v^3*(base s+17/2*(v⁻¹-1)) =
      cut*v^2*(v*base s+(1-v)*(17/2)) := by field_simp
  rw [he,small,one_div,mul_inv_rev]
  calc
    _ = (v*base s+(1-v)*(17/2))⁻¹ * ((cut*v^2)⁻¹*(cut*v^2))*3 := by ring
    _ = _ := by rw [inv_mul_cancel₀ (by positivity)];ring

lemma small_substitution {s a b : ℝ} (hs : 0 ≤ s)
    (ha : 0 < a) (hb : b ≤ 1) (hab : a ≤ b) :
    (∫ x in (cut*a^3)..(cut*b^3),row s x) = ∫ v in a..b,small s v := by
  let f := fun t : ℝ => cut*t^3
  let d := fun t : ℝ => cut*(3*t^2)
  have h₀ (t : ℝ) : HasDerivAt f (d t) t := by
    simpa only [d,f,Nat.cast_ofNat,Nat.reduceSub] using (hasDerivAt_pow 3 t).const_mul cut
  have h₁ : ContinuousOn (row s) (f '' uIcc a b) := by
    apply (row_cont hs).mono
    rw [uIcc_of_le hab]
    rintro _ ⟨x,hx,rfl⟩
    have hr := ha.trans_le hx.1
    exact mul_pos cut_pos (pow_pos hr 3)
  have he := intervalIntegral.integral_comp_mul_deriv' (fun t _ => h₀ t)
    (by unfold d;fun_prop) h₁
  change (∫ x in (f a)..(f b),row s x) = _
  rw [←he]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hab]
  exact fun x hx => small_eval (ha.trans_le hx.1) (hx.2.trans hb)

end
end XorOpenProblems.Coefficient
