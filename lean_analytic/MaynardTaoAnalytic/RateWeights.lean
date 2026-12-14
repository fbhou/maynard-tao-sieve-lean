module

public import MaynardTaoAnalytic.TrialMoments
public import MaynardTaoAnalytic.CellFiber

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Short and long reciprocal integrals with a quadratic cost. -/
open Set
variable {N L d : ℝ}

def width (L : ℝ) := 1/L^8
def longLog (L : ℝ) := 7*log L
def shortLog (L : ℝ) := L+1-longLog L
def cost (N L x : ℝ) := 1/(N*L) + x + L*x^2

lemma width_pos (hL : 0 < L) : 0 < width L := by unfold width;positivity

lemma width_lt (hL : 1 < L) : width L < 1 :=
  (div_lt_one (pow_pos (lt_trans zero_lt_one hL) 8)).mpr (one_lt_pow₀ hL (by norm_num))

lemma cost_pos (hN : 0 < N) (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) :
    0 < cost N L x := by unfold cost;positivity

lemma inv_cost_int (hN : 0 < N) (hL : 0 < L) :
    IntegrableOn (fun x => (cost N L x)⁻¹) (Icc 0 1) volume :=
  ((show ContinuousOn (cost N L) (Icc 0 1) by unfold cost;fun_prop).inv₀
    (fun _ hx => (cost_pos hN hL hx.1).ne')).integrableOn_Icc

lemma short_integral (hN : 0 < N) (hL : 1 < L) (hne : N ≤ exp L)
    (hbig : L^7 ≤ exp L) :
    (∫ x in Icc 0 (width L), (cost N L x)⁻¹) ≤ shortLog L := by
  have hl : 0 < L := by linarith
  have hd := width_pos hl
  have h₁ := w_inv (mul_pos hN hl) zero_lt_one (mul_pos (mul_pos hN hl) hd)
  rw [mul_one,mul_div_cancel_left₀ _ (by positivity),div_one] at h₁
  have hi : IntegrableOn (fun x => (weight (N*L) 1 x)⁻¹) (Icc 0 (width L)) volume :=
    ((show ContinuousOn (weight (N*L) 1) (Icc 0 (width L)) by unfold weight;fun_prop).inv₀
      (fun _ hx => (weight_pos (mul_pos hN hl) zero_lt_one hx.1).ne')).integrableOn_Icc
  refine le_trans (b := ∫ x in Icc (0:ℝ) (width L), (weight (N*L) 1 x)⁻¹) ?_ ?_
  · refine setIntegral_mono_on
      ((inv_cost_int hN hl).mono_set (Icc_subset_Icc_right (width_lt hL).le)) hi
      measurableSet_Icc (fun x hx => ?_)
    simp only [← one_div]
    apply one_div_le_one_div_of_le (weight_pos (mul_pos hN hl) zero_lt_one hx.1)
    unfold weight cost
    linarith [mul_nonneg hl.le (sq_nonneg x)]
  rw [h₁,show N*L*width L = N/L^7 by unfold width;field_simp]
  have hh : 1 + N/L^7 ≤ 2*exp L/L^7 := by field_simp;linarith
  refine (log_le_log (by positivity) hh).trans ?_
  rw [log_div (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
    log_exp,log_pow,shortLog,longLog]
  norm_num
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

lemma long_integral (hN : 0 < N) (hL : 1 < L) :
    (∫ x in Ioc (width L) 1, (cost N L x)⁻¹) ≤ longLog L := by
  have hl : 0 < L := by linarith
  let d := width L
  have hd : 0 < d := width_pos hl
  have hd1 : d < 1 := width_lt hL
  let w x := x+L*x^2
  have hp (x) (hx : x ∈ Icc d 1) : 0 < w x := by
    have : 0 < x := hd.trans_le hx.1
    unfold w;positivity
  have hi : ContinuousOn (fun x => (w x)⁻¹) (Icc d 1) :=
    (show ContinuousOn w (Icc d 1) by unfold w;fun_prop).inv₀ (fun x hx => (hp x hx).ne')
  refine le_trans (b := ∫ x in Ioc d 1, (w x)⁻¹) ?_ ?_
  · refine setIntegral_mono_on ((inv_cost_int hN hl).mono_set
      (show Ioc d 1 ⊆ Icc 0 1 from fun _ hx => ⟨(hd.trans hx.1).le,hx.2⟩))
      (hi.integrableOn_Icc.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun x hx => ?_
    simp only [← one_div]
    apply one_div_le_one_div_of_le (hp x (Ioc_subset_Icc_self hx))
    unfold cost w;linarith [show 0 < 1/(N*L) by positivity]
  have hder (x) (hx : x ∈ uIcc d 1) :
      HasDerivAt (fun x => log x - log (1+L*x)) ((w x)⁻¹) x := by
    rw [uIcc_of_le hd1.le] at hx
    have hx0 := hd.trans_le hx.1
    convert (hasDerivAt_log hx0.ne').sub
      ((((hasDerivAt_id' x).const_mul L).const_add 1).log (by positivity)) using 1
    unfold w
    field_simp;ring
  rw [← intervalIntegral.integral_of_le hd1.le,intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    (by apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hd1.le];exact hi)]
  have hbound : 1+L*d ≤ (1+L)/L := by
    have h₁ : L^2*d ≤ 1 := by
      unfold d width
      rw [mul_one_div,div_le_one (by positivity)]
      exact pow_le_pow_right₀ hL.le (by norm_num)
    rw [le_div_iff₀ hl];linarith
  have hh := log_le_log (by positivity) hbound
  rw [log_div (by positivity) hl.ne'] at hh
  have he : log d = -8 * log L := by unfold d width;rw [one_div,log_inv,log_pow];norm_num
  rw [log_one,mul_one,he,longLog]
  linarith

end
end MaynardTaoAnalytic.Rates
