module

public import PriceKernel

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounds uniform in the pre-insertion coordinates, including very
short fibers. -/

variable {h : Table} {d b s p C m : ℝ}

lemma short_lower (hh : Regular h C) (hs : 0 ≤ s) (hs' : s ≤ 1) (hp : 0 ≤ p) :
    -80 ≤ ∫ t in Icc (0:ℝ) (√s),term h s p t := by
  have h₀ := sqrt_nonneg s
  have h₁ : √s ≤ 1 := by simpa using Real.sqrt_le_sqrt hs'
  refine le_trans (b:=∫ _t in Icc (0:ℝ) (√s),(-80:ℝ)) ?_ ?_
  · rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
        ENNReal.toReal_ofReal h₀]
    linarith only [h₁]
  refine setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
    (hh.term_cont hs hp).integrableOn_Icc measurableSet_Icc ?_
  intro t ht
  have he := hh.denominator hs hp ht
  have hk := (abs_le.mp (hh.height (s-t^2) (p+t^3)
    (sub_nonneg.mpr ((Real.le_sqrt ht.1 hs).mp ht.2)) (add_nonneg hp (pow_nonneg ht.1 3)))).1
  exact (le_div_iff₀ (by linarith only [he] : 0 < 1+t*h (s-t^2) (p+t^3))).mpr
    (by linarith only [he,hk])

lemma shifted_log (hb : 0 < b) (hs : √b ≤ s) :
    log (s+b) ≤ log s+√b := by
  have hn := sqrt_pos.mpr hb
  have ht := hn.trans_le hs
  have h₀ := Real.log_le_sub_one_of_pos (show 0 < (s+b)/s by positivity)
  rw [Real.log_div (by positivity) ht.ne',add_div,div_self ht.ne'] at h₀
  have h₁ := div_le_div_of_nonneg_left hb.le hn hs
  have h₂ : b/√b = √b := (div_eq_iff hn.ne').mpr (by rw [←sq,Real.sq_sqrt hb.le])
  linarith only [h₀,h₁,h₂]

lemma uniform_price (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    state h s p+log (s+b) - 2*(∫ t in Icc (0:ℝ) (√s),term h s p t) ≤ d+√b := by
  rcases le_total (√b) s with h₁|h₁
  · have he := ht _ _ ((sqrt_pos.mpr hb).trans_le h₁) hp
    linarith only [he,shifted_log hb h₁]
  have hb₁ : b ≤ 1 := (log_nonpos_iff hb.le).mp (by linarith only [hl])
  have hbb : b ≤ √b := (Real.le_sqrt hb.le hb.le).mpr (by nlinarith)
  have hs₁ : s ≤ 1 := h₁.trans (by simpa using sqrt_le_sqrt hb₁)
  have hu := log_le_log (add_pos_of_nonneg_of_pos hs hb) (show s+b ≤ 2*√b by linarith)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt hb.le] at hu
  linarith only [hd,hs,hu,hl,hh.state_le hs hp,Real.log_two_lt_d9,
    short_lower hh hs hs₁ hp,sqrt_nonneg b]

lemma fee_budget (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hm : m = -log b + d) :
    (∫ x in Icc (0:ℝ) s,(fee h b s p x)⁻¹) ≤ m-state h s p+81*√b := by
  linarith only [bare_integral hh hb hs hp,uniform_price hh hd ht hb hl hs hp,hm]

lemma motion_price (hh : Regular h C) (hb : 0 < b) (hp : 0 ≤ p) (x : ℝ) (hx : x ∈ Icc 0 s) :
    ratio h m b s p x ≤ (m+state h s p)*(fee h b s p x)⁻¹+8*C := by
  have hw := hh.fee_pos hb hp hx
  rw [ratio,← div_eq_mul_inv,div_le_iff₀ hw,add_mul,div_mul_cancel₀ _ hw.ne']
  linarith only [hh.motion _ _ _ hp hx.1 hx.2,mul_nonneg hh.nonneg hb.le,
    mul_le_mul_of_nonneg_left (hh.fee_low (b:=b) hp hx) hh.nonneg]

lemma ratio_budget (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hm : m = -log b + d) (hsm : s ≤ m) :
    (∫ x in Icc (0:ℝ) s,ratio h m b s p x)
      ≤ (m+state h s p)*(m-state h s p+81*√b)+8*C*s := by
  have hf : IntegrableOn (fun x => (fee h b s p x)⁻¹) (Icc 0 s) := ((hh.fee_cont b s p).continuousOn.inv₀
    (s:=Icc 0 s) fun _ hx => (hh.fee_pos hb hp hx).ne').integrableOn_Icc (μ:=volume)
  let u := m+state h s p
  have hu : 0 < u := hh.state_pos hs hp hsm
  have h₁ := setIntegral_mono_on (hh.ratio_cont (m:=m) hb hp).integrableOn_Icc
      (g:=fun x => u*(fee h b s p x)⁻¹+8*C)
      ((hf.integrable.const_mul u).add (integrableOn_const (C:=8*C) isCompact_Icc.measure_lt_top.ne))
      measurableSet_Icc (motion_price hh hb hp)
  rw [integral_add (hf.integrable.const_mul _) (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    integral_const_mul,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal hs,mul_comm s] at h₁
  exact h₁.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (fee_budget hh hd ht hb hl hs hp hm) hu.le) _)

def error (C b m : ℝ) := 6642*√b+(648*C+16*C^2)/m

lemma normalized_budget (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    (hb : 0 < b) (hl : log b ≤ -500) (hs : 0 ≤ s) (hp : 0 ≤ p)
    (hm : m = -log b + d) (hsm : s ≤ m) :
    (∫ x in Icc (0:ℝ) s,ratio h m b s p x) ≤ m*(m+error C b m) := by
  have hm1 : 1 ≤ m := by linarith only [hm,hd,hl]
  have hm0 := zero_lt_one.trans_le hm1
  have hu := hh.state_le hs hp
  have h₁ : m+state h s p ≤ 82*m := by linarith
  refine (ratio_budget hh hd ht hb hl hs hp hm hsm).trans ?_
  rw [error]
  linarith only [mul_div_cancel₀ (648*C+16*C^2) hm0.ne',
    mul_le_mul_of_nonneg_right h₁ (sqrt_nonneg b),
    mul_le_mul_of_nonneg_left hu hh.nonneg,sq_nonneg (state h s p + 4*C)]

end
end XorOpenProblems.DirectUpper
