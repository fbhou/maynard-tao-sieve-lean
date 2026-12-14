module

public import MaynardTaoAnalytic.FiniteGap
public import MaynardTaoAnalytic.EqualTail

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Explicit choices of scales. The constants are generous so that
only elementary logarithmic limits are needed at the final step. -/
open Topology
variable {N T m α L : ℝ}

def width (L : ℝ) := 88000*log L/L^2

lemma scales (hL : 1000 ≤ L) (hn : L^12 ≤ N) (hw : α = width L) :
    4 ≤ N ∧ 2*L ≤ N ∧ 1/L^2 ≤ α ∧ L ≤ N*α ∧ 96*(2*L+1) ≤ N*α^5 := by
  have hl : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  have hh : 1 ≤ log L := by
    rw [Real.le_log_iff_exp_le hl0];linarith [Real.exp_one_lt_d9]
  have hm : 1/L^2 ≤ α := by
    rw [hw,width];exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hp : L^2 ≤ L^12 := pow_le_pow_right₀ hl (by norm_num)
  refine ⟨by nlinarith,by nlinarith,hm,?_,?_⟩
  · have hx := mul_le_mul hn hm (by positivity) (by nlinarith : 0 ≤ N)
    refine le_trans ?_ hx
    field_simp
    exact one_le_pow₀ hl
  have h := mul_le_mul hn (pow_le_pow_left₀ (by positivity : 0 ≤ 1/L^2) hm 5)
    (by positivity) (by nlinarith : 0 ≤ N)
  refine le_trans ?_ h
  rw [show L^12*(1/L^2)^5 = L^2 by field_simp]
  nlinarith

lemma price_upper (hn : 0 < N) (hL : 1000 ≤ L) (hw : α = width L)
    (ha : 1/L^2 ≤ α) :
    price N (10*α) ≤ N*(1760000*(log L/L)^2) := by
  have hl : 0 < L := by linarith
  have he : -log (10*α) ≤ 2*log L := by
    have h := Real.log_le_log (by positivity : 0 < 1/L^2) (by linarith [show 0 < 1/L^2 by positivity] : 1/L^2 ≤ 10*α)
    rw [one_div,Real.log_inv,Real.log_pow,Nat.cast_ofNat] at h
    linarith
  have hα : 0 < α := lt_of_lt_of_le (by positivity) ha
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ N*(10*α))).trans_eq ?_
  rw [hw,width];ring

lemma width_limit : Tendsto width atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := ((h.div_atTop (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id))).const_mul 88000
  rw [mul_zero] at h'
  exact h'.congr (fun t => by unfold width;ring)

lemma scale_eventually : ∀ᶠ N : ℝ in atTop,
    let L := log N
    1000 ≤ L ∧ L^12 ≤ N ∧ width L ≤ 1/10000 ∧ 1000*(1760000*(log L/L)^2) ≤ 1 := by
  have h : Tendsto (fun t : ℝ => log t/t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h' := (((h.comp tendsto_log_atTop).pow 2).const_mul 1760000).const_mul 1000
  norm_num at h'
  have h₁ : Tendsto (fun x : ℝ => log x ^ 12 / x) atTop (𝓝 0) := by
    have ht := (isLittleO_log_rpow_rpow_atTop (12:ℝ) zero_lt_one).tendsto_div_nhds_zero
    simpa only [show (12:ℝ) = (↑(12:ℕ):ℝ) by norm_num,rpow_natCast,rpow_one] using ht
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually (eventually_ge_atTop 1000),
    (width_limit.comp tendsto_log_atTop).eventually (Iio_mem_nhds
      (by norm_num : (0:ℝ) < 1/10000)),h'.eventually (Iio_mem_nhds zero_lt_one),
    h₁.eventually (Iio_mem_nhds zero_lt_one)] with N hn hl he hf hg
  exact ⟨hl,(div_le_one hn).mp (le_of_lt hg),le_of_lt he,le_of_lt hf⟩

end
end MaynardTaoAnalytic.Gap

