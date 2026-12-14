module

public import MaynardTaoAnalytic.WindowBalance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Optimization of the inserted coordinate. The weight is bounded by
one on the whole line and equals (1+b t)⁻² on the integration domain. -/
open Set Topology
def taper (b : ℝ) : Window where
  val t := (1+max 0 (b*t))⁻¹ ^ 2
  meas := by fun_prop
  pos := fun t => sq_nonneg _
  le := fun t => by
    have h : 1 ≤ 1+max 0 (b*t) := le_add_of_nonneg_right (le_max_left _ _)
    exact pow_le_one₀ (inv_nonneg.mpr (by linarith)) (inv_le_one_of_one_le₀ h)

def gain (k : ℝ) := (1 - (1+k)⁻¹ ^ 2)/2

variable {b k δ : ℝ}

lemma taper_eq (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (taper b).val t = (1+b*t)⁻¹ ^ 2 := by
  simp only [taper,max_eq_right (mul_nonneg hb ht)]

lemma gain_nonneg (hk : 0 ≤ k) : 0 ≤ gain k := by
  have h := inv_le_one_of_one_le₀ (show 1 ≤ 1+k by linarith)
  exact div_nonneg (sub_nonneg.mpr (pow_le_one₀ (by positivity) h)) (by norm_num)

lemma gain_half (k : ℝ) : gain k ≤ 1/2 := by
  unfold gain;linarith [sq_nonneg (1+k)⁻¹]

lemma gain_limit : Tendsto gain atTop (𝓝 (1/2)) := by
  have h := (tendsto_atTop_add_const_left _ (1:ℝ) tendsto_id).inv_tendsto_atTop
  change Tendsto (fun k : ℝ => (1 - (1+k)⁻¹ ^ 2)/2) atTop (𝓝 (1/2))
  simpa using (((h.pow 2).const_sub 1).div_const 2)

lemma taper_integral (hb : 0 < b) (hk : 0 ≤ k) :
    ∫ t in Icc (0:ℝ) (k/b), (1+b*t)⁻¹ ^ 3 = gain k / b := by
  have hh : 0 ≤ k / b := div_nonneg hk hb.le
  have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (k/b)) :
      HasDerivAt (fun x => (1 - (1+b*x)⁻¹ ^ 2)/(2*b)) ((1+b*t)⁻¹ ^ 3) t := by
    rw [uIcc_of_le hh] at ht
    have ht0 := ht.1
    have ht' : 0 < 1+b*t := by positivity
    convert (((((hasDerivAt_id' t).const_mul b).const_add 1).inv ht'.ne').pow 2
      |>.const_sub 1).div_const (2*b) using 1
    simp only [Pi.inv_apply]
    field_simp
    linear_combination -2 * mul_inv_cancel₀ ht'.ne'
  have hc : ContinuousOn (fun t => (1+b*t)⁻¹ ^ 3) (uIcc (0:ℝ) (k/b)) := by
    rw [uIcc_of_le hh]
    exact ((show ContinuousOn (fun t => 1+b*t) (Icc (0:ℝ) (k/b)) by fun_prop).inv₀
      (fun t ht => by have h := ht.1;positivity)).pow 3
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hh,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hc.intervalIntegrable,mul_div_cancel₀ _ hb.ne']
  unfold gain
  norm_num;ring

lemma taper_mass (hb : 0 < b) (hk : 0 ≤ k) :
    (taper b).mass (k/b) + b * (taper b).first (k/b) = gain k / b := by
  let V t := (taper b).val t ^ 2
  have hv : Continuous V := by unfold V taper;dsimp only;fun_prop (disch := intros; positivity)
  have hi : IntegrableOn V (Icc 0 (k/b)) volume := hv.continuousOn.integrableOn_Icc
  have hj : IntegrableOn (fun t => t*V t) (Icc 0 (k/b)) volume :=
    (continuous_id.mul hv).continuousOn.integrableOn_Icc
  unfold Window.mass Window.first
  rw [← taper_integral hb hk,← integral_const_mul,← integral_add hi (hj.const_mul _)]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have ht := hx.1
  simp only [V,taper_eq hb.le ht]
  field_simp


end
end MaynardTaoAnalytic.Fock
