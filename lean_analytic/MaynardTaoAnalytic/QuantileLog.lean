module

public import MaynardTaoAnalytic.QuantileScore

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Layer integration for the quantile Jacobian, truncated at distance
a from the upper endpoint. The error depends only on the cdf bound. -/
open Set
variable {n : ℕ} {a x δ N : ℝ} {u : Vec n}

def capLog (a x : ℝ) := -log (max a (1-x))
def costLog (u : Vec n) := ∑ i,-log (1-u i)
def kernelAt (x q : ℝ) := (Iio x).indicator (fun t => (1-t)⁻¹) q

lemma inv_one_int (ha : 0 < a) (ha1 : a ≤ 1) :
    (∫ t in Icc (0:ℝ) (1-a),(1-t)⁻¹) = -log a := by
  have h := intervalIntegral.integral_comp_sub_left (fun t : ℝ => t⁻¹) 1 (a:=0) (b:=1-a)
  rw [sub_sub_cancel,sub_zero,integral_inv_of_pos ha zero_lt_one,one_div,log_inv] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (sub_nonneg.mpr ha1)]
  exact h

lemma inv_one_on (ha : 0 < a) :
    IntegrableOn (fun q : ℝ => (1-q)⁻¹) (Icc 0 (1-a)) := by
  apply ContinuousOn.integrableOn_Icc
  exact (continuousOn_const.sub continuousOn_id).inv₀ fun t h =>
    (by change (1:ℝ)-t ≠ 0;linarith [h.2])

lemma kernel_int (ha : 0 < a) (x : ℝ) :
    IntegrableOn (kernelAt x) (Icc 0 (1-a)) :=
  (inv_one_on ha).integrable.indicator measurableSet_Iio

lemma cap_integral (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 ≤ x) :
    (∫ q in Icc (0:ℝ) (1-a),kernelAt x q) = capLog a x := by
  unfold kernelAt capLog
  rw [integral_Icc_eq_integral_Ico,setIntegral_indicator measurableSet_Iio]
  have hi : Ico (0:ℝ) (1-a) ∩ Iio x = Ico 0 (min (1-a) x) := by
    ext t;simp [lt_min_iff]
  have he : min (1-a) x = 1-max a (1-x) := by
    rcases le_total (1-a) x with h|h
    · rw [min_eq_left h,max_eq_left (by linarith)]
    rw [min_eq_right h,max_eq_right (by linarith)];ring
  rw [hi,he,← integral_Icc_eq_integral_Ico,inv_one_int (lt_max_of_lt_left ha)
    (max_le ha1 (by linarith))]

lemma sum_kernel (u : Vec n) (q : ℝ) :
    ∑ i,kernelAt (u i) q = ((n:ℝ)-((Finset.univ.filter fun i => u i ≤ q).card:ℝ))*(1-q)⁻¹ := by
  have he (i) : kernelAt (u i) q = (1-event (Iic q) (u i))*(1-q)⁻¹ := by
    by_cases h : u i ≤ q
    · simp [kernelAt,event,h,not_lt.mpr h]
    simp [kernelAt,event,h,lt_of_not_ge h]
  simp only [he,← Finset.sum_mul,Finset.sum_sub_distrib,cdf_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma cap_comparison (hn : N = (n:ℝ)) (hn0 : 0 < N) (ha : 0 < a) (ha1 : a ≤ 1)
    (hu : ∀ i,0 ≤ u i) (h : near u δ) :
    |(∑ i,capLog a (u i))-N*(1-a)| ≤ N*δ*(-log a) := by
  have hi : IntegrableOn (fun q => ∑ i,kernelAt (u i) q) (Icc 0 (1-a)) :=
    integrable_finsetSum _ (fun _ _ => kernel_int ha _)
  have hc : IntegrableOn (fun _ => N) (Icc (0:ℝ) (1-a)) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have he : (∑ i,capLog a (u i))-N*(1-a) = ∫ q in Icc (0:ℝ) (1-a),
      (∑ i,kernelAt (u i) q) - N := by
    rw [integral_sub hi hc,integral_finsetSum _ (fun _ _ => kernel_int ha _),
      setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,sub_zero,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha1),mul_comm (1-a)]
    simp_rw [fun i => cap_integral ha ha1 (hu i)]
  rw [he,← inv_one_int ha ha1,← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (setIntegral_mono_on
    (Relative.minusInt hi hc).abs ((inv_one_on ha).integrable.const_mul _) measurableSet_Icc ?_)
  intro q hq
  have hq' : q ∈ Icc (0:ℝ) 1 := ⟨hq.1,by linarith [hq.2]⟩
  have hv : 0 < 1-q := by linarith [hq.2]
  have hh : (∑ i,kernelAt (u i) q)-N = N*(q-cdf u q)*(1-q)⁻¹ := by
    rw [sum_kernel,cdf,← hn]
    field_simp;ring
  rw [hh,abs_mul,abs_mul,abs_of_pos hn0,abs_of_pos (inv_pos.mpr hv),abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h q hq') hn0.le)
    (inv_pos.mpr hv).le

end
end MaynardTaoAnalytic.Gap

