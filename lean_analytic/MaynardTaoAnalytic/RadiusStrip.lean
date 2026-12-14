module

public import MaynardTaoAnalytic.RelativeAsymptotics
public import MaynardTaoAnalytic.RadiusCalculus

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A compact truncation of the double exponential integral. An inner
slack interval of length L fits in the outer interval of length 2L. -/
open Set Topology
variable {a L t : ℝ}

def strip (a L s t : ℝ) :=
  (Icc t (t+L)).indicator (fun z => exp (-z)/(a+t)) s

def truncE (a L : ℝ) := ∫ t in Icc (0:ℝ) L, exp (-t)/(a+t)

lemma truncE_limit (ha : 0 < a) : Tendsto (truncE a) atTop (𝓝 (radiusE a)) := by
  refine (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_exp_div_add ha)
    (show Tendsto (fun L : ℝ => L) atTop atTop from tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  rw [intervalIntegral.integral_of_le hL,truncE,integral_Icc_eq_integral_Ioc]

lemma trunc_limit (ha : 0 < a) :
    Tendsto (fun L => (1-exp (-L))*truncE a L) atTop (𝓝 (radiusE a)) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  simpa only [sub_zero,one_mul] using h.mul (truncE_limit ha)

lemma strip_int (ha : 0 < a) (L : ℝ) : Integrable (fun p : ℝ × ℝ => strip a L p.1 p.2)
    ((volume.restrict (Icc (0:ℝ) (2*L))).prod (volume.restrict (Icc (0:ℝ) L))) := by
  have hm : Measurable (fun p : ℝ × ℝ => strip a L p.1 p.2) := by
    unfold strip
    simp only [indicator,mem_Icc]
    exact Measurable.ite ((measurableSet_le measurable_snd measurable_fst).inter
      (measurableSet_le measurable_fst (measurable_snd.add_const L))) (by fun_prop) measurable_const
  refine (integrable_const (1/a)).mono' hm.aestronglyMeasurable ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  unfold strip
  by_cases hs : p.1 ∈ Icc p.2 (p.2+L)
  · rw [indicator_of_mem hs,Real.norm_of_nonneg (div_nonneg (exp_pos _).le (add_nonneg ha.le hp.2.1))]
    exact div_le_div₀ zero_le_one (exp_le_one_iff.mpr (neg_nonpos.mpr hp.1.1))
      ha (le_add_of_nonneg_right hp.2.1)
  rw [indicator_of_notMem hs,norm_zero];positivity

lemma strip_column (ht : t ∈ Icc (0:ℝ) L) :
    (∫ s in Icc (0:ℝ) (2*L),strip a L s t) = (1-exp (-L))*(exp (-t)/(a+t)) := by
  have hL : 0 ≤ L := ht.1.trans ht.2
  have he : Icc t (t+L) ⊆ Icc (0:ℝ) (2*L) := Icc_subset_Icc ht.1 (by linarith [ht.2])
  unfold strip
  rw [setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr he,integral_div,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (le_add_of_nonneg_right hL)]
  have hd (s : ℝ) : HasDerivAt (fun z => -exp (-z)) (exp (-s)) s := by
    simpa using! (hasDerivAt_id s).neg.exp.neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun s : ℝ => exp (-s))).intervalIntegrable _ _),
    neg_add,exp_add];ring

lemma strip_integral (ha : 0 < a) (L : ℝ) :
    (∫ s in Icc (0:ℝ) (2*L),∫ t in Icc (0:ℝ) L,strip a L s t) =
      (1-exp (-L))*truncE a L := by
  rw [integral_integral_swap (strip_int ha L),truncE,← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun _ h => strip_column h

end
end MaynardTaoAnalytic.Radial

