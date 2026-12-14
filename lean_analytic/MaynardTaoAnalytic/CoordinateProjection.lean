module

public import MaynardTaoAnalytic.MeanProduct

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The orthogonal projection onto the normalized half-line factor
in one coordinate. All norms are computed on the full product space
with the simplex trial extended by zero. -/
open Set Topology
variable {n : ℕ} {b : ℝ}

lemma shape_meas (b : ℝ) : Measurable (shape b) :=
  Measurable.indicator (by fun_prop) measurableSet_Ici

def coeffLine (b : ℝ) (f : ℝ → ℝ) := ∫ t, shape b t * f t

def lineDist (b : ℝ) (f : ℝ → ℝ) (c : ℝ) := ∫ t, (f t-shape b t*c)^2

lemma projection_best (hb : 0 < b) {f : ℝ → ℝ} (hf : Measurable f)
    (hi : Integrable (fun x => f x^2) volume) (c : ℝ) :
    lineDist b f (coeffLine b f) ≤ lineDist b f c := by
  have h := shape_norm hb
  have hm := (memLp_two_iff_integrable_sq (shape_meas b).aestronglyMeasurable).mpr h.1
  have hmix : Integrable (fun t => shape b t * f t) volume := hm.integrable_mul ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hi)
  have he (a : ℝ) : lineDist b f a = (∫ t,f t^2) - 2*a*coeffLine b f + a^2 := by
    have hi' : Integrable (fun x => f x^2-2*a*(shape b x*f x)) volume :=
      hi.sub (hmix.const_mul _)
    unfold lineDist coeffLine
    conv_lhs => enter [2,t];rw [show (f t-shape b t*a)^2 =
      (f t)^2-2*a*(shape b t*f t)+a^2*(shape b t)^2 by ring]
    rw [integral_add hi' (h.1.const_mul _),integral_sub hi (hmix.const_mul _),
      integral_const_mul,integral_const_mul,h.2,mul_one]
  rw [he,he]; linarith [sq_nonneg (c-coeffLine b f)]

def shadow (f : L2Simplex (n+2)) (i : Fin (n+2)) (y : Vec (n+1)) (s : ℝ) :=
  onSimplex (n+2) f (i.insertNth s y)

def projectionError (f : L2Simplex (n+2)) (i : Fin (n+2)) :=
  ∫ y, lineDist (scale n) (shadow f i y) (coeffLine (scale n) (shadow f i y))

lemma shadow_meas (f : L2Simplex (n+2)) (i : Fin (n+2)) :
    Measurable (fun p : Vec (n+1) × ℝ => shadow f i p.1 p.2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) i
  exact (trial_ext f).meas.comp (e.symm.measurable.comp measurable_swap)

lemma projection_integrable (f : L2Simplex (n+2)) (i : Fin (n+2)) :
    Integrable (fun y => lineDist (scale n) (shadow f i y)
      (coeffLine (scale n) (shadow f i y))) volume ∧
      projectionError f i ≤ ∫ x, distSq f i x := by
  let b := scale n
  let V (y : Vec (n+1)) := √(((n+2:ℕ):ℝ)/Mk_val (n+2)) * T_op i f y
  let c (y) := coeffLine b (shadow f i y)
  have hm := shadow_meas f i
  have hc : Measurable c := ((shape_meas b).comp measurable_snd |>.mul hm).stronglyMeasurable.integral_prod_right'.measurable
  have hl : Measurable (fun y => lineDist b (shadow f i y) (c y)) :=
    ((hm.sub (((shape_meas b).comp measurable_snd).mul (hc.comp measurable_fst))).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable
  have hp := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr
    (slice_integrable i (L2Simplex.integrable_sq_onSimplex f))
  have hle : ∀ᵐ y : Vec (n+1) ∂volume,
      lineDist b (shadow f i y) (c y) ≤ ∫ s, distSq f i (i.insertNth s y) := by
    filter_upwards [hp.prod_right_ae] with y hy
    refine (projection_best (scale_pos n) (f:=shadow f i y)
      (hm.comp (measurable_const.prodMk measurable_id)) hy (V y)).trans_eq ?_
    unfold lineDist
    congr 1;ext s
    simp only [distSq,shadow,factorized,productTrial,A_raw,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove,V,scale]
  have hprod := slice_integrable i (distSq_int f i)
  have hsw := (Measure.measurePreserving_swap.integrable_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding).mpr hprod
  have hI : Integrable (fun y => lineDist b (shadow f i y) (c y)) volume := by
    refine hsw.integral_prod_left.mono' hl.aestronglyMeasurable ?_
    filter_upwards [hle] with y hy
    rw [Real.norm_of_nonneg (show 0 ≤ lineDist b (shadow f i y) (c y)
      from integral_nonneg fun _ => sq_nonneg _)]
    exact hy
  refine ⟨hI,?_⟩
  rw [slice_integral i (distSq_int f i),integral_integral_swap hprod]
  exact integral_mono_ae hI hsw.integral_prod_left hle

theorem near_projection_limit {F : ∀ n,L2Simplex (n+2)} (hF : Near F) :
    Tendsto (fun n => (∑ i, projectionError (F n) i)/((n+2:ℕ):ℝ)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => div_nonneg (Finset.sum_nonneg fun _ _ => ?_) (by positivity))
    (fun n => div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
      (projection_integrable (F n) i).2) (by positivity)) (near_product_limit hF)
  exact integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _

end
end MaynardTaoAnalytic.Empirical
