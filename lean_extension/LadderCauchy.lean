module

public import LadderMoment
public import MaynardTaoAnalytic.FiberAndRadiusBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The two inequalities for a marginal in a single output cell. -/
variable {a b T : ℝ}

def price (a b : ℝ) := log (b+a)-log b

lemma price_nn (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ price a b :=
  sub_nonneg.mpr (log_le_log hb (le_add_of_nonneg_right ha))

lemma price_int (ha : 0 ≤ a) (hb : 0 < b) :
    (∫ t in Icc (0:ℝ) a,(b+t)⁻¹) = price a b := by
  have h (t : ℝ) (ht : t ∈ uIcc 0 a) : HasDerivAt (fun x => log (b+x)) (b+t)⁻¹ t := by
    rw [uIcc_of_le ha] at ht
    simpa using (((hasDerivAt_id' t).const_add b).log
      (add_pos_of_pos_of_nonneg hb ht.1).ne')
  have hc : ContinuousOn (fun t => (b+t)⁻¹) (Icc 0 a) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun _ ht =>
      (add_pos_of_pos_of_nonneg hb ht.1).ne')
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt h
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hc.integrableOn_Icc)]
  rw [add_zero,price]

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {f : ℝ × α → ℝ}

def lengthAt (μ : Measure α) (f : ℝ × α → ℝ) (t : ℝ) :=
  √(∫ z,f (t,z)^2 ∂μ)

lemma length_bfn (hf : BFn f) (μ : Measure α) [IsFiniteMeasure μ] :
    BFn (lengthAt μ f) := bfn_sqrt (hf.sq.integrate μ)

lemma marginal_length (hf : BFn f) (T : ℝ) (μ : Measure α) [IsFiniteMeasure μ] :
    √(∫ z,(∫ t in Icc 0 T,f (t,z))^2 ∂μ) ≤ ∫ t in Icc 0 T,lengthAt μ f t := by
  let g := fun z => ∫ t in Icc 0 T,f (t,z)
  have hg : BFn g := (hf.comp (u:=Prod.swap) measurable_swap).integrate
    (volume.restrict (Icc (0:ℝ) T))
  let d := ∫ z,g z ^ 2 ∂μ
  have hd : 0 ≤ d := integral_nonneg fun _ => sq_nonneg _
  change √d ≤ _
  rcases hd.eq_or_lt with he|he
  · rw [←he,sqrt_zero]
    exact integral_nonneg fun _ => sqrt_nonneg _
  have hi := (hf.mul (hg.comp (u:=fun p : ℝ × α => p.2) measurable_snd)).int
    ((volume.restrict (Icc 0 T)).prod μ)
  have h := integral_mono hi.integral_prod_left
    (((length_bfn hf μ).intervalInt 0 T).integrable.mul_const (√d)) (by
      intro t
      have hp := hf.comp (u:=fun z => (t,z)) (measurable_const.prodMk measurable_id)
      exact (le_abs_self _).trans (bochner_L2_cauchy_schwarz
        (hp.sq.int μ) (hg.sq.int μ) ((hp.mul hg).int μ)))
  rw [integral_integral_swap hi,integral_mul_const] at h
  simp only [integral_mul_const] at h
  have hv : d ≤ (∫ t in Icc 0 T,lengthAt μ f t) * √d := by
    simpa only [d,g,sq] using h
  apply (mul_le_mul_iff_left₀ (sqrt_pos.mpr he)).mp
  rwa [←sq,sq_sqrt hd]

lemma small_cs (hf : BFn f) (ha : 0 < a) (hb : 0 < b)
    (μ : Measure α) [IsFiniteMeasure μ] :
    (∫ t in Icc 0 a,lengthAt μ f t)^2 ≤ price a b*
      (∫ t in Ico 0 a,∫ z,(b+t)*f (t,z)^2 ∂μ) := by
  have hg := length_bfn hf μ
  have hh := weighted_cauchy_schwarz_Icc ha (w:=fun t => b+t)
    (fun _ ht => add_pos_of_pos_of_nonneg hb ht.1) (by fun_prop)
    (hg.intervalInt 0 a) (hg.sq.intervalInt 0 a)
  rw [price_int ha.le hb,integral_Icc_eq_integral_Ico (f:=fun t => (b+t)*(lengthAt μ f t)^2)] at hh
  refine hh.trans_eq (congrArg (price a b * ·) ?_)
  apply integral_congr_ae
  filter_upwards with t
  rw [lengthAt,sq_sqrt (integral_nonneg fun _ => sq_nonneg _),integral_const_mul]

end
end XorOpenProblems.Ladder
