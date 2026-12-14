module

public import MaynardTaoAnalytic.QuantileChange
public import MaynardTaoAnalytic.FiberTests

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Arbitrary bounded nonnegative tests on one quantile. The integral
over the full positive line gives an upper bound on the simplex. -/
open Set Moments
variable {n : ℕ} {b : ℝ} {g : ℝ → ℝ}

structure Band (g : ℝ → ℝ) : Prop where
  meas : Measurable g
  range : ∀ u,0 ≤ g u ∧ g u ≤ 1

def event (S : Set ℝ) := S.indicator (fun _ => (1:ℝ))

lemma event_band {S : Set ℝ} (hs : MeasurableSet S) : Band (event S) := by
  refine ⟨measurable_const.indicator hs,fun t => ?_⟩
  by_cases h : t ∈ S <;> simp [event,h]

def sample (b : ℝ) (i : Fin n) (g : ℝ → ℝ) (x : Vec n) := g (quantile b (x i))
def taper (b : ℝ) (i : Fin n) (x : Vec n) := (1+b*x i)⁻¹
def mean (g : ℝ → ℝ) := ∫ u in Icc (0:ℝ) 1,g u

lemma Band.sample_test (hg : Band g) (b : ℝ) (i : Fin n) : Test (sample b i g) :=
  ⟨hg.meas.comp (by unfold quantile;fun_prop),fun _ _ => hg.range _⟩

lemma Band.mean_pos (hg : Band g) : 0 ≤ mean g :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => (hg.range _).1

lemma taper_test (hb : 0 < b) (i : Fin n) : Test (taper b i) := by
  refine ⟨by unfold taper;fun_prop,fun x hx => ?_⟩
  have ht : 1 ≤ 1+b*x i := le_add_of_nonneg_right (mul_nonneg hb.le (hx.1 i))
  exact ⟨inv_nonneg.mpr (zero_le_one.trans ht),inv_le_one_of_one_le₀ ht⟩

lemma sample_fixed {i j : Fin (n+1)} (h : j ≠ i) (b : ℝ) (g : ℝ → ℝ) :
    Fixed j (fun x => sample b i g x*taper b i x) := by
  intro x t;simp only [sample,taper,Function.update_of_ne h.symm]

lemma Band.shape_int (hg : Band g) (hb : 0 < b) :
    Integrable (fun t => shape b t^2 * g (quantile b t)) := by
  have hm := hg.meas.comp (show Measurable (quantile b) by unfold quantile;fun_prop)
  refine (shape_norm hb).1.mono' ((shape_norm hb).1.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg.range _).1)]
  exact mul_le_of_le_one_right (sq_nonneg _) (hg.range _).2

lemma Band.full_line (hg : Band g) (hb : 0 < b) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    let r := fun x => shape b (x i)^2*g (quantile b (x i))* A_raw i f x^2
    Integrable r ∧ (∫ x,r x) = mean g * J_func i f := by
  intro r
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have he : r ∘ e.symm = fun p => shape b p.1^2*g (quantile b p.1) * T_op i f p.2 ^ 2 := by
    ext p
    change r (i.insertNth p.1 p.2) = _
    simp only [r,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  constructor
  · apply (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp
    rw [he,Measure.volume_eq_prod]
    exact (hg.shape_int hb).mul_prod (T_op_sq_integrable i f)
  rw [← hmp.integral_comp' (g:=r)]
  change (∫ p,(r ∘ e.symm) p) = _
  rw [he,Measure.volume_eq_prod,integral_prod_mul (fun t => shape b t^2*g (quantile b t))
    (fun y => T_op i f y ^ 2),quantile_change hb]
  rfl

lemma Band.line_cap (hg : Band g) (hb : 0 < b) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    b * E (A_op i f) (fun x => sample b i g x * taper b i x^2) ≤ mean g * J_func i f := by
  let r := fun x => shape b (x i)^2*g (quantile b (x i))* A_raw i f x^2
  obtain ⟨hi,he⟩ := hg.full_line hb i f
  rw [← he,E,← integral_const_mul]
  have hp : 0 ≤ᵐ[volume] r :=
    Eventually.of_forall fun _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hg.range _).1) (sq_nonneg _)
  refine le_trans (le_of_eq ?_) (integral_mono_measure
    (Measure.restrict_le_self (s:=simplex (n+1))) hp hi)
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (simplex_measurableSet _),A_op_ae_eq i f] with x hx ha
  simp only [ha,sample,taper,shape,indicator_of_mem (show x i ∈ Ici (0:ℝ) from hx.1 i),
    div_pow,inv_pow,Real.sq_sqrt hb.le]
  ring

end
end MaynardTaoAnalytic.Gap

