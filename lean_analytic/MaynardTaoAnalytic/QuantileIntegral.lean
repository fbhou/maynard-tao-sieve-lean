module

public import MaynardTaoAnalytic.TopProduct

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Testing the squared densities and integrating one quantile. -/
open Set Topology
variable {n : ℕ} {b q : ℝ}

def hit (b q t : ℝ) := if quantile b t ≤ q then (1:ℝ) else 0
def centered (b q t : ℝ) := hit b q t - q

lemma hit_range (b q t : ℝ) : 0 ≤ hit b q t ∧ hit b q t ≤ 1 := by
  unfold hit;split <;> norm_num

lemma centered_meas (b q : ℝ) : Measurable (centered b q) := by
  have h : Measurable (quantile b) := by unfold quantile;fun_prop
  exact (Measurable.ite (measurableSet_le h measurable_const)
    measurable_const measurable_const).sub_const _

lemma centered_range (b : ℝ) (hq : q ∈ Icc (0:ℝ) 1) (t : ℝ) : |centered b q t| ≤ 1 := by
  rw [abs_le,centered]
  constructor <;> linarith [(hit_range b q t).1,(hit_range b q t).2,hq.1,hq.2]

lemma quantile_integral (hb : 0 < b) (hq : q ∈ Icc (0:ℝ) 1) :
    (∫ x : ℝ, shape b x ^ 2 * hit b q x) = q := by
  rcases hq.2.eq_or_lt with h | h
  · rw [h];refine Eq.trans ?_ (shape_norm hb).2
    congr 1;ext x
    by_cases hx : 0 ≤ x
    · have hq : quantile b x ≤ 1 := by unfold quantile;exact sub_le_self _ (by positivity)
      rw [hit,ite_eq_left hq,mul_one]
    · simp [shape,show x ∉ Ici (0:ℝ) from hx]
  have h₀ := hq.1
  have h₁ := sub_pos.mpr h
  let a := q/(b*(1-q))
  have ha : 0 ≤ a := by unfold a;positivity
  have he : (fun t => shape b t ^ 2 * hit b q t) =
      (Icc (0:ℝ) a).indicator (fun t => shape b t ^ 2) := by
    ext t
    by_cases ht : 0 ≤ t
    · have hi : quantile b t ≤ q ↔ t ≤ a := by
        rw [quantile_formula hb.le ht,div_le_iff₀ (by positivity)]
        unfold a;rw [le_div_iff₀ (by positivity)]
        constructor <;> intro h <;> linarith
      simp only [hit,hi,indicator,mem_Icc,ht,true_and]
      split <;> simp
    · simp [shape,ht,show t ∉ Icc (0:ℝ) a from fun h => ht h.1]
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ha]
  have hi := (shape_norm hb).1.intervalIntegrable (a:=0) (b:=a)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => shape_deriv hb x (by
    rw [uIcc_of_le ha] at hx;exact hx.1)) hi,quantile_formula hb.le ha]
  have hz : quantile b 0 = 0 := by simp [quantile]
  rw [hz,sub_zero]
  unfold a
  field_simp
  ring

lemma integrable_test {X : Type*} [MeasurableSpace X] {μ : Measure X} {F H : X → ℝ}
    (hf : Integrable F μ) (hh : Measurable H) (hb : ∀ x, |H x| ≤ 1) :
    Integrable (fun x => F x * H x) μ := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x)

lemma centered_zero (hb : 0 < b) (hq : q ∈ Icc (0:ℝ) 1) :
    (∫ x, shape b x ^ 2 * centered b q x) = 0 := by
  have hm : Measurable (hit b q) := by
    have h : Measurable (quantile b) := by unfold quantile;fun_prop
    exact Measurable.ite (measurableSet_le h measurable_const) measurable_const measurable_const
  have h := shape_norm hb
  have hi := integrable_test h.1 hm (fun x => (abs_of_nonneg (hit_range b q x).1).le.trans
    (hit_range b q x).2)
  simp only [centered,mul_sub]
  rw [integral_sub hi (h.1.mul_const q),integral_mul_const,quantile_integral hb hq,h.2,one_mul,sub_self]

end
end MaynardTaoAnalytic.Fock
