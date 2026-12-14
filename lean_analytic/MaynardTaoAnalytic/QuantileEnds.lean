module

public import MaynardTaoAnalytic.SharpBand

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Truncate the two logarithmic endpoint costs only for the purpose
of applying a bounded test. At a selected point neither truncation binds. -/
open Set
variable {N a t : ℝ}

def endCost (a t : ℝ) := max (log a-log t) 0
def guardFn (N a t : ℝ) := if 0 < t then min 1 (endCost a t/N) else 1
def reflected (g : ℝ → ℝ) (t : ℝ) := g (1-t)

lemma guard_band (hn : 0 < N) (a : ℝ) : Band (guardFn N a) := by
  constructor
  · unfold guardFn endCost
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  intro t;unfold guardFn
  split
  · exact ⟨le_min zero_le_one (div_nonneg (le_max_right _ _) hn.le),min_le_left _ _⟩
  exact ⟨zero_le_one,le_rfl⟩

lemma Band.reflect {g : ℝ → ℝ} (hg : Band g) : Band (reflected g) :=
  ⟨hg.meas.comp (by fun_prop),fun _ => hg.range _⟩

lemma reflected_mean (g : ℝ → ℝ) : mean (reflected g) = mean g := by
  unfold mean reflected
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_sub_left g 1,
    sub_self,sub_zero,intervalIntegral.integral_of_le zero_le_one]

lemma guard_mean (hn : 0 < N) (ha : 0 < a) (ha1 : a ≤ 1) :
    mean (guardFn N a) ≤ a/N := by
  let g := guardFn N a
  have h₁ : (∫ t in Icc (0:ℝ) 1,g t) = ∫ t in Icc (0:ℝ) a,g t := by
    have he : (Icc (0:ℝ) 1).indicator g = (Icc (0:ℝ) a).indicator g := by
      ext t
      by_cases ht : t ∈ Icc (0:ℝ) a
      · rw [indicator_of_mem ht,indicator_of_mem (Icc_subset_Icc_right ha1 ht)]
      rw [indicator_of_notMem ht]
      by_cases hu : t ∈ Icc (0:ℝ) 1
      · have h : a < t := lt_of_not_ge (fun hh => ht ⟨hu.1,hh⟩)
        have hz : log a-log t ≤ 0 := sub_nonpos.mpr (Real.log_le_log ha h.le)
        rw [indicator_of_mem hu];simp [g,guardFn,ha.trans h,endCost,max_eq_right hz]
      rw [indicator_of_notMem hu]
    rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc,he]
  have hi : IntegrableOn log (Icc 0 a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha.le).mp intervalIntegral.intervalIntegrable_log'
  have h₂ := integrableOn_const (C:=log a) (μ:=volume) (s:=Icc (0:ℝ) a) isCompact_Icc.measure_lt_top.ne
  have hd : IntegrableOn (fun t => (log a-log t)/N) (Icc (0:ℝ) a) :=
    (Relative.minusInt h₂ hi).div_const _
  have he : (∫ t in Icc (0:ℝ) a,(log a-log t)/N) = a/N := by
    rw [integral_div,integral_sub h₂ hi,setIntegral_const,Measure.real,Real.volume_Icc,
      sub_zero,ENNReal.toReal_ofReal ha.le,smul_eq_mul,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha.le,integral_log];ring
  unfold mean
  rw [h₁,← he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc]
  refine setIntegral_mono_on ((guard_band hn a).mean_int.mono_set
    (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ha1)))
    (hd.mono_set Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
  unfold g guardFn endCost
  rw [ite_eq_left ht.1,max_eq_left (sub_nonneg.mpr (log_le_log ht.1 ht.2))]
  exact min_le_right _ _

lemma guard_recover (hn : 0 < N) (h : guardFn N a t < 1) :
    0 < t ∧ endCost a t = N*guardFn N a t := by
  unfold guardFn at *
  split_ifs at * with ht
  · rw [min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl 1)).le]
    exact ⟨ht,(mul_div_cancel₀ _ hn.ne').symm⟩
  exact (lt_irrefl _ h).elim

end
end MaynardTaoAnalytic.Gap

