module

public import MaynardTaoAnalytic.AngularConvolution
public import MaynardTaoAnalytic.KernelPartition

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Replace two nonnegative coordinates by their sum and the
first coordinate. No boundary convention affects the formula. -/
open Set Relative

lemma wedge_total {f : Binary} (hf : R2 f) (R : ℝ) :
    wedge R f = ∫ r in Icc 0 R,∫ x in Icc 0 r,f x (r-x) := by
  let F := fun x r => if x ≤ r then f x (r-x) else 0
  have hF : R2 F := fun hx hr =>
    bIf (hf hx (hr.sub hx)) (BFn.const _) (measurableSet_le hx.meas hr.meas)
  refine Eq.trans ?_ ((swap_rect hF 0 R 0 R).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    change (∫ y in Icc 0 (R-x),f x y) = ∫ r in Icc 0 R,if x ≤ r then f x (r-x) else 0
    rw [row_top hx.1,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2),
      ← intervalIntegral.integral_of_le hx.2,intervalIntegral.integral_comp_sub_right (f x),sub_self]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  exact row_cut (f:=fun x => f x (r-x)) hr.1 hr.2

lemma along_sum {f : Ternary} (hf : R3 f) (R : ℝ) :
    cone R f = wedge R (fun z r => ∫ x in Icc 0 r,f x (r-x) z) := by
  have h : R3 (fun z x y => f x y z) := fun hz hx hy => hf hx hy hz
  rw [cone_cycle hf]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ =>
    wedge_total (f:=fun x y => f x y z) (h.slice z) _

lemma third_row {f : Ternary} (hf : R3 f) (R : ℝ) :
    cone R f = wedge R (fun y z => ∫ x in Icc 0 (R-y-z),f x y z) := by
  have h : R3 (fun z x y => f x y z) := fun hz hx hy => hf hx hy hz
  rw [cone_cycle hf,cone_cycle h]
  rfl

end
end MaynardTaoAnalytic.Quartic

