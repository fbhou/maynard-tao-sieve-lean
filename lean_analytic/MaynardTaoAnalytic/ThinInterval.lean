module

public import MaynardTaoAnalytic.RadiusDispersion
public import MaynardTaoAnalytic.ProjectionLoss

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform integral bounds and elementary rules for a moving length. -/
open Relative Set
variable {u v a b C : ℝ} {f : Unary}

lemma integral_abs_const (ha : a ≤ b) (h : ∀ t ∈ Icc a b,|f t| ≤ C) :
    |∫ t in Icc a b,f t| ≤ (b-a)*C := by
  have hh := norm_integral_le_of_norm_le_const (f:=f) (C:=C) (μ:=volume.restrict (Icc a b))
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht;exact h t ht)
  rw [Real.norm_eq_abs,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ha),
    mul_comm] at hh
  exact hh

lemma row_abs (ha : 0 ≤ b) (h : ∀ t ∈ Icc 0 b,|f t| ≤ C) :
    |∫ t in Icc 0 b,f t| ≤ b*C := by
  simpa only [sub_zero] using integral_abs_const ha h

lemma row_join (h : R1 f) (ha : a ≤ u) (hb : u ≤ b) :
    (∫ t in Icc a b,f t) = (∫ t in Icc a u,f t)+∫ t in Icc u b,f t := by
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (ha.trans hb),
    ← intervalIntegral.integral_of_le ha,← intervalIntegral.integral_of_le hb]
  exact (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha |>.mpr (h.int _ _))
    (intervalIntegrable_iff_integrableOn_Icc_of_le hb |>.mpr (h.int _ _))).symm

lemma wedge_short {F : Binary} (hf : R2 F) {R : ℝ} (hr : 0 ≤ R)
    (hh : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → |F x y| ≤ C) :
    |wedge R F| ≤ C*R^2/2 := by
  have hu := wedge_mono hf (g:=fun _ _ => C) (r2_const _) fun x y hx hy hxy =>
    (abs_le.mp (hh x y hx hy hxy)).2
  have hl := wedge_mono (f:=fun _ _ => -C) (r2_const _) hf fun x y hx hy hxy =>
    (abs_le.mp (hh x y hx hy hxy)).1
  rw [wedge_const hr] at hu hl
  exact abs_le.mpr ⟨by linarith,hu⟩

lemma rb (h : tri u v) : 1-u-v ≤ 1 := by linarith [h.1,h.2.1]

lemma stretch_wedge (f : Binary) (hu : 0 ≤ u) :
    wedge u f = u^2*wedge 1 (fun x y => f (u*x) (u*y)) := by
  rw [wedge,Low.scale_unit _ hu,wedge,pow_two,mul_assoc]
  congr 1
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by
    rw [show u-u*x=u*(1-x) by ring,Low.scale_interval _ (sub_nonneg.mpr hx.2) hu]

lemma section_point {x y z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hyz : tri y z) :
    solid x ((1-x)*y) ((1-x)*z) := by
  have hp := sub_nonneg.mpr hx.2
  exact ⟨hx.1,mul_nonneg hp hyz.1,mul_nonneg hp hyz.2.1,by
    linarith only [mul_le_mul_of_nonneg_left hyz.2.2 hp]⟩

end
end MaynardTaoAnalytic.Quartic

