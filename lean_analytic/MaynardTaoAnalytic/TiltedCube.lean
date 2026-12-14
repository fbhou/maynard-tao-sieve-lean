module

public import MaynardTaoAnalytic.TripleProjection

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Algebraic change of weight on the unit cube. The image is
zero outside the simplex and the denominators are positive globally. -/
open Set Relative
namespace Cube

def shrink (x : ℝ) := (max 1 (stretch x))⁻¹
def tilt (F : Ternary) (x y z : ℝ) :=
  if x+y+z ≤ 1 then F x y z * (shrink x*shrink y*shrink z) else 0

lemma shrink_reg : R1 shrink := by
  have hi : Continuous shrink := Continuous.inv₀ (continuous_const.max stretch_cont)
    fun _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'
  intro α _ x hx
  exact R1.cont (f:=shrink) hi hx

lemma shrink_eq {x : ℝ} (h : 0 ≤ x) : shrink x=(stretch x)⁻¹ := by
  rw [shrink,max_eq_right (stretch_one h)]

variable {F : Ternary} {q : Binary}

lemma tilt_reg (hf : R3 F) : R3 (tilt F) := fun hx hy hz =>
  bIf ((hf hx hy hz).mul (((shrink_reg hx).mul (shrink_reg hy)).mul (shrink_reg hz)))
    (BFn.const _) (measurableSet_le ((hx.meas.add hy.meas).add hz.meas) measurable_const)

lemma tilt_sym (hf : S3 F) : S3 (tilt F) := by
  refine ⟨tilt_reg hf.reg,?_,?_⟩
  · intro x y z;rw [tilt,tilt,hf.flip x y z,add_comm x y,mul_comm (shrink x)]
  intro x y z
  rw [tilt,tilt,hf.cycle x y z,show x+y+z=y+z+x by ring,
    show shrink x*shrink y*shrink z=shrink y*shrink z*shrink x by ring]

lemma tilt_action (F : Ternary) {x y z : ℝ} (h : solid x y z) :
    tilt F x y z * (stretch x*stretch y*stretch z) = F x y z := by
  have hp {t : ℝ} (ht : 0 ≤ t) : 0 < stretch t := zero_lt_one.trans_le (stretch_one ht)
  rw [tilt,ite_eq_left h.2.2.2,shrink_eq h.1,shrink_eq h.2.1,shrink_eq h.2.2.1]
  have hx := hp h.1
  have hy := hp h.2.1
  have hz := hp h.2.2.1
  field_simp

lemma tilt_support (F : Ternary) {x y z : ℝ} (h : 1 < x+y+z) : tilt F x y z=0 := by
  rw [tilt,ite_eq_right (not_le.mpr h)]

lemma slice_int (F : Ternary) (x : ℝ) (f : Binary)
    (hv : ∀ y z,tilt F x y z=0 → f y z=0) (hx : 0 ≤ x) :
    sheet f = wedge (1-x) f := by
  rw [embed_wedge _ (sub_le_self 1 hx)]
  exact setIntegral_congr_fun measurableSet_Icc fun y _ =>
    setIntegral_congr_fun measurableSet_Icc fun z _ => by
      split
      · rfl
      next h => exact hv y z (tilt_support F (by linarith))

lemma a_tilt (F : Ternary) {x y : ℝ} (h : tri x y) :
    Low.lineTest (1-x-y) psi (F x y) = N * a (tilt F) x y * (stretch x*stretch y) := by
  have hh : 1-x-y ≤ 1 := rb h
  rw [a,← project_int,← integral_mul_const,Low.lineTest,← cut_upper _ hh]
  refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
  split
  · next he =>
    have ht : solid x y z := h.third ⟨hz.1,he⟩
    rw [factor1,← tilt_action F ht];ring
  next he => rw [tilt_support F (by linarith)];ring

lemma b_formula (F : Ternary) (x : ℝ) :
    N*b F x = sheet (fun y z => F x y z*axis y z) := by
  rw [b,← project_int,sheet]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  rw [a,project,div_mul_eq_mul_div,← integral_mul_const,← integral_div]
  exact setIntegral_congr_fun measurableSet_Icc fun z _ => by unfold axis;ring

def trace (q : Binary) (F : Ternary) (x : ℝ) :=
  wedge (1-x) (fun y z => channel q x y z*F x y z)

lemma trace_reg (hq : R2 q) (hf : R3 F) : R1 (trace q F) := by
  intro α _ x hx
  unfold trace
  exact bWedge ((BFn.const _).sub hx) fun hy hz =>
    (channel_reg hq ((hx.comp measurable_fst).comp measurable_fst) hy hz).mul
      (hf ((hx.comp measurable_fst).comp measurable_fst) hy hz)

lemma b_decomposition (hq : R2 q) (hf : R3 F) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    N*b (tilt F) x =
      wedge (1-x) (fun y z => tilt F x y z*error2 q x y z)+chosen x/stretch x*trace q F x := by
  have h₁ : R2 (fun y z => tilt F x y z*error2 q x y z) := fun hy hz =>
    (tilt_reg hf (BFn.const _) hy hz).mul (error_slice hq x hy hz)
  have h₂ : R2 (fun y z => chosen x/stretch x*(channel q x y z*F x y z)) := fun hy hz =>
    (BFn.const _).mul ((section_reg hq x hy hz).mul (hf (BFn.const _) hy hz))
  rw [b_formula,slice_int F x _ (fun y z he => by rw [he,zero_mul]) hx.1,trace,
    ← wedge_scale,← wedge_add h₁ h₂]
  apply wedge_congr
  intro y z hy hz hs
  have ht : solid x y z := ⟨hx.1,hy,hz,by linarith⟩
  have hp := zero_lt_one.trans_le (stretch_one hx.1)
  rw [← tilt_action F ht]
  unfold error2 channel joint
  field_simp;ring

end Cube

end
end MaynardTaoAnalytic.Quartic

