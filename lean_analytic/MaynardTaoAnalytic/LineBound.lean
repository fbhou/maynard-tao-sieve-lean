module

public import MaynardTaoAnalytic.LineGain
public import MaynardTaoAnalytic.TraceBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The one-coordinate form is bounded by the first projection
after the algebraic change of weight. -/
open Set Relative Low
namespace Cube

lemma line_bound {u : Unary} {L : ℝ} (hf : R1 u) (hL : L ∈ I) :
    gain L u ≤ (lineTest L psi u)^2/budget L + 175/1000*lineMoment L u := by
  let v := (Icc 0 L).indicator u
  have h₁ : gain L v = gain L u := by
    unfold Low.gain
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    have he : (∫ y in Icc 0 (L-x),v y) = ∫ y in Icc 0 (L-x),u y :=
      setIntegral_congr_fun measurableSet_Icc fun y hy =>
        indicator_of_mem (show y ∈ Icc (0:ℝ) L from ⟨hy.1,hy.2.trans (sub_le_self _ hx.1)⟩) u
    rw [he,show v x = u x from indicator_of_mem hx _]
  have h₂ : lineTest L psi v = lineTest L psi u :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [show v x = u x from indicator_of_mem hx _]
  have h₃ : lineMoment L v = lineMoment L u :=
    setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [show v x = u x from indicator_of_mem hx _]
  have hh := line_cost (f:=v) (hf.cut 0 L) hL
  rw [h₁,h₂,h₃] at hh
  have hp : 0 ≤ lineMoment L u := setIntegral_nonneg measurableSet_Icc fun _ ht =>
    mul_nonneg ht.1 (sq_nonneg _)
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) hL.2) hp))

lemma budget_lower {x y : ℝ} (h : tri x y) :
    4575/10000 * (stretch x*stretch y)^2 ≤ budget (1-x-y) := by
  have hx := stretch_one h.1
  have hy := stretch_one h.2.1
  have hl : stretch x*stretch y ≤ (1+39/200*(1-(1-x-y)))^2 := by
    unfold stretch
    linarith only [sq_nonneg (x-y)]
  rw [budget,show 4=(2:ℕ)*2 by decide,pow_mul]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hl 2) (by norm_num)

lemma budget_line (F : Ternary) {x y : ℝ} (h : tri x y) :
    (lineTest (1-x-y) psi (F x y))^2/budget (1-x-y) ≤
      409/1000*N*a (tilt F) x y^2 := by
  have hp := N_pos
  have hl : N ≤ 409/1000*(4575/10000) := by norm_num [N]
  have hu := budget_pos (show 1-x-y ∈ I from ⟨h.base,rb h⟩)
  rw [a_tilt F h,div_le_iff₀ hu]
  have hh := mul_le_mul_of_nonneg_left (budget_lower h)
    (show 0 ≤ 409/1000*N*a (tilt F) x y^2 by positivity)
  refine le_trans ?_ hh
  linarith only [mul_le_mul_of_nonneg_right hl (show
    0 ≤ N*a (tilt F) x y^2*(stretch x*stretch y)^2 by positivity)]

lemma triangle_to_sheet {u : Binary} (hr : R2 u) :
    wedge 1 (fun x y => u x y^2) ≤ sheet (fun x y => u x y^2) := by
  have hh : R2 (fun x y => if x+y ≤ 1 then u x y^2 else 0) := fun hx hy =>
    bIf (hr hx hy).sq (BFn.const _) (measurableSet_le (hx.meas.add hy.meas) measurable_const)
  have hd : R2 (fun x y => u x y^2) := fun hx hy => (hr hx hy).sq
  rw [wedge_rect]
  exact sheet_open hh hd fun x _ y _ => by split <;> [rfl;exact sq_nonneg _]

lemma gain_tri (F : Ternary) (hf : S3 F) :
    cone 1 (lineGain F) ≤
      (409/1000*N)*sheet (fun x y => a (tilt F) x y^2)+175/1000*cone 1 (position F) := by
  let u := a (tilt F)
  have hu : R2 u := fun hx hy => a_reg (F:=tilt F) (tilt_reg hf.reg) hx hy
  let d := fun x y => ∫ z in Icc 0 (1-x-y),position F z x y
  let g := fun x y => ∫ z in Icc 0 (1-x-y),lineGain F z x y
  have hd : R2 d := fun hx hy => R3.moving (f:=fun x y z => position F z x y)
    (fun hx hy hz => position_reg hf.reg hz hx hy) 1 hx hy
  have hg : R2 g := fun hx hy => R3.moving (f:=fun x y z => lineGain F z x y)
    (fun hx hy hz => gain_reg hf.reg hz hx hy) 1 hx hy
  have ha : R2 (fun x y => 409/1000*N*u x y^2) := fun hx hy => (BFn.const _).mul (hu hx hy).sq
  have hb : R2 (fun x y => 175/1000*d x y) := fun hx hy => (BFn.const _).mul (hd hx hy)
  have hc : R2 (fun x y => 409/1000*N*u x y^2 + 175/1000*d x y) :=
    fun hx hy => (ha hx hy).add (hb hx hy)
  rw [third_row (gain_reg hf.reg),third_row (position_reg hf.reg)]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (triangle_to_sheet hu)
    (by have := N_pos;positivity)) le_rfl)
  rw [← wedge_scale,← wedge_scale,← wedge_add ha hb]
  apply wedge_mono hg hc
  intro x y hx hy hxy
  have h : tri x y := ⟨hx,hy,hxy⟩
  unfold g
  rw [one_gain hf,one_pos hf]
  exact (line_bound (u:=F x y) (R3.section₃ (f:=F) hf.reg x y) ⟨h.base,rb h⟩).trans
    (add_le_add (budget_line F h) le_rfl)

end Cube

end
end MaynardTaoAnalytic.Quartic

