module

public import MaynardTaoAnalytic.LineBound

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Sum the three section estimates and convert the resulting
cube weight back to the original simplex. -/
open Set Relative
namespace Cube
variable {F : Ternary} {q : Binary}

def chargeOne (g : Ternary) (x y z : ℝ) := (22+184*x)/1000*g x y z^2
def chargeAll (g : Ternary) (x y z : ℝ) :=
  (1066+184*(x+y+z))/1000*g x y z^2

lemma charge_reg {g : Ternary} (hg : R3 g) : R3 (chargeOne g) := by
  intro α _ x y z hx hy hz
  have ha : R1 (fun t : ℝ => (22+184*t)/1000) := R1.cont (f:=fun t : ℝ => (22+184*t)/1000) (by fun_prop)
  exact (ha hx).mul (hg hx hy hz).sq

lemma charge_sum {g : Ternary} (hg : S3 g) :
    cubed (chargeAll g)=cubed (fun x y z => g x y z^2)+3*cubed (chargeOne g) := by
  have ha : R3 (fun x y z => g x y z^2) := fun hx hy hz => (hg.reg hx hy hz).sq
  have hb : R3 (chargeOne g) := charge_reg hg.reg
  have hc : R3 (turns (chargeOne g)) := fun hx hy hz => turns_reg hb hx hy hz
  rw [← cubed_turns hb,← cubed_add ha hc]
  apply cubed_congr
  intro x _ y _ z _
  unfold chargeAll turns chargeOne
  rw [hg.cycle z x y,← hg.cycle x y z];ring

lemma b_integral (hq : Profile q) (hf : R3 F) :
    N^2*(∫ x in Icc (0:ℝ) 1,b (tilt F) x^2) ≤
      cubed (chargeOne (tilt F))+20400*∫ x in Icc (0:ℝ) 1,trace q F x^2 := by
  have ha : R3 (chargeOne (tilt F)) := fun hx hy hz =>
    charge_reg (g:=tilt F) (tilt_reg hf) hx hy hz
  have hb : R1 (fun x => N^2*b (tilt F) x^2) :=
    fun hx => (BFn.const _).mul (b_reg (F:=tilt F) (tilt_reg hf) hx).sq
  have hc : R1 (fun x => 20400*trace q F x^2) :=
    fun hx => (BFn.const _).mul (trace_reg hq.reg hf hx).sq
  rw [cubed,← integral_const_mul,← integral_const_mul,← integral_add
    (cube_int1 ha) (hc.int 0 1)]
  refine setIntegral_mono_on (hb.int 0 1) ((cube_int1 ha).add (hc.int _ _))
    measurableSet_Icc fun t ht => ?_
  have hh := b_bound hq hf ht
  rw [sheet,← integral_const_mul] at hh
  simp only [chargeOne,integral_const_mul] at hh ⊢
  exact hh

lemma tilt_sum (hq : Profile q) (hf : S3 F) :
    3*N*sheet (fun x y => a (tilt F) x y^2) ≤ cubed (chargeAll (tilt F))+
      61200*∫ x in Icc (0:ℝ) 1,trace q F x^2 := by
  rw [charge_sum (tilt_sym hf)]
  linarith only [projection_bound (tilt_sym hf),b_integral hq hf.reg]

lemma product_weight {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    stretch (x+y+z) ≤ stretch x*stretch y*stretch z := by
  unfold stretch
  linarith only [mul_nonneg hx hy,mul_nonneg hx hz,mul_nonneg hy hz,
    mul_nonneg (mul_nonneg hx hy) hz]

lemma weighted_point (F : Ternary) {x y z : ℝ} (h : solid x y z) :
    409/1000 * chargeAll (tilt F) x y z ≤
      445/1000 * F x y z^2-175/1000*radiusCost F x y z := by
  have hi : x+y+z ∈ Icc (0:ℝ) 1 := ⟨by linarith [h.1,h.2.1,h.2.2.1],h.2.2.2⟩
  have ht : 0 ≤ stretch (x+y+z) := by linarith [stretch_one hi.1]
  have hp := pow_le_pow_left₀ ht (product_weight h.1 h.2.1 h.2.2.1) 2
  have hk : 0 ≤ (445-175*(x+y+z))/1000 := by linarith [hi.2]
  have hh := (total_cap hi).trans (mul_le_mul_of_nonneg_left hp hk)
  unfold chargeAll radiusCost
  rw [← tilt_action F h]
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (tilt F x y z))]

lemma weighted_sum (hf : S3 F) :
    409/1000*cubed (chargeAll (tilt F)) ≤
      445/1000 * square3 F-175/1000*cone 1 (radiusCost F) := by
  have h₁ : R3 (fun x y z => 445/1000*F x y z^2) :=
    fun hx hy hz => (BFn.const _).mul (hf.reg hx hy hz).sq
  have h₂ : R3 (fun x y z => 175/1000*radiusCost F x y z) :=
    fun hx hy hz => (BFn.const _).mul (radius_reg hf.reg hx hy hz)
  have h₃ : R3 (fun x y z => 409/1000*chargeAll (tilt F) x y z) := by
    have ha : R1 (fun t : ℝ => (1066+184*t)/1000) := R1.cont (f:=fun t : ℝ => (1066+184*t)/1000) (by fun_prop)
    intro α _ x y z hx hy hz
    exact (BFn.const _).mul ((ha ((hx.add hy).add hz)).mul (tilt_reg hf.reg hx hy hz).sq)
  rw [← cubed_scale,square3,← cone_scale,← cone_scale,← cone_sub h₁ h₂]
  refine le_trans (b:=cone 1 (fun x y z => 409/1000*chargeAll (tilt F) x y z)) ?_
    (cone_mono h₃ (fun hx hy hz => (h₁ hx hy hz).sub (h₂ hx hy hz))
      fun _ _ _ hx hy hz hs => weighted_point F ⟨hx,hy,hz,hs⟩)
  rw [embed_cone _ le_rfl]
  apply le_of_eq
  apply cubed_congr
  intro x _ y _ z _
  split
  · rfl
  next he => simp [chargeAll,tilt_support F (lt_of_not_ge he)]

theorem remainder_coercive (hq : Profile q) (hf : S3 F) {η : ℝ} (hn : Normal q F η) :
    1/5*length3 F^2-130000*η^2 ≤ deficit F F := by
  have ht := trace_bound hq hf hn
  have h₀ := mul_le_mul_of_nonneg_right three_range.1 (square3_nn F)
  rw [length3_sq,deficit_value hf]
  linarith only [h₀,square3_nn F,sq_nonneg η,ht,weighted_sum hf,tilt_sum hq hf,
    radius_three hf,gain_tri F hf]

end Cube

end
end MaynardTaoAnalytic.Quartic

