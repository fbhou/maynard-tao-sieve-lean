module

public import MaynardTaoAnalytic.FluxError

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The nonnegative defect on each section. The kernel linking
two points is integrated on a tetrahedron, so swapping the points
makes the nonnegative square explicit. -/
open Set Relative

variable {q p : Binary} {x y z : ℝ}

lemma Profile.lower (hq : Profile q) (h : tri x y) :
    1/2 ≤ q x y := by
  linarith only [(large_range h).1,(abs_le.mp (table_close h)).1,(abs_le.mp (hq.close h)).1]

def ratio (q p : Binary) (x y : ℝ) := p x y*(max (1/2) (q x y))⁻¹

lemma ratio_reg (hq : R2 q) (hp : R2 p) : R2 (ratio q p) := by
  have h : Continuous (fun t : ℝ => (max (1/2) t)⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun t => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
      (le_max_left _ _)))
  intro α _ x y hx hy
  exact (hp hx hy).mul (R1.cont h (hq hx hy))

lemma Profile.ratio_eq (hq : Profile q) (p : Binary) (h : tri x y) :
    channel p 0 x y = ratio q p x y*channel q 0 x y := by
  have hp := hq.lower h
  have hh : q x y ≠ 0 := by linarith
  rw [ratio,max_eq_right hp,channel,channel]
  field_simp

lemma Profile.base_nn (hq : Profile q) (h : tri x y) : 0 ≤ channel q 0 x y := by
  rw [channel,sub_zero]
  exact mul_nonneg h.base (by linarith [hq.lower h])

def tension (q p : Binary) (x y z : ℝ) :=
  channel p 0 x y * (ratio q p x y*channel q 0 x z-channel p 0 x z)

lemma tension_reg (hq : R2 q) (hp : R2 p) : R3 (tension q p) :=
  fun hx hy hz => (section_reg hp 0 hx hy).mul
    (((ratio_reg hq hp hx hy).mul (section_reg hq 0 hx hz)).sub (section_reg hp 0 hx hz))

lemma tension_nn (hq : Profile q) (hp : R2 p) : 0 ≤ cone 1 (tension q p) := by
  have h : R3 (tension q p) := tension_reg hq.reg hp
  have h' : R3 (fun x y z => tension q p x z y) := fun hx hy hz => h hx hz hy
  suffices hu : 0 ≤ cone 1 (tension q p)+cone 1 (fun x y z => tension q p x z y) by
    rw [← cone_tail h] at hu;linarith
  rw [← cone_add h h']
  apply cone_nonneg
  intro x y z hx hy hz hs
  have hs' : solid x y z := ⟨hx,hy,hz,hs⟩
  unfold tension
  rw [hq.ratio_eq p hs'.xy,hq.ratio_eq p hs'.xz]
  linarith only [mul_nonneg (mul_nonneg (hq.base_nn hs'.xy) (hq.base_nn hs'.xz))
    (sq_nonneg (ratio q p x y-ratio q p x z))]

lemma tension_int (hq : R2 q) (hp : R2 p) (x y : ℝ) :
    lastRow (tension q p) x y =
      channel p 0 x y * (ratio q p x y * short q 0 x y-short p 0 x y) := by
  have hi (q) (h : R2 q) : R1 (channel q 0 x) :=
    fun hz => channel_reg h (BFn.const _) (BFn.const _) hz
  unfold lastRow tension short
  rw [sub_zero,integral_const_mul,integral_sub
      ((R1.int (f:=channel q 0 x) (hi q hq) _ _).integrable.const_mul _)
      (R1.int (f:=channel p 0 x) (hi p hp) _ _),integral_const_mul]

lemma tension_eq (hq : Profile q) (hp : R2 p) (hs : ∀ x y,p x y=p y x) (ht : tri x y) :
    channel p 0 x y * flux (Mk_val 3) p 0 x y =
      lastRow (tension q p) x y + lastRow (tension q p) y x := by
  have h₀ := hq.flux_zero ht
  have h₁ := hq.ratio_eq p ht
  have hr : ratio q p y x = ratio q p x y := by rw [ratio,ratio,hq.sym y x,hs y x]
  rw [tension_int hq.reg hp,tension_int hq.reg hp,hr,channel_flip hs 0 y x]
  unfold flux at *
  rw [h₁]
  linear_combination ratio q p x y^2*channel q 0 x y*h₀

theorem pair_nonnegative (hq : Profile q) (hp : R2 p) (hs : ∀ x y,p x y=p y x) :
    0 ≤ wedge 1 (fun x y => channel p 0 x y*flux (Mk_val 3) p 0 x y) := by
  have hh : R2 (lastRow (tension q p)) :=
    fun hx hy => R3.moving (f:=tension q p) (tension_reg hq.reg hp) 1 hx hy
  have ht : R2 (fun x y => lastRow (tension q p) y x) := fun hx hy => hh hy hx
  have he : wedge 1 (fun x y => channel p 0 x y*flux (Mk_val 3) p 0 x y) =
      wedge 1 (fun x y => lastRow (tension q p) x y + lastRow (tension q p) y x) :=
    wedge_congr fun _ _ hx hy hz => tension_eq hq hp hs ⟨hx,hy,hz⟩
  rw [he,wedge_add hh ht,← wedge_swap hh]
  exact add_nonneg (tension_nn hq hp) (tension_nn hq hp)

end
end MaynardTaoAnalytic.Quartic

