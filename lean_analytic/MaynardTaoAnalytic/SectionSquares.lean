module

public import MaynardTaoAnalytic.SectionCoefficients
public import MaynardTaoAnalytic.BernsteinEnvelope

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The individual exact moment checks bound the square of
each section in the radial Bernstein expansion. -/
open Set Certificate Grid Relative
namespace Section

def component (j : ℕ) (x y : ℝ) := val x y (diff j) / constant

lemma component_cont (j : ℕ) : R2 (component j) :=
  R2.cont (f:=component j) ((continuous_val _).div_const _)

lemma constant_pos : 0 < (constant:ℝ) := by
  have hd := digits_pos
  unfold constant Grid.denom
  push_cast;positivity

lemma check_means {j : ℕ} (h : check j = true) :
    wedge 1 (fun x y => component j x y ^ 2) ≤ (level j:ℝ)/1000000000 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  have hm := mass_result (N:=104) zero_le_one 0 0 0 (numerator j) h.1
  rw [← Int.cast_one (R:=ℝ),code_val] at hm
  have hg : 0 < (massDen 104 0 0 0:ℝ) := by unfold massDen;positivity
  have hc := constant_pos
  have he (x y : ℝ) : weight2 (↑(1:ℤ)) 0 0 0 x y*val x y (numerator j) =
      (constant:ℝ)^2*component j x y^2 := by
    simp only [weight2,pow_zero,one_mul,numerator,times_val,component]
    field_simp
  simp_rw [he] at hm
  rw [wedge_scale] at hm
  push_cast at hm
  have hh : 1000000000*(encode 1 (massArray 104 0 0 0 (numerator j)):ℝ) ≤
      level j * (massDen 104 0 0 0:ℝ) * (constant:ℝ)^2 := by exact_mod_cast h.2
  rw [hm] at hh
  rw [le_div_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_left _ (mul_pos hg (sq_pos_of_pos hc))
  linarith only [hh]

theorem component_bound (j : ℕ) (hj : j ≤ 22) :
    wedge 1 (fun x y => component j x y ^ 2) ≤ (level j:ℝ)/1000000000 :=
  check_means (all_pass j hj)

end Section

end
end MaynardTaoAnalytic.Quartic

