module

public import MaynardTaoAnalytic.ThreeMoments

@[expose] public section

namespace MaynardTaoAnalytic.Enclosure
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An enclosure of width 10^(-40). Both endpoints are rationals,
and the strict inequalities are conclusions in the original space. -/
open Quartic Grid Gap

lemma arithmetic {A B C : ℝ}
    (ha : (X:ℝ) = allMoments*A) (hb : (Y:ℝ) = allMoments*B)
    (hc : (Z:ℝ) = allMoments*C) :
    3/2*B<C ∧ (L/(den:ℝ))*B<C ∧
    (2*(L/(den:ℝ))-3/2)*C-(L/(den:ℝ))^2*B+3*(C-2*(L/(den:ℝ))*B+(L/(den:ℝ))^2*A) <
      ((L+1)/(den:ℝ))*(C-3/2*B) := by
  have hp : (0:ℝ) < den := by exact_mod_cast den_pos
  have ht : 3*(Y:ℝ)<2*(Z:ℝ) ∧ (L:ℝ)*Y < den*(Z:ℝ) ∧
      (4*(L:ℝ)-3*den)*den*Z-2*(L:ℝ)^2*Y+
        6*((den:ℝ)^2*Z-2*L*den*Y+(L:ℝ)^2*X) <
        ((L:ℝ)+1)*den*(2*Z-3*Y) := by
    exact_mod_cast integer_test
  rw [ha,hb,hc] at ht
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ all_pos.le
    linarith only [ht.1]
  · field_simp
    apply lt_of_mul_lt_mul_left _ all_pos.le
    linarith only [ht.2.1]
  field_simp
  apply lt_of_mul_lt_mul_left _ all_pos.le
  linarith only [ht.2.2]

theorem bracket : (L:ℝ)/den < Mk_val 3 ∧ Mk_val 3 < ((L:ℝ)+1)/den := by
  have hh := arithmetic X_eq Y_eq Z_eq
  have hs (x y : ℝ) : p x y=p y x :=
    (identical symmetry x y).trans (val_swap _ _ _)
  exact from_moments (p:=p) (continuous_val _) hs q_reg rfl rfl rfl
    hh.1 hh.2.1 hh.2.2

theorem norm_three_40 :
    16464404872946082141523754415798870600762 < (10:ℝ)^40*Mk_val 3 ∧
    (10:ℝ)^40*Mk_val 3 < 16464404872946082141523754415798870600763 := by
  have h := bracket
  norm_num [L,den] at h
  constructor <;> linarith only [h]

end
end MaynardTaoAnalytic.Enclosure

