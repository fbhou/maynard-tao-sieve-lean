module

public import MaynardTaoAnalytic.RankFour
public import MaynardTaoAnalytic.QuantitativeGaps

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Paper IV, Theorem 1.3(b). The equality at the threshold in
dimension four uses no approximate eigenvalue hypothesis. -/
open Set Low Gap

theorem second_four : second 2 = Mk_val 3 := by
  have he : 1+(Mk_val 3-1) = Mk_val 3 := by ring
  exact le_antisymm ((marginal_rank_four.second_le he.ge).trans_eq he)
    ((boundary 2).symm.le.trans (B_const_le_lambda2 (units_pos 4)))

theorem dimension_four :
    spectrum ℝ (A_u (units 4)) ∩ Ioi (Mk_val 3) = {Mk_val 4} ∧
      gap 2 = Mk_val 4-Mk_val 3 ∧
      ∀ g : L2Simplex 4,A_u (units 4) g = Mk_val 4 • g →
        ∃ c : ℝ,g = c • Fhat (units_pos 4) := by
  have h := exact_of_second second_four.le
  refine ⟨h.1,h.2,fun g he => maximizer_unique (units_pos 4) ?_ he (Fhat_spec (units_pos 4)).2.2⟩
  exact norm_ne_zero_iff.mp (by rw [(Fhat_spec _).1];norm_num)

theorem exact_upper_spectrum {k : ℕ} (hk : k+1=3 ∨ k+1=4) :
    spectrum ℝ (A_u (units (k+1))) ∩ Ioi (Mk_val k) = {Mk_val (k+1)} ∧
    gamma (k+1) = Mk_val (k+1) - Mk_val k ∧
    ∃ F : L2Simplex (k+1), ‖F‖ = 1 ∧ A_u (units (k+1)) F=Mk_val (k+1) • F ∧
      ∀ g : L2Simplex (k+1),A_u (units (k+1)) g=Mk_val (k+1) • g → ∃ c : ℝ,g=c • F := by
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · have ht := Fhat_spec (units_pos 3)
    exact ⟨dimension_three.1,dimension_three.2.1,_,ht.1,ht.2.2,dimension_three.2.2⟩
  have ht := Fhat_spec (units_pos 4)
  exact ⟨dimension_four.1,dimension_four.2.1,_,ht.1,ht.2.2,dimension_four.2.2⟩

theorem gap_four_range :
    19896738/100000000 < gamma 4 ∧ gamma 4 < 19896792/100000000 := by
  have hh := abs_le.mp norm_three
  norm_num [target,digits,guess] at hh
  change _ < gap 2 ∧ gap 2 < _
  rw [dimension_four.2.1]
  constructor <;> linarith only [hh,Certificate.lower4,Certificate.top4]

end
end MaynardTaoAnalytic.Quartic

