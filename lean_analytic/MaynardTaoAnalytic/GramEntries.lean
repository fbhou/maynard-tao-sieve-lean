module

public import MaynardTaoAnalytic.GramMoments
public import MaynardTaoAnalytic.GramPair00
public import MaynardTaoAnalytic.GramPair10
public import MaynardTaoAnalytic.GramPair11
public import MaynardTaoAnalytic.GramPair20
public import MaynardTaoAnalytic.GramPair21
public import MaynardTaoAnalytic.GramPair22

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Verification of the 18 moment polynomials, with reflection
of the indices by symmetry. -/
namespace Angular

def entry (i j k : ℕ) := data (max i j) (min i j) k

lemma checked {i j k : ℕ} (hi : i ≤ 2) (h : j ≤ i) (hk : k ≤ 2) :
    (combined i j k - data i j k).zero = true := by
  rcases (show (i=0 ∧ j=0) ∨ (i=1 ∧ j=0) ∨ (i=1 ∧ j=1) ∨
      (i=2 ∧ j=0) ∨ (i=2 ∧ j=1) ∨ (i=2 ∧ j=2) by omega) with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact checked00 _ hk
  · exact checked10 _ hk
  · exact checked11 _ hk
  · exact checked20 _ hk
  · exact checked21 _ hk
  · exact checked22 _ hk

lemma entry_val {R : ℝ} (hr : 0 ≤ R) {i j k : ℕ} (hi : i ≤ 2) (hj : j ≤ 2) (hk : k ≤ 2) :
    (entry i j k).ev R = moment R i j k := by
  unfold entry
  rw [← Certificate.RP.equal (checked (max_le hi hj) (min_le_max) hk) R,
    combined_eval hr _ _ _ (by omega)]
  rcases le_total i j with h|h
  · rw [max_eq_right h,min_eq_left h,moment_swap]
  rw [max_eq_left h,min_eq_right h]

end Angular

end
end MaynardTaoAnalytic.Quartic

