module

public import MeshBook

@[expose] public section

namespace XorOpenProblems.PriceTable

/-! Integer inequalities for the price table. Each block uses
small kernel evaluations so that the maximum live memory stays
bounded independently of the total number of nodes. -/

noncomputable section
def band (i left : Nat) : Nat → Bool
  | 0 => true
  | n+1 => verify book i (left+n) && band i left n

def Checked (i left count : Nat) : Prop :=
  ∀ j : Nat, left ≤ j → j < left+count → verify book i j = true

theorem checked (i left count : Nat) (h : band i left count = true) :
    Checked i left count := by
  induction count with
  | zero => intro j h₁ h₂;omega
  | succ count ih =>
    rw [band,Bool.and_eq_true] at h
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le (show j ≤ left+count by omega) with he|he
    · rw [he];exact h.1
    exact ih h.2 j hj he

theorem merge (i left m n : Nat) (h : Checked i left m) (g : Checked i (left+m) n) :
    Checked i left (m+n) := by
  intro j hj hj'
  by_cases h' : j < left+m
  · exact h j hj h'
  exact g j (by omega) (by omega)

def Region (start len : Nat) : Prop :=
  ∀ i : Nat, start ≤ i → i < start+len → Checked i 0 401

theorem singleton (i : Nat) (h : Checked i 0 401) : Region i 1 := by
  intro j hj hj'
  rwa [show j=i by omega]

theorem combine (start m n : Nat) (h : Region start m) (g : Region (start+m) n) :
    Region start (m+n) := by
  intro i hi hi'
  by_cases h' : i < start+m
  · exact h i hi h'
  exact g i (by omega) (by omega)

end
end XorOpenProblems.PriceTable
