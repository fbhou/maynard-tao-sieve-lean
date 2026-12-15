module

public import MeshBands

@[expose] public section
namespace XorOpenProblems.PriceTable

noncomputable section

def hx (i j : Nat) := digit (book.h[i]?.getD 0) (min j 400)
def bx (i j : Nat) := digit (book.b[i]?.getD 0) (min j 400)
def cx (i j : Nat) := digit (book.c[400-i]?.getD 0) (min j 400)

def border (i : Nat) := if i=0 then 105000000 else if i<300 then 89200000 else 100000000

def goodNode (i j : Nat) : Bool :=
  let h := hx i j
  let b := bx i j
  let c := cx i j
  decide (70000000 ≤ c ∧ c ≤ b ∧ b ≤ h ∧ h ≤ 1100000000) &&
  decide (min 400 (j+1)*100000000 ≤ min 400 (j+1)*h+4480000000) &&
  decide (i=0 ∨ 300 ≤ i → 100000000 ≤ h) &&
  decide (i=400 → h=100000000) &&
  decide (j=400 → h=border i) &&
  decide (0<j → 2*b+hx i (j-1)+hx i (j+1) ≤ 4*h) &&
  decide (0<i ∧ i<400 → 2*c+bx (i-1) j+bx (i+1) j ≤ 4*b) &&
  decide (i=0 → c=b ∧ 100000000 ≤ b ∧ bx 0 (j+1) ≤ b ∧ bx 1 j ≤ b)

def checkN (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => f k && checkN f k

theorem checkN_all {f : Nat → Bool} {n : Nat} (h : checkN f n = true)
    (i : Nat) (hi : i<n) : f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [checkN,Bool.and_eq_true] at h
    by_cases hh : i=n
    · rw [hh];exact h.1
    exact ih h.2 (by omega)

def checkGuards (start len : Nat) : Bool :=
  checkN (fun j => checkN (goodNode (start+j)) 401) len

def Guarded (start len : Nat) : Prop :=
  ∀ i j, start ≤ i → i < start+len → j ≤ 400 → goodNode i j = true

theorem guarded (start len : Nat) (hg : checkGuards start len = true) : Guarded start len := by
  intro i j hi hi' hj
  have h := checkN_all hg (i-start) (by omega)
  rw [Nat.add_sub_of_le hi] at h
  exact checkN_all h j (by omega)

theorem guarded_add (start m n : Nat) (h : Guarded start m) (g : Guarded (start+m) n) :
    Guarded start (m+n) := by
  intro i j hi hi' hj
  by_cases h' : i < start+m
  · exact h i j hi h' hj
  exact g i j (by omega) (by omega) hj

end
end XorOpenProblems.PriceTable
