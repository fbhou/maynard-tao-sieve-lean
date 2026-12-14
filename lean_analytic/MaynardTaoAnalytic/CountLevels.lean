module

public import MaynardTaoAnalytic.CountLines

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The unnormalized sum over all choices of the active coordinates. -/
open Finset
variable {n m : ℕ} {S : Finset (Fin n)} {t R : ℝ} {F : Vec m → ℝ}

def sets (n m : ℕ) := (univ : Finset (Fin n)).powersetCard m

lemma sets_mem : S ∈ sets n m ↔ S.card = m := by simp [sets]

lemma sets_card (n m : ℕ) : (sets n m).card = n.choose m := by simp [sets]

def copyIn (S : Finset (Fin n)) (t R : ℝ) (F : Vec m → ℝ) : Vec n → ℝ :=
  if h : S.card = m then cell (listing_exists h).some t R F else fun _ => 0

def level (n : ℕ) (t R : ℝ) (F : Vec m → ℝ) : Vec n → ℝ :=
  fun x => ∑ S ∈ sets n m,copyIn S t R F x

def levelMass (n m : ℕ) (t R : ℝ) := n.choose m * cellVolume n m t R

lemma levelMass_pos (h : m ≤ n) (ht : 0 < t) (hR : 0 < R) :
    0 < levelMass n m t R := by
  have hp := Nat.choose_pos h
  unfold levelMass cellVolume; positivity

lemma copy_eq (hs : Sym F) (e : Listing S m) : copyIn S t R F = cell e t R F := by
  rw [copyIn,dite_eq_left (order_card e)]
  exact ordered_cell hs _ _

lemma copy_good (hf : Regular F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+n*t ≤ 1) (S : Finset (Fin n)) : Regular (copyIn S t R F) := by
  unfold copyIn;split
  · exact cell_regular hf _ ht hR hcap
  · exact Regular.zero _

lemma level_good (hf : Regular F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+n*t ≤ 1) : Regular (level n t R F) :=
  Regular.finite_sum _ (fun _ _ => copy_good hf ht hR hcap _)

lemma copy_class (hf : Regular F) (hR : 0 < R)
    {x : Vec n} (hx : copyIn S t R F x ≠ 0) :
    S = univ.filter (fun i => t ≤ x i) := by
  unfold copyIn at hx;split at hx
  · rename_i hm
    ext i;rw [mem_filter]
    constructor
    · exact fun h => ⟨mem_univ _,cell_active hf hR hx i h⟩
    · intro h
      by_contra he
      exact (not_lt.mpr h.2) ((cell_inside hx).1 i he).2
  exact (hx rfl).elim

lemma level_count (hf : Regular F) (hR : 0 < R) {x : Vec n}
    (hx : level n t R F x ≠ 0) : (univ.filter fun i => t ≤ x i).card = m := by
  obtain ⟨S,hs,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [← copy_class hf hR he]
  exact sets_mem.mp hs

lemma level_norm (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+n*t ≤ 1) : mass (level n t R F) = levelMass n m t R := by
  have hsum (x : Vec n) : (level n t R F x)^2 = ∑ S ∈ sets n m, (copyIn S t R F x)^2 := by
    rw [level,sq,sum_mul]
    refine sum_congr rfl fun S hS => ?_
    rw [Finset.mul_sum,sum_eq_single_of_mem S hS,sq]
    intro U _ hne
    by_cases hx : copyIn S t R F x = 0
    · rw [hx,zero_mul]
    have hzero : copyIn U t R F x = 0 := by
      by_contra hu
      exact hne ((copy_class hf.toRegular hR hu).trans (copy_class hf.toRegular hR hx).symm)
    rw [hzero,mul_zero]
  have hi (S : Finset (Fin n)) (_ : S ∈ sets n m) := (copy_good hf.toRegular ht hR hcap S).trial.sq
  rw [mass]
  simp_rw [hsum]
  rw [integral_finsetSum _ hi]
  have he (S) (hs : S ∈ sets n m) : mass (copyIn S t R F) = cellVolume n m t R := by
    obtain ⟨e⟩ := listing_exists (sets_mem.mp hs)
    rw [copy_eq hf.sym e,cell_mass hf e ht hR]
  change (∑ S ∈ sets n m,mass (copyIn S t R F)) = _
  rw [sum_congr rfl he,sum_const,sets_card,nsmul_eq_mul];rfl

end
end MaynardTaoAnalytic.Rates
