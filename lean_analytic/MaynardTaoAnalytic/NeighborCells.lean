module

public import MaynardTaoAnalytic.PositiveForms

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Diagonal and neighboring blocks of the variational trial. -/
open Finset
variable {n m : ℕ} {F : Vec m → ℝ} {S : Finset (Fin (n+1))} {t R : ℝ}

def embed (e : Listing S m) : Fin m ↪ Fin (n+1) :=
  ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩

lemma cell_le (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+(↑(n+1:ℕ):ℝ)*t ≤ 1) (e : Listing S m) (x : Vec (n+1)) :
    cell e t R F x ≤ level (n+1) t R F x := by
  rw [← copy_eq hf.sym e]
  exact single_le_sum (f:=fun U => copyIn U t R F x)
    (fun _ _ => (copy_good hf.toRegular ht hR hcap _).pos x) (sets_mem.mpr (order_card e))

lemma level_diagonal (hf : UnitTrial F) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+(↑(n+1:ℕ):ℝ)*t ≤ 1) :
    levelMass (n+1) m t R * (R*power F) ≤
      form (level (n+1) t R F) (level (n+1) t R F) := by
  let A := level (n+1) t R F
  have ha : Regular A := level_good hf.toRegular ht hR hcap
  have hp (S : Finset (Fin (n+1))) (_ : S ∈ sets (n+1) m) := copy_good hf.toRegular ht hR hcap S
  have h (S : Finset (Fin (n+1))) (hs : S ∈ sets (n+1) m) :
      cellVolume (n+1) m t R * (R*power F) ≤ form (copyIn S t R F) A := by
    obtain ⟨e⟩ := listing_exists (sets_mem.mp hs)
    rw [copy_eq hf.sym e]
    have he := cell_regular hf.toRegular e ht hR hcap
    refine le_trans ?_ (short_row he ha (embed e) (H:=fun _ => cell e t R F)
      (fun _ => he) (fun _ => cell_le hf ht hR hcap e))
    change _ ≤ ∑ j, energy (e j) (cell e t R F)
    simp_rw [cell_energy_eq e ht hR,← Finset.mul_sum];exact le_rfl
  have hh := sum_le_sum h
  rw [sum_const,sets_card,nsmul_eq_mul,← mul_assoc,← form_sum_left hp ha] at hh
  exact hh

lemma level_neighbor {F : Vec (m+1) → ℝ} {G : Vec m → ℝ}
    (hf : UnitTrial F) (hg : UnitTrial G) (ht : 0 < t) (hR : 0 < R)
    (hcap : R+(↑(n+1:ℕ):ℝ)*t ≤ 1) :
    levelMass (n+1) (m+1) t R * ((↑(m+1:ℕ):ℝ)*t*overlap F G) ≤
      form (level (n+1) t R F) (level (n+1) t R G) := by
  let A := level (n+1) t R G
  have ha : Regular A := level_good hg.toRegular ht hR hcap
  have hp (S : Finset (Fin (n+1))) (_ : S ∈ sets (n+1) (m+1)) := copy_good hf.toRegular ht hR hcap S
  have h (S : Finset (Fin (n+1))) (hs : S ∈ sets (n+1) (m+1)) :
      cellVolume (n+1) (m+1) t R * ((↑(m+1:ℕ):ℝ)*t*overlap F G) ≤ form (copyIn S t R F) A := by
    obtain ⟨e⟩ := listing_exists (sets_mem.mp hs)
    rw [copy_eq hf.sym e]
    refine le_trans ?_ (short_row (cell_regular hf.toRegular e ht hR hcap) ha (embed e)
      (H:=fun j => cell (dropListing e j) t R G)
      (fun j => cell_regular hg.toRegular _ ht hR hcap)
      (fun j => cell_le hg ht hR hcap (dropListing e j)))
    change _ ≤ ∑ j,∫ x,cell e t R F x * line (e j) (cell (dropListing e j) t R G) x
    simp_rw [cell_overlap hf hg.toRegular e ht hR,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by ring)
  have hh := sum_le_sum h
  rw [sum_const,sets_card,nsmul_eq_mul,← mul_assoc,← form_sum_left hp ha] at hh
  exact hh

end
end MaynardTaoAnalytic.Rates
