module

public import Mathlib.Combinatorics.Hall.Finite
public import MaynardTaoAnalytic.SelectTypical

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Lower coordinatewise matching by a finite Hall argument.
The sets of admissible partners are nested, so their cardinalities
are controlled by a single empirical distribution function. -/
open Finset
variable {n : ℕ} {u v : Vec n} {a b : ℝ}

def Below (v u : Vec n) := ∀ q ∈ Set.Icc (0:ℝ) 1,cdf u q ≤ cdf v q

lemma Below.permutation (h : Below v u) (hu : ∀ i,u i ∈ Set.Icc (0:ℝ) 1)
    (hn : (0:ℝ) < n) : ∃ σ : Equiv.Perm (Fin n),∀ i,v i ≤ u (σ i) := by
  let P := fun i => univ.filter (fun j => v j ≤ u i)
  have h₁ (i) : (univ.filter fun j => u j ≤ u i).card ≤ (P i).card := by
    have he := h _ (hu i)
    rw [cdf,cdf,div_le_div_iff_of_pos_right hn] at he
    exact Nat.cast_le.mp he
  have h₂ (S : Finset (Fin n)) : S.card ≤ (S.biUnion P).card := by
    rcases S.eq_empty_or_nonempty with hz|hp
    · simp [hz]
    obtain ⟨i,hi,hmax⟩ := exists_max_image S u hp
    have hsub : S ⊆ univ.filter (fun j => u j ≤ u i) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,hmax j hj⟩
    have hsub' : P i ⊆ S.biUnion P :=
      fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
    exact (card_le_card hsub).trans ((h₁ i).trans (card_le_card hsub'))
  obtain ⟨f,hf,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' P).mp h₂
  let σ := Equiv.ofBijective f (show Function.Bijective f from ⟨hf,Finite.surjective_of_injective hf⟩)
  refine ⟨σ.symm,fun i => ?_⟩
  have he : v (σ (σ.symm i)) ≤ u (σ.symm i) := (mem_filter.mp (hm _)).2
  rwa [Equiv.apply_symm_apply] at he

lemma quant_order (hb : 0 < b) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : quantile b x ≤ quantile b y) : x ≤ y := by
  rw [quantile_formula hb.le hx,quantile_formula hb.le hy,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact le_of_mul_le_mul_left (by linarith : b*x ≤ b*y) hb

lemma Down.dominates {F : Vec n → ℝ} (hF : Down F) (hb : 0 < b)
    {x y : Vec n} (hn : (0:ℝ) < n) (hx : x ∈ simplex n) (hy : ∀ i,0 ≤ y i)
    (ht : Typical (quant b x) a) (h : Below (quant b y) (quant b x)) : F x ≤ F y := by
  obtain ⟨σ,hσ⟩ := h.permutation (fun i => ⟨(ht.inside i).1.le,(ht.inside i).2.le⟩) hn
  have he : ∀ i,y i ≤ (x ∘ σ) i :=
    fun i => quant_order hb (hy _) (hx.1 _) (hσ i)
  exact (hF.sym x σ).symm.le.trans (hF.dec _ _ hy he)

end
end MaynardTaoAnalytic.Gap

