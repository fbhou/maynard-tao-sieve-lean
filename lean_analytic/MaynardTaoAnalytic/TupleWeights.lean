module

public import MaynardTaoAnalytic.LengthEstimate

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Tuple weights. Repetitions are allowed, so the sum of the
monomials is exactly a power of the sum of squares. -/
open Finset

abbrev Picks (n p : ℕ) := Fin (p+1) → Fin n
variable {n p : ℕ} (I : Picks n p) (x : Vec n)
def total (I : Picks n p) (x : Vec n) := ∑ a,x (I a)
def monoSq (I : Picks n p) (x : Vec n) := ∏ a,x (I a)^2
def divided (I : Picks n p) (x : Vec n) := monoSq I x / total I x
def restSq (I : Picks n p) (x : Vec n) (a : Fin (p+1)) := ∏ j ∈ univ.erase a,x (I j)^2

variable {x}

lemma mono_test : Test (monoSq I) := by
  refine ⟨by unfold monoSq;fun_prop,fun x hx =>
    ⟨prod_nonneg (fun _ _ => sq_nonneg _),?_⟩⟩
  exact prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ =>
    pow_le_one₀ (hx.1 _) (simplex_subset_unitCube _ hx (I j) trivial).2

lemma total_pos (hx : x ∈ simplex n) : 0 ≤ total I x := sum_nonneg fun _ _ => hx.1 _

lemma total_weight (hx : x ∈ simplex n) : total I x * divided I x = monoSq I x := by
  by_cases h : total I x = 0
  · have hi : x (I 0) ≤ total I x :=
      single_le_sum (f:=fun j => x (I j)) (fun _ _ => hx.1 _) (mem_univ 0)
    have hz : x (I 0) = 0 := (hi.trans h.le).antisymm (hx.1 _)
    rw [h,zero_mul,monoSq,← mul_prod_erase _ _ (mem_univ 0),hz]
    ring
  rw [divided,mul_div_cancel₀ _ h]

lemma divided_bound (a : Fin (p+1)) (hx : x ∈ simplex n) :
    divided I x ≤ x (I a) * restSq I x a := by
  have hr : 0 ≤ restSq I x a := prod_nonneg fun _ _ => sq_nonneg _
  have hi := hx.1 (I a)
  have ht := total_pos I hx
  rcases ht.eq_or_lt with h|h
  · rw [divided,← h,div_zero]
    exact mul_nonneg hi hr
  have he : x (I a) ≤ total I x :=
    single_le_sum (f:=fun j => x (I j)) (fun _ _ => hx.1 _) (mem_univ a)
  rw [divided,div_le_iff₀ h,monoSq,← mul_prod_erase _ _ (mem_univ a)]
  change x (I a)^2 * restSq I x a ≤ _
  linarith [mul_le_mul_of_nonneg_left he (mul_nonneg hi hr)]

lemma divided_test : Test (divided I) := by
  refine ⟨by unfold divided monoSq total;fun_prop,fun x hx =>
    ⟨div_nonneg ((mono_test I).range x hx).1 (total_pos I hx),?_⟩⟩
  have hr : restSq I x 0 ≤ 1 := prod_le_one₀ (fun _ _ => sq_nonneg _) fun j _ =>
    pow_le_one₀ (hx.1 _) (simplex_subset_unitCube _ hx (I j) trivial).2
  exact (divided_bound I 0 hx).trans
    ((mul_le_of_le_one_right (hx.1 _) hr).trans (simplex_subset_unitCube _ hx _ trivial).2)

lemma divided_fixed (J : Picks (n+1) p) {i : Fin (n+1)} (hi : i ∉ Set.range J) :
    Fixed i (divided J) := by
  intro x t
  have he (j) : Function.update x i t (J j) = x (J j) :=
    Function.update_of_ne (fun h => hi ⟨j,h⟩) _ _
  simp only [divided,monoSq,total,he]

lemma sum_mono (p : ℕ) (x : Vec n) : ∑ I : Picks n p,monoSq I x = z x^(p+1) :=
  (Fintype.sum_pow (fun i => x i^2) (p+1)).symm

lemma sum_rest (x : Vec n) (a : Fin (p+1)) (g : Fin n → ℝ) :
    ∑ I : Picks n p,g (I a) * restSq I x a = (∑ i,g i) * z x ^ p := by
  let v (j : Fin (p+1)) (i : Fin n) := if j = a then g i else x i^2
  have h := Fintype.prod_sum (κ := fun _ : Fin (p+1) => Fin n) v
  have h₁ (I : Picks n p) : ∏ j,v j (I j) = g (I a)*restSq I x a := by
    rw [← mul_prod_erase _ _ (mem_univ a),show v a (I a) = g (I a) by simp [v]]
    exact congrArg (g (I a)* ·) (prod_congr rfl fun j hj => by simp [v,(mem_erase.mp hj).1])
  simp_rw [h₁] at h
  rw [← h,← mul_prod_erase _ _ (mem_univ a),show (∑ i,v a i) = ∑ i,g i by simp [v]]
  have h₂ : ∏ j ∈ univ.erase a,∑ i,v j i = ∏ _j ∈ univ.erase a,z x := by
    refine prod_congr rfl fun j hj => ?_
    simp only [v,ite_eq_right (mem_erase.mp hj).1,z]
  rw [h₂,prod_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,Nat.add_sub_cancel]

lemma sum_divided_bound (p : ℕ) (hx : x ∈ simplex n) :
    ∑ I : Picks n p,divided I x ≤ W x ^ p := by
  refine le_trans (sum_le_sum (s:=univ) fun I _ => divided_bound I 0 hx) ?_
  rw [sum_rest x 0 x]
  exact (mul_le_of_le_one_left (pow_nonneg (z_test.range x hx).1 p) hx.2).trans
    (pow_le_pow_left₀ (z_test.range x hx).1 (z_W x) p)

end
end MaynardTaoAnalytic.Moments
