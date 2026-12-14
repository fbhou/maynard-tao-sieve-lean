module

public import MaynardTaoAnalytic.LowRanks

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact cdf of the reference law over the central interval and a
one-sided estimate over the whole unit interval. -/
open Finset
variable {n : ℕ} {a r q : ℝ} {S : Finset (Fin n)}

lemma Reserve.outside_card (hs : Reserve S a r) :
    (Sᶜ.card:ℝ) = (n:ℝ)*(1-r) := by
  rw [card_compl,Nat.cast_sub (card_le_univ _),hs.card,Fintype.card_fin];ring

lemma Reserve.outside_prob (hs : Reserve S a r) (q : ℝ) :
    (S.card:ℝ)+(Sᶜ.card:ℝ)*(q/(1-r)) = (n:ℝ)*(r+q) := by
  have hp : 0 < 1-r := hs.small.trans hs.spare
  rw [hs.outside_card,hs.card]
  field_simp

lemma Reserve.center_le (hs : Reserve S a r) (u v : Vec n) (hq : 0 ≤ q) :
    center (squeeze S a r u v) q ≤ r+q := by
  rw [center,div_le_iff₀ hs.big,mul_comm (r+q),← hs.outside_prob q,← sum_add_sum_compl S,
    ← nsmul_eq_mul,← sum_const]
  have hc : ∑ _i ∈ S,(1:ℝ) = S.card := by simp
  rw [← hc]
  apply add_le_add
  · exact sum_le_sum fun i _ => (chance_range ((hs.cut u v).pos i) hq).2
  refine sum_le_sum fun i hi => ?_
  rw [squeeze,ite_eq_right (mem_compl.mp hi),chance]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (hs.small.trans hs.spare).le

lemma Reserve.center_eq (hs : Reserve S a r) (u v : Vec n) (h₁ : a ≤ q) (h₂ : q ≤ 1-r) :
    center (squeeze S a r u v) q = r+q := by
  have he : ∑ i ∈ S,chance (squeeze S a r u v i) q = S.card := by
    refine (sum_congr rfl (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
    intro i hi
    rw [chance,min_eq_right ((hs.squeeze_small hi u v).trans h₁),div_self ((hs.cut u v).pos i).ne']
  have hc : ∑ i ∈ Sᶜ,chance (squeeze S a r u v i) q = (Sᶜ.card:ℝ)*(q/(1-r)) := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => by
      rw [squeeze,ite_eq_right (mem_compl.mp hi),chance,min_eq_left h₂]
  rw [center,div_eq_iff hs.big.ne',← sum_add_sum_compl S,he,hc,mul_comm (r+q),hs.outside_prob]

lemma Reserve.support_bound (hs : Reserve S a r) (u v : Vec n) (i : Fin n) :
    squeeze S a r u v i ≤ 1-r := by
  by_cases hi : i ∈ S
  · exact (hs.squeeze_small hi u v).trans hs.spare.le
  rw [squeeze,ite_eq_right hi]

lemma Reserve.cdf_small (hs : Reserve S a r) {u v z : Vec n}
    (hu : Typical u a) (hu' : low a u ⊆ S)
    (hz : ∀ i,z i ≤ squeeze S a r u v i) (hq : q ≤ 2*a) :
    cdf u q ≤ cdf z q := by
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (Nat.cast_nonneg _)
  intro i hi
  have h := (mem_filter.mp hi).2
  have he := hu' (show i ∈ low a u from mem_filter.mpr ⟨mem_univ _,h.trans hq⟩)
  exact mem_filter.mpr ⟨mem_univ _,(hz i).trans ((hs.below hu he v).trans h)⟩

end
end MaynardTaoAnalytic.Gap

