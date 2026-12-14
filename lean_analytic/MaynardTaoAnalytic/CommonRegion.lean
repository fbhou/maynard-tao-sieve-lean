module

public import MaynardTaoAnalytic.ReserveMean
public import MaynardTaoAnalytic.ReserveVolume
public import MaynardTaoAnalytic.QuantileOrder

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A large part of one product box lies below both selected points
in the coordinate order up to permutations. -/
open Set
variable {n : ℕ} {a r b α : ℝ} {u v x : Vec n} {S : Finset (Fin n)} {G : Finset ℝ}

lemma Reserve.dominance (hs : Reserve S a r) (hu : Typical u a) (hu' : low a u ⊆ S)
    (hg : Grid α G) (ha : a = 10*α) (hz : ∀ i,quant b x i ≤ squeeze S a r u v i)
    (hn : noise b (squeeze S a r u v) G x < α^2) :
    Below (quant b x) u := by
  have hp : 0 < α := by linarith [hs.small]
  intro q hq
  rcases le_total q (2*a) with h|h
  · exact hs.cdf_small hu hu' hz h
  rcases le_total q (1-r) with huq|huq
  · obtain ⟨l,hl,t,_,h₁,h₂,h₃⟩ := hg.cover q hq
    have he := (abs_lt.mp (noise_test hp hn hl)).1
    rw [hs.center_eq u v (by linarith) (h₁.trans huq)] at he
    linarith [(abs_le.mp (hu.cdf q hq)).2,hs.lower,cdf_mono (quant b x) h₁]
  have he : Finset.univ.filter (fun i => quant b x i ≤ q) = Finset.univ :=
    Finset.filter_true_of_mem (fun i _ => ((hz i).trans (hs.support_bound _ _ i)).trans huq)
  rw [cdf,cdf,he]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ _)) (Nat.cast_nonneg _)

theorem Reserve.common (hs : Reserve S a r) (hu : Typical u a) (hv : Typical v a)
    (hu' : low a u ⊆ S) (hv' : low a v ⊆ S)
    (hg : Grid α G) (ha : a = 10*α) (hx : law b (squeeze S a r u v) x ≠ 0)
    (hn : noise b (squeeze S a r u v) G x < α^2) :
    (∀ i,0 ≤ x i) ∧ Below (quant b x) u ∧ Below (quant b x) v ∧ near (quant b x) (10*a) := by
  have hp : 0 < α := by linarith [hs.small]
  have hc := (hs.cut u v).support hx
  have hz (i) : quant b x i ≤ squeeze S a r u v i := (hc i).2
  have h₁ := hs.dominance hu hu' hg ha hz hn
  have h₂ : Below (quant b x) v := by
    rw [squeeze_swap S a r u v] at hn hz
    exact hs.dominance hv hv' hg ha hz hn
  refine ⟨fun i => (hc i).1,h₁,h₂,?_⟩
  intro q hq
  obtain ⟨l,_,t,ht,hl,hq',h₃⟩ := hg.cover q hq
  have he := (abs_lt.mp (noise_test hp hn ht)).2
  have h₄ := hs.center_le u v (hg.valid t ht).1
  rw [abs_le]
  exact ⟨by linarith [h₁ q hq,(abs_le.mp (hu.cdf q hq)).1],
    by linarith [cdf_mono (quant b x) hq',hs.width]⟩

end
end MaynardTaoAnalytic.Gap

