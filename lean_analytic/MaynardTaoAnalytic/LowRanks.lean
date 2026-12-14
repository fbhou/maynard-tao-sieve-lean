module

public import MaynardTaoAnalytic.LogCost
public import MaynardTaoAnalytic.ProductVariance

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reserve at most 9a of the coordinates for the lower endpoints
of two selected points. No factorials enter the volume estimate. -/
open Finset
variable {n : ℕ} {a N r : ℝ} {u v d : Vec n} {S : Finset (Fin n)}

def low (a : ℝ) (u : Vec n) := univ.filter (fun i => u i ≤ 2*a)

structure Reserve (S : Finset (Fin n)) (a r : ℝ) : Prop where
  small : 0 < a
  upper : a ≤ 1/1000
  lower : 8*a ≤ r
  width : r ≤ 9*a
  card : (S.card:ℝ) = (n:ℝ)*r
  big : (0:ℝ) < n

lemma Typical.low_card (hu : Typical u a) (ha : 0 < a) (ha' : a ≤ 1/1000)
    (hn : (0:ℝ) < n) : ((low a u).card:ℝ) ≤ (n:ℝ)*(3*a) := by
  have h := (abs_le.mp (hu.cdf _ (show 2*a ∈ Set.Icc (0:ℝ) 1 from
    ⟨by positivity,by linarith⟩))).2
  rw [mul_comm,← div_le_iff₀ hn]
  change Gap.cdf u (2*a) ≤ 3*a
  linarith

theorem reserve_pair (hu : Typical u a) (hv : Typical v a)
    (ha : 0 < a) (ha' : a ≤ 1/1000) (hn : 1 ≤ (n:ℝ)*a) :
    ∃ (S : Finset (Fin n)) (r : ℝ),Reserve S a r ∧ low a u ⊆ S ∧ low a v ⊆ S := by
  have hn' : (0:ℝ) < n := pos_of_mul_pos_left (by linarith : 0 < (n:ℝ)*a) ha.le
  let k := ⌈(n:ℝ)*(8*a)⌉₊
  have hk : (n:ℝ)*(8*a) ≤ k := Nat.le_ceil _
  have hk' : (k:ℝ) ≤ (n:ℝ)*(9*a) := by
    have h : (k:ℝ) < (n:ℝ)*(8*a)+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h₁ : (low a u ∪ low a v).card ≤ k := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    have h := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le (low a u) (low a v))
    rw [Nat.cast_add] at h
    linarith [hu.low_card ha ha' hn',hv.low_card ha ha' hn']
  have h₂ : k ≤ (univ : Finset (Fin n)).card := by
    rw [card_univ,Fintype.card_fin]
    exact Nat.cast_le (α:=ℝ) |>.mp (hk'.trans (mul_le_of_le_one_right hn'.le (by linarith)))
  obtain ⟨S,hs,_,hc⟩ := exists_subsuperset_card_eq (subset_univ _) h₁ h₂
  refine ⟨S,k/(n:ℝ),⟨ha,ha',?_,?_,?_,hn'⟩,subset_union_left.trans hs,
    subset_union_right.trans hs⟩
  · rw [le_div_iff₀ hn',mul_comm];exact hk
  · rw [div_le_iff₀ hn',mul_comm];exact hk'
  rw [hc,mul_div_cancel₀ _ hn'.ne']

def squeeze (S : Finset (Fin n)) (a r : ℝ) (u v : Vec n) (i : Fin n) :=
  if i ∈ S then a*exp (-endCost a (u i)-endCost a (v i)) else 1-r

lemma Reserve.rpos (hs : Reserve S a r) : 0 < r := by linarith [hs.lower,hs.small]
lemma Reserve.rsmall (hs : Reserve S a r) : r ≤ 1/2 := by linarith [hs.upper,hs.width]
lemma Reserve.spare (hs : Reserve S a r) : a < 1-r := by linarith [hs.upper,hs.width]

lemma squeeze_le {x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a * exp (-endCost a x) ≤ x := by
  have h : -endCost a x ≤ log x - log a := by
    linarith [show log a-log x ≤ endCost a x from le_max_left _ _]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h) ha.le).trans_eq (by
    rw [exp_sub,exp_log ha,exp_log hx,mul_div_cancel₀ _ ha.ne'])

lemma Reserve.squeeze_small (hs : Reserve S a r) {i : Fin n} (hi : i ∈ S) (u v : Vec n) :
    squeeze S a r u v i ≤ a := by
  rw [squeeze,ite_eq_left hi]
  apply mul_le_of_le_one_right hs.small.le
  exact exp_le_one_iff.mpr (by exact sub_nonpos.mpr ((neg_nonpos.mpr (le_max_right _ _)).trans (le_max_right _ _)))

lemma Reserve.cut (hs : Reserve S a r) (u v : Vec n) : Cut (squeeze S a r u v) := by
  have ha := hs.small
  constructor
  · intro i;unfold squeeze;split
    · positivity
    · exact ha.trans hs.spare
  intro i
  by_cases h : i ∈ S
  · exact (hs.squeeze_small h u v).trans (by linarith [hs.upper])
  rw [squeeze,ite_eq_right h];linarith [hs.rpos]

lemma Reserve.below (hs : Reserve S a r) (hu : Typical u a) {i : Fin n}
    (hi : i ∈ S) (v : Vec n) : squeeze S a r u v i ≤ u i := by
  rw [squeeze,ite_eq_left hi]
  exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (sub_le_self _ (show 0 ≤ endCost a (v i) from le_max_right _ _))) hs.small.le).trans
      (squeeze_le hs.small (hu.inside i).1)

lemma squeeze_swap (S : Finset (Fin n)) (a r : ℝ) (u v : Vec n) :
    squeeze S a r u v = squeeze S a r v u := by
  ext i;unfold squeeze
  rw [show -endCost a (u i)-endCost a (v i) = -endCost a (v i)-endCost a (u i) by ring]

end
end MaynardTaoAnalytic.Gap

