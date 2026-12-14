module

public import MaynardTaoAnalytic.SectorCross

public import MaynardTaoAnalytic.CellDeficit

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Count-sector tail projections. Changing one coordinate can cross
only one layer. A line between the two sides of a cutoff must have
its short endpoint on the side with the larger empirical count. -/
open Set
variable {n : ℕ} {a r q k : ℝ}

def score (plus : Bool) (q : ℝ) (x : Vec (n+2)) :=
  if plus then empirical q x-q else q-empirical q x

def tailSet (n : ℕ) (plus : Bool) (q a : ℝ) :=
  {x : Vec (n+2) | a ≤ score plus q x}

lemma tail_meas (n : ℕ) (plus : Bool) (q a : ℝ) : MeasurableSet (tailSet n plus q a) := by
  apply measurableSet_le measurable_const
  cases plus
  · exact measurable_const.sub (empirical_meas _ _)
  · exact (empirical_meas _ _).sub measurable_const

lemma score_update (plus : Bool) (q : ℝ) (i : Fin (n+2)) (x : Vec (n+2)) (t : ℝ) :
    score plus q x - score plus q (Function.update x i t) ≤ 1/((n+2:ℕ):ℝ) := by
  have he : empirical q x - empirical q (Function.update x i t) =
      (hit (scale n) q (x i) - hit (scale n) q t)/((n+2:ℕ):ℝ) := by
    rw [← sub_sub_sub_cancel_right _ _ q,empirical_center,empirical_center,← sub_div,
      ← Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rw [Function.update_self,centered,centered,sub_sub_sub_cancel_right]
    · intro j _ hj;rw [Function.update_of_ne hj,sub_self]
  have hu := hit_range (scale n) q (x i)
  have hv := hit_range (scale n) q t
  cases plus
  · change q-empirical q x - (q-empirical q (Function.update x i t)) ≤ _
    rw [sub_sub_sub_cancel_left,← neg_sub,he,← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [hu.1,hv.2]) (by positivity)
  · change empirical q x-q - (empirical q (Function.update x i t)-q) ≤ _
    rw [sub_sub_sub_cancel_right,he]
    exact div_le_div_of_nonneg_right (by linarith [hu.2,hv.1]) (by positivity)

lemma cross_short (hk : 0 < k) {i : Fin (n+2)} {x : Vec (n+2)} (hx : x ∈ simplex (n+2))
    {t : ℝ} (he : empirical (k/(1+k)) (Function.update x i t) < empirical (k/(1+k)) x) :
    x i ≤ k/scale n := by
  by_contra hn
  have hl : ¬ quantile (scale n) (x i) ≤ k/(1+k) := mt (count_event hk (hx.1 i)).mp hn
  apply not_le.mpr he
  unfold empirical
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro j hj
  obtain ⟨hj,ht⟩ := Finset.mem_filter.mp hj
  by_cases h : j = i
  · exact (hl (h ▸ ht)).elim
  exact Finset.mem_filter.mpr ⟨hj,by rwa [Function.update_of_ne h]⟩

lemma indicator_support {s : Set (Vec n)} {F : Vec n → ℝ} {x : Vec n}
    (hx : s.indicator F x ≠ 0) : x ∈ s := by
  by_contra hn;exact hx (indicator_of_notMem hn _)

lemma trial_sum {F : Vec n → ℝ} (hf : Trial F) {S U : Set (Vec n)}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (h : S ⊆ U) :
    (hf.cut hS).lift + (hf.cut (hU.diff hS)).lift = (hf.cut hU).lift := by
  apply Lp.ext
  filter_upwards [(hf.cut hS).ae,(hf.cut (hU.diff hS)).ae,(hf.cut hU).ae,
    Lp.coeFn_add (hf.cut hS).lift (hf.cut (hU.diff hS)).lift] with x h₁ h₂ h₃ ha
  rw [ha,Pi.add_apply,h₁,h₂,h₃]
  by_cases hx : x ∈ S
  · simp [hx,h hx]
  simp [indicator,hx]

lemma form_layer {F : Vec (n+2) → ℝ} (hf : Trial F)
    (plus : Bool) (q a : ℝ) :
    let S := tailSet n plus q a
    let U := tailSet n plus q (a - 1/((n+2:ℕ):ℝ))
    form (S.indicator F) F = form (S.indicator F) (S.indicator F) +
      form (S.indicator F) ((U \ S).indicator F) := by
  intro S U
  have hS : MeasurableSet S := tail_meas _ _ _ _
  have hU : MeasurableSet U := tail_meas _ _ _ _
  have hs : S ⊆ U := fun _ hx => le_trans (sub_le_self a (show (0:ℝ) ≤ 1/((n+2:ℕ):ℝ) by positivity)) hx
  have hp (x : Vec (n+2)) (hx : x ∈ S) (i : Fin (n+2)) :
      line i F x = line i (U.indicator F) x := by
    unfold line
    congr 1;ext t
    have ht : Function.update x i t ∈ U := by
      change a ≤ score plus q x at hx
      change _ ≤ score plus q (Function.update x i t)
      linarith [score_update plus q i x t]
    rw [indicator_of_mem ht]
  have he (i : Fin (n+2)) (x : Vec (n+2)) :
      S.indicator F x * line i F x = S.indicator F x * line i (U.indicator F) x := by
    by_cases hx : x ∈ S
    · rw [hp _ hx i]
    · simp [hx]
  have h₁ : form (S.indicator F) F = form (S.indicator F) (U.indicator F) := by
    unfold form;simp_rw [he]
  rw [h₁,(hf.cut hS).form_eq (hf.cut hU),(hf.cut hS).form_eq (hf.cut hS),
    (hf.cut hS).form_eq (hf.cut (hU.diff hS)),← trial_sum hf hS hU hs,map_add,inner_add_right]

lemma mass_layer {F : Vec n → ℝ} (hf : Trial F) {S U : Set (Vec n)}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (h : S ⊆ U) :
    mass (U.indicator F) = mass (S.indicator F) + mass ((U \ S).indicator F) := by
  unfold mass
  rw [← integral_add (hf.cut hS).sq (hf.cut (hU.diff hS)).sq]
  congr 1;ext x
  by_cases hx : x ∈ S
  · simp [hx,h hx]
  simp [indicator,hx]

end
end MaynardTaoAnalytic.Empirical
