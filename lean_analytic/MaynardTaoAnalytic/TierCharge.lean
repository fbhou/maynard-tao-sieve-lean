module

public import MaynardTaoAnalytic.TierRamsey

@[expose] public section

/-! Tier counts with the actual number of heavy vertices subtracted.
The infinite range of small weights is handled by a geometric tail. -/
namespace MaynardTaoAnalytic.Tail
open Finset Real Packing
open scoped Classical
variable {k s : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}

noncomputable def lights (u : Fin k → ℝ) :=
  univ.filter (fun i => 0 < u i ∧ u i ≤ 1/2)

abbrev TierBound (k s j : ℕ) (C : ℝ) := ∀ (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
  (V : Finset (Fin k)) (t : ℕ), t ≤ s → CliqueBoundOn G V t → IndepBoundOn G V j →
    (V.card:ℝ) ≤ t*C

lemma bound_two {U : ℝ} (hs : (s:ℝ) ≤ U) : TierBound k s 2 (C2 U) := by
  intro G _ V t ht hcl hi
  have h : (t:ℝ) ≤ U := (Nat.cast_le.mpr ht).trans hs
  exact (tier_two G V hcl hi).trans (mul_le_mul_of_nonneg_left
    (by unfold C2; linarith) (by positivity))

lemma bound_three {U : ℝ} (hs : (s:ℝ) ≤ U) : TierBound k s 3 (C3 U) := by
  intro G _ V t ht hcl hi
  have h : (t:ℝ) ≤ U := (Nat.cast_le.mpr ht).trans hs
  have hU : 0 ≤ U := (Nat.cast_nonneg t).trans h
  exact (tier_three G V hcl hi).trans (mul_le_mul_of_nonneg_left
    (by unfold C3; gcongr) (by positivity))

lemma bound_four {U : ℝ} (hs : (s:ℝ) ≤ U) : TierBound k s 4 (C4 U) := by
  intro G _ V t ht hcl hi
  have h : (t:ℝ) ≤ U := (Nat.cast_le.mpr ht).trans hs
  have hU : 0 ≤ U := (Nat.cast_nonneg t).trans h
  exact (tier_four G V hcl hi).trans (mul_le_mul_of_nonneg_left
    (by unfold C4; gcongr) (by positivity))

lemma charge_count (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) {x C : ℝ} {j : ℕ}
    (hx0 : 1 / ((j+1:ℕ):ℝ) ≤ x) (hx1 : x ≤ 1/2) (hb : TierBound k s j C) :
    let H := heavy u (1/2)
    ((lights u |>.filter fun i => x < u i).card:ℝ) ≤
      ((s-H.card:ℕ):ℝ)*C + ((H.filter fun v => x < 1-u v).card:ℝ)*(C-1) := by
  intro H
  let G : SimpleGraph (Fin k) := { Adj := Γ.adj, symm := ⟨hΓ.1⟩, loopless := ⟨hΓ.2⟩ }
  have hH_cl : FinsetIsClique Γ.adj H := heavy_clique hΓ hu le_rfl
  have hH_le := hcl _ hH_cl
  let Hj := H.filter (fun v => 1-x ≤ u v)
  let Hrem := H.filter (fun v => x < 1-u v)
  let Lj := (lights u).filter (fun i => x < u i)
  let W := Lj ∪ Hrem
  change (Lj.card:ℝ) ≤ ((s-H.card:ℕ):ℝ)*C + (Hrem.card:ℝ)*(C-1)
  have hdisj_LH : Disjoint Lj Hrem := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).2.2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi2).1).2
    linarith
  have hH_split : H.card = Hj.card + Hrem.card := by
    have hdisj : Disjoint Hj Hrem := by rw [Finset.disjoint_filter]; intro v _ h1 h2; linarith
    have hunion : Hj ∪ Hrem = H := by
      ext v; simp only [Hj, Hrem, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; by_cases h : 1 - x ≤ u v
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr ⟨hv, by linarith⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]

  have hW_gt : ∀ w ∈ W, x < u w := by
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact (Finset.mem_filter.mp h).2
    · exact lt_of_le_of_lt hx1 (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  -- Every vertex in `Hj` is adjacent to every vertex in `W`, and `Hj ∩ W = ∅`!
  have hW_disj_Hj : Disjoint Hj W := by
    rw [Finset.disjoint_left]; intro v hv hw
    rcases Finset.mem_union.mp hw with hL | hHr
    · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2.2
      linarith
    · have h1 := (Finset.mem_filter.mp hv).2
      have h2 := (Finset.mem_filter.mp hHr).2
      linarith
  have hHj_adj_W : ∀ v ∈ Hj, ∀ w ∈ W, G.Adj v w := fun v hv w hw => by
    have huv : 1 - x ≤ u v := (Finset.mem_filter.mp hv).2
    have huw := hW_gt w hw
    have hne : v ≠ w := fun heq => Finset.disjoint_left.mp hW_disj_Hj hv (heq ▸ hw)
    by_contra hnadj
    have hind : IsIndep Γ {v, w} := by
      intro a ha b hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact hΓ.2 _
      · exact hnadj
      · exact fun h => hnadj (hΓ.1 _ _ h)
      · exact hΓ.2 _
    have hsum := hu.2 {v, w} hind
    rw [Finset.sum_pair hne] at hsum; linarith
  -- Therefore `W` has `CliqueBoundOn G W (s - Hj.card)` and `IndepBoundOn G W j`!
  have hW_cl : CliqueBoundOn G W (s - Hj.card) := by
    intro K hKW hKcl
    have hdisj : Disjoint Hj K := Finset.disjoint_of_subset_right hKW hW_disj_Hj
    have hunion_cl : FinsetIsClique Γ.adj (Hj ∪ K) := by
      intro a ha b hb hab
      rcases Finset.mem_union.mp ha with ha1 | ha2 <;> rcases Finset.mem_union.mp hb with hb1 | hb2
      · exact hH_cl a (Finset.mem_filter.mp ha1).1 b (Finset.mem_filter.mp hb1).1 hab
      · exact hHj_adj_W a ha1 b (hKW hb2)
      · exact hΓ.1 _ _ (hHj_adj_W b hb1 a (hKW ha2))
      · exact hKcl a ha2 b hb2 hab
    have hle := hcl (Hj ∪ K) hunion_cl
    rw [Finset.card_union_of_disjoint hdisj] at hle; omega
  have hW_ind : IndepBoundOn G W j := by
    intro I hIW hI
    have hI_ind : IsIndep Γ I := fun a ha b hb hadj => hI a ha b hb hadj
    have hsum := hu.2 I hI_ind
    by_contra hgt; push Not at hgt
    have hge : (j + 1 : ℕ) ≤ I.card := hgt
    have h1 : (I.card : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) < ∑ i ∈ I, u i := by
      have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
      have hlt := Finset.sum_lt_sum_of_nonempty hI_ne (fun i hi => hx0.trans_lt (hW_gt i (hIW hi)))
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    have hge_one : (1 : ℝ) ≤ (I.card : ℝ) * ((1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
      rw [mul_one_div, one_le_div (by positivity)]; exact_mod_cast hge
    linarith
  have hW_le : (W.card:ℝ) ≤ ((s-Hj.card:ℕ):ℝ)*C :=
    hb G W _ (by omega) hW_cl hW_ind
  have hW_card : (W.card : ℝ) = (Lj.card : ℝ) + (Hrem.card : ℝ) := by
    rw [Finset.card_union_of_disjoint hdisj_LH, Nat.cast_add]
  have hHj_le_s : Hj.card ≤ s := le_trans (Finset.card_le_card (Finset.filter_subset _ _)) hH_le
  have hsub_eq : ((s - Hj.card : ℕ) : ℝ) = ((s - H.card : ℕ) : ℝ) + (Hrem.card : ℝ) := by
    have : s - Hj.card = (s - H.card) + Hrem.card := by omega
    exact_mod_cast this
  rw [hW_card, hsub_eq] at hW_le
  linarith

noncomputable def pay (z w x : ℝ) : ℝ := if z < x then w else 0

lemma charge (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) {x C b : ℝ} {j : ℕ} (h0 : 0 ≤ b)
    (hx0 : 1 / ((j+1:ℕ):ℝ) ≤ x) (hx1 : x ≤ 1/2) (hb : TierBound k s j C) :
    let H := heavy u (1/2)
    (∑ i ∈ lights u, pay x b (u i)) ≤
      ((s-H.card:ℕ):ℝ)*(C*b) + ∑ v ∈ H, pay x ((C-1)*b) (1-u v) := by
  intro H
  unfold pay
  rw [← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h := charge_count hΓ hcl hu hx0 hx1 hb
  dsimp only at h
  unfold H
  linarith only [mul_le_mul_of_nonneg_right h h0]

private lemma choose_five (s : ℕ) : ((s+5).choose 5:ℝ) = C5 s := by
  have h := Nat.add_choose_mul_factorial_mul_factorial s 5
  have h' := congrArg (fun z : ℕ => (z:ℝ)) h
  have hf : 0 < (s.factorial:ℝ) := by positivity
  norm_num [Nat.factorial_succ] at h'
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ hf; unfold C5; linarith
  · apply le_of_mul_le_mul_right _ hf; unfold C5; linarith

private lemma geometric_terms {s : ℕ} {x U : ℝ} (hx : 0 ≤ x) (hs : (s:ℝ) ≤ U)
    {j : ℕ} (hj : 5 ≤ j) :
    ((s+(j+1)).choose (j+1):ℝ) * x^((j+1)-1) ≤
      ((U+6)/6*x)*(((s+j).choose j:ℝ)*x^(j-1)) := by
  have he : ((s:ℝ)+j+1)*((s+j).choose j:ℝ) =
      ((s+(j+1)).choose (j+1):ℝ)*(j+1:ℝ) := by
    rw [← Nat.add_assoc]; exact_mod_cast Nat.add_one_mul_choose_eq (s+j) j
  have hj' : (5:ℝ) ≤ j := by exact_mod_cast hj
  have hfac : (s:ℝ)+j+1 ≤ (U+6)/6*(j+1:ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have h : ((s+(j+1)).choose (j+1):ℝ) ≤ (U+6)/6 * ((s+j).choose j:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (j:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_right hfac (Nat.cast_nonneg (α := ℝ) ((s+j).choose j))]
  rw [Nat.add_sub_cancel]
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hx j)).trans_eq ?_
  rw [show x^j = x^(j-1)*x by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]]
  ring


private lemma geom_sum {s : ℕ} {x U : ℝ} (hx : 0 ≤ x) (hs : (s:ℝ) ≤ U)
    (N : ℕ) (hN : 5 ≤ N) :
    (∑ j ∈ Icc 5 N, ((s+j).choose j:ℝ)*x^(j-1)) * (1-(U+6)/6*x) ≤ C5 s * x^4 := by
  let f (j : ℕ) := ((s+j).choose j:ℝ)*x^(j-1)
  let q := (U+6)/6*x
  have hmain (n : ℕ) (hn : 5 ≤ n) :
      (∑ j ∈ Icc 5 n, f j)*(1-q) + q*f n ≤ f 5 := by
    induction n, hn using Nat.le_induction with
    | base =>
      rw [Icc_self, sum_singleton]
      exact le_of_eq (by ring)
    | succ n hn ih =>
      have he : Icc 5 (n+1) = insert (n+1) (Icc 5 n) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      have hstep : f (n+1) ≤ q*f n := geometric_terms hx hs hn
      rw [he, sum_insert (by simp)]
      linarith
  have hq : 0 ≤ q := by
    have hU := (Nat.cast_nonneg (α := ℝ) s).trans hs
    unfold q; positivity
  have h : (∑ j ∈ Icc 5 N, f j)*(1-q) ≤ f 5 :=
    (le_add_of_nonneg_right (mul_nonneg hq (show 0 ≤ f N by unfold f; positivity))).trans (hmain N hN)
  unfold f at h
  rw [choose_five] at h
  exact h

lemma deep_cost (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) {x U R : ℝ} (hx : 0 < x) (hs : (s:ℝ) ≤ U)
    (hr : (U+6)/6*x < 1) (hR : C5 U * x^4 ≤ s * R * (1-(U+6)/6*x)) :
    (∑ i ∈ lights u, x ^ (max 5 ⌊(u i)⁻¹⌋₊ - 1)) ≤ s*R := by
  let q (i : Fin k) := max 5 ⌊(u i)⁻¹⌋₊
  let N := max 5 (univ.sup q)
  have hN : 5 ≤ N := le_max_left _ _
  have hq (i : Fin k) : q i ∈ Icc 5 N := mem_Icc.mpr
    ⟨le_max_left _ _, (le_sup (mem_univ i)).trans (le_max_right _ _)⟩
  have hcard (j : ℕ) :
      ((lights u).filter (fun i => q i = j)).card ≤ (s+j).choose j := by
    let V := (lights u).filter (fun i => q i = j)
    have hgt (i : Fin k) (hi : i ∈ V) : 1/((j+1:ℕ):ℝ) < u i := by
      obtain ⟨hl, he⟩ := mem_filter.mp hi
      have hui := (mem_filter.mp hl).2.1
      have hqj : ⌊(u i)⁻¹⌋₊ ≤ j := (le_max_right _ _).trans_eq he
      rw [one_div, inv_lt_comm₀ (by positivity) hui]
      exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hqj)
    have hc := ramsey_count hΓ hu V (restrictGraph_cliqueBound hcl V) hgt
    rw [← Nat.choose_symm (show j ≤ s+j by omega), Nat.add_sub_cancel_right]
    exact le_trans (Nat.le_add_right _ 1) hc
  have hsum := Finset.sum_fiberwise_of_maps_to (s := lights u) (t := Icc 5 N)
    (g := q) (f := fun i => x^(q i-1)) (fun i _ => hq i)
  rw [← hsum]
  refine le_trans (b := ∑ j ∈ Icc 5 N, ((s+j).choose j:ℝ)*x^(j-1)) ?_ ?_
  · refine sum_le_sum fun j _ => ?_
    have he (i) (hi : i ∈ (lights u).filter (fun i => q i = j)) : x^(q i-1) = x^(j-1) := by
      rw [(mem_filter.mp hi).2]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard j)) (by positivity)
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr hr)
    have hU := (Nat.cast_nonneg (α := ℝ) s).trans hs
    refine (geom_sum hx.le hs N hN).trans (le_trans ?_ hR)
    exact mul_le_mul_of_nonneg_right (by unfold C5; gcongr) (by positivity)

end MaynardTaoAnalytic.Tail
