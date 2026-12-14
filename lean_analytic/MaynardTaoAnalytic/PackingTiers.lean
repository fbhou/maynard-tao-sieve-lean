module

public import MaynardTaoAnalytic.PrefixCertificates

@[expose] public section

/-! Paper III, Certificate B. We place every positive weight in a tier j ≥ 2.
The vertices above 2/3 use up part of the clique budget in the second
tier. This single improvement pays for every large weight in the table. -/
namespace MaynardTaoAnalytic
namespace Packing
open Real Finset
open scoped Classical

variable {k s : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}

/-- Zero coordinates receive a harmless tier beyond the cardinality of the graph. -/
noncomputable def tier (k : ℕ) (x : ℝ) : ℕ :=
  if 0 < x then max 2 ⌊x⁻¹⌋₊ else k+3

lemma tier_ge (k : ℕ) (x : ℝ) : 2 ≤ tier k x := by unfold tier; split <;> omega

lemma tier_heavy {x : ℝ} (hx : 1/2 < x) : tier k x = 2 := by
  have h : 0 < x := by linarith
  have hl : x⁻¹ < 2 := by rw [inv_lt_iff_one_lt_mul₀ h]; linarith
  have hn : ⌊x⁻¹⌋₊ < 2 := Nat.floor_lt (inv_nonneg.mpr h.le) |>.mpr (by norm_num; exact hl)
  rw [tier, ite_eq_left h, max_eq_left hn.le]

lemma tier_gt {x : ℝ} {j : ℕ} (h : tier k x ≤ j) (hj : j < k+3) :
    1 / ((j+1 : ℕ):ℝ) < x := by
  unfold tier at h
  split_ifs at h with hx
  · have hf := (le_trans (le_max_right 2 ⌊x⁻¹⌋₊) h)
    rw [one_div, inv_lt_comm₀ (by positivity) hx]
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_succ hf)
  · omega

lemma tier_upper {x : ℝ} (hx : 0 < x) (hu : x ≤ 1/2) :
    x * (tier k x : ℝ) ≤ 1 := by
  rw [tier, ite_eq_left hx, Nat.cast_max, Nat.cast_ofNat, mul_max_of_nonneg _ _ hx.le,
    max_le_iff]
  refine ⟨by linarith, ?_⟩
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr hx.le)) hx.le).trans_eq
    (mul_inv_cancel₀ hx.ne')

lemma adjacent (hΓ : IsSimpleFinGraph Γ) (hu : u ∈ DetectorPolytope Γ)
    {i j : Fin k} (hne : i ≠ j) (h : 1 < u i + u j) : Γ.adj i j := by
  by_contra hnot
  have hind : IsIndep Γ {i,j} := by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact hΓ.2 _
    · exact hnot
    · exact fun h' => hnot (hΓ.1 _ _ h')
    · exact hΓ.2 _
  have hsum := hu.2 _ hind
  rw [sum_pair hne] at hsum
  exact h.not_ge hsum

noncomputable def heavy (u : Fin k → ℝ) (c : ℝ) := univ.filter (fun i => c < u i)

lemma heavy_clique (hΓ : IsSimpleFinGraph Γ) (hu : u ∈ DetectorPolytope Γ)
    {c : ℝ} (hc : 1/2 ≤ c) : FinsetIsClique Γ.adj (heavy u c) := by
  intro i hi j hj hij
  exact adjacent hΓ hu hij (by linarith [(mem_filter.mp hi).2, (mem_filter.mp hj).2])

lemma ramsey_count (hΓ : IsSimpleFinGraph Γ) (hu : u ∈ DetectorPolytope Γ)
    {t j : ℕ} (V : Finset (Fin k)) (hcl : CliqueBound (restrictGraph Γ V).adj t)
    (hgt : ∀ x ∈ V, 1 / ((j+1:ℕ):ℝ) < u x) :
    V.card + 1 ≤ (t+j).choose t := by
  have h := ramsey_binomial_bound (t+j) t j rfl (V := Fin V.card)
    (adj := (restrictGraph Γ V).adj) (restrictGraph_simple hΓ V).1
    (restrictGraph_simple hΓ V).2 hcl (indepBound_of_weight_gt hu j V hgt)
  rwa [Fintype.card_fin] at h

lemma second_tier_count (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) :
    let V := univ.filter (fun i => tier k (u i) ≤ 2)
    let H := heavy u (2/3)
    (V.card:ℝ) ≤ ((s+2).choose s:ℝ) - 1 - H.card * ((s:ℝ)+1)/2 := by
  intro V H
  have hH : FinsetIsClique Γ.adj H := heavy_clique hΓ hu (by norm_num)
  have hsub : H ⊆ V := by
    intro i hi
    have h : 2/3 < u i := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (tier_heavy (by linarith : 1/2 < u i)).le⟩
  let W := V \ H
  have hwt (i) (hi : i ∈ W) : 1 / ((2+1:ℕ):ℝ) < u i :=
    tier_gt (mem_filter.mp (mem_sdiff.mp hi).1).2 (by omega)
  have hclW : CliqueBound (restrictGraph Γ W).adj (s-H.card) := by
    intro K hK
    let f := fun a => ((W.equivFin.symm a : W) : Fin k)
    have hf : Function.Injective f := fun _ _ h => W.equivFin.symm.injective (Subtype.ext h)
    have hmem (i) (hi : i ∈ K.image f) : i ∈ W := by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      exact (W.equivFin.symm a).2
    have hcross (i) (hi : i ∈ H) (j) (hj : j ∈ K.image f) : Γ.adj i j := by
      have hm := hmem j hj
      have ht := hwt j hm
      norm_num at ht
      have hh : 2/3 < u i := (mem_filter.mp hi).2
      exact adjacent hΓ hu (fun e => (mem_sdiff.mp hm).2 (e ▸ hi)) (by linarith)
    have hbig : FinsetIsClique Γ.adj (H ∪ K.image f) := by
      intro i hi j hj hij
      rcases mem_union.mp hi with h1|h1 <;> rcases mem_union.mp hj with h2|h2
      · exact hH _ h1 _ h2 hij
      · exact hcross _ h1 _ h2
      · exact hΓ.1 _ _ (hcross _ h2 _ h1)
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h1
        obtain ⟨b, hb, rfl⟩ := mem_image.mp h2
        exact hK _ ha _ hb (fun e => hij (congrArg f e))
    have hdisj : Disjoint H (K.image f) :=
      disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp (hmem i hj)).2 hi)
    have h := hcl _ hbig
    rw [card_union_of_disjoint hdisj, card_image_of_injective _ hf] at h
    omega
  have hbound := ramsey_count hΓ hu W hclW hwt
  have hhs := hcl H hH
  have hc : W.card + H.card = V.card := card_sdiff_add_card_eq_card hsub
  have aux (a : ℕ) : (a+2).choose a * 2 = (a+2)*(a+1) := by
    rw [← Nat.choose_symm (show a ≤ a+2 by omega), show a+2-a = 2 by omega, Nat.choose_two_right]
    have h := Nat.even_mul_succ_self (a+1)
    have hd : 2 ∣ (a+2)*(a+1) := by rw [mul_comm]; exact even_iff_two_dvd.mp h
    rw [show a+2-1 = a+1 by omega, Nat.div_mul_cancel hd]
  have h1 : (W.card:ℝ) + 1 ≤ ((s-H.card+2).choose (s-H.card):ℝ) := by exact_mod_cast hbound
  have h2 : ((s-H.card+2).choose (s-H.card):ℝ)*2 = ((s:ℝ)-H.card+2)*(s-H.card+1:ℝ) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (aux (s-H.card))
    push_cast [Nat.cast_sub hhs] at h; exact h
  have h3 : ((s+2).choose s:ℝ)*2 = (s+2:ℝ)*(s+1:ℝ) := by exact_mod_cast aux s
  have h4 : (W.card:ℝ)+H.card = V.card := by exact_mod_cast hc
  have h5 : (H.card:ℝ) ≤ s := by exact_mod_cast hhs
  linarith [mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) H.card)]

private lemma tier_count (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) (j : ℕ) :
    (univ.filter (fun i => tier k (u i) ≤ j)).card + 1 ≤ (s+j).choose s := by
  let V := univ.filter (fun i => tier k (u i) ≤ j)
  by_cases hj : j < k+3
  · exact ramsey_count hΓ hu V (restrictGraph_cliqueBound hcl V) fun i hi =>
      tier_gt (mem_filter.mp hi).2 hj
  have hcard : V.card ≤ k := by simpa using card_le_univ V
  have he (a : ℕ) : (a+j).choose a = (a+j).choose j := by
    rw [← Nat.choose_symm (show a ≤ a+j by omega), show a+j-a = j by omega]
  have h := Nat.choose_le_choose j (show 1+j ≤ s+j by omega)
  rw [← he 1, ← he s, Nat.choose_one_right] at h
  exact le_trans (by change V.card + 1 ≤ 1+j; omega) h

private lemma pascal_diff {s n : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) :
    ((s+n).choose s : ℝ) = ((s+(n-1)).choose s:ℝ) + ((s-1+n).choose n:ℝ) := by
  obtain ⟨a, rfl⟩ : ∃ a, s = a+1 := ⟨s-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = b+1 := ⟨n-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [show a+1+(b+1) = (a+1+b).succ by omega, show a+1 = a.succ from rfl,
    Nat.choose_succ_succ, Nat.cast_add, add_comm]
  congr 1
  rw [show a+1+b = a+(b+1) by omega, ← Nat.choose_symm (show a ≤ a+(b+1) by omega),
    show a+(b+1)-a = b+1 by omega]

/-- Abel summation with a single improved bound for tier 2. -/
lemma tier_cost (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    (∑ i, x ^ tier k (u i)) ≤ ((1-x)⁻¹)^s - 1 - s*x + s*x^2 -
      (heavy u (2/3)).card * ((s:ℝ)+1)/2 * (1-x) * x^2 := by
  let q (i : Fin k) := tier k (u i)
  let Q := max 3 (univ.sup q)
  have hQ : 3 ≤ Q := le_max_left _ _
  let C (j : ℕ) := ((s-1+j).choose j : ℝ)
  let g := ((heavy u (2/3)).card:ℝ) * ((s:ℝ)+1)/2
  let A (j : ℕ) := ((s+j).choose s:ℝ) - 1 - if j = 2 then g else 0
  have hN (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ Q) : ((univ.filter fun i => q i ≤ j).card:ℝ) ≤ A j := by
    by_cases h : j = 2
    · subst j; simpa only [A, ↓reduceIte] using second_tier_count hΓ hcl hu
    simp only [A, h, ↓reduceIte, sub_zero, le_sub_iff_add_le]
    exact_mod_cast tier_count hs hΓ hcl hu j
  have h := abel_tier_sum_le (q := q) (Q := Q) (q₀ := 2) (by omega)
    (fun i => ⟨tier_ge _ _, (Finset.le_sup (mem_univ i)).trans (le_max_right 3 _)⟩)
    (b := fun n => x^n) (pow_nonneg hx.le) (fun n => by
      rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hx1.le) hN
  have hdiff (j : ℕ) (hj : j ∈ Icc 3 Q) :
      (A j - A (j-1))*x^j = C j*x^j + if j = 3 then g*x^3 else 0 := by
    have h3 := (mem_Icc.mp hj).1
    have hp := pascal_diff hs (show 1 ≤ j by omega)
    unfold A C
    by_cases he : j = 3
    · subst j; norm_num at hp ⊢; rw [hp]; ring
    simp only [show j ≠ 2 by omega, show j-1 ≠ 2 by omega, he, ↓reduceIte, hp]
    ring
  have h2 : A 2 = C 2 + s - g := by
    simp only [A, C, ↓reduceIte]
    have h := pascal_diff hs (show 1 ≤ 2 by omega)
    rw [h]
    norm_num [Nat.choose_one_right, show (s+1).choose s = s+1 by
      rw [← Nat.choose_symm (show s ≤ s+1 by omega), show s+1-s = 1 by omega, Nat.choose_one_right]]
    ring
  have hsum : ∑ j ∈ Icc 3 Q, (A j - A (j-1))*x^j =
      (∑ j ∈ Icc 3 Q, C j*x^j) + g*x^3 := by
    rw [sum_congr rfl hdiff, sum_add_distrib, sum_ite_eq']
    simp [hQ]
  have hb : (∑ j ∈ range (Q+1), C j*x^j) ≤ ((1-x)⁻¹)^s := by
    have hb := neg_binom_partial_sum_le (s-1) Q hx.le hx1
    rwa [Nat.sub_add_cancel hs] at hb
  have hset : range (Q+1) = insert 0 (insert 1 (insert 2 (Icc 3 Q))) := by
    ext j; simp only [mem_range, mem_insert, mem_Icc]; omega
  have h0 : C 0 = 1 := by simp [C]
  have h1 : C 1 = s := by simp [C, Nat.sub_add_cancel hs]
  rw [hset, sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), h0, h1,
    pow_zero, pow_one] at hb
  change (∑ i, x^q i) ≤ ((1-x)⁻¹)^s - 1 - s*x + s*x^2 - g*(1-x)*x^2
  change (∑ i, x^q i) ≤ A 2*x^2 + ∑ j ∈ Icc 3 Q, (A j-A (j-1))*x^j at h
  rw [hsum, h2] at h
  linarith

/-- A,P,Q give the three assigned fiber sizes for units, weights in
(1/2,2/3], and weights above 2/3, respectively. -/
noncomputable def cost (k : ℕ) (x P Q t : ℝ) :=
  if 2/3 < t then Q else if 1/2 < t then P else x ^ tier k t

lemma total_cost (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hu : u ∈ DetectorPolytope Γ) {x P Q : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hp : x^2 ≤ P) (hq : Q ≤ P + ((s:ℝ)+1)/2 * (1-x)*x^2) :
    ∑ i, cost k x P Q (u i) ≤ ((1-x)⁻¹)^s - 1 - s*x + s*P := by
  have he (i : Fin k) : cost k x P Q (u i) = x ^ tier k (u i) +
      (if 1/2 < u i then P - x^2 else 0) + (if 2/3 < u i then Q-P else 0) := by
    unfold cost
    by_cases h : 1/2 < u i
    · rw [tier_heavy h, ite_eq_left h, ite_eq_left h]
      split_ifs <;> ring
    · simp only [h, show ¬ 2/3 < u i by linarith, ↓reduceIte, add_zero]
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hh : ((heavy u (1/2)).card:ℝ) ≤ s := by
    exact_mod_cast hcl _ (heavy_clique hΓ hu le_rfl)
  have hl := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hp)
  have ht := mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α := ℝ) (heavy u (2/3)).card)
  have hb := tier_cost hs hΓ hcl hu hx hx1
  unfold heavy at hl ht hb
  linarith

end Packing
end MaynardTaoAnalytic
