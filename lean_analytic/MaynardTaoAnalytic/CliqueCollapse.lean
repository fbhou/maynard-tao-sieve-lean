module

public import MaynardTaoAnalytic.TailCover

@[expose] public section
/-! Paper III. Universal comparison, stable-set membership, stability, and
all maximizing detectors. The statements take only the graph, detector,
prefix and trial hypotheses of the paper. -/
namespace MaynardTaoAnalytic

open Finset
open scoped Classical

theorem residual_stability_all (s : ℕ) (hs : 1 ≤ s) (r : ℕ) :
    ResidualStabilityAt (1/10^6) s r :=
  stability_from_packing_and_tail krylov_bounds subcap_packing subcap_tail s hs r

theorem uniform_prefix_comparison {k : ℕ} (r s : ℕ) {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤ Mk_val (r+s) :=
  uniform_comparison_from_packing_and_tail krylov_bounds subcap_packing subcap_tail k r s hΓ hcl hu

theorem universal_clique_collapse {n s : ℕ} {Γ : FinGraph (n+1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) (hex : ∃ K, IsClique Γ K ∧ K.card = s) :
    M_graph Γ = Mk_val s :=
  clique_collapse_from_packing_and_tail krylov_bounds subcap_packing subcap_tail hΓ hcl hex

theorem universal_stab_membership {n s : ℕ} (hs : 1 ≤ s) {Γ : FinGraph (n+1)}
    (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s) {F : L2Simplex (n+1)} (hF : F ≠ 0) :
    (fun i => J_func i F / (Mk_val s * ‖F‖^2)) ∈ STAB Γ :=
  stab_membership_from_packing_and_tail krylov_bounds subcap_packing subcap_tail hs hΓ hcl hF

variable {k s : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}

/-- The s-th largest nonnegative coordinate, with zero padding. -/
noncomputable def detectorRank (s : ℕ) (u : Fin k → ℝ) : ℝ :=
  (insert 0 ((univ.filter fun i => s ≤ (univ.filter (fun j => u i ≤ u j)).card).image u)).max'
    (insert_nonempty _ _)

lemma detectorRank_spec (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ) (hu : u ∈ DetectorPolytope Γ) :
    let t := detectorRank s u
    0 ≤ t ∧ t ≤ 1 ∧ (univ.filter fun i => t < u i).card < s ∧
      (0 < t → s ≤ (univ.filter fun i => t ≤ u i).card) := by
  intro t
  let J := univ.filter fun i => s ≤ (univ.filter (fun j => u i ≤ u j)).card
  let A := insert (0:ℝ) (J.image u)
  have hmem : t ∈ A := max'_mem _ _
  have hmax (z : ℝ) (hz : z ∈ A) : z ≤ t := le_max' _ _ hz
  have hi (i) : u i ≤ 1 := by
    simpa using hu.2 {i} (fun x hx y hy => by simp at hx hy; subst x; subst y; exact hΓ.2 _)
  refine ⟨hmax 0 (mem_insert_self _ _), ?_, ?_, ?_⟩
  · rcases mem_insert.mp hmem with h|h
    · rw [h]; norm_num
    obtain ⟨i,_,he⟩ := mem_image.mp h
    exact he ▸ hi i
  · let B := univ.filter fun i => t < u i
    by_contra! h
    obtain ⟨i,hb,hmin⟩ := exists_min_image B u (card_pos.mp (hs.trans h))
    have hJ : i ∈ J := mem_filter.mpr ⟨mem_univ _, h.trans
      (card_le_card fun j hj => mem_filter.mpr ⟨mem_univ _, hmin j hj⟩)⟩
    exact (mem_filter.mp hb).2.not_ge (hmax _ (mem_insert_of_mem (mem_image_of_mem u hJ)))
  · intro ht
    obtain ⟨i,hj,he⟩ := mem_image.mp ((mem_insert.mp hmem).resolve_left ht.ne')
    rw [← he]
    exact (mem_filter.mp hj).2

theorem uniform_stability (r : ℕ) (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) (hu : u ∈ DetectorPolytope Γ) :
    (1/10^6) * (Mk_val (r+s)-Mk_val (r+s-1)) * (1-detectorRank s u) ≤
      Mk_val (r+s) - M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) := by
  obtain ⟨hl,hr,hc,_⟩ := detectorRank_spec hs hΓ hu
  exact uniform_stability_from_packing_and_tail krylov_bounds subcap_packing subcap_tail
    s k r hs hΓ hcl hu hl hr hc

theorem prefix_max_clique_distance (r : ℕ) (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) (hex : ∃ K, IsClique Γ K ∧ K.card = s) (hu : u ∈ DetectorPolytope Γ) :
    ∃ K, IsClique Γ K ∧ K.card = s ∧ ∀ i, |u i - indVec K i| ≤
      2 * (Mk_val (r+s) - M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u)) /
        ((1/10^6) * (Mk_val (r+s)-Mk_val (r+s-1))) := by
  let t := detectorRank s u
  obtain ⟨_,ht,_,hord⟩ := detectorRank_spec hs hΓ hu
  have h₁ : ∀ i, u i ≤ 1 := fun i => by
    simpa using hu.2 {i} (fun x hx y hy => by simp at hx hy; subst x; subst y; exact hΓ.2 _)
  have hΔ := sub_pos.mpr (Mk_val_strict_mono (show r+s-1 < r+s by omega))
  have hden : 0 < (1/10^6) * (Mk_val (r+s)-Mk_val (r+s-1)) := by positivity
  have hd : 2*(1-t) ≤ 2 * (Mk_val (r+s) - M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u)) /
        ((1/10^6) * (Mk_val (r+s)-Mk_val (r+s-1))) := by
    rw [le_div_iff₀ hden]
    unfold t; linarith [uniform_stability r hs hΓ hcl hu]
  by_cases ht' : t ≤ 1/2
  · obtain ⟨K,hK,hcard⟩ := hex
    refine ⟨K,hK,hcard,fun i => le_trans ?_ hd⟩
    unfold indVec
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hu.1 i,h₁ i]
  let K := univ.filter fun i => t ≤ u i
  have hK : IsClique Γ K := by
    intro i hi j hj hij
    exact Packing.adjacent hΓ hu hij (by linarith [(mem_filter.mp hi).2,(mem_filter.mp hj).2])
  have hcard : K.card = s := le_antisymm (hcl K hK) (hord (by change 0 < t; linarith))
  refine ⟨K,hK,hcard,fun i => le_trans ?_ hd⟩
  change t ≤ 1 at ht
  unfold indVec
  split_ifs with hi
  · rw [abs_le]; constructor <;> linarith [(mem_filter.mp hi).2,h₁ i]
  · have hi' : u i ≤ 1-t := by
      by_contra! hh
      have cross (j) (hj : j ∈ K) : Γ.adj i j :=
        Packing.adjacent hΓ hu (fun e => hi (e ▸ hj)) (by linarith [(mem_filter.mp hj).2])
      have hc : IsClique Γ (insert i K) := by
        intro a ha b hb hab
        rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
        · exact (hab rfl).elim
        · exact cross _ hb'
        · exact hΓ.1 _ _ (cross _ ha')
        · exact hK _ ha' _ hb' hab
      have hsize := hcl _ hc
      rw [card_insert_of_notMem hi, hcard] at hsize; omega
    rw [sub_zero, abs_of_nonneg (hu.1 i)]
    linarith

lemma binary_norm {v : Fin k → ℝ} (hv : ∀ i, v i = 0 ∨ v i = 1) :
    M_var_any v = Mk_val (univ.filter (fun i => v i = 1)).card := by
  let S := univ.filter fun i => v i = 1
  have h0 : restrictWeight v Sᶜ = fun _ => 0 := by
    ext a
    have ha : (Sᶜ.equivFin.symm a).1 ∉ S := mem_compl.mp (Sᶜ.equivFin.symm a).2
    exact (hv _).resolve_right fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h1 : restrictWeight v S = fun _ => 1 := by
    ext a
    exact (mem_filter.mp (S.equivFin.symm a).2).2
  have hn (i) : 0 ≤ v i := by rcases hv i with h|h <;> simp [h]
  rw [M_var_any_split_subset hn S, h0, h1, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones]

lemma prefix_indicator (r : ℕ) (K : Finset (Fin k)) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) (indVec K)) = Mk_val (r+K.card) := by
  let v := Fin.append (fun _ : Fin r => (1:ℝ)) (indVec K)
  have hv (i) : v i = 0 ∨ v i = 1 := by
    refine Fin.addCases ?_ ?_ i
    · intro j; simp [v]
    · intro j; by_cases hj : j ∈ K <;> simp [v,indVec,hj]
  rw [binary_norm hv]
  congr 1
  have he : (univ.filter (fun i => v i = 1)).card = ∑ i, if v i = 1 then 1 else (0:ℕ) := by
    rw [← sum_filter]; simp
  rw [he, Fin.sum_univ_add]
  simp [v,indVec]

theorem maximizing_prefix_detectors (r : ℕ) (hs : 1 ≤ s) (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) (hex : ∃ K, IsClique Γ K ∧ K.card = s) (hu : u ∈ DetectorPolytope Γ) :
    M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) = Mk_val (r+s) ↔
      ∃ K, IsClique Γ K ∧ K.card = s ∧ u = indVec K := by
  constructor
  · intro he
    obtain ⟨K, hK, hc, hd⟩ := prefix_max_clique_distance r hs hΓ hcl hex hu
    refine ⟨K,hK,hc,funext fun i => ?_⟩
    have hi := hd i
    rw [he, sub_self, mul_zero, zero_div] at hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hi (abs_nonneg _)))
  · rintro ⟨K,_,hc,rfl⟩
    rw [prefix_indicator, hc]

theorem maximizing_detectors {n : ℕ} (hs : 1 ≤ s) {Γ : FinGraph (n+1)}
    (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj s)
    (hex : ∃ K, IsClique Γ K ∧ K.card = s) {u : Fin (n+1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var u = M_graph Γ ↔ ∃ K, IsClique Γ K ∧ K.card = s ∧ u = indVec K := by
  rw [universal_clique_collapse hΓ hcl hex]
  exact maximizing_detectors_from_packing_and_tail krylov_bounds subcap_packing subcap_tail hs hΓ hcl hex hu

end MaynardTaoAnalytic
