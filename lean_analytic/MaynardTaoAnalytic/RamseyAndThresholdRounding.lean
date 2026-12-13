module

public import MaynardTaoAnalytic.FiberAndRadiusBounds
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Explicit Ramsey Bounds, Shearer's Triangle-Free Independence Bound, and Bin Packing

This module formalizes the finite graph-theoretic and probabilistic-combinatorial engine
of Paper III:
1. `ramsey_binomial_bound`: `|V| ≤ Nat.choose (t + j) t - 1` whenever `ω(G) ≤ t` and `α(G) ≤ j`.
2. `ramsey_R34_le_9`, `ramsey_R3_sharp`, `ramsey_omega3_bound`: sharp small Ramsey bounds
   used in the unit-norm partition theorem for `ω ≤ 3`.
3. `shearerF`, `shearer_triangle_free_indep`, `ramsey_indep_two_shearer`: Shearer's convex
   potential `f(x) = (x log x - x + 1) / (x - 1)^2` and triangle-free bound `α(G) ≥ ∑ f(d_v)`,
   giving `|V| ≤ t / f(t)` whenever `ω(G) ≤ t` and `α(G) ≤ 2`.
4. `linear_ramsey_bound`: linear-in-`t` Ramsey bound
   `N(t, j) ≤ (t + j - 2 choose j - 2) - 1 + (s / (log s - 1)) * (t + j - 2 choose j - 1) ≤ t C_j`
   for `s ≥ 10000`, `0 ≤ t ≤ s`, `j ≥ 2`.
5. `bin_pack_two_of_sum_lt` & `bin_pack_three_of_sum_lt`: deterministic greedy bin-packing
   lemmas for `ω = 2` and `ω = 3`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical BigOperators

/-! ### Section 1: Graph Clique / Independence Predicates and Elementary Ramsey Bounds -/

/-- A subset `S : Finset V` is a clique for a symmetric irreflexive adjacency relation `adj`. -/
def FinsetIsClique {V : Type*} (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y

/-- A subset `S : Finset V` is an independent set for `adj`. -/
def FinsetIsIndep {V : Type*} (adj : V → V → Prop) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y

/-- Upper bound `ω(G) ≤ t`: every clique has cardinality at most `t`. -/
def CliqueBound {V : Type*} (adj : V → V → Prop) (t : ℕ) : Prop :=
  ∀ S : Finset V, FinsetIsClique adj S → S.card ≤ t

/-- Upper bound `α(G) ≤ j`: every independent set has cardinality at most `j`. -/
def IndepBound {V : Type*} (adj : V → V → Prop) (j : ℕ) : Prop :=
  ∀ S : Finset V, FinsetIsIndep adj S → S.card ≤ j

lemma cliqueBound_empty {V : Type*} [Fintype V] {adj : V → V → Prop}
    (h0 : CliqueBound adj 0) : Fintype.card V = 0 := by
  by_contra hne
  have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hne
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  have h1 : FinsetIsClique adj {v} := fun x hx y hy hxy => by
    simp only [Finset.mem_singleton] at hx hy; exact absurd (hx.trans hy.symm) hxy
  have hc := h0 {v} h1
  simp at hc

lemma indepBound_empty {V : Type*} [Fintype V] {adj : V → V → Prop}
    (hirr : ∀ v, ¬ adj v v) (h0 : IndepBound adj 0) : Fintype.card V = 0 := by
  by_contra hne
  have hpos : 0 < Fintype.card V := Nat.pos_of_ne_zero hne
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
  have h1 : FinsetIsIndep adj {v} := fun x hx y hy => by
    simp only [Finset.mem_singleton] at hx hy; rw [hx, hy]; exact hirr v
  have hc := h0 {v} h1
  simp at hc

/-- Neighborhood induction step: for any vertex `v`, its neighbor set `N(v)` has `ω ≤ t - 1`, `α ≤ j`,
and its non-neighbor set `B(v)` (excluding `v`) has `ω ≤ t`, `α ≤ j - 1`. -/
lemma neighbor_nonneighbor_partition {V : Type*} [Fintype V]
    {adj : V → V → Prop} (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (v : V) :
    let N : Finset V := Finset.univ.filter (fun u => adj v u)
    let B : Finset V := Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)
    Fintype.card V = 1 + N.card + B.card ∧
    (∀ t, CliqueBound adj (t + 1) →
      CliqueBound (fun x y : N => adj x.1 y.1) t) ∧
    (∀ j, IndepBound adj j →
      IndepBound (fun x y : N => adj x.1 y.1) j) ∧
    (∀ t, CliqueBound adj t →
      CliqueBound (fun x y : B => adj x.1 y.1) t) ∧
    (∀ j, IndepBound adj (j + 1) →
      IndepBound (fun x y : B => adj x.1 y.1) j) := by
  intro N B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hdisj1 : Disjoint ({v} : Finset V) N := by
      rw [Finset.disjoint_singleton_left]; simp [N, hirr v]
    have hdisj2 : Disjoint (insert v N) B := by
      rw [Finset.disjoint_left]
      intro u hu huB
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at huB
      simp only [Finset.mem_insert, N, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      rcases hu with rfl | hadj
      · exact huB.1 rfl
      · exact huB.2 hadj
    have hunion : (insert v N) ∪ B = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_insert, N, B, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      by_cases huv : u = v
      · left; left; exact huv
      · by_cases ha : adj v u
        · left; right; exact ha
        · right; exact ⟨huv, ha⟩
    have hv_not_N : v ∉ N := by simp [N, hirr v]
    calc Fintype.card V = (Finset.univ : Finset V).card := rfl
      _ = ((insert v N) ∪ B).card := by rw [hunion]
      _ = (insert v N).card + B.card := Finset.card_union_of_disjoint hdisj2
      _ = 1 + N.card + B.card := by rw [Finset.card_insert_of_notMem hv_not_N]; omega
  · intro t ht S hS
    let S' : Finset V := insert v (S.map (Function.Embedding.subtype _))
    have hv_not : v ∉ S.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro u _ huv
      have huN : adj v u.1 := (Finset.mem_filter.mp u.2).2
      rw [huv] at huN; exact hirr v huN
    have hcl : FinsetIsClique adj S' := by
      intro x hx y hy hxy
      simp only [S', Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp y'.2).2
      · rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact hsym _ _ (Finset.mem_filter.mp x'.2).2
        · exact hS x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
    have hc := ht S' hcl
    simp only [S', Finset.card_insert_of_notMem hv_not, Finset.card_map] at hc
    omega
  · intro j hj S hS
    have hind : FinsetIsIndep adj (S.map (Function.Embedding.subtype _)) := by
      intro x hx y hy
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hS x' hx' y' hy'
    simpa [Finset.card_map] using hj _ hind
  · intro t ht S hS
    have hcl : FinsetIsClique adj (S.map (Function.Embedding.subtype _)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hS x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))
    simpa [Finset.card_map] using ht _ hcl
  · intro j hj S hS
    let S' : Finset V := insert v (S.map (Function.Embedding.subtype _))
    have hv_not : v ∉ S.map (Function.Embedding.subtype _) := by
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, not_exists, not_and]
      intro u _ huv
      exact (Finset.mem_filter.mp u.2).2.1 huv
    have hind : FinsetIsIndep adj S' := by
      intro x hx y hy
      simp only [S', Finset.mem_insert, Finset.mem_map, Function.Embedding.coe_subtype] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩
      · rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact hirr _
        · exact (Finset.mem_filter.mp y'.2).2.2
      · rcases hy with rfl | ⟨y', hy', rfl⟩
        · intro hadj; exact (Finset.mem_filter.mp x'.2).2.2 (hsym _ _ hadj)
        · exact hS x' hx' y' hy'
    have hc := hj S' hind
    simp only [S', Finset.card_insert_of_notMem hv_not, Finset.card_map] at hc
    omega

/-- **Elementary Binomial Ramsey Bound:**
Any finite simple graph with `ω(G) ≤ t` and `α(G) ≤ j` satisfies `|V| ≤ Nat.choose (t + j) t - 1`
(equivalently `|V| + 1 ≤ Nat.choose (t + j) t`). -/
theorem ramsey_binomial_bound :
    ∀ (m t j : ℕ), t + j = m →
    ∀ {V : Type*} [Fintype V] {adj : V → V → Prop},
      (∀ x y, adj x y → adj y x) → (∀ x, ¬ adj x x) →
      CliqueBound adj t → IndepBound adj j →
      Fintype.card V + 1 ≤ Nat.choose (t + j) t := by
  intro m
  induction m with
  | zero =>
    intro t j htj V _ adj _ _ ht _
    have ht0 : t = 0 := by omega
    subst ht0
    have hcard := cliqueBound_empty ht
    simp [hcard]
  | succ m ih =>
    intro t j htj V _ adj hsym hirr ht hj
    cases t with
    | zero =>
      have hcard := cliqueBound_empty ht
      simp [hcard]
    | succ t =>
      cases j with
      | zero =>
        have hcard := indepBound_empty hirr hj
        simp [hcard]
      | succ j =>
        by_cases hemp : Fintype.card V = 0
        · rw [hemp, zero_add]
          exact Nat.choose_pos (by omega)
        · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hemp)
          obtain ⟨hpart, hN_cl, hN_in, hB_cl, hB_in⟩ :=
            neighbor_nonneighbor_partition hsym hirr v
          let N := Finset.univ.filter (fun u => adj v u)
          let B := Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)
          have hpart' : Fintype.card V = 1 + N.card + B.card := hpart
          have hN := ih t (j + 1) (by omega) (V := N) (adj := fun x y => adj x.1 y.1)
            (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hN_cl t ht) (hN_in (j + 1) hj)
          have hB := ih (t + 1) j (by omega) (V := B) (adj := fun x y => adj x.1 y.1)
            (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hB_cl (t + 1) ht) (hB_in j hj)
          simp only [Fintype.card_coe] at hN hB
          have hpas : Nat.choose (t + 1 + (j + 1)) (t + 1) =
              Nat.choose (t + (j + 1)) t + Nat.choose (t + 1 + j) (t + 1) := by
            have h1 : t + 1 + (j + 1) = (t + j + 1) + 1 := by omega
            have h2 : t + (j + 1) = t + j + 1 := by omega
            have h3 : t + 1 + j = t + j + 1 := by omega
            rw [h1, h2, h3, Nat.choose_succ_succ]
          omega

/-- **Sharp Ramsey Bound `R(3, 4) ≤ 9`:**
Any triangle-free graph (`ω ≤ 2`) with `α ≤ 3` has at most 8 vertices. -/
theorem ramsey_R34_le_8 {V : Type*} [Fintype V] {adj : V → V → Prop}
    (hsym : ∀ x y, adj x y → adj y x) (hirr : ∀ x, ¬ adj x x)
    (ht : CliqueBound adj 2) (hj : IndepBound adj 3) :
    Fintype.card V ≤ 8 := by
  by_contra hgt
  push Not at hgt
  -- First show every vertex has degree `≤ 3` and non-degree `≤ 5`
  have hdeg_le : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card ≤ 3 := by
    intro v
    have hind : FinsetIsIndep adj (Finset.univ.filter (fun u => adj v u)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      have hne_vx : v ≠ x := fun h => hirr v (h ▸ hx)
      have hne_vy : v ≠ y := fun h => hirr v (h ▸ hy)
      have hne_xy : x ≠ y := fun h => hirr x (h ▸ hxy)
      have hcl : FinsetIsClique adj ({v, x, y} : Finset V) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact absurd rfl hab
        · exact hx
        · exact hy
        · exact hsym _ _ hx
        · exact absurd rfl hab
        · exact hxy
        · exact hsym _ _ hy
        · exact hsym _ _ hxy
        · exact absurd rfl hab
      have hc := ht {v, x, y} hcl
      have h3 : ({v, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hne_xy]
        · simp [hne_vx, hne_vy]
      omega
    exact hj _ hind
  have hnon_le : ∀ v : V, (Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)).card ≤ 5 := by
    intro v
    obtain ⟨_, _, _, hB_cl, hB_in⟩ := neighbor_nonneighbor_partition hsym hirr v
    let B := Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)
    have hR33 := ramsey_binomial_bound 4 2 2 rfl (V := B) (adj := fun x y => adj x.1 y.1)
      (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hB_cl 2 ht) (hB_in 2 hj)
    simp only [Fintype.card_coe] at hR33
    have hch : Nat.choose (2 + 2) 2 = 6 := by decide
    have hBeq : B.card = (Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)).card := rfl
    omega
  -- Hence `|V| ≤ 9`, so `|V| = 9`, and EVERY vertex has degree exactly `3`!
  have hcard_eq : Fintype.card V = 9 := by
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
    obtain ⟨hpart, _, _, _, _⟩ := neighbor_nonneighbor_partition hsym hirr v
    have h1 := hdeg_le v
    have h2 := hnon_le v
    omega
  have hdeg_eq3 : ∀ v : V, (Finset.univ.filter (fun u => adj v u)).card = 3 := by
    intro v
    obtain ⟨hpart, _, _, _, _⟩ := neighbor_nonneighbor_partition hsym hirr v
    have h1 := hdeg_le v
    have h2 := hnon_le v
    omega
  -- Handshaking parity: `∑ v, deg v = 9 * 3 = 27` is odd, while `∑ v, deg v` is even!
  have hsum_odd : ∑ v : V, (Finset.univ.filter (fun u => adj v u)).card = 27 := by
    simp_rw [hdeg_eq3, Finset.sum_const, Finset.card_univ, hcard_eq]; rfl
  -- Count ordered adjacent pairs `{(v, u) | adj v u}`: involution `(v, u) ↦ (u, v)` has no fixed points!
  have hsum_even : Even (∑ v : V, (Finset.univ.filter (fun u => adj v u)).card) := by
    let E : Finset (V × V) := Finset.univ.filter (fun p => adj p.1 p.2)
    have hcard_E : E.card = ∑ v : V, (Finset.univ.filter (fun u => adj v u)).card := by
      have hbi : E = Finset.univ.biUnion (fun v : V =>
          (Finset.univ.filter (fun u => adj v u)).map ⟨fun u => (v, u), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨v, u⟩
        simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        constructor
        · intro h; exact ⟨v, u, h, rfl⟩
        · rintro ⟨a, b, hab, heq⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          exact hab
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun v _ => by simp
      · intro v₁ _ v₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_map] at h1 h2
        rcases h1 with ⟨u₁, _, h1⟩; rcases h2 with ⟨u₂, _, h2⟩
        have hv1 : v₁ = a := (Prod.mk.inj h1).1
        have hv2 : v₂ = a := (Prod.mk.inj h2).1
        exact hne (hv1.trans hv2.symm)
    rw [← hcard_E]
    -- Partition `E` by any linear order on `V`: `E = E_lt ∪ E_gt` of equal cardinalities
    let _ : LinearOrder V := Fintype.equivFin V |>.linearOrder
    let E_lt : Finset (V × V) := E.filter (fun p => p.1 < p.2)
    let E_gt : Finset (V × V) := E.filter (fun p => p.2 < p.1)
    have hdisj : Disjoint E_lt E_gt := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [E_lt, E_gt, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hunion : E = E_lt ∪ E_gt := by
      ext p
      simp only [E_lt, E_gt, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        have hadj : adj p.1 p.2 := (Finset.mem_filter.mp hp).2
        have hne : p.1 ≠ p.2 := fun h => hirr p.1 (h ▸ hadj)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · left; exact ⟨hp, hlt⟩
        · right; exact ⟨hp, hgt⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hcard_eq_swap : E_lt.card = E_gt.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [E_lt, E_gt, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hsym _ _ hp.1, hp.2⟩
      · intro p₁ _ p₂ _ h
        ext
        · exact (Prod.mk.inj h).2
        · exact (Prod.mk.inj h).1
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [E_lt, E_gt, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hsym _ _ hp.1, hp.2⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_eq_swap]
    exact ⟨E_gt.card, rfl⟩
  rw [hsum_odd] at hsum_even
  rcases hsum_even with ⟨k, hk⟩
  omega

/-- Sharp `ω ≤ 2` Ramsey bound for `q ≥ 3`: `|V| ≤ Nat.choose (q + 2) 2 - 2` (i.e. `R(3, q+1) ≤ (q+2 choose 2) - 1`). -/
theorem ramsey_R3_sharp :
    ∀ q : ℕ, 3 ≤ q →
    ∀ {V : Type*} [Fintype V] {adj : V → V → Prop},
      (∀ x y, adj x y → adj y x) → (∀ x, ¬ adj x x) →
      CliqueBound adj 2 → IndepBound adj q →
      Fintype.card V + 2 ≤ Nat.choose (q + 2) 2 := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    intro V _ adj hsym hirr ht hj
    have h8 := ramsey_R34_le_8 hsym hirr ht hj
    have hch : Nat.choose (3 + 2) 2 = 10 := by decide
    omega
  | succ q hq ih =>
    intro V _ adj hsym hirr ht hj
    by_cases hemp : Fintype.card V = 0
    · have hch : 2 ≤ Nat.choose (q + 1 + 2) 2 := by
        have h1 : Nat.choose 5 2 = 10 := by decide
        have h2 := Nat.choose_le_choose 2 (show 5 ≤ q + 1 + 2 by omega)
        omega
      omega
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hemp)
      obtain ⟨hpart, hN_cl, hN_in, hB_cl, hB_in⟩ := neighbor_nonneighbor_partition hsym hirr v
      let N := Finset.univ.filter (fun u => adj v u)
      let B := Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)
      have hpart' : Fintype.card V = 1 + N.card + B.card := hpart
      -- `N` has `ω ≤ 1` (independent set!) so `N.card ≤ q + 1`
      have hN_card : N.card ≤ q + 1 := by
        have hN_b := ramsey_binomial_bound (1 + (q + 1)) 1 (q + 1) rfl (V := N)
          (adj := fun x y => adj x.1 y.1) (fun x y h => hsym _ _ h) (fun x => hirr x.1)
          (hN_cl 1 ht) (hN_in (q + 1) hj)
        simp only [Fintype.card_coe, Nat.choose_one_right] at hN_b
        omega
      have hB_card := ih (V := B) (adj := fun x y => adj x.1 y.1)
        (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hB_cl 2 ht) (hB_in q hj)
      simp only [Fintype.card_coe] at hB_card
      have hpas : Nat.choose (q + 1 + 2) 2 = Nat.choose (q + 2) 2 + (q + 2) := by
        have h1 : q + 1 + 2 = (q + 2) + 1 := by omega
        have h2 : Nat.choose (q + 2) (Nat.succ 1) = Nat.choose (q + 2) 2 := rfl
        rw [h1, Nat.choose_succ_succ, Nat.choose_one_right, h2]
        omega
      omega

/-- Sharp `ω ≤ 3` Ramsey bound sequence `A_q`: `A 2 = 8, A 3 = 17, A (q+1) = A q + (q+3 choose 2) - 1`. -/
def omega3RamseyCap : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 8
  | 3 => 17
  | q + 1 => omega3RamseyCap q + (Nat.choose (q + 3) 2 - 1)

theorem ramsey_omega3_bound :
    ∀ q : ℕ, 2 ≤ q →
    ∀ {V : Type*} [Fintype V] {adj : V → V → Prop},
      (∀ x y, adj x y → adj y x) → (∀ x, ¬ adj x x) →
      CliqueBound adj 3 → IndepBound adj q →
      Fintype.card V ≤ omega3RamseyCap q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base =>
    -- `ω ≤ 3, α ≤ 2`: taking complements gives `ω ≤ 2, α ≤ 3` so `|V| ≤ 8`!
    intro V _ adj hsym hirr ht hj
    let cadj : V → V → Prop := fun x y => x ≠ y ∧ ¬ adj x y
    have hcsym : ∀ x y, cadj x y → cadj y x := fun x y ⟨hne, hna⟩ =>
      ⟨hne.symm, fun h => hna (hsym _ _ h)⟩
    have hcirr : ∀ x, ¬ cadj x x := fun x ⟨hne, _⟩ => hne rfl
    have hct : CliqueBound cadj 2 := fun S hS => hj S fun x hx y hy hadj => by
      have hne : x ≠ y := fun h => hirr x (h ▸ hadj)
      exact (hS x hx y hy hne).2 hadj
    have hcj : IndepBound cadj 3 := fun S hS => ht S fun x hx y hy hne => by
      by_contra hna
      exact hS x hx y hy ⟨hne, hna⟩
    simpa [omega3RamseyCap] using ramsey_R34_le_8 hcsym hcirr hct hcj
  | succ q hq ih =>
    intro V _ adj hsym hirr ht hj
    by_cases hemp : Fintype.card V = 0
    · omega
    · obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hemp)
      obtain ⟨hpart, hN_cl, hN_in, hB_cl, hB_in⟩ := neighbor_nonneighbor_partition hsym hirr v
      let N := Finset.univ.filter (fun u => adj v u)
      let B := Finset.univ.filter (fun u => u ≠ v ∧ ¬ adj v u)
      have hpart' : Fintype.card V = 1 + N.card + B.card := hpart
      have hN := ramsey_R3_sharp (q + 1) (by omega) (V := N) (adj := fun x y => adj x.1 y.1)
        (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hN_cl 2 ht) (hN_in (q + 1) hj)
      have hB := ih (V := B) (adj := fun x y => adj x.1 y.1)
        (fun x y h => hsym _ _ h) (fun x => hirr x.1) (hB_cl 3 ht) (hB_in q hj)
      simp only [Fintype.card_coe] at hN hB
      -- Match `q = 2` (`q + 1 = 3`, `omega3RamseyCap 3 = 17`) vs `q ≥ 3`
      rcases eq_or_lt_of_le hq with rfl | hq3
      · have hch : Nat.choose (2 + 1 + 2) 2 = 10 := by decide
        have hcap3 : omega3RamseyCap (2 + 1) = 17 := rfl
        have hcap2 : omega3RamseyCap 2 = 8 := rfl
        omega
      · have hcap_succ : omega3RamseyCap (q + 1) = omega3RamseyCap q + (Nat.choose (q + 3) 2 - 1) := by
          obtain ⟨r, rfl⟩ : ∃ r, q = r + 3 := ⟨q - 3, by omega⟩
          rfl
        have hch_eq : q + 1 + 2 = q + 3 := by omega
        rw [hch_eq] at hN
        omega

/-! ### Section 2: Greedy Bin-Packing Lemmas for `ω = 2` and `ω = 3` -/

/-- **Two-Bin Packing Lemma (`ω = 2`):**
Given `n` items with `0 ≤ w i ≤ 1/4` and `∑ w i < 7/4`, there is a 2-partition
`bin : Fin n → Fin 2` such that each bin has total weight `≤ 1`. -/
lemma bin_pack_two_of_sum_lt {n : ℕ} (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 1 / 4)
    (hsum : ∑ i : Fin n, w i < 7 / 4) :
    ∃ bin : Fin n → Fin 2, ∀ b : Fin 2,
      ∑ i ∈ Finset.univ.filter (fun i => bin i = b), w i ≤ 1 := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun _ => by simp⟩
  | succ n ih =>
    let w' : Fin n → ℝ := fun i => w i.castSucc
    have hsum' : ∑ i : Fin n, w' i < 7 / 4 := by
      have htot := hsum
      rw [Fin.sum_univ_castSucc] at htot
      linarith [hw_nn (Fin.last n)]
    obtain ⟨bin', hbin'⟩ := ih w' (fun i => hw_nn i.castSucc) (fun i => hw_le i.castSucc) hsum'
    set s0 : ℝ := ∑ i ∈ Finset.univ.filter (fun i => bin' i = 0), w' i
    set s1 : ℝ := ∑ i ∈ Finset.univ.filter (fun i => bin' i = 1), w' i
    have hpart : s0 + s1 = ∑ i : Fin n, w' i := by
      have hunion : (Finset.univ.filter (fun i : Fin n => bin' i = 0)) ∪
          (Finset.univ.filter (fun i : Fin n => bin' i = 1)) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rcases Fin.eq_zero_or_eq_succ (bin' i) with h | ⟨k, hk⟩
        · left; exact h
        · right; fin_cases k; exact hk
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => bin' i = 0))
          (Finset.univ.filter (fun i : Fin n => bin' i = 1)) := by
        rw [Finset.disjoint_left]; intro i h0 h1
        simp only [Finset.mem_filter] at h0 h1; rw [h0.2] at h1; exact absurd h1.2 (by decide)
      rw [← Finset.sum_union hdisj, hunion]
    have hfit : s0 + w (Fin.last n) ≤ 1 ∨ s1 + w (Fin.last n) ≤ 1 := by
      by_contra h
      push Not at h
      have htot := hsum
      rw [Fin.sum_univ_castSucc] at htot
      linarith [hw_le (Fin.last n), hpart, h.1, h.2]
    -- Place `Fin.last n` into whichever bin fits
    let b_last : Fin 2 := if s0 + w (Fin.last n) ≤ 1 then 0 else 1
    refine ⟨Fin.snoc (α := fun _ => Fin 2) bin' b_last, fun b => ?_⟩
    have hrew : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => Fin.snoc (α := fun _ => Fin 2) bin' b_last i = b), w i =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n => bin' i = b), w' i) +
          (if b_last = b then w (Fin.last n) else 0) := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, w']
    rw [hrew]
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨k, rfl⟩
    · by_cases h0 : s0 + w (Fin.last n) ≤ 1
      · simp only [b_last, h0, ↓reduceIte]; exact h0
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp only [b_last, h0, ↓reduceIte, h10, add_zero]; exact hbin' 0
    · fin_cases k
      have hs1 : (⟨0, by decide⟩ : Fin 1).succ = (1 : Fin 2) := rfl
      rw [hs1]
      by_cases h0 : s0 + w (Fin.last n) ≤ 1
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        simp only [b_last, h0, ↓reduceIte, h01, add_zero]; exact hbin' 1
      · have h1 : s1 + w (Fin.last n) ≤ 1 := hfit.resolve_left h0
        simp only [b_last, h0, ↓reduceIte]; exact h1

/-- **Three-Bin Packing Lemma (`ω = 3`):**
Given `n` items with `0 ≤ w i ≤ 21/100`, at most `8` items exceeding `3/50`, and
`∑ w i < 72/25`, there is a 3-partition `bin : Fin n → Fin 3` such that each bin has total weight `≤ 1`. -/
lemma bin_pack_three_of_sum_lt {n : ℕ} (w : Fin n → ℝ)
    (hw_nn : ∀ i, 0 ≤ w i) (hw_le : ∀ i, w i ≤ 21 / 100)
    (hheavy : (Finset.univ.filter (fun i : Fin n => 3 / 50 < w i)).card ≤ 8)
    (hsum : ∑ i : Fin n, w i < 72 / 25) :
    ∃ bin : Fin n → Fin 3, ∀ b : Fin 3,
      ∑ i ∈ Finset.univ.filter (fun i => bin i = b), w i ≤ 1 := by
  -- Step 1: Assign all heavy items (`w i > 3/50`, at most 8 of them) round-robin mod 3 (at most 3 per bin, each ≤ 3*(21/100) = 63/100 ≤ 1)
  -- Step 2: Inductively pack light items (`w i ≤ 3/50`) into the 3 bins greedily!
  let H : Finset (Fin n) := Finset.univ.filter (fun i => 3 / 50 < w i)
  let L : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (3 / 50 < w i))
  have hHL_disj : Disjoint H L := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [H, L, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hHL_union : H ∪ L = Finset.univ := by
    ext i; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em (3 / 50 < w i)
  -- Prove by induction on `S ⊆ L` that `H ∪ S` admits a 3-packing with each bin `≤ 1`
  have hpack_sub : ∀ S : Finset (Fin n), S ⊆ L →
      ∃ bin : Fin n → Fin 3, ∀ b : Fin 3,
        ∑ i ∈ (H ∪ S).filter (fun i => bin i = b), w i ≤ 1 := by
    intro S hSL
    induction S using Finset.induction_on with
    | empty =>
      -- Round-robin on `H` via `Finset.equivFin H`: at most 3 elements map to each `b : Fin 3`
      let eH : H ≃ Fin H.card := H.equivFin
      let bin0 : Fin n → Fin 3 := fun i =>
        if hi : i ∈ H then ⟨(eH ⟨i, hi⟩).1 % 3, Nat.mod_lt _ (by decide)⟩ else 0
      refine ⟨bin0, fun b => ?_⟩
      simp only [Finset.union_empty]
      have hcard_b : (H.filter (fun i => bin0 i = b)).card ≤ 3 := by
        -- Map `x ↦ ⟨min ((eH ⟨x, hx⟩).1 / 3) 2, ...⟩ : Fin 3` injectively!
        have hle := Finset.card_le_card_of_injOn
          (s := H.filter (fun i => bin0 i = b)) (t := (Finset.univ : Finset (Fin 3)))
          (f := fun i => if hi : i ∈ H then ⟨min ((eH ⟨i, hi⟩).1 / 3) 2, by omega⟩ else 0)
          (fun _ _ => Finset.mem_univ _)
          (fun x hx y hy hxy => by
            have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
            have hyH : y ∈ H := (Finset.mem_filter.mp hy).1
            have hxb : (eH ⟨x, hxH⟩).1 % 3 = b.1 := by
              have h1 := (Finset.mem_filter.mp hx).2
              simp only [bin0, hxH, ↓reduceDIte] at h1
              exact congrArg Fin.val h1
            have hyb : (eH ⟨y, hyH⟩).1 % 3 = b.1 := by
              have h1 := (Finset.mem_filter.mp hy).2
              simp only [bin0, hyH, ↓reduceDIte] at h1
              exact congrArg Fin.val h1
            simp only [hxH, hyH, ↓reduceDIte] at hxy
            have hval : min ((eH ⟨x, hxH⟩).1 / 3) 2 = min ((eH ⟨y, hyH⟩).1 / 3) 2 :=
              congrArg Fin.val hxy
            have hxlt : (eH ⟨x, hxH⟩).1 < 8 := lt_of_lt_of_le (eH _).2 hheavy
            have hylt : (eH ⟨y, hyH⟩).1 < 8 := lt_of_lt_of_le (eH _).2 hheavy
            have hdiv : (eH ⟨x, hxH⟩).1 / 3 = (eH ⟨y, hyH⟩).1 / 3 := by omega
            have heq_e : eH ⟨x, hxH⟩ = eH ⟨y, hyH⟩ := Fin.ext (by omega)
            exact congrArg Subtype.val (eH.injective heq_e))
        simpa using hle
      calc ∑ i ∈ H.filter (fun i => bin0 i = b), w i
          ≤ ∑ _i ∈ H.filter (fun i => bin0 i = b), (21 / 100 : ℝ) :=
            Finset.sum_le_sum fun i _ => hw_le i
        _ = ((H.filter (fun i => bin0 i = b)).card : ℝ) * (21 / 100) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (3 : ℝ) * (21 / 100) := by
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_b) (by norm_num)
        _ ≤ 1 := by norm_num
    | @insert x S hxS ihS =>
      have hSL' : S ⊆ L := Finset.Subset.trans (Finset.subset_insert x S) hSL
      have hxL : x ∈ L := hSL (Finset.mem_insert_self x S)
      have hx_le : w x ≤ 3 / 50 := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxL; exact hxL
      have hx_not_HS : x ∉ H ∪ S := by
        simp only [Finset.mem_union, not_or]
        exact ⟨Finset.disjoint_right.mp hHL_disj hxL, hxS⟩
      obtain ⟨bin', hbin'⟩ := ihS hSL'
      set s0 := ∑ i ∈ (H ∪ S).filter (fun i => bin' i = 0), w i
      set s1 := ∑ i ∈ (H ∪ S).filter (fun i => bin' i = 1), w i
      set s2 := ∑ i ∈ (H ∪ S).filter (fun i => bin' i = 2), w i
      have hsum_HS : s0 + s1 + s2 = ∑ i ∈ H ∪ S, w i := by
        have hpart : ∀ b : Fin 3, (H ∪ S).filter (fun i => bin' i = b) =
            (H ∪ S).filter (fun i => bin' i = b) := fun _ => rfl
        have hsum3 : ∑ b : Fin 3, ∑ i ∈ (H ∪ S).filter (fun i => bin' i = b), w i = ∑ i ∈ H ∪ S, w i := by
          rw [← Finset.sum_biUnion]
          · congr 1; ext i; simp
          · intro b₁ _ b₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]; intro i h1 h2
            simp only [Finset.mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
        rw [Fin.sum_univ_three] at hsum3
        exact hsum3
      have hsum_le_tot : (∑ i ∈ H ∪ S, w i) + w x < 72 / 25 := by
        have hsub : insert x (H ∪ S) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw_nn i)
        rw [Finset.sum_insert hx_not_HS] at hle
        linarith
      have hfit : s0 + w x ≤ 1 ∨ s1 + w x ≤ 1 ∨ s2 + w x ≤ 1 := by
        by_contra h
        push Not at h
        linarith [hsum_HS, hsum_le_tot, hx_le, h.1, h.2.1, h.2.2]
      let b_x : Fin 3 := if s0 + w x ≤ 1 then 0 else if s1 + w x ≤ 1 then 1 else 2
      let bin_new : Fin n → Fin 3 := Function.update bin' x b_x
      refine ⟨bin_new, fun b => ?_⟩
      have hunion_eq : H ∪ insert x S = insert x (H ∪ S) := by ext i; simp
      rw [hunion_eq, Finset.filter_insert]
      have hfilt_eq : (H ∪ S).filter (fun i => bin_new i = b) = (H ∪ S).filter (fun i => bin' i = b) := by
        refine Finset.filter_congr fun i hi => ?_
        have hix : i ≠ x := fun h => hx_not_HS (h ▸ hi)
        simp [bin_new, Function.update_of_ne hix]
      rw [hfilt_eq]
      by_cases hbx : bin_new x = b
      · rw [ite_eq_left_iff.mpr (fun h => absurd hbx h),
          Finset.sum_insert (fun h => hx_not_HS (Finset.mem_filter.mp h).1)]
        have hb_eq : b_x = b := by simpa [bin_new] using hbx
        rw [← hb_eq]
        by_cases h0 : s0 + w x ≤ 1
        · simp only [b_x, h0, ↓reduceIte]; change w x + s0 ≤ 1; linarith
        · by_cases h1 : s1 + w x ≤ 1
          · simp only [b_x, h0, h1, ↓reduceIte]; change w x + s1 ≤ 1; linarith
          · have h2 : s2 + w x ≤ 1 := (hfit.resolve_left h0).resolve_left h1
            simp only [b_x, h0, h1, ↓reduceIte]; change w x + s2 ≤ 1; linarith
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hbx)]; exact hbin' b
  obtain ⟨bin, hbin⟩ := hpack_sub L Finset.Subset.rfl
  refine ⟨bin, fun b => ?_⟩
  simpa [hHL_union] using hbin b

/-! ### Section 3: Shearer's Triangle-Free Bound and Linear Ramsey Bound -/

/-- Shearer's function `f(x) = ∫_0^1 (1 - u) / (1 + (x - 1) u) du` for `x ≥ 0`. -/
noncomputable def shearerF (x : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, (1 - u) / (1 + (x - 1) * u)

/-- Negative slope `-f'(x) = ∫_0^1 u(1 - u) / (1 + (x - 1) u)^2 du` for `x > 0`. -/
noncomputable def shearerNegDeriv (x : ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, u * (1 - u) / (1 + (x - 1) * u) ^ 2

private lemma shearer_denom_pos {x u : ℝ} (hx : 0 ≤ x) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < 1 + (x - 1) * u := by
  nlinarith

private lemma shearer_denom_pos_Icc {x u : ℝ} (hx : 0 < x) (hu : u ∈ Icc (0 : ℝ) 1) :
    0 < 1 + (x - 1) * u := by
  have h1 : 1 + (x - 1) * u = (1 - u) + x * u := by ring
  rw [h1]
  by_cases hu0 : u = 0
  · subst hu0; norm_num
  · have hpos : 0 < u := lt_of_le_of_ne hu.1 (Ne.symm hu0)
    linarith [mul_pos hx hpos, sub_nonneg.mpr hu.2]

lemma shearerF_integrableOn {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun u : ℝ => (1 - u) / (1 + (x - 1) * u)) (Ioo (0 : ℝ) 1) volume := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · refine (integrableOn_const (C := (1 : ℝ)) (by simp)).congr_fun (fun u hu => ?_) measurableSet_Ioo
    have hne : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    have hden : 1 + (0 - 1) * u = 1 - u := by ring
    rw [hden, div_self hne]
  · have hcont : ContinuousOn (fun u : ℝ => (1 - u) / (1 + (x - 1) * u)) (Icc (0 : ℝ) 1) :=
      (continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        (fun u hu => ne_of_gt (shearer_denom_pos_Icc hx_pos hu))
    exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma shearerNegDeriv_integrableOn {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ => u * (1 - u) / (1 + (x - 1) * u) ^ 2) (Ioo (0 : ℝ) 1) volume := by
  have hcont : ContinuousOn (fun u : ℝ => u * (1 - u) / (1 + (x - 1) * u) ^ 2) (Icc (0 : ℝ) 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
      ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
      (fun u hu => pow_ne_zero 2 (ne_of_gt (shearer_denom_pos_Icc hx hu)))
  exact hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma shearerF_zero : shearerF 0 = 1 := by
  unfold shearerF
  have heq : ∫ u in Ioo (0 : ℝ) 1, (1 - u) / (1 + (0 - 1) * u) = ∫ _u in Ioo (0 : ℝ) 1, (1 : ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    have hne : 1 - u ≠ 0 := ne_of_gt (sub_pos.mpr hu.2)
    rw [show 1 + (0 - 1) * u = 1 - u by ring, div_self hne]
  rw [heq, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_mul]

lemma shearerF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shearerF x := by
  unfold shearerF
  exact setIntegral_nonneg measurableSet_Ioo fun u hu =>
    div_nonneg (sub_nonneg.mpr (le_of_lt hu.2)) (le_of_lt (shearer_denom_pos hx hu.1 hu.2))

lemma shearerF_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : shearerF y ≤ shearerF x := by
  unfold shearerF
  refine setIntegral_mono_on (shearerF_integrableOn (le_trans hx hxy)) (shearerF_integrableOn hx)
    measurableSet_Ioo fun u hu => ?_
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr (le_of_lt hu.2))
    (shearer_denom_pos hx hu.1 hu.2) (by nlinarith [hu.1, hxy])

lemma shearerNegDeriv_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    shearerNegDeriv y ≤ shearerNegDeriv x := by
  unfold shearerNegDeriv
  refine setIntegral_mono_on (shearerNegDeriv_integrableOn (lt_of_lt_of_le hx hxy))
    (shearerNegDeriv_integrableOn hx) measurableSet_Ioo fun u hu => ?_
  have hd1 := shearer_denom_pos (le_of_lt hx) hu.1 hu.2
  have hd2 := shearer_denom_pos (le_trans (le_of_lt hx) hxy) hu.1 hu.2
  refine div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hu.1) (sub_nonneg.mpr (le_of_lt hu.2)))
    (pow_pos hd1 2) ?_
  exact sq_le_sq' (by linarith) (by nlinarith [hu.1, hxy])

/-- Convexity tangent lower bound for Shearer's function:
for all `x > 0` and `y ≥ 0`, `shearerF y ≥ shearerF x - shearerNegDeriv x * (y - x)`. -/
lemma shearerF_tangent_le {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    shearerF x - shearerNegDeriv x * (y - x) ≤ shearerF y := by
  unfold shearerF shearerNegDeriv
  have h1 : ∫ u in Ioo (0 : ℝ) 1, ((1 - u) / (1 + (x - 1) * u) -
      (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2)) ≤
      ∫ u in Ioo (0 : ℝ) 1, (1 - u) / (1 + (y - 1) * u) := by
    refine setIntegral_mono_on
      ((shearerF_integrableOn (le_of_lt hx)).sub ((shearerNegDeriv_integrableOn hx).const_mul (y - x)))
      (shearerF_integrableOn hy) measurableSet_Ioo fun u hu => ?_
    have hdx := shearer_denom_pos (le_of_lt hx) hu.1 hu.2
    have hdy := shearer_denom_pos hy hu.1 hu.2
    have hdiff : (1 - u) / (1 + (y - 1) * u) -
        ((1 - u) / (1 + (x - 1) * u) - (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2)) =
        u ^ 2 * (1 - u) * (y - x) ^ 2 / ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) := by
      have hne1 : 1 + (x - 1) * u ≠ 0 := ne_of_gt hdx
      have hne2 : 1 + (y - 1) * u ≠ 0 := ne_of_gt hdy
      apply mul_right_cancel₀ (mul_ne_zero hne2 (pow_ne_zero 2 hne1))
      have hA : (1 - u) / (1 + (y - 1) * u) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) =
          (1 - u) * (1 + (x - 1) * u) ^ 2 := by
        rw [← mul_assoc, div_mul_cancel₀ _ hne2]
      have hB : (1 - u) / (1 + (x - 1) * u) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) =
          (1 - u) * (1 + (y - 1) * u) * (1 + (x - 1) * u) := by
        have : (1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2 = (1 + (x - 1) * u) * ((1 + (y - 1) * u) * (1 + (x - 1) * u)) := by ring
        rw [this, ← mul_assoc, div_mul_cancel₀ _ hne1]; ring
      have hC : (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) =
          (y - x) * u * (1 - u) * (1 + (y - 1) * u) := by
        have : (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) =
            (y - x) * (1 + (y - 1) * u) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2 * (1 + (x - 1) * u) ^ 2) := by ring
        rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 hne1)]; ring
      have hsplit : ((1 - u) / (1 + (y - 1) * u) -
          ((1 - u) / (1 + (x - 1) * u) - (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2))) *
          ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) =
          (1 - u) / (1 + (y - 1) * u) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) -
          (1 - u) / (1 + (x - 1) * u) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) +
          (y - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2) * ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) := by ring
      rw [hsplit, hA, hB, hC, div_mul_cancel₀ _ (mul_ne_zero hne2 (pow_ne_zero 2 hne1))]
      ring
    have hnn : 0 ≤ u ^ 2 * (1 - u) * (y - x) ^ 2 / ((1 + (y - 1) * u) * (1 + (x - 1) * u) ^ 2) :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (le_of_lt hu.2))) (sq_nonneg _))
        (mul_nonneg (le_of_lt hdy) (sq_nonneg _))
    linarith
  rw [integral_sub (shearerF_integrableOn (le_of_lt hx)) ((shearerNegDeriv_integrableOn hx).const_mul (y - x)),
    integral_const_mul] at h1
  linarith

/-- Shearer's differential identity `(x + 1) f(x) - (x² - x) (-f'(x)) = 1` for all `x > 0`. -/
lemma shearer_diff_identity {x : ℝ} (hx : 0 < x) :
    (x + 1) * shearerF x - (x ^ 2 - x) * shearerNegDeriv x = 1 := by
  unfold shearerF shearerNegDeriv
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((shearerF_integrableOn (le_of_lt hx)).const_mul (x + 1))
      ((shearerNegDeriv_integrableOn hx).const_mul (x ^ 2 - x)),
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let H : ℝ → ℝ := fun u => u * (1 + x - u) / (1 + (x - 1) * u)
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((x + 1) * ((1 - u) / (1 + (x - 1) * u)) -
        (x ^ 2 - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hd : 0 < 1 + (x - 1) * u := shearer_denom_pos_Icc hx hu
    have hne : 1 + (x - 1) * u ≠ 0 := ne_of_gt hd
    have hnum : HasDerivAt (fun t : ℝ => t * (1 + x - t)) (1 + x - 2 * u) u := by
      have h1 : HasDerivAt (fun t : ℝ => 1 + x - t) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub (1 + x)
      have h2 := (hasDerivAt_id u).mul h1
      have hfn : (id * fun t : ℝ => 1 + x - t) = fun t : ℝ => t * (1 + x - t) := by ext t; rfl
      rw [hfn] at h2
      convert h2 using 1
      simp only [id_eq]; ring
    have hden : HasDerivAt (fun t : ℝ => 1 + (x - 1) * t) (x - 1) u := by
      simpa using ((hasDerivAt_id u).const_mul (x - 1)).const_add 1
    convert hnum.div hden hne using 1
    field_simp; ring
  have hcont : ContinuousOn (fun u : ℝ => (x + 1) * ((1 - u) / (1 + (x - 1) * u)) -
      (x ^ 2 - x) * (u * (1 - u) / (1 + (x - 1) * u) ^ 2)) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).div
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun u hu => ne_of_gt (shearer_denom_pos_Icc hx hu))).sub
      (continuousOn_const.mul ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
        ((continuousOn_const.add (continuousOn_const.mul continuousOn_id)).pow 2)
        fun u hu => pow_ne_zero 2 (ne_of_gt (shearer_denom_pos_Icc hx hu))))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hx_ne : x ≠ 0 := ne_of_gt hx
  dsimp only [H]
  have h1 : 1 * (1 + x - 1) / (1 + (x - 1) * 1) = 1 := by
    rw [show 1 * (1 + x - 1) = x by ring, show 1 + (x - 1) * 1 = x by ring, div_self hx_ne]
  have h0 : 0 * (1 + x - 0) / (1 + (x - 1) * 0) = 0 := by norm_num
  linarith

/-- Closed form `shearerF x = (x * log x - x + 1) / (x - 1)²` for `x > 0`, `x ≠ 1`,
and lower bound `(log x - 1) / x ≤ shearerF x` for `x > 1`. -/
lemma shearerF_closed_form {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    shearerF x = (x * Real.log x - x + 1) / (x - 1) ^ 2 := by
  unfold shearerF
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let G : ℝ → ℝ := fun u => -u / (x - 1) + x / (x - 1) ^ 2 * Real.log (1 + (x - 1) * u)
  have hxm1 : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G ((1 - u) / (1 + (x - 1) * u)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hd : 0 < 1 + (x - 1) * u := shearer_denom_pos_Icc hx hu
    have hne : 1 + (x - 1) * u ≠ 0 := ne_of_gt hd
    have h1 : HasDerivAt (fun t : ℝ => -t / (x - 1)) (-1 / (x - 1)) u := by
      have := ((hasDerivAt_id u).neg).div_const (x - 1)
      simpa using this
    have h2 : HasDerivAt (fun t : ℝ => 1 + (x - 1) * t) (x - 1) u := by
      simpa using ((hasDerivAt_id u).const_mul (x - 1)).const_add 1
    have h3 : HasDerivAt (fun t : ℝ => x / (x - 1) ^ 2 * Real.log (1 + (x - 1) * t))
        (x / (x - 1) ^ 2 * ((x - 1) / (1 + (x - 1) * u))) u :=
      (h2.log hne).const_mul (x / (x - 1) ^ 2)
    convert h1.add h3 using 1
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 hxm1) hne)
    have hA : -1 / (x - 1) * ((x - 1) ^ 2 * (1 + (x - 1) * u)) = -(x - 1) * (1 + (x - 1) * u) := by
      have : (x - 1) ^ 2 * (1 + (x - 1) * u) = (x - 1) * ((x - 1) * (1 + (x - 1) * u)) := by ring
      rw [this, ← mul_assoc, div_mul_cancel₀ _ hxm1]; ring
    have hB : x / (x - 1) ^ 2 * ((x - 1) / (1 + (x - 1) * u)) * ((x - 1) ^ 2 * (1 + (x - 1) * u)) =
        x * (x - 1) := by
      have : x / (x - 1) ^ 2 * ((x - 1) / (1 + (x - 1) * u)) * ((x - 1) ^ 2 * (1 + (x - 1) * u)) =
          (x / (x - 1) ^ 2 * (x - 1) ^ 2) * ((x - 1) / (1 + (x - 1) * u) * (1 + (x - 1) * u)) := by ring
      rw [this, div_mul_cancel₀ _ (pow_ne_zero 2 hxm1), div_mul_cancel₀ _ hne]
    have hC : (1 - u) / (1 + (x - 1) * u) * ((x - 1) ^ 2 * (1 + (x - 1) * u)) =
        (1 - u) * (x - 1) ^ 2 := by
      rw [mul_comm ((x - 1) ^ 2), ← mul_assoc, div_mul_cancel₀ _ hne]
    rw [add_mul, hA, hB, hC]; ring
  have hcont : ContinuousOn (fun u : ℝ => (1 - u) / (1 + (x - 1) * u)) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_const.sub continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun u hu => ne_of_gt (shearer_denom_pos_Icc hx hu)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [G]
  simp only [mul_one, mul_zero, add_zero, Real.log_one, neg_zero, zero_div, sub_zero]
  rw [show 1 + (x - 1) = x by ring]
  field_simp; ring

lemma log_sub_one_div_le_shearerF {x : ℝ} (hx : Real.exp 1 < x) :
    (Real.log x - 1) / x ≤ shearerF x := by
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hlog_gt : 1 < Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hx
  rw [shearerF_closed_form hx0 (ne_of_gt hx1)]
  have hnum : x * (Real.log x - 1) ≤ x * Real.log x - x + 1 := by linarith
  have hden_le : (x - 1) ^ 2 ≤ x ^ 2 := sq_le_sq' (by linarith) (by linarith)
  calc (Real.log x - 1) / x = x * (Real.log x - 1) / x ^ 2 := by field_simp
    _ ≤ (x * Real.log x - x + 1) / x ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg x)
    _ ≤ (x * Real.log x - x + 1) / (x - 1) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) (pow_pos (sub_pos.mpr hx1) 2) hden_le

/-- Induced clique bound on a vertex subset `V : Finset α`: every clique `K ⊆ V` has `|K| ≤ t`. -/
def CliqueBoundOn {α : Type*} (G : SimpleGraph α) (V : Finset α) (t : ℕ) : Prop :=
  ∀ K ⊆ V, FinsetIsClique G.Adj K → K.card ≤ t

/-- Induced independence bound on a vertex subset `V : Finset α`: every independent set `I ⊆ V` has `|I| ≤ j`. -/
def IndepBoundOn {α : Type*} (G : SimpleGraph α) (V : Finset α) (j : ℕ) : Prop :=
  ∀ I ⊆ V, FinsetIsIndep G.Adj I → I.card ≤ j

/-- **Shearer's Triangle-Free Independence Bound (1983):**
Every triangle-free finite graph `(V, G)` has an independent set `I ⊆ V` with
`I.card ≥ ∑ v ∈ V, shearerF (deg_V(v))`. -/
theorem shearer_triangle_free_indep {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Finset α) (htf : CliqueBoundOn G V 2) :
    ∃ I ⊆ V, FinsetIsIndep G.Adj I ∧
      ∑ v ∈ V, shearerF (((V.filter (fun u => G.Adj v u)).card : ℕ) : ℝ) ≤ (I.card : ℝ) := by
  -- Strong induction on `V.card`
  suffices hstrong : ∀ m : ℕ, ∀ W : Finset α, W.card ≤ m → CliqueBoundOn G W 2 →
      ∃ I ⊆ W, FinsetIsIndep G.Adj I ∧
        ∑ v ∈ W, shearerF (((W.filter (fun u => G.Adj v u)).card : ℕ) : ℝ) ≤ (I.card : ℝ) from
    hstrong V.card V le_rfl htf
  intro m
  induction m with
  | zero =>
    intro W hW _
    have hWe : W = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hW)
    subst hWe
    exact ⟨∅, Finset.Subset.refl _, fun _ hx => (Finset.notMem_empty _ hx).elim, by simp⟩
  | succ m ih =>
    intro W hW htfW
    by_cases hWe : W = ∅
    · subst hWe
      exact ⟨∅, Finset.Subset.refl _, fun _ hx => (Finset.notMem_empty _ hx).elim, by simp⟩
    -- If there is an isolated vertex `v₀ ∈ W`, delete `v₀` and add it to the inductive independent set
    by_cases hiso : ∃ v₀ ∈ W, (W.filter (fun u => G.Adj v₀ u)).card = 0
    · obtain ⟨v₀, hv₀, hdeg0⟩ := hiso
      have hcard_lt : (W.erase v₀).card ≤ m := by
        have := Finset.card_erase_of_mem hv₀; omega
      have htf' : CliqueBoundOn G (W.erase v₀) 2 := fun K hK hcl =>
        htfW K (Finset.Subset.trans hK (Finset.erase_subset v₀ W)) hcl
      obtain ⟨I, hIW, hI_ind, hI_bound⟩ := ih (W.erase v₀) hcard_lt htf'
      have hv₀_notI : v₀ ∉ I := fun h => (Finset.mem_erase.mp (hIW h)).1 rfl
      refine ⟨insert v₀ I, Finset.insert_subset hv₀ (Finset.Subset.trans hIW (Finset.erase_subset v₀ W)), ?_, ?_⟩
      · intro x hx y hy
        rcases Finset.mem_insert.mp hx with hxv | hxI <;> rcases Finset.mem_insert.mp hy with hyv | hyI
        · rw [hxv, hyv]; exact G.loopless.irrefl v₀
        · rw [hxv]; intro hadj
          have hmem : y ∈ W.filter (fun u => G.Adj v₀ u) :=
            Finset.mem_filter.mpr ⟨Finset.erase_subset v₀ W (hIW hyI), hadj⟩
          have : 0 < (W.filter (fun u => G.Adj v₀ u)).card := Finset.card_pos.mpr ⟨y, hmem⟩
          omega
        · rw [hyv]; intro hadj
          have hmem : x ∈ W.filter (fun u => G.Adj v₀ u) :=
            Finset.mem_filter.mpr ⟨Finset.erase_subset v₀ W (hIW hxI), G.symm.symm _ _ hadj⟩
          have : 0 < (W.filter (fun u => G.Adj v₀ u)).card := Finset.card_pos.mpr ⟨x, hmem⟩
          omega
        · exact hI_ind x hxI y hyI
      · rw [Finset.card_insert_of_notMem hv₀_notI, Nat.cast_add, Nat.cast_one,
          ← Finset.add_sum_erase _ _ hv₀, hdeg0, Nat.cast_zero, shearerF_zero]
        have hsum_eq : ∑ v ∈ W.erase v₀, shearerF (((W.filter (fun u => G.Adj v u)).card : ℕ) : ℝ) =
            ∑ v ∈ W.erase v₀, shearerF ((((W.erase v₀).filter (fun u => G.Adj v u)).card : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          congr 3; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨huW, hadj⟩
            refine ⟨⟨?_, huW⟩, hadj⟩
            intro huv; rw [huv] at hadj
            have hmem : v ∈ W.filter (fun w => G.Adj v₀ w) :=
              Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hv).2, G.symm.symm _ _ hadj⟩
            have : 0 < (W.filter (fun w => G.Adj v₀ w)).card := Finset.card_pos.mpr ⟨v, hmem⟩
            omega
          · rintro ⟨⟨_, huW⟩, hadj⟩; exact ⟨huW, hadj⟩
        linarith
    -- Every vertex in `W` has degree ≥ 1! Average over deletions `W_v = W \ ({v} ∪ N(v))`.
    push Not at hiso
    have hdeg_pos : ∀ v ∈ W, 1 ≤ (W.filter (fun u => G.Adj v u)).card := fun v hv =>
      Nat.pos_of_ne_zero (hiso v hv)
    let deg : α → ℕ := fun v => (W.filter (fun u => G.Adj v u)).card
    let Wv : α → Finset α := fun v => W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
    let degv : α → α → ℕ := fun v i => ((Wv v).filter (fun u => G.Adj i u)).card
    -- Show `0 ≤ ∑ v ∈ W, (1 + ∑ i ∈ Wv v, shearerF (degv v i) - ∑ i ∈ W, shearerF (deg i))`
    have havg_nonneg : (0 : ℝ) ≤ ∑ v ∈ W,
        (1 + (∑ i ∈ Wv v, shearerF ((degv v i : ℕ) : ℝ)) - ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) := by
      -- First lower-bound each `v`-term using convexity `shearerF (degv v i) ≥ shearerF (deg i) + (-f'(deg i)) * (deg i - degv v i)`
      have hconv_step : ∀ v ∈ W,
          (1 + (∑ i ∈ Wv v, (shearerF ((deg i : ℕ) : ℝ) +
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)))) -
            ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) ≤
          (1 + (∑ i ∈ Wv v, shearerF ((degv v i : ℕ) : ℝ)) - ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) := by
        intro v _
        have hsum_le : ∑ i ∈ Wv v, (shearerF ((deg i : ℕ) : ℝ) +
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ))) ≤
            ∑ i ∈ Wv v, shearerF ((degv v i : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiW : i ∈ W := (Finset.mem_filter.mp hi).1
          have hdi : (0 : ℝ) < ((deg i : ℕ) : ℝ) := Nat.cast_pos.mpr (hdeg_pos i hiW)
          have ht := shearerF_tangent_le hdi (Nat.cast_nonneg (degv v i))
          linarith
        linarith
      -- Sum over `v ∈ W`:
      -- Part A: `∑_{v ∈ W} (∑_{i ∈ Wv v} f(d_i) - ∑_{i ∈ W} f(d_i)) = -∑_{i ∈ W} (1 + d_i) f(d_i)`
      have hpartA : ∑ v ∈ W, ((∑ i ∈ Wv v, shearerF ((deg i : ℕ) : ℝ)) - ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) =
          -∑ i ∈ W, (((deg i : ℕ) : ℝ) + 1) * shearerF ((deg i : ℕ) : ℝ) := by
        have hsub : ∀ v ∈ W, (∑ i ∈ Wv v, shearerF ((deg i : ℕ) : ℝ)) - ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ) =
            -∑ i ∈ W, if (i = v ∨ G.Adj v i) then shearerF ((deg i : ℕ) : ℝ) else 0 := fun v _ => by
          have hsplit : ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ) =
              (∑ i ∈ Wv v, shearerF ((deg i : ℕ) : ℝ)) +
              ∑ i ∈ W.filter (fun u => u = v ∨ G.Adj v u), shearerF ((deg i : ℕ) : ℝ) := by
            have := (Finset.sum_filter_add_sum_filter_not W (fun u => u = v ∨ G.Adj v u)
              (fun i => shearerF ((deg i : ℕ) : ℝ))).symm
            have hnot : W.filter (fun u => ¬ (u = v ∨ G.Adj v u)) = Wv v := by
              ext u; simp [Wv, not_or]
            rw [hnot] at this; linarith
          have h2 : ∑ i ∈ W.filter (fun u => u = v ∨ G.Adj v u), shearerF ((deg i : ℕ) : ℝ) =
              ∑ i ∈ W, if (i = v ∨ G.Adj v i) then shearerF ((deg i : ℕ) : ℝ) else 0 :=
            Finset.sum_filter _ _
          linarith
        rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hset : W.filter (fun v => i = v ∨ G.Adj v i) = insert i (W.filter (fun v => G.Adj i v)) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hvW, rfl | hadj⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hvW, G.symm.symm _ _ hadj⟩
          · rintro (rfl | ⟨hvW, hadj⟩)
            · exact ⟨hi, Or.inl rfl⟩
            · exact ⟨hvW, Or.inr (G.symm.symm _ _ hadj)⟩
        have hnotmem : i ∉ W.filter (fun v => G.Adj i v) := by simp
        rw [hset, Finset.card_insert_of_notMem hnotmem, Nat.cast_add, Nat.cast_one]
      -- Part B: for every `i ∈ W`, `∑_{v ∈ W, i ∈ Wv v} (deg i - degv v i) = ∑_{j ∈ N_W(i)} (deg j - 1)`
      have hpartB : ∑ v ∈ W, ∑ i ∈ Wv v,
            shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) =
          ∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) *
            ∑ j ∈ W.filter (fun u => G.Adj i u), (((deg j : ℕ) : ℝ) - 1) := by
        have hrew : ∀ v ∈ W,
            ∑ i ∈ Wv v, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) =
            ∑ i ∈ W, if i ∈ Wv v then
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) else 0 :=
          fun v _ => by rw [← Finset.sum_filter]; congr 1; ext i; simp [Wv]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← Finset.sum_filter]
        have hpull : ∑ v ∈ W.filter (fun v => i ∈ Wv v),
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) =
            shearerNegDeriv ((deg i : ℕ) : ℝ) *
              ∑ v ∈ W.filter (fun v => i ∈ Wv v), (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
        rw [hpull]; congr 1
        -- Count pairs `(v, j)` with `v ∈ W`, `i ∈ Wv v` (i.e. `v ≠ i ∧ ¬ G.Adj v i`), `j ∈ N_W(i)`, `j ∉ Wv v` (i.e. `j = v ∨ G.Adj v j`)
        -- Since `i ∈ Wv v` implies `¬ G.Adj i v`, we cannot have `j = v`! So `j ∉ Wv v ↔ G.Adj j v`!
        have hdiff_nat : ∀ v ∈ W.filter (fun v => i ∈ Wv v),
            (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)) =
            ∑ j ∈ W.filter (fun u => G.Adj i u), if G.Adj j v then (1 : ℝ) else 0 := fun v hv => by
          have hvW : v ∈ W := (Finset.mem_filter.mp hv).1
          have hiv : i ≠ v ∧ ¬ G.Adj v i := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
          have hsub : (Wv v).filter (fun u => G.Adj i u) ⊆ W.filter (fun u => G.Adj i u) :=
            fun u hu => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1,
              (Finset.mem_filter.mp hu).2⟩
          have hsdiff : (W.filter (fun u => G.Adj i u)) \ ((Wv v).filter (fun u => G.Adj i u)) =
              (W.filter (fun u => G.Adj i u)).filter (fun j => G.Adj j v) := by
            ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Wv, not_and]
            constructor
            · rintro ⟨⟨hjW, hij⟩, hnot⟩
              refine ⟨⟨hjW, hij⟩, ?_⟩
              have hne : j ≠ v := by rintro rfl; exact hiv.2 (G.symm.symm _ _ hij)
              by_contra hnot_jv
              have hnot_vj : ¬ G.Adj v j := fun h => hnot_jv (G.symm.symm _ _ h)
              exact hnot ⟨hjW, hne, hnot_vj⟩ hij
            · rintro ⟨⟨hjW, hij⟩, hjv⟩
              exact ⟨⟨hjW, hij⟩, fun ⟨_, _, hnvj⟩ _ => hnvj (G.symm.symm _ _ hjv)⟩
          have hcard_sub : ((W.filter (fun u => G.Adj i u)) \ ((Wv v).filter (fun u => G.Adj i u))).card =
              deg i - degv v i := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
          rw [hsdiff] at hcard_sub
          have hle : degv v i ≤ deg i := Finset.card_le_card hsub
          have hcast : ((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ) =
              (((W.filter (fun u => G.Adj i u)).filter (fun j => G.Adj j v)).card : ℝ) := by
            have : (deg i - degv v i : ℕ) = ((W.filter (fun u => G.Adj i u)).filter (fun j => G.Adj j v)).card :=
              hcard_sub.symm
            rw [← this, Nat.cast_sub hle]
          rw [hcast, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        rw [Finset.sum_congr rfl hdiff_nat, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjW : j ∈ W := (Finset.mem_filter.mp hj).1
        have hij : G.Adj i j := (Finset.mem_filter.mp hj).2
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        -- By triangle-freeness, EVERY neighbor `v ∈ N_W(j)` with `v ≠ i` has `¬ G.Adj v i`, so `i ∈ Wv v`!
        have hset : (W.filter (fun v => i ∈ Wv v)).filter (fun v => G.Adj j v) =
            (W.filter (fun v => G.Adj j v)).erase i := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase, Wv]
          constructor
          · rintro ⟨⟨hvW, _, hiv, _⟩, hjv⟩
            exact ⟨hiv.symm, hvW, hjv⟩
          · rintro ⟨hvi, hvW, hjv⟩
            refine ⟨⟨hvW, hi, hvi.symm, ?_⟩, hjv⟩
            intro hvi_adj
            -- `{i, j, v}` would be a triangle in `W`, contradicting `htfW`!
            have hne_ij : i ≠ j := G.ne_of_adj hij
            have hne_jv : j ≠ v := G.ne_of_adj hjv
            have hcl3 : FinsetIsClique G.Adj ({i, j, v} : Finset α) := by
              intro a ha b hb hab
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact (hab rfl).elim
              · exact hij
              · exact G.symm.symm _ _ hvi_adj
              · exact G.symm.symm _ _ hij
              · exact (hab rfl).elim
              · exact hjv
              · exact hvi_adj
              · exact G.symm.symm _ _ hjv
              · exact (hab rfl).elim
            have hcard3 : ({i, j, v} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [hne_ij, hvi.symm]),
                Finset.card_insert_of_notMem (by simp [hne_jv]), Finset.card_singleton]
            have hsub3 : ({i, j, v} : Finset α) ⊆ W := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hle2 := htfW {i, j, v} hsub3 hcl3
            omega
        have hi_mem : i ∈ W.filter (fun v => G.Adj j v) := Finset.mem_filter.mpr ⟨hi, G.symm.symm _ _ hij⟩
        rw [hset, Finset.card_erase_of_mem hi_mem, Nat.cast_sub (hdeg_pos j hjW), Nat.cast_one]
      -- Part C: By monotonicity of `shearerNegDeriv`, `∑_{i ∈ W} (-f'(d_i)) ∑_{j ~ i} (d_j - 1) ≥ ∑_{i ∈ W} (-f'(d_i)) d_i (d_i - 1)`
      have hpartC : ∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ)) ≤
          ∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) *
            ∑ j ∈ W.filter (fun u => G.Adj i u), (((deg j : ℕ) : ℝ) - 1) := by
        have hlhs : ∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ)) =
            ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]; change _ = ((deg i : ℕ) : ℝ) * _; ring
        have hrhs : ∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) *
              ∑ j ∈ W.filter (fun u => G.Adj i u), (((deg j : ℕ) : ℝ) - 1) =
            ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg j : ℕ) : ℝ) - 1) :=
          Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
        rw [hlhs, hrhs]
        -- Difference = `1/2 * ∑_{i ∈ W} ∑_{j ~ i} (g(d_i) - g(d_j)) * (d_j - d_i) ≥ 0`!
        have hdiff_2 : 2 * ((∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg j : ℕ) : ℝ) - 1)) -
            (∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
              shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - 1))) =
            ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
              (shearerNegDeriv ((deg i : ℕ) : ℝ) - shearerNegDeriv ((deg j : ℕ) : ℝ)) *
                (((deg j : ℕ) : ℝ) - ((deg i : ℕ) : ℝ)) := by
          have hsym_sum : ∀ F : α → α → ℝ,
              (∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u), F i j) =
              ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u), F j i := fun F => by
            have h1 : ∀ i, ∑ j ∈ W.filter (fun u => G.Adj i u), F i j =
                ∑ j ∈ W, if G.Adj i j then F i j else 0 := fun i => by rw [← Finset.sum_filter]
            have h2 : ∀ i, ∑ j ∈ W.filter (fun u => G.Adj i u), F j i =
                ∑ j ∈ W, if G.Adj i j then F j i else 0 := fun i => by rw [← Finset.sum_filter]
            simp_rw [h1, h2]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
            by_cases hadj : G.Adj i j
            · simp [hadj, G.symm.symm _ _ hadj]
            · have hadj' : ¬ G.Adj j i := fun h => hadj (G.symm.symm _ _ h)
              simp [hadj, hadj']
          set S1 := ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
            shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg j : ℕ) : ℝ) - ((deg i : ℕ) : ℝ))
          have hS1_eq : (∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
                shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg j : ℕ) : ℝ) - 1)) -
              (∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
                shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - 1)) = S1 := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by ring
          rw [hS1_eq, two_mul]
          dsimp only [S1]
          conv_lhs => rhs; rw [hsym_sum (fun i j => shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg j : ℕ) : ℝ) - ((deg i : ℕ) : ℝ)))]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        have hsum_nn : (0 : ℝ) ≤ ∑ i ∈ W, ∑ j ∈ W.filter (fun u => G.Adj i u),
            (shearerNegDeriv ((deg i : ℕ) : ℝ) - shearerNegDeriv ((deg j : ℕ) : ℝ)) *
              (((deg j : ℕ) : ℝ) - ((deg i : ℕ) : ℝ)) := by
          refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
          have hjW : j ∈ W := (Finset.mem_filter.mp hj).1
          have hdi : (0 : ℝ) < ((deg i : ℕ) : ℝ) := Nat.cast_pos.mpr (hdeg_pos i hi)
          have hdj : (0 : ℝ) < ((deg j : ℕ) : ℝ) := Nat.cast_pos.mpr (hdeg_pos j hjW)
          rcases le_total ((deg i : ℕ) : ℝ) ((deg j : ℕ) : ℝ) with hle | hle
          · exact mul_nonneg (sub_nonneg.mpr (shearerNegDeriv_antitone hdi hle)) (sub_nonneg.mpr hle)
          · exact mul_nonneg_of_nonpos_of_nonpos
              (sub_nonpos.mpr (shearerNegDeriv_antitone hdj hle)) (sub_nonpos.mpr hle)
        linarith
      -- Combine Parts A, B, C and `shearer_diff_identity`:
      have htotal_zero : ∑ i ∈ W, (1 - (((deg i : ℕ) : ℝ) + 1) * shearerF ((deg i : ℕ) : ℝ) +
            shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ))) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hdi : (0 : ℝ) < ((deg i : ℕ) : ℝ) := Nat.cast_pos.mpr (hdeg_pos i hi)
        linarith [shearer_diff_identity hdi]
      have hlower_sum : ∑ v ∈ W,
            (1 + (∑ i ∈ Wv v, (shearerF ((deg i : ℕ) : ℝ) +
                shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ)))) -
              ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) =
          (∑ _v ∈ W, (1 : ℝ)) +
          (∑ v ∈ W, ((∑ i ∈ Wv v, shearerF ((deg i : ℕ) : ℝ)) - ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ))) +
          (∑ v ∈ W, ∑ i ∈ Wv v, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) - ((degv v i : ℕ) : ℝ))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_add_distrib]; ring
      have hstep_sum := Finset.sum_le_sum hconv_step
      rw [hlower_sum, hpartA, hpartB] at hstep_sum
      have hcomb_eq : (∑ _v ∈ W, (1 : ℝ)) +
          (-∑ i ∈ W, (((deg i : ℕ) : ℝ) + 1) * shearerF ((deg i : ℕ) : ℝ)) +
          (∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ))) = 0 := by
        rw [← htotal_zero]
        have h1 : ∑ i ∈ W, (1 - (((deg i : ℕ) : ℝ) + 1) * shearerF ((deg i : ℕ) : ℝ) +
            shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ))) =
            (∑ _i ∈ W, (1 : ℝ)) - (∑ i ∈ W, (((deg i : ℕ) : ℝ) + 1) * shearerF ((deg i : ℕ) : ℝ)) +
            (∑ i ∈ W, shearerNegDeriv ((deg i : ℕ) : ℝ) * (((deg i : ℕ) : ℝ) ^ 2 - ((deg i : ℕ) : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        linarith
      linarith
    -- Therefore there exists `v ∈ W` with `∑_{i ∈ W} f(d_i) ≤ 1 + ∑_{i ∈ Wv v} f(degv v i)`!
    have hex_v : ∃ v ∈ W,
        ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ) ≤ 1 + ∑ i ∈ Wv v, shearerF ((degv v i : ℕ) : ℝ) := by
      by_contra hall; push Not at hall
      have hneg : ∑ v ∈ W, (1 + (∑ i ∈ Wv v, shearerF ((degv v i : ℕ) : ℝ)) -
          ∑ i ∈ W, shearerF ((deg i : ℕ) : ℝ)) < 0 :=
        Finset.sum_neg (fun v hv => sub_neg.mpr (hall v hv)) (Finset.nonempty_iff_ne_empty.mpr hWe)
      linarith
    obtain ⟨v, hvW, hv_ineq⟩ := hex_v
    have hWv_sub : Wv v ⊆ W.erase v := fun u hu =>
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hu).2.1, (Finset.mem_filter.mp hu).1⟩
    have hWv_card : (Wv v).card ≤ m := by
      have h1 := Finset.card_le_card hWv_sub
      have h2 := Finset.card_erase_of_mem hvW
      omega
    have htf_Wv : CliqueBoundOn G (Wv v) 2 := fun K hK hcl =>
      htfW K (Finset.Subset.trans hK (Finset.Subset.trans hWv_sub (Finset.erase_subset v W))) hcl
    obtain ⟨I, hI_sub, hI_ind, hI_bound⟩ := ih (Wv v) hWv_card htf_Wv
    have hv_notI : v ∉ I := fun h => (Finset.mem_filter.mp (hI_sub h)).2.1 rfl
    refine ⟨insert v I, Finset.insert_subset hvW (Finset.Subset.trans hI_sub
      (Finset.Subset.trans hWv_sub (Finset.erase_subset v W))), ?_, ?_⟩
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxv | hxI <;> rcases Finset.mem_insert.mp hy with hyv | hyI
      · rw [hxv, hyv]; exact G.loopless.irrefl v
      · rw [hxv]; exact (Finset.mem_filter.mp (hI_sub hyI)).2.2
      · rw [hyv]; intro hadj; exact (Finset.mem_filter.mp (hI_sub hxI)).2.2 (G.symm.symm _ _ hadj)
      · exact hI_ind x hxI y hyI
    · rw [Finset.card_insert_of_notMem hv_notI, Nat.cast_add, Nat.cast_one]
      linarith

/-- **Shearer Bound for `α(G) ≤ 2` (taking complements):**
If `G` has clique number `≤ t` and independence number `≤ 2`, with `t ≤ s` and `e < s`,
then `V.card ≤ t * (s / (log s - 1))`. -/
theorem ramsey_indep_two_shearer {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Finset α) {t s : ℕ} (ht : CliqueBoundOn G V t) (hi : IndepBoundOn G V 2)
    (hts : t ≤ s) (hs : Real.exp 1 < (s : ℝ)) :
    (V.card : ℝ) ≤ (t : ℝ) * ((s : ℝ) / (Real.log (s : ℝ) - 1)) := by
  have hlog_pos : 0 < Real.log (s : ℝ) - 1 := by
    have : 1 < Real.log (s : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hs
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_trans (Real.exp_pos 1) hs
  -- The complement graph `Gᶜ` is triangle-free on `V` (`CliqueBoundOn Gᶜ V 2`) and has max degree `≤ t`
  have htf_compl : CliqueBoundOn Gᶜ V 2 := by
    intro K hK hcl
    refine hi K hK fun x hx y hy hadj => ?_
    by_cases hxy : x = y
    · exact G.loopless.irrefl x (hxy ▸ hadj)
    · exact (hcl x hx y hy hxy).2 hadj
  have hdeg_le : ∀ v ∈ V, (V.filter (fun u => Gᶜ.Adj v u)).card ≤ s := fun v hv => by
    have hcl_N : FinsetIsClique G.Adj (V.filter (fun u => Gᶜ.Adj v u)) := by
      intro x hx y hy hxy
      by_contra hnot
      have hxV := (Finset.mem_filter.mp hx).1
      have hyV := (Finset.mem_filter.mp hy).1
      have hvx := (Finset.mem_filter.mp hx).2
      have hvy := (Finset.mem_filter.mp hy).2
      have hind3 : FinsetIsIndep G.Adj ({v, x, y} : Finset α) := by
        intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact G.loopless.irrefl _
        · exact hvx.2
        · exact hvy.2
        · intro h; exact hvx.2 (G.symm.symm _ _ h)
        · exact G.loopless.irrefl _
        · exact hnot
        · intro h; exact hvy.2 (G.symm.symm _ _ h)
        · intro h; exact hnot (G.symm.symm _ _ h)
        · exact G.loopless.irrefl _
      have hcard3 : ({v, x, y} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hvx.1, hvy.1]),
          Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      have hsub3 : ({v, x, y} : Finset α) ⊆ V := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      have hle2 := hi {v, x, y} hsub3 hind3
      omega
    exact le_trans (ht _ (Finset.filter_subset _ V) hcl_N) hts
  obtain ⟨I, hIV, hI_ind_compl, hI_bound⟩ := shearer_triangle_free_indep Gᶜ V htf_compl
  -- `I` is independent in `Gᶜ`, hence a clique in `G`, so `I.card ≤ t`!
  have hI_le_t : (I.card : ℝ) ≤ (t : ℝ) := by
    have hcl_I : FinsetIsClique G.Adj I := by
      intro x hx y hy hxy
      by_contra hnot
      exact hI_ind_compl x hx y hy ⟨hxy, hnot⟩
    exact_mod_cast ht I hIV hcl_I
  have hsum_ge : (V.card : ℝ) * shearerF (s : ℝ) ≤
      ∑ v ∈ V, shearerF (((V.filter (fun u => Gᶜ.Adj v u)).card : ℕ) : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun v hv => shearerF_antitone (Nat.cast_nonneg _) (by exact_mod_cast hdeg_le v hv)
  have hf_ge : (Real.log (s : ℝ) - 1) / (s : ℝ) ≤ shearerF (s : ℝ) :=
    log_sub_one_div_le_shearerF hs
  have hprod : (V.card : ℝ) * ((Real.log (s : ℝ) - 1) / (s : ℝ)) ≤ (t : ℝ) := by
    calc (V.card : ℝ) * ((Real.log (s : ℝ) - 1) / (s : ℝ))
        ≤ (V.card : ℝ) * shearerF (s : ℝ) := mul_le_mul_of_nonneg_left hf_ge (Nat.cast_nonneg _)
      _ ≤ (I.card : ℝ) := le_trans hsum_ge hI_bound
      _ ≤ (t : ℝ) := hI_le_t
  have hmul := (div_le_iff₀ hs_pos).mp (show (V.card : ℝ) * (Real.log (s : ℝ) - 1) / (s : ℝ) ≤ (t : ℝ) by
    simpa only [mul_div_assoc] using hprod)
  have hdiv : (V.card : ℝ) ≤ (t : ℝ) * (s : ℝ) / (Real.log (s : ℝ) - 1) := by
    rw [le_div_iff₀ hlog_pos]; exact hmul
  simpa only [mul_div_assoc] using hdiv

/-- Linear-in-`t` Ramsey polynomial `A_j(t) = C(t + j - 2, j - 2) - 1 + b * C(t + j - 2, j - 1)`. -/
noncomputable def ramseyPoly (b : ℝ) (j t : ℕ) : ℝ :=
  ((Nat.choose (t + j - 2) (j - 2) : ℕ) : ℝ) - 1 + b * ((Nat.choose (t + j - 2) (j - 1) : ℕ) : ℝ)

lemma ramseyPoly_zero (b : ℝ) {j : ℕ} (hj : 2 ≤ j) : ramseyPoly b j 0 = 0 := by
  unfold ramseyPoly
  have h1 : 0 + j - 2 = j - 2 := by omega
  have h2 : j - 2 < j - 1 := by omega
  rw [h1, Nat.choose_self, Nat.choose_eq_zero_of_lt h2]
  norm_num

/-- **Explicit Linear-in-`t` Ramsey Bound (Paper III, Lemma "An explicit Ramsey bound"):**
For `s ≥ 3` (`e < s`), `b = s / (log s - 1)`, `0 ≤ t ≤ s`, `j ≥ 2`, any graph on `V` with
`CliqueBound G V t` and `IndepBound G V j` satisfies
`V.card ≤ ramseyPoly b j t ≤ t * (ramseyPoly b j s / s)`. -/
theorem linear_ramsey_bound {α : Type*} [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Finset α) {t s j : ℕ} (ht : CliqueBoundOn G V t) (hi : IndepBoundOn G V j)
    (hts : t ≤ s) (hs : Real.exp 1 < (s : ℝ)) (hj : 2 ≤ j) :
    let b : ℝ := (s : ℝ) / (Real.log (s : ℝ) - 1)
    (V.card : ℝ) ≤ ramseyPoly b j t ∧
      ramseyPoly b j t ≤ (t : ℝ) * (ramseyPoly b j s / (s : ℝ)) := by
  intro b
  have hlog_pos : 0 < Real.log (s : ℝ) - 1 := by
    have : 1 < Real.log (s : ℝ) := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hs
    linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := lt_trans (Real.exp_pos 1) hs
  have hb_nn : 0 ≤ b := div_nonneg (le_of_lt hs_pos) (le_of_lt hlog_pos)
  -- First prove `(V.card : ℝ) ≤ ramseyPoly b j t` by induction on `j ≥ 2` and `t`
  have hmain : ∀ m : ℕ, ∀ t' : ℕ, t' ≤ s → ∀ W : Finset α,
      CliqueBoundOn G W t' → IndepBoundOn G W (m + 2) → (W.card : ℝ) ≤ ramseyPoly b (m + 2) t' := by
    intro m
    induction m with
    | zero =>
      intro t' ht's W htW hiW
      have h1 := ramsey_indep_two_shearer G W htW hiW ht's hs
      have hpoly : ramseyPoly b 2 t' = (t' : ℝ) * b := by
        unfold ramseyPoly; simp [Nat.choose_zero_right, Nat.choose_one_right, mul_comm]
      rw [hpoly]; exact h1
    | succ m ih =>
      intro t'
      induction t' with
      | zero =>
        intro _ W htW _
        have hWe : W = ∅ := by
          by_contra hne
          obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hcl1 : FinsetIsClique G.Adj {v} := fun a ha b hb hab => by
            simp only [Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim
          have hle0 := htW {v} (Finset.singleton_subset_iff.mpr hv) hcl1
          simp at hle0
        subst hWe; simp [ramseyPoly_zero b (by omega : 2 ≤ m + 1 + 2)]
      | succ t' iht =>
        intro ht's W htW hiW
        by_cases hWe : W = ∅
        · subst hWe
          have hpoly_nn : 0 ≤ ramseyPoly b (m + 1 + 2) (t' + 1) := by
            unfold ramseyPoly
            have hge1 : 1 ≤ Nat.choose (t' + 1 + (m + 1 + 2) - 2) (m + 1 + 2 - 2) :=
              Nat.choose_pos (by omega)
            have : (1 : ℝ) ≤ ((Nat.choose (t' + 1 + (m + 1 + 2) - 2) (m + 1 + 2 - 2) : ℕ) : ℝ) := by
              exact_mod_cast hge1
            linarith [mul_nonneg hb_nn (Nat.cast_nonneg (Nat.choose (t' + 1 + (m + 1 + 2) - 2) (m + 1 + 2 - 1)))]
          simpa using hpoly_nn
        · obtain ⟨v, hvW⟩ := Finset.nonempty_iff_ne_empty.mpr hWe
          let N_adj := W.filter (fun u => G.Adj v u)
          let N_non := W.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
          have hpart : W.card = 1 + N_adj.card + N_non.card := by
            have hdisj1 : Disjoint ({v} : Finset α) N_adj :=
              Finset.disjoint_singleton_left.mpr (by simp [N_adj])
            have hdisj2 : Disjoint (insert v N_adj) N_non := by
              rw [Finset.disjoint_left]; intro u hu1 hu2
              have hu2' := (Finset.mem_filter.mp hu2).2
              rcases Finset.mem_insert.mp hu1 with rfl | huA
              · exact hu2'.1 rfl
              · exact hu2'.2 (Finset.mem_filter.mp huA).2
            have hunion : W = (insert v N_adj) ∪ N_non := by
              ext u; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, N_adj, N_non]
              constructor
              · intro hu
                by_cases huv : u = v
                · exact Or.inl (Or.inl huv)
                · by_cases hadj : G.Adj v u
                  · exact Or.inl (Or.inr ⟨hu, hadj⟩)
                  · exact Or.inr ⟨hu, huv, hadj⟩
              · rintro ((rfl | ⟨hu, _⟩) | ⟨hu, _⟩) <;> assumption
            rw [hunion, Finset.card_union_of_disjoint hdisj2,
              Finset.card_insert_of_notMem (by simp [N_adj])]
            omega
          have ht_adj : CliqueBoundOn G N_adj t' := fun K hK hcl => by
            have hv_notK : v ∉ K := fun h => G.loopless.irrefl v (Finset.mem_filter.mp (hK h)).2
            have hcl' : FinsetIsClique G.Adj (insert v K) := by
              intro a ha b hb hab
              rcases Finset.mem_insert.mp ha with rfl | haK <;> rcases Finset.mem_insert.mp hb with rfl | hbK
              · exact (hab rfl).elim
              · exact (Finset.mem_filter.mp (hK hbK)).2
              · exact G.symm.symm _ _ (Finset.mem_filter.mp (hK haK)).2
              · exact hcl a haK b hbK hab
            have hle := htW (insert v K) (Finset.insert_subset hvW
              (Finset.Subset.trans hK (Finset.filter_subset _ W))) hcl'
            rw [Finset.card_insert_of_notMem hv_notK] at hle; omega
          have hi_adj : IndepBoundOn G N_adj (m + 1 + 2) := fun I hI hind =>
            hiW I (Finset.Subset.trans hI (Finset.filter_subset _ W)) hind
          have ht_non : CliqueBoundOn G N_non (t' + 1) := fun K hK hcl =>
            htW K (Finset.Subset.trans hK (Finset.filter_subset _ W)) hcl
          have hi_non : IndepBoundOn G N_non (m + 2) := fun I hI hind => by
            have hv_notI : v ∉ I := fun h => (Finset.mem_filter.mp (hI h)).2.1 rfl
            have hind' : FinsetIsIndep G.Adj (insert v I) := by
              intro a ha b hb
              rcases Finset.mem_insert.mp ha with rfl | haI <;> rcases Finset.mem_insert.mp hb with rfl | hbI
              · exact G.loopless.irrefl _
              · exact (Finset.mem_filter.mp (hI hbI)).2.2
              · intro hadj; exact (Finset.mem_filter.mp (hI haI)).2.2 (G.symm.symm _ _ hadj)
              · exact hind a haI b hbI
            have hle := hiW (insert v I) (Finset.insert_subset hvW
              (Finset.Subset.trans hI (Finset.filter_subset _ W))) hind'
            rw [Finset.card_insert_of_notMem hv_notI] at hle; omega
          have h1 := iht (Nat.le_of_succ_le ht's) N_adj ht_adj hi_adj
          have h2 := ih (t' + 1) ht's N_non ht_non hi_non
          -- Pascal's identity: `1 + ramseyPoly b (m+3) t' + ramseyPoly b (m+2) (t'+1) = ramseyPoly b (m+3) (t'+1)`!
          have hpascal : 1 + ramseyPoly b (m + 1 + 2) t' + ramseyPoly b (m + 2) (t' + 1) =
              ramseyPoly b (m + 1 + 2) (t' + 1) := by
            unfold ramseyPoly
            have hc1 : Nat.choose (t' + (m + 1)) (m + 1) + Nat.choose (t' + (m + 1)) m =
                Nat.choose (t' + (m + 1) + 1) (m + 1) := by
              rw [add_comm]; exact (Nat.choose_succ_succ (t' + (m + 1)) m).symm
            have hc2 : Nat.choose (t' + (m + 1)) (m + 2) + Nat.choose (t' + (m + 1)) (m + 1) =
                Nat.choose (t' + (m + 1) + 1) (m + 2) := by
              rw [add_comm]; exact (Nat.choose_succ_succ (t' + (m + 1)) (m + 1)).symm
            have h1' : ((Nat.choose (t' + (m + 1)) (m + 1) : ℕ) : ℝ) +
                ((Nat.choose (t' + (m + 1)) m : ℕ) : ℝ) =
                ((Nat.choose (t' + (m + 1) + 1) (m + 1) : ℕ) : ℝ) := by exact_mod_cast hc1
            have h2' : ((Nat.choose (t' + (m + 1)) (m + 2) : ℕ) : ℝ) +
                ((Nat.choose (t' + (m + 1)) (m + 1) : ℕ) : ℝ) =
                ((Nat.choose (t' + (m + 1) + 1) (m + 2) : ℕ) : ℝ) := by exact_mod_cast hc2
            have hn1 : t' + (m + 1 + 2) - 2 = t' + (m + 1) := by omega
            have hn2 : t' + 1 + (m + 2) - 2 = t' + (m + 1) := by omega
            have hn3 : t' + 1 + (m + 1 + 2) - 2 = t' + (m + 1) + 1 := by omega
            have hn4 : m + 1 + 2 - 2 = m + 1 := by omega
            have hn5 : m + 1 + 2 - 1 = m + 2 := by omega
            have hn6 : m + 2 - 2 = m := by omega
            have hn7 : m + 2 - 1 = m + 1 := by omega
            rw [hn1, hn2, hn3, hn4, hn5, hn6, hn7, ← h1', ← h2']
            ring
          have hcard_r : (W.card : ℝ) = 1 + (N_adj.card : ℝ) + (N_non.card : ℝ) := by exact_mod_cast hpart
          linarith
  -- Second, prove `ramseyPoly b j t ≤ t * (ramseyPoly b j s / s)` via monotonicity of `t ↦ A_j(t)/t`
  have hlin : ramseyPoly b j t ≤ (t : ℝ) * (ramseyPoly b j s / (s : ℝ)) := by
    -- Suffices to show `s * A_j(t) ≤ t * A_j(s)`, proved by showing `t ↦ (C(t + k, k) - 1) / t` and `t ↦ C(t + k, k + 1) / t` are nondecreasing!
    have hchoose_mono : ∀ k a b_n : ℕ, a ≤ b_n →
        (b_n : ℝ) * (((Nat.choose (a + k) (k + 1) : ℕ) : ℝ)) ≤
        (a : ℝ) * (((Nat.choose (b_n + k) (k + 1) : ℕ) : ℝ)) := by
      intro k a b_n hab
      -- Identity: `(k + 1) * C(n + k, k + 1) = n * C(n + k, k)`!
      have hid : ∀ n : ℕ, (k + 1) * Nat.choose (n + k) (k + 1) = n * Nat.choose (n + k) k := fun n => by
        cases n with
        | zero => simp
        | succ n' =>
          have h := Nat.add_one_mul_choose_eq (n' + k) k
          have h1 := Nat.choose_mul_succ_eq (n' + k) k
          have hsub : n' + k + 1 - k = n' + 1 := by omega
          have hadd : n' + k + 1 = n' + 1 + k := by omega
          rw [hsub, hadd] at h1
          rw [hadd] at h
          linarith
      have hmul_le : (k + 1 : ℝ) * ((b_n : ℝ) * ((Nat.choose (a + k) (k + 1) : ℕ) : ℝ)) ≤
          (k + 1 : ℝ) * ((a : ℝ) * ((Nat.choose (b_n + k) (k + 1) : ℕ) : ℝ)) := by
        have hA : ((k + 1 : ℕ) : ℝ) * ((Nat.choose (a + k) (k + 1) : ℕ) : ℝ) =
            (a : ℝ) * ((Nat.choose (a + k) k : ℕ) : ℝ) := by exact_mod_cast hid a
        have hB : ((k + 1 : ℕ) : ℝ) * ((Nat.choose (b_n + k) (k + 1) : ℕ) : ℝ) =
            (b_n : ℝ) * ((Nat.choose (b_n + k) k : ℕ) : ℝ) := by exact_mod_cast hid b_n
        have hcm : ((Nat.choose (a + k) k : ℕ) : ℝ) ≤ ((Nat.choose (b_n + k) k : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose k (Nat.add_le_add_right hab k)
        have hprod := mul_le_mul_of_nonneg_left hcm (mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg b_n))
        push_cast at hA hB
        nlinarith
      exact le_of_mul_le_mul_left hmul_le (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    have hchoose_sub1_mono : ∀ k a b_n : ℕ, a ≤ b_n →
        (b_n : ℝ) * (((Nat.choose (a + k) k : ℕ) : ℝ) - 1) ≤
        (a : ℝ) * (((Nat.choose (b_n + k) k : ℕ) : ℝ) - 1) := by
      intro k
      induction k with
      | zero => intro a b_n _; simp
      | succ k ihk =>
        intro a b_n hab
        -- `C(n + k + 1, k + 1) - 1 = (C(n + k, k) - 1) + C(n + k, k + 1)` (Pascal)!
        have hsplit : ∀ n : ℕ, (((Nat.choose (n + (k + 1)) (k + 1) : ℕ) : ℝ) - 1) =
            (((Nat.choose (n + k) k : ℕ) : ℝ) - 1) + ((Nat.choose (n + k) (k + 1) : ℕ) : ℝ) := fun n => by
          have hp : Nat.choose (n + k + 1) (k + 1) = Nat.choose (n + k) k + Nat.choose (n + k) (k + 1) :=
            Nat.choose_succ_succ (n + k) k
          have hcast : ((Nat.choose (n + (k + 1)) (k + 1) : ℕ) : ℝ) =
              ((Nat.choose (n + k) k : ℕ) : ℝ) + ((Nat.choose (n + k) (k + 1) : ℕ) : ℝ) := by
            rw [show n + (k + 1) = n + k + 1 by omega]; exact_mod_cast hp
          linarith
        rw [hsplit a, hsplit b_n]
        linarith [ihk a b_n hab, hchoose_mono k a b_n hab]
    have h1 := hchoose_sub1_mono (j - 2) t s hts
    have h2 := hchoose_mono (j - 2) t s hts
    have hmul : (s : ℝ) * ramseyPoly b j t ≤ (t : ℝ) * ramseyPoly b j s := by
      unfold ramseyPoly
      have hj1 : j - 2 + 1 = j - 1 := by omega
      have hts1 : t + j - 2 = t + (j - 2) := by omega
      have hss1 : s + j - 2 = s + (j - 2) := by omega
      rw [hts1, hss1, ← hj1]
      nlinarith
    rw [mul_div_assoc', le_div_iff₀ hs_pos, mul_comm]
    exact hmul
  have hj_eq : j = (j - 2) + 2 := by omega
  refine ⟨?_, hlin⟩
  rw [hj_eq] at hi ⊢
  exact hmain (j - 2) t hts V ht hi

end MaynardTaoAnalytic
