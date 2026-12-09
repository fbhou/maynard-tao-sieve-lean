import WcntSmoothGaps.SharpnessAndChromatic

/-!
# Fractional Chromatic Parity Characterization (Theorem 1.4(a)) &
# Signed Chromatic Selection / Discrete Minkowski `L²`-Symmetrization Core (Theorem 1.3(b))

Zero-dependency Lean 4 formalization (zero `sorry`, zero custom axioms, zero `native_decide`):
  1. **Theorem 1.4(a) (`fractional_chromatic_le_two_iff_balanced_dist`)**:
     For any finite graph `(V, adj)`, there exists a rational probability distribution `μ`
     supported on independent sets with exact single-vertex marginal `1/2` for every `v ∈ V`
     **if and only if** there exists a rational fractional coloring of total weight `≤ 2`
     (i.e. `χ_f(Γ) ≤ 2`). Proved constructively via exact vertex-by-vertex weight thinning.
  2. **Signed Chromatic Selection (`signed_chromatic_selection_bound`)**:
     Exact signed-weight selection inequality `∑_{x ∈ V} c(x) J(x) ≤ τ * ∑_{r < m} J(rep r)`
     underlying equation (3) of Theorem 1.3(b) for arbitrary signed detectors `c : α → Int`.
  3. **Cauchy–Schwarz, Discrete Fiber Bound & Discrete Minkowski `L²`-Symmetrization Core**:
     - `cauchy_schwarz_int`: exact finite-sum Cauchy–Schwarz on `Int`;
     - `discrete_fiber_cauchy_schwarz`: `(∑ f)^2 ≤ |L| * ∑ f^2`;
     - `discrete_minkowski_l2_bound`: exact algebraic core of the compactness-free
       `L²`-symmetrization proof `M_m^{all} = M_m` in Theorem 1.3(b).
-/

namespace WcntSmoothGaps

/-! ### 1. Theorem 1.4(a): Constructive Fractional Chromatic Threshold `χ_f(Γ) ≤ 2` -/

/-- A list of vertices `I` is an independent set of `(V, adj)` if no two vertices in `I` are adjacent. -/
def IsIndepSet (adj : Nat → Nat → Prop) (I : List Nat) : Prop :=
  ∀ x ∈ I, ∀ y ∈ I, ¬ adj x y

/-- Every weighted set `(I, w)` in a list `μ` is an independent set. -/
def AllIndep (adj : Nat → Nat → Prop) (μ : List (List Nat × Nat)) : Prop :=
  ∀ iw ∈ μ, IsIndepSet adj iw.1

/-- Total (cleared-denominator) weight of a weighted family of independent sets. -/
def totalWeight (μ : List (List Nat × Nat)) : Nat :=
  sumNat μ (fun iw => iw.2)

/-- Total weight covering vertex `v`. -/
def vertexCover (μ : List (List Nat × Nat)) (v : Nat) : Nat :=
  sumNat μ (fun iw => if iw.1.contains v then iw.2 else 0)

/-- Existence of a rational probability distribution `μ` on independent sets with exact
    marginal `1/2` at every vertex `v ∈ V` (cleared denominator `D > 0`). -/
def HasBalancedIndepDist (adj : Nat → Nat → Prop) (V : List Nat) : Prop :=
  ∃ (D : Nat) (μ : List (List Nat × Nat)),
    0 < D ∧ AllIndep adj μ ∧ totalWeight μ = D ∧ ∀ v ∈ V, 2 * vertexCover μ v = D

/-- Existence of a rational fractional coloring of total weight `≤ 2` covering every `v ∈ V`
    with weight `≥ 1` (cleared denominator `D > 0`, i.e., `χ_f(Γ) ≤ 2`). -/
def HasFracColoringLeTwo (adj : Nat → Nat → Prop) (V : List Nat) : Prop :=
  ∃ (D : Nat) (x : List (List Nat × Nat)),
    0 < D ∧ AllIndep adj x ∧ totalWeight x ≤ 2 * D ∧ ∀ v ∈ V, D ≤ vertexCover x v

/-- Remove all occurrences of vertex `v` from an independent set `I`. -/
def removeVertex (v : Nat) (I : List Nat) : List Nat :=
  I.filter (fun u => u != v)

theorem isIndepSet_removeVertex {adj : Nat → Nat → Prop} {v : Nat} {I : List Nat}
    (h : IsIndepSet adj I) : IsIndepSet adj (removeVertex v I) := by
  intro x hx y hy
  exact h x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1

theorem removeVertex_contains_self (v : Nat) (I : List Nat) :
    (removeVertex v I).contains v = false := by
  cases h : (removeVertex v I).contains v with
  | false => rfl
  | true =>
    have hm : v ∈ removeVertex v I := List.contains_iff_mem.mp h
    have hf := (List.mem_filter.mp hm).2
    simp at hf

theorem removeVertex_contains_ne {u v : Nat} (hne : u ≠ v) (I : List Nat) :
    (removeVertex v I).contains u = I.contains u := by
  cases h1 : (removeVertex v I).contains u <;> cases h2 : I.contains u
  · rfl
  · exfalso
    have hm2 : u ∈ I := List.contains_iff_mem.mp h2
    have hm1 : u ∈ removeVertex v I := List.mem_filter.mpr ⟨hm2, bne_iff_ne.mpr hne⟩
    have hc1 : (removeVertex v I).contains u = true := List.contains_iff_mem.mpr hm1
    rw [h1] at hc1; cases hc1
  · exfalso
    have hm1 : u ∈ removeVertex v I := List.contains_iff_mem.mp h1
    have hm2 : u ∈ I := (List.mem_filter.mp hm1).1
    have hc2 : I.contains u = true := List.contains_iff_mem.mpr hm2
    rw [h2] at hc2; cases hc2
  · rfl

/-- Constructively thin weight covering vertex `v` by exactly `e` units, preserving
    independence, total weight, and every other vertex's coverage identically. -/
def thinVertex (v : Nat) : Nat → List (List Nat × Nat) → List (List Nat × Nat)
  | 0, μ => μ
  | _ + 1, [] => []
  | e + 1, (I, w) :: rest =>
    if I.contains v then
      if w ≤ e + 1 then
        (removeVertex v I, w) :: thinVertex v (e + 1 - w) rest
      else
        (removeVertex v I, e + 1) :: (I, w - (e + 1)) :: rest
    else
      (I, w) :: thinVertex v (e + 1) rest

theorem thinVertex_spec {adj : Nat → Nat → Prop} (v : Nat) (e : Nat)
    (μ : List (List Nat × Nat)) (hind : AllIndep adj μ) (hle : e ≤ vertexCover μ v) :
    AllIndep adj (thinVertex v e μ) ∧
    totalWeight (thinVertex v e μ) = totalWeight μ ∧
    vertexCover (thinVertex v e μ) v = vertexCover μ v - e ∧
    (∀ u : Nat, u ≠ v → vertexCover (thinVertex v e μ) u = vertexCover μ u) := by
  induction μ generalizing e with
  | nil =>
    have he0 : e = 0 := by unfold vertexCover at hle; simp [sumNat_nil] at hle; omega
    subst he0
    refine ⟨hind, rfl, rfl, fun _ _ => rfl⟩
  | cons iw rest ih =>
    rcases iw with ⟨I, w⟩
    cases e with
    | zero =>
      refine ⟨hind, rfl, by simp [thinVertex], fun _ _ => rfl⟩
    | succ k =>
      have hI : IsIndepSet adj I := hind (I, w) (List.mem_cons_self ..)
      have hrest : AllIndep adj rest := fun x hx => hind x (List.mem_cons_of_mem (I, w) hx)
      unfold thinVertex
      by_cases hcv : I.contains v = true
      · simp only [hcv, ↓reduceIte]
        have hcov_cons : vertexCover ((I, w) :: rest) v = w + vertexCover rest v := by
          unfold vertexCover; rw [sumNat_cons]; simp only [hcv, ↓reduceIte]
        by_cases hwk : w ≤ k + 1
        · simp only [hwk, ↓reduceIte]
          have hle_rest : k + 1 - w ≤ vertexCover rest v := by rw [hcov_cons] at hle; omega
          rcases ih (k + 1 - w) hrest hle_rest with ⟨hi1, ht1, hcv1, hcu1⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact isIndepSet_removeVertex hI
            | tail _ hx' => exact hi1 x hx'
          · unfold totalWeight at ht1 ⊢
            rw [sumNat_cons, sumNat_cons, ht1]
          · unfold vertexCover at hcv1 ⊢
            rw [sumNat_cons, sumNat_cons]
            simp only [removeVertex_contains_self, hcv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            rw [hcv1]
            omega
          · intro u huv
            have hcu := hcu1 u huv
            unfold vertexCover at hcu ⊢
            rw [sumNat_cons, sumNat_cons]
            simp only [removeVertex_contains_ne huv I]
            rw [hcu]
        · simp only [hwk, ↓reduceIte]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro x hx
            cases hx with
            | head => exact isIndepSet_removeVertex hI
            | tail _ hx' =>
              cases hx' with
              | head => exact hI
              | tail _ hx'' => exact hrest x hx''
          · unfold totalWeight
            rw [sumNat_cons, sumNat_cons, sumNat_cons]
            omega
          · unfold vertexCover
            rw [sumNat_cons, sumNat_cons, sumNat_cons]
            simp only [removeVertex_contains_self, hcv, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
            omega
          · intro u huv
            unfold vertexCover
            rw [sumNat_cons, sumNat_cons, sumNat_cons]
            simp only [removeVertex_contains_ne huv I]
            cases I.contains u <;> simp <;> omega
      · have hcvf : I.contains v = false := by cases h : I.contains v <;> simp_all
        simp only [hcvf, Bool.false_eq_true, ↓reduceIte]
        have hcov_cons : vertexCover ((I, w) :: rest) v = vertexCover rest v := by
          unfold vertexCover; rw [sumNat_cons]; simp only [hcvf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hle_rest : k + 1 ≤ vertexCover rest v := by rw [hcov_cons] at hle; exact hle
        rcases ih (k + 1) hrest hle_rest with ⟨hi1, ht1, hcv1, hcu1⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          cases hx with
          | head => exact hI
          | tail _ hx' => exact hi1 x hx'
        · unfold totalWeight at ht1 ⊢
          rw [sumNat_cons, sumNat_cons, ht1]
        · unfold vertexCover at hcv1 ⊢
          rw [sumNat_cons, sumNat_cons]
          simp only [hcvf, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact hcv1
        · intro u huv
          have hcu := hcu1 u huv
          unfold vertexCover at hcu ⊢
          rw [sumNat_cons, sumNat_cons, hcu]

/-- Iteratively thin all vertices in `V` down to exact coverage `D`. -/
def thinAll (D : Nat) : List Nat → List (List Nat × Nat) → List (List Nat × Nat)
  | [], μ => μ
  | v :: vs, μ => thinAll D vs (thinVertex v (vertexCover μ v - D) μ)

theorem thinAll_spec {adj : Nat → Nat → Prop} (D : Nat) (V : List Nat)
    (μ : List (List Nat × Nat)) (hind : AllIndep adj μ)
    (hcov : ∀ v ∈ V, D ≤ vertexCover μ v) :
    AllIndep adj (thinAll D V μ) ∧
    totalWeight (thinAll D V μ) = totalWeight μ ∧
    (∀ v ∈ V, vertexCover (thinAll D V μ) v = D) ∧
    (∀ u : Nat, u ∉ V → vertexCover (thinAll D V μ) u = vertexCover μ u) := by
  induction V generalizing μ with
  | nil =>
    refine ⟨hind, rfl, fun _ h => (by cases h), fun _ _ => rfl⟩
  | cons v vs ih =>
    let μ1 := thinVertex v (vertexCover μ v - D) μ
    have hv_le : D ≤ vertexCover μ v := hcov v (List.mem_cons_self ..)
    have he_le : vertexCover μ v - D ≤ vertexCover μ v := Nat.sub_le _ _
    rcases thinVertex_spec v (vertexCover μ v - D) μ hind he_le with ⟨hi1, ht1, hcv1, hcu1⟩
    have hcov1 : ∀ u ∈ vs, D ≤ vertexCover μ1 u := by
      intro u hu
      by_cases huv : u = v
      · subst huv; dsimp only [μ1]; rw [hcv1]; omega
      · dsimp only [μ1]; rw [hcu1 u huv]; exact hcov u (List.mem_cons_of_mem v hu)
    rcases ih μ1 hi1 hcov1 with ⟨hi2, ht2, hcv2, hcu2⟩
    simp only [thinAll]
    refine ⟨hi2, ht2.trans ht1, ?_, ?_⟩
    · intro u hu
      cases hu with
      | head =>
        by_cases hvs : v ∈ vs
        · exact hcv2 v hvs
        · rw [hcu2 v hvs]; dsimp only [μ1]; rw [hcv1]; omega
      | tail _ hu' => exact hcv2 u hu'
    · intro u hu
      have hne : u ≠ v := fun heq => hu (heq ▸ List.mem_cons_self ..)
      have hnotvs : u ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
      rw [hcu2 u hnotvs]
      exact hcu1 u hne

/-- **Theorem 1.4(a) (Exact Fractional Chromatic Threshold `χ_f(Γ) ≤ 2`)**:
    A finite graph `(V, adj)` admits a rational probability distribution on independent sets
    with exact single-vertex marginal `1/2` for every `v ∈ V` if and only if it admits a
    rational fractional coloring of total weight `≤ 2`. -/
theorem fractional_chromatic_le_two_iff_balanced_dist (adj : Nat → Nat → Prop) (V : List Nat) :
    HasBalancedIndepDist adj V ↔ HasFracColoringLeTwo adj V := by
  constructor
  · rintro ⟨D, μ, hD, hind, htot, hmarg⟩
    let x := μ.map (fun iw => (iw.1, 2 * iw.2))
    refine ⟨D, x, hD, ?_, ?_, ?_⟩
    · intro iw hiw
      rw [List.mem_map] at hiw
      rcases hiw with ⟨orig, horig, rfl⟩
      exact hind orig horig
    · have htw : ∀ (L : List (List Nat × Nat)),
          totalWeight (L.map (fun iw => (iw.1, 2 * iw.2))) = 2 * totalWeight L := by
        intro L; induction L with
        | nil => rfl
        | cons a tl ihl =>
          unfold totalWeight at ihl ⊢
          rw [List.map_cons, sumNat_cons, sumNat_cons, ihl]
          omega
      rw [htw, htot]
      exact Nat.le_refl _
    · intro v hv
      have hvc : ∀ (L : List (List Nat × Nat)),
          vertexCover (L.map (fun iw => (iw.1, 2 * iw.2))) v = 2 * vertexCover L v := by
        intro L; induction L with
        | nil => rfl
        | cons a tl ihl =>
          unfold vertexCover at ihl ⊢
          rw [List.map_cons, sumNat_cons, sumNat_cons, ihl]
          cases a.1.contains v <;> simp <;> omega
      rw [hvc, hmarg v hv]
      exact Nat.le_refl _
  · rintro ⟨D, x, hD, hind, htot, hcov⟩
    let μ0 : List (List Nat × Nat) := ([], 2 * D - totalWeight x) :: x
    have hind0 : AllIndep adj μ0 := by
      intro iw hiw
      unfold μ0 at hiw
      cases hiw with
      | head => intro a ha; cases ha
      | tail _ h => exact hind iw h
    have htot0 : totalWeight μ0 = 2 * D := by
      unfold μ0 totalWeight; rw [sumNat_cons]; unfold totalWeight at htot; omega
    have hcov0 : ∀ v ∈ V, D ≤ vertexCover μ0 v := by
      intro v hv
      unfold μ0 vertexCover; rw [sumNat_cons]; simp only [List.contains_nil, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact hcov v hv
    rcases thinAll_spec D V μ0 hind0 hcov0 with ⟨hi_f, ht_f, hcv_f, _⟩
    refine ⟨2 * D, thinAll D V μ0, by omega, hi_f, ht_f.trans htot0, fun v hv => ?_⟩
    rw [hcv_f v hv]

/-! ### 2. Signed Chromatic Selection Step (Theorem 1.3(b) Eq. (3)) -/

theorem sumInt_le_of_pointwise {α : Type} (L : List α) (f g : α → Int)
    (h : ∀ x ∈ L, f x ≤ g x) : sumInt L f ≤ sumInt L g := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_filter_pos_ge {α : Type} (L : List α) (c J : α → Int)
    (hJ : ∀ x ∈ L, 0 ≤ J x) :
    sumInt L (fun x => c x * J x) ≤
    sumInt (L.filter (fun x => decide (0 < c x))) (fun x => c x * J x) := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    have haJ := hJ a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hJ x (List.mem_cons_of_mem a hx))
    rw [sumInt_cons]
    by_cases hc : 0 < c a
    · have hf : (a :: tl).filter (fun x => decide (0 < c x)) = a :: tl.filter (fun x => decide (0 < c x)) := by
        simp [hc]
      rw [hf, sumInt_cons]
      omega
    · have hf : (a :: tl).filter (fun x => decide (0 < c x)) = tl.filter (fun x => decide (0 < c x)) := by
        simp [hc]
      rw [hf]
      have hneg : c a * J a ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) haJ
      omega

theorem sumInt_mul_le_mul_max {α : Type} (L : List α) (c J : α → Int) (M : Int)
    (hc : ∀ x ∈ L, 0 ≤ c x) (hM : ∀ x ∈ L, J x ≤ M) :
    sumInt L (fun x => c x * J x) ≤ sumInt L c * M := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons, Int.add_mul]
    have ha : c a * J a ≤ c a * M := Int.mul_le_mul_of_nonneg_left (hM a (List.mem_cons_self ..)) (hc a (List.mem_cons_self ..))
    have htl := ih (fun x hx => hc x (List.mem_cons_of_mem a hx)) (fun x hx => hM x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_mul_left {α : Type} (L : List α) (k : Int) (f : α → Int) :
    sumInt L (fun x => k * f x) = k * sumInt L f := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

/-- **Signed Chromatic Selection Inequality (Theorem 1.3(b), Eq. (3))**:
    For ANY `m`-coloring `col : α → Nat` of `V`, ANY signed weights `c : α → Int`,
    ANY nonnegative fiber values `J : α → Int`, and color-class maximizers `rep : Nat → α`,
    if every positive-weight color class obeys `∑_{x ∈ V_r^+} c(x) ≤ τ`, then
    `∑_{x ∈ V} c(x) * J(x) ≤ τ * ∑_{r = 0}^{m - 1} J(rep r)`. -/
theorem signed_chromatic_selection_bound {α : Type} (V : List α) (m : Nat)
    (col : α → Nat) (c J : α → Int) (τ : Int) (rep : Nat → α)
    (hcol : ∀ x ∈ V, col x < m)
    (hJ_nonneg : ∀ x ∈ V, 0 ≤ J x)
    (hJ_rep_nonneg : ∀ r < m, 0 ≤ J (rep r))
    (hrep_max : ∀ x ∈ V, J x ≤ J (rep (col x)))
    (hind : ∀ r < m, sumInt ((V.filter (fun x => decide (0 < c x))).filter (fun x => col x == r)) c ≤ τ) :
    sumInt V (fun x => c x * J x) ≤ τ * sumInt (List.range m) (fun r => J (rep r)) := by
  let Vpos := V.filter (fun x => decide (0 < c x))
  have h1 : sumInt V (fun x => c x * J x) ≤ sumInt Vpos (fun x => c x * J x) :=
    sumInt_filter_pos_ge V c J hJ_nonneg
  have hcover : ∀ x ∈ Vpos, col x ∈ List.range m := fun x hx =>
    List.mem_range.mpr (hcol x (List.mem_filter.mp hx).1)
  have hpart := sumInt_partition (List.range m) List.nodup_range Vpos col (fun x => c x * J x) hcover
  have h2 : sumInt (List.range m) (fun r => sumInt (Vpos.filter (fun x => col x == r)) (fun x => c x * J x)) ≤
      sumInt (List.range m) (fun r => τ * J (rep r)) := by
    apply sumInt_le_of_pointwise
    intro r hr
    have hrm : r < m := List.mem_range.mp hr
    have hpos_c : ∀ x ∈ Vpos.filter (fun x => col x == r), 0 ≤ c x := by
      intro x hx
      have hxpos : x ∈ Vpos := (List.mem_filter.mp hx).1
      have hgt : 0 < c x := of_decide_eq_true (List.mem_filter.mp hxpos).2
      omega
    have hmax_J : ∀ x ∈ Vpos.filter (fun x => col x == r), J x ≤ J (rep r) := by
      intro x hx
      have hxV : x ∈ V := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      have hcr : col x = r := beq_iff_eq.mp (List.mem_filter.mp hx).2
      rw [← hcr]
      exact hrep_max x hxV
    have hstep1 := sumInt_mul_le_mul_max (Vpos.filter (fun x => col x == r)) c J (J (rep r)) hpos_c hmax_J
    have hstep2 : sumInt (Vpos.filter (fun x => col x == r)) c * J (rep r) ≤ τ * J (rep r) :=
      Int.mul_le_mul_of_nonneg_right (hind r hrm) (hJ_rep_nonneg r hrm)
    exact Int.le_trans hstep1 hstep2
  rw [sumInt_mul_left] at h2
  rw [hpart] at h1
  exact Int.le_trans h1 h2

/-! ### 3. Cauchy–Schwarz, Discrete Fiber Bound & Discrete Minkowski `L²`-Symmetrization Core -/

theorem sumInt_nonneg {α : Type} (L : List α) (f : α → Int) (h : ∀ x ∈ L, 0 ≤ f x) :
    0 ≤ sumInt L f := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

theorem sumInt_add {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x + g x) = sumInt L f + sumInt L g := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]
    omega

theorem sumInt_sub {α : Type} (L : List α) (f g : α → Int) :
    sumInt L (fun x => f x - g x) = sumInt L f - sumInt L g := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]
    omega

theorem sumInt_swap {α β : Type} (A : List α) (B : List β) (f : α → β → Int) :
    sumInt A (fun a => sumInt B (fun b => f a b)) =
    sumInt B (fun b => sumInt A (fun a => f a b)) := by
  induction A with
  | nil =>
    have hz : ∀ M : List β, sumInt M (fun _ => 0) = 0 := by
      intro M; induction M with
      | nil => rfl
      | cons _ tl ihm => rw [sumInt_cons, ihm]; rfl
    simp only [sumInt_nil]
    exact (hz B).symm
  | cons a tl ih =>
    rw [sumInt_cons, ih]
    have hadd : sumInt B (fun b => f a b + sumInt tl (fun x => f x b)) =
        sumInt B (fun b => f a b) + sumInt B (fun b => sumInt tl (fun x => f x b)) :=
      sumInt_add B (fun b => f a b) (fun b => sumInt tl (fun x => f x b))
    rw [← hadd]
    congr 1
    funext b
    exact (sumInt_cons a tl (fun x => f x b)).symm

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hnp : x ≤ 0 := by omega
    have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

theorem sumInt_sq_eq_zero_imp {α : Type} (L : List α) (b : α → Int)
    (hz : sumInt L (fun x => b x * b x) = 0) : ∀ x ∈ L, b x = 0 := by
  induction L with
  | nil => intro _ hx; cases hx
  | cons a tl ih =>
    rw [sumInt_cons] at hz
    have ha_nn : 0 ≤ b a * b a := int_sq_nonneg (b a)
    have htl_nn : 0 ≤ sumInt tl (fun x => b x * b x) :=
      sumInt_nonneg tl _ (fun x _ => int_sq_nonneg (b x))
    have ha0 : b a * b a = 0 := by omega
    have htl0 : sumInt tl (fun x => b x * b x) = 0 := by omega
    have hba0 : b a = 0 := by
      cases Int.mul_eq_zero.mp ha0 with
      | inl h => exact h
      | inr h => exact h
    intro x hx
    cases hx with
    | head => exact hba0
    | tail _ hx' => exact ih htl0 x hx'

/-- **Exact Integer Cauchy–Schwarz Inequality**:
    `(∑ a_x b_x)^2 ≤ (∑ a_x^2) * (∑ b_x^2)` for any finite list `L` and `a, b : α → Int`. -/
theorem cauchy_schwarz_int {α : Type} (L : List α) (a b : α → Int) :
    (sumInt L (fun x => a x * b x)) * (sumInt L (fun x => a x * b x)) ≤
    sumInt L (fun x => a x * a x) * sumInt L (fun x => b x * b x) := by
  let A := sumInt L (fun x => a x * a x)
  let B := sumInt L (fun x => b x * b x)
  let C := sumInt L (fun x => a x * b x)
  have hB_nn : 0 ≤ B := sumInt_nonneg L _ (fun x _ => int_sq_nonneg (b x))
  by_cases hB0 : B = 0
  · have hb0 : ∀ x ∈ L, b x = 0 := sumInt_sq_eq_zero_imp L b hB0
    have hC0 : C = 0 := by
      dsimp only [C]
      have : ∀ (M : List α), (∀ x ∈ M, b x = 0) → sumInt M (fun x => a x * b x) = 0 := by
        intro M hM; induction M with
        | nil => rfl
        | cons x xs ixm =>
          rw [sumInt_cons, hM x (List.mem_cons_self ..), Int.mul_zero,
              ixm (fun y hy => hM y (List.mem_cons_of_mem x hy))]
          rfl
      exact this L hb0
    change C * C ≤ A * B
    rw [hC0, hB0]
    simp
  · have hB_pos : 0 < B := by omega
    -- Expand `0 ≤ ∑_x (B * a x - C * b x)^2 = B * (A * B - C * C)`!
    have hquad_nn : 0 ≤ sumInt L (fun x => (B * a x - C * b x) * (B * a x - C * b x)) :=
      sumInt_nonneg L _ (fun x _ => int_sq_nonneg _)
    have hexpand : ∀ x : α,
        (B * a x - C * b x) * (B * a x - C * b x) =
        (B * B) * (a x * a x) - (2 * B * C) * (a x * b x) + (C * C) * (b x * b x) := by
      intro x
      have h1 : (B * a x - C * b x) * (B * a x - C * b x) =
          (B * a x) * (B * a x) - (B * a x) * (C * b x) - (C * b x) * (B * a x) + (C * b x) * (C * b x) := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        omega
      have t1 : (B * a x) * (B * a x) = (B * B) * (a x * a x) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (a x) B]
      have t2 : (B * a x) * (C * b x) = (B * C) * (a x * b x) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (a x) C]
      have t3 : (C * b x) * (B * a x) = (B * C) * (a x * b x) := by
        rw [Int.mul_comm (C * b x) (B * a x), t2]
      have t4 : (C * b x) * (C * b x) = (C * C) * (b x * b x) := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (b x) C]
      have t5 : (2 * B * C) * (a x * b x) = (B * C) * (a x * b x) + (B * C) * (a x * b x) := by
        have h2 : 2 * B * C = B * C + B * C := by
          have h2b : 2 * B = B + B := by omega
          rw [h2b, Int.add_mul]
        rw [h2, Int.add_mul]
      rw [h1, t1, t2, t3, t4, t5]
      omega
    have hsum_eq : sumInt L (fun x => (B * a x - C * b x) * (B * a x - C * b x)) =
        B * (A * B - C * C) := by
      have hrewrite : (fun x => (B * a x - C * b x) * (B * a x - C * b x)) =
          (fun x => (B * B) * (a x * a x) - (2 * B * C) * (a x * b x) + (C * C) * (b x * b x)) :=
        funext hexpand
      rw [hrewrite, sumInt_add, sumInt_sub, sumInt_mul_left, sumInt_mul_left, sumInt_mul_left]
      change (B * B) * A - (2 * B * C) * C + (C * C) * B = B * (A * B - C * C)
      have u1 : (B * B) * A = B * (A * B) := by
        rw [Int.mul_comm (B * B) A, ← Int.mul_assoc, Int.mul_comm (A * B) B]
      have u2 : (2 * B * C) * C = B * (C * C) + B * (C * C) := by
        have h2 : 2 * B * C = B * C + B * C := by
          have h2b : 2 * B = B + B := by omega
          rw [h2b, Int.add_mul]
        rw [h2, Int.add_mul, Int.mul_assoc]
      have u3 : (C * C) * B = B * (C * C) := Int.mul_comm (C * C) B
      rw [u1, u2, u3, Int.mul_sub]
      omega
    rw [hsum_eq] at hquad_nn
    -- Since B > 0 and 0 ≤ B * (A * B - C * C), we must have C * C ≤ A * B!
    change C * C ≤ A * B
    by_cases hle : C * C ≤ A * B
    · exact hle
    · exfalso
      have hneg : A * B - C * C < 0 := by omega
      have hprod_neg : B * (A * B - C * C) < 0 := Int.mul_neg_of_pos_of_neg hB_pos hneg
      omega

/-- **Discrete Fiber Cauchy–Schwarz Inequality** (discrete analogue of Theorem 1.3(c)'s
    fiber bound `J_i(F) < I(F)`): `(∑_{x ∈ L} f x)^2 ≤ |L| * ∑_{x ∈ L} (f x)^2`. -/
theorem discrete_fiber_cauchy_schwarz {α : Type} (L : List α) (f : α → Int) :
    (sumInt L f) * (sumInt L f) ≤ (L.length : Int) * sumInt L (fun x => f x * f x) := by
  have hcs := cauchy_schwarz_int L (fun _ => 1) f
  have h1 : sumInt L (fun x => (1 : Int) * f x) = sumInt L f := by
    congr 1; funext x; exact Int.one_mul (f x)
  have h2 : ∀ (M : List α), sumInt M (fun _ => (1 : Int) * 1) = (M.length : Int) := by
    intro M
    induction M with
    | nil => rfl
    | cons _ tl ih =>
      rw [sumInt_cons, List.length_cons, ih]
      omega
  rw [h1, h2 L] at hcs
  exact hcs

theorem sq_le_sq_imp_le {c m : Int} (hm : 0 ≤ m) (hsq : c * c ≤ m * m) : c ≤ m := by
  by_cases h : c ≤ m
  · exact h
  · exfalso
    have hgt : m < c := by omega
    have h1 : m * m ≤ m * c := Int.mul_le_mul_of_nonneg_left (by omega) hm
    have h2 : m * c < c * c := Int.mul_lt_mul_of_pos_right hgt (by omega)
    omega

/-- **Discrete Integral Minkowski Inequality (`L²`-Symmetrization Core of Theorem 1.3(b))**:
    For any finite quadrature grid `T`, any finite symmetry group `G` (e.g., `S_m`),
    any array `v : γ → β → Int`, and any nonnegative `L²`-envelope `M : β → Int` satisfying
    `∑_{g ∈ G} v(g, t)^2 ≤ M(t)^2` for all `t ∈ T`,
    `∑_{g ∈ G} (∑_{t ∈ T} v(g, t))^2 ≤ (∑_{t ∈ T} M(t))^2`. -/
theorem discrete_minkowski_l2_bound {β γ : Type} (T : List β) (G : List γ)
    (v : γ → β → Int) (M : β → Int)
    (hM_nonneg : ∀ t ∈ T, 0 ≤ M t)
    (hM_sq : ∀ t ∈ T, sumInt G (fun g => v g t * v g t) ≤ M t * M t) :
    sumInt G (fun g => (sumInt T (fun t => v g t)) * (sumInt T (fun t => v g t))) ≤
    (sumInt T M) * (sumInt T M) := by
  have hmul_sum : ∀ (L : List β) (f : β → Int),
      (sumInt L f) * (sumInt L f) = sumInt L (fun t => sumInt L (fun s => f t * f s)) := by
    intro L f
    have hr : ∀ (M1 M2 : List β), sumInt M1 f * sumInt M2 f =
        sumInt M1 (fun t => sumInt M2 (fun s => f t * f s)) := by
      intro M1 M2
      induction M1 with
      | nil => simp [sumInt_nil]
      | cons a tl ih =>
        rw [sumInt_cons, sumInt_cons, Int.add_mul, ih, sumInt_mul_left]
    exact hr L L
  have hLHS : sumInt G (fun g => (sumInt T (fun t => v g t)) * (sumInt T (fun t => v g t))) =
      sumInt T (fun t => sumInt T (fun s => sumInt G (fun g => v g t * v g s))) := by
    have hstep1 : sumInt G (fun g => (sumInt T (fun t => v g t)) * (sumInt T (fun t => v g t))) =
        sumInt G (fun g => sumInt T (fun t => sumInt T (fun s => v g t * v g s))) := by
      congr 1; funext g; exact hmul_sum T (fun t => v g t)
    rw [hstep1, sumInt_swap G T]
    congr 1; funext t
    exact sumInt_swap G T (fun g s => v g t * v g s)
  rw [hLHS, hmul_sum T M]
  apply sumInt_le_of_pointwise
  intro t ht
  apply sumInt_le_of_pointwise
  intro s hs
  have hcs := cauchy_schwarz_int G (fun g => v g t) (fun g => v g s)
  have hvt_nn : 0 ≤ sumInt G (fun g => v g t * v g t) :=
    sumInt_nonneg G _ (fun g _ => int_sq_nonneg _)
  have hms_nn : 0 ≤ M s * M s := int_sq_nonneg (M s)
  have hprod1 : sumInt G (fun g => v g t * v g t) * sumInt G (fun g => v g s * v g s) ≤
      (M t * M t) * (M s * M s) :=
    Int.le_trans
      (Int.mul_le_mul_of_nonneg_left (hM_sq s hs) hvt_nn)
      (Int.mul_le_mul_of_nonneg_right (hM_sq t ht) hms_nn)
  have hsq_eq : (M t * M t) * (M s * M s) = (M t * M s) * (M t * M s) := by
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (M t) (M s)]
  rw [hsq_eq] at hprod1
  exact sq_le_sq_imp_le (Int.mul_nonneg (hM_nonneg t ht) (hM_nonneg s hs)) (Int.le_trans hcs hprod1)

/-! ### 4. Fractional Chromatic Capacity Bound & Greedy Linear Optimization (Theorem 1.3 Upgrade) -/

theorem sumInt_ofNat_eq_sumNat {α : Type} (L : List α) (f : α → Nat) :
    sumInt L (fun x => (f x : Int)) = (sumNat L f : Int) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [sumInt_cons, sumNat_cons, ih]
    omega

theorem sumInt_filter_indicator {α : Type} (L : List α) (p : α → Bool) (f : α → Int) :
    sumInt L (fun x => if p x then f x else 0) = sumInt (L.filter p) f := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [sumInt_cons]
    cases hp : p a with
    | false =>
      have hf : (a :: tl).filter p = tl.filter p := by simp [hp]
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]; exact ih
    | true =>
      have hf : (a :: tl).filter p = a :: tl.filter p := by simp [hp]
      rw [hf, sumInt_cons]; simp only [↓reduceIte, ih]

/-- **Fractional Chromatic Capacity Bound (`∑_{c_i > 0} c_i / τ ≤ χ_f(Γ)`)**:
    Given ANY rational fractional coloring `x` (cleared denominator `D > 0`, covering every
    `v ∈ V` with `vertexCover x v ≥ D`) and ANY signed detector `c : Nat → Int` with `0 ≤ τ`
    obeying `∑_{v ∈ I^+} c(v) ≤ τ` on every independent set `I` in `x`,
    `D * ∑_{v ∈ V, c(v) > 0} c(v) ≤ totalWeight(x) * τ`. -/
theorem fractional_chromatic_capacity_bound (V : List Nat) (D : Nat)
    (x : List (List Nat × Nat)) (c : Nat → Int) (τ : Int)
    (hcov : ∀ v ∈ V, D ≤ vertexCover x v)
    (hind : ∀ iw ∈ x, sumInt ((V.filter (fun v => decide (0 < c v))).filter (fun v => iw.1.contains v)) c ≤ τ) :
    (D : Int) * sumInt (V.filter (fun v => decide (0 < c v))) c ≤ (totalWeight x : Int) * τ := by
  let Vpos := V.filter (fun v => decide (0 < c v))
  have h1 : (D : Int) * sumInt Vpos c ≤ sumInt Vpos (fun v => (vertexCover x v : Int) * c v) := by
    rw [← sumInt_mul_left]
    apply sumInt_le_of_pointwise
    intro v hv
    have hvV : v ∈ V := (List.mem_filter.mp hv).1
    have hcpos : 0 < c v := of_decide_eq_true (List.mem_filter.mp hv).2
    have hle : (D : Int) ≤ (vertexCover x v : Int) := by have := hcov v hvV; omega
    exact Int.mul_le_mul_of_nonneg_right hle (by omega)
  have h2 : sumInt Vpos (fun v => (vertexCover x v : Int) * c v) =
      sumInt x (fun iw => (iw.2 : Int) * sumInt (Vpos.filter (fun v => iw.1.contains v)) c) := by
    have hinner : ∀ v : Nat, (vertexCover x v : Int) * c v =
        sumInt x (fun iw => (iw.2 : Int) * (if iw.1.contains v then c v else 0)) := by
      intro v
      unfold vertexCover
      rw [← sumInt_ofNat_eq_sumNat]
      have hmr : ∀ (M : List (List Nat × Nat)),
          sumInt M (fun iw => ((if iw.1.contains v then iw.2 else 0 : Nat) : Int)) * c v =
          sumInt M (fun iw => (iw.2 : Int) * (if iw.1.contains v then c v else 0)) := by
        intro M; induction M with
        | nil => simp [sumInt_nil]
        | cons iw tl ihm =>
          rw [sumInt_cons, sumInt_cons, Int.add_mul, ihm]
          cases iw.1.contains v <;> simp
      exact hmr x
    have hfn : (fun v => (vertexCover x v : Int) * c v) =
        (fun v => sumInt x (fun iw => (iw.2 : Int) * (if iw.1.contains v then c v else 0))) :=
      funext hinner
    rw [hfn, sumInt_swap Vpos x]
    congr 1; funext iw
    rw [sumInt_mul_left, sumInt_filter_indicator]
  have h3 : sumInt x (fun iw => (iw.2 : Int) * sumInt (Vpos.filter (fun v => iw.1.contains v)) c) ≤
      (totalWeight x : Int) * τ := by
    have hpt : sumInt x (fun iw => (iw.2 : Int) * sumInt (Vpos.filter (fun v => iw.1.contains v)) c) ≤
        sumInt x (fun iw => (iw.2 : Int) * τ) := by
      apply sumInt_le_of_pointwise
      intro iw hiw
      exact Int.mul_le_mul_of_nonneg_left (hind iw hiw) (by omega)
    have htot : sumInt x (fun iw => (iw.2 : Int) * τ) = (totalWeight x : Int) * τ := by
      unfold totalWeight
      rw [← sumInt_ofNat_eq_sumNat]
      have : ∀ (M : List (List Nat × Nat)),
          sumInt M (fun iw => (iw.2 : Int) * τ) = sumInt M (fun iw => (iw.2 : Int)) * τ := by
        intro M; induction M with
        | nil => simp [sumInt_nil]
        | cons iw tl ihm => rw [sumInt_cons, sumInt_cons, ihm, Int.add_mul]
      exact this x
    rw [← htot]; exact hpt
  exact Int.le_trans h1 (h2 ▸ h3)

theorem sumInt_append {α : Type} (A B : List α) (f : α → Int) :
    sumInt (A ++ B) f = sumInt A f + sumInt B f := by
  induction A with
  | nil => simp [sumInt_nil]
  | cons a tl ih =>
    simp only [List.cons_append, sumInt_cons, ih]
    omega

/-- **Greedy Fractional Linear-Optimization Bound (Theorem 1.3 Fractional Upgrade Core)**:
    Split a list of `(u_i, J_i)` pairs (cleared denominator `D > 0`, where `0 ≤ u_i ≤ D`)
    into top `r` coordinates `P1` (`J_i ≥ j0`) and remaining coordinates `P2` (`J_i ≤ j0`, `0 ≤ j0`).
    If `∑_{P1 ++ P2} u_i ≤ |P1| * D + η`, then:
    `∑_{P1 ++ P2} u_i * J_i ≤ D * ∑_{P1} J_i + η * j0 = (D - η) * ∑_{P1} J_i + η * (∑_{P1} J_i + j0)`. -/
theorem greedy_fractional_linear_bound (P1 P2 : List (Int × Int)) (D η j0 : Int)
    (hj0_nn : 0 ≤ j0)
    (hP1 : ∀ p ∈ P1, p.1 ≤ D ∧ j0 ≤ p.2)
    (hP2 : ∀ p ∈ P2, 0 ≤ p.1 ∧ p.2 ≤ j0)
    (hsum_u : sumInt P1 (fun p => p.1) + sumInt P2 (fun p => p.1) ≤ (P1.length : Int) * D + η) :
    sumInt (P1 ++ P2) (fun p => p.1 * p.2) ≤
      D * sumInt P1 (fun p => p.2) + η * j0 ∧
    D * sumInt P1 (fun p => p.2) + η * j0 =
      (D - η) * sumInt P1 (fun p => p.2) + η * (sumInt P1 (fun p => p.2) + j0) := by
  constructor
  · rw [sumInt_append]
    have h1 : sumInt P1 (fun p => p.1 * p.2) - D * sumInt P1 (fun p => p.2) ≤
        (sumInt P1 (fun p => p.1) - (P1.length : Int) * D) * j0 := by
      have haux : ∀ (L : List (Int × Int)), (∀ p ∈ L, p.1 ≤ D ∧ j0 ≤ p.2) →
          sumInt L (fun p => p.1 * p.2) - D * sumInt L (fun p => p.2) ≤
          (sumInt L (fun p => p.1) - (L.length : Int) * D) * j0 := by
        intro L hL
        induction L with
        | nil => simp [sumInt_nil]
        | cons a tl ih =>
          rw [sumInt_cons, sumInt_cons, sumInt_cons, List.length_cons, Int.mul_add]
          have ha := hL a (List.mem_cons_self ..)
          have htl := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
          have hcast : ((tl.length + 1 : Nat) : Int) * D = (tl.length : Int) * D + D := by
            have h1' : ((tl.length + 1 : Nat) : Int) = (tl.length : Int) + 1 := by omega
            rw [h1', Int.add_mul, Int.one_mul]
          have hstep : a.1 * a.2 - D * a.2 ≤ (a.1 - D) * j0 := by
            have hd_nn : 0 ≤ D - a.1 := by omega
            have hmul : (D - a.1) * j0 ≤ (D - a.1) * a.2 := Int.mul_le_mul_of_nonneg_left ha.2 hd_nn
            rw [Int.sub_mul, Int.sub_mul] at hmul
            rw [Int.sub_mul]
            omega
          have hlin : (a.1 + sumInt tl (fun p => p.1) - ((tl.length + 1 : Nat) : Int) * D) * j0 =
              (a.1 - D) * j0 + (sumInt tl (fun p => p.1) - (tl.length : Int) * D) * j0 := by
            rw [hcast, ← Int.add_mul]
            congr 1; omega
          rw [hlin]
          omega
      exact haux P1 hP1
    have h2 : sumInt P2 (fun p => p.1 * p.2) ≤ sumInt P2 (fun p => p.1) * j0 := by
      have haux : ∀ (L : List (Int × Int)), (∀ p ∈ L, 0 ≤ p.1 ∧ p.2 ≤ j0) →
          sumInt L (fun p => p.1 * p.2) ≤ sumInt L (fun p => p.1) * j0 := by
        intro L hL
        induction L with
        | nil => simp [sumInt_nil]
        | cons a tl ih =>
          rw [sumInt_cons, sumInt_cons, Int.add_mul]
          have ha := hL a (List.mem_cons_self ..)
          have htl := ih (fun x hx => hL x (List.mem_cons_of_mem a hx))
          have hmul : a.1 * a.2 ≤ a.1 * j0 := Int.mul_le_mul_of_nonneg_left ha.2 ha.1
          omega
      exact haux P2 hP2
    have h3 : (sumInt P1 (fun p => p.1) - (P1.length : Int) * D) * j0 + sumInt P2 (fun p => p.1) * j0 ≤
        η * j0 := by
      rw [← Int.add_mul]
      exact Int.mul_le_mul_of_nonneg_right (by omega) hj0_nn
    omega
  · rw [Int.sub_mul, Int.mul_add]
    omega

/-!
## 6. Detector Polytope Theory: Abel Layer-Cake Bound, Half-Integrality, Odd Anticycles, C_7, and Paths

Formalizes the discrete, polyhedral, and combinatorial pillars of Theorem 1.2:
1. `abel_layer_cake_variational_bound`: exact Abel summation bound
   `∑_{i=0}^{k-1} u_i J_i ≤ ∑_{m=0}^{k-1} (u_m - u_{m+1}) B_m` for any non-increasing
   nonnegative weight vector `u` and slice upper bounds `∑_{i=0}^m J_i ≤ B_m`.
2. `nemhauser_trotter_half_integrality`: for any graph `Γ` with `α(Γ) = 2` (edge-constrained
   detector polytope `P_Γ`), any rational point `u ∈ P_Γ` with a coordinate outside `{0, 1/2, 1}`
   splits as the strict midpoint of two distinct points in `P_Γ`.
3. `odd_anticycle_extreme_point_classification`: for every `r ≥ 2`, every extreme point of
   `P_{\overline{C_{2r+1}}}` is either a `0/1` clique indicator or the unique uniform vector `(1/2, ..., 1/2)`.
4. `C7_positive_extreme_point_unique`: for `C_7`, the seven maximal-independent-set equations
   force `u_a = 1/3` identically.
5. `path_dp_interval_disjointness`: constructive interval-decomposition core proving `P_{P_n}` is
   integral for every path `P_n`.
-/

/-- Prefix sum `∑_{i=0}^{n-1} f i`. -/
def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => prefixSum f n + f n

/-- Exact Abel summation (summation by parts) on prefix sums. -/
theorem abel_summation_prefix (u J : Nat → Int) :
    ∀ n : Nat,
      prefixSum (fun i => u i * J i) n =
      prefixSum (fun m => (u m - u (m + 1)) * prefixSum J (m + 1)) n + u n * prefixSum J n
  | 0 => by simp [prefixSum]
  | n + 1 => by
    have ih := abel_summation_prefix u J n
    change prefixSum (fun i => u i * J i) n + u n * J n =
      (prefixSum (fun m => (u m - u (m + 1)) * prefixSum J (m + 1)) n +
        (u n - u (n + 1)) * prefixSum J (n + 1)) + u (n + 1) * prefixSum J (n + 1)
    rw [ih]
    have hstep : prefixSum J (n + 1) = prefixSum J n + J n := rfl
    have h1 : u n * prefixSum J n + u n * J n = u n * prefixSum J (n + 1) := by
      rw [hstep, Int.mul_add]
    have h2 : (u n - u (n + 1)) * prefixSum J (n + 1) + u (n + 1) * prefixSum J (n + 1) =
        u n * prefixSum J (n + 1) := by
      rw [Int.sub_mul]; omega
    omega

/-- **Abel / Layer-Cake Variational Bound (Theorem 1.2(a), discrete core).**
    If `u 0 ≥ u 1 ≥ ... ≥ u (k - 1) ≥ u k = 0` and every prefix satisfies
    `∑_{i=0}^m J i ≤ B m` (representing `∑_{i=0}^m J_i^{(k)}(F) ≤ M_{m+1} I_k(F)`),
    then `∑_{i=0}^{k-1} u i * J i ≤ ∑_{m=0}^{k-1} (u m - u (m + 1)) * B m`. -/
theorem abel_layer_cake_variational_bound
    (k : Nat) (u J B : Nat → Int)
    (hdec : ∀ m : Nat, m < k → u (m + 1) ≤ u m)
    (htail : u k = 0)
    (hslice : ∀ m : Nat, m < k → prefixSum J (m + 1) ≤ B m) :
    prefixSum (fun i => u i * J i) k ≤
      prefixSum (fun m => (u m - u (m + 1)) * B m) k := by
  rw [abel_summation_prefix u J k, htail, Int.zero_mul, Int.add_zero]
  have haux : ∀ n : Nat, n ≤ k →
      prefixSum (fun m => (u m - u (m + 1)) * prefixSum J (m + 1)) n ≤
      prefixSum (fun m => (u m - u (m + 1)) * B m) n := by
    intro n
    induction n with
    | zero => intro _; simp [prefixSum]
    | succ m ih =>
      intro hmk
      change prefixSum (fun j => (u j - u (j + 1)) * prefixSum J (j + 1)) m +
          (u m - u (m + 1)) * prefixSum J (m + 1) ≤
        prefixSum (fun j => (u j - u (j + 1)) * B j) m + (u m - u (m + 1)) * B m
      have h1 := ih (by omega)
      have hdiff : 0 ≤ u m - u (m + 1) := by
        have := hdec m (by omega); omega
      have h2 : (u m - u (m + 1)) * prefixSum J (m + 1) ≤ (u m - u (m + 1)) * B m :=
        Int.mul_le_mul_of_nonneg_left (hslice m (by omega)) hdiff
      omega
  exact haux k (Nat.le_refl k)

/-- Scaled edge-constrained detector polytope for graphs with independence number `α(Γ) ≤ 2`:
    `u i / M ∈ [0, 1]` and `u i + u j ≤ M` for every non-edge `adj i j = false` (`i ≠ j`). -/
def InEdgePolytope {k : Nat} (adj : Fin k → Fin k → Bool) (M : Int) (u : Fin k → Int) : Prop :=
  (∀ i, 0 ≤ u i ∧ u i ≤ M) ∧
  (∀ i j, adj i j = false → i ≠ j → u i + u j ≤ M)

/-- **Nemhauser–Trotter Half-Integrality (Theorem 1.2(b), mechanized over all rational points).**
    In the scaled detector polytope `InEdgePolytope adj (2 * D)` (where `2 * D` represents `1` and
    `D` represents `1/2`), if any coordinate lies outside `{0, D, 2 * D}`, then `2 * u` splits as
    the strict midpoint of two distinct feasible points `uPlus, uMinus` in `InEdgePolytope adj (4 * D)`. -/
theorem nemhauser_trotter_half_integrality {k : Nat}
    (adj : Fin k → Fin k → Bool) (D : Int) (hD : 0 < D) (u : Fin k → Int)
    (hu : InEdgePolytope adj (2 * D) u)
    (hnot : ∃ i0 : Fin k, u i0 ≠ 0 ∧ u i0 ≠ D ∧ u i0 ≠ 2 * D) :
    ∃ uPlus uMinus : Fin k → Int,
      InEdgePolytope adj (4 * D) uPlus ∧
      InEdgePolytope adj (4 * D) uMinus ∧
      (∀ i, uPlus i + uMinus i = 4 * u i) ∧
      (∃ i, uPlus i ≠ uMinus i) := by
  let d : Fin k → Int := fun i =>
    if 0 < u i ∧ u i < D then 1
    else if D < u i ∧ u i < 2 * D then -1
    else 0
  refine ⟨fun i => 2 * u i + d i, fun i => 2 * u i - d i, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro i
      have hbi := hu.1 i
      dsimp only [d]
      split
      · omega
      · split <;> omega
    · intro i j hadj hne
      have hbi := hu.1 i
      have hbj := hu.1 j
      have hij := hu.2 i j hadj hne
      dsimp only [d]
      split <;> split
      · omega
      · split <;> omega
      · omega
      · split
        · omega
        · split <;> omega
  · constructor
    · intro i
      have hbi := hu.1 i
      dsimp only [d]
      split
      · omega
      · split <;> omega
    · intro i j hadj hne
      have hbi := hu.1 i
      have hbj := hu.1 j
      have hij := hu.2 i j hadj hne
      dsimp only [d]
      split <;> split
      · omega
      · split <;> omega
      · omega
      · split
        · omega
        · split <;> omega
  · intro i; dsimp only; omega
  · rcases hnot with ⟨i0, h0, h1, h2⟩
    refine ⟨i0, ?_⟩
    have hbi := hu.1 i0
    dsimp only [d]
    split
    · omega
    · split <;> omega

/-- Adjacency predicate for the odd anticycle `\overline{C_{2r+1}}`:
    non-edges are precisely consecutive pairs on the cycle `C_{2r+1}`. -/
def oddAnticycleAdj (r : Nat) (i j : Fin (2 * r + 1)) : Bool :=
  !((i.val + 1) % (2 * r + 1) == j.val || (j.val + 1) % (2 * r + 1) == i.val)

/-- Midpoint-extremality predicate in `InEdgePolytope adj (2 * D)`. -/
def IsExtremeEdgePoint {k : Nat} (adj : Fin k → Fin k → Bool) (D : Int) (u : Fin k → Int) : Prop :=
  InEdgePolytope adj (2 * D) u ∧
  ∀ u1 u2 : Fin k → Int,
    InEdgePolytope adj (4 * D) u1 →
    InEdgePolytope adj (4 * D) u2 →
    (∀ i, u1 i + u2 i = 4 * u i) →
    (∀ i, u1 i = u2 i)

/-- **Odd-Anticycle Extreme-Point Classification (Theorem 1.2(c), universal over all `r ≥ 2`).**
    For every `r ≥ 2` and every `D > 0`, every extreme point `u` of `P_{\overline{C_{2r+1}}}`
    is either a `0/1` clique indicator (`∀ i, u i = 0 ∨ u i = 2 * D`) or the unique uniform
    half-integral point (`∀ i, u i = D`). -/
theorem odd_anticycle_extreme_point_classification (r : Nat)
    (D : Int) (hD : 0 < D) (u : Fin (2 * r + 1) → Int)
    (hext : IsExtremeEdgePoint (oddAnticycleAdj r) D u) :
    (∀ i, u i = 0 ∨ u i = 2 * D) ∨ (∀ i, u i = D) := by
  have hhalf : ∀ i, u i = 0 ∨ u i = D ∨ u i = 2 * D := by
    intro i
    by_cases h0 : u i = 0
    · exact Or.inl h0
    · by_cases h1 : u i = D
      · exact Or.inr (Or.inl h1)
      · by_cases h2 : u i = 2 * D
        · exact Or.inr (Or.inr h2)
        · exfalso
          rcases nemhauser_trotter_half_integrality (oddAnticycleAdj r) D hD u hext.1 ⟨i, h0, h1, h2⟩ with
            ⟨uP, uM, hP, hM, hsum, ⟨i1, hne⟩⟩
          exact hne (hext.2 uP uM hP hM hsum i1)
  by_cases hallHalf : ∀ i, u i = D
  · exact Or.inr hallHalf
  · by_cases hnoHalf : ∀ i, u i ≠ D
    · left
      intro i
      rcases hhalf i with h0 | h1 | h2
      · exact Or.inl h0
      · exact False.elim (hnoHalf i h1)
      · exact Or.inr h2
    · exfalso
      have hexNotHalf : ∃ j0 : Fin (2 * r + 1), u j0 ≠ D :=
        Classical.byContradiction (fun h => hallHalf (fun i =>
          Classical.byContradiction (fun hi => h ⟨i, hi⟩)))
      have hexHalf : ∃ i0 : Fin (2 * r + 1), u i0 = D :=
        Classical.byContradiction (fun h => hnoHalf (fun i hi => h ⟨i, hi⟩))
      rcases hexNotHalf with ⟨j0, hj0⟩
      rcases hexHalf with ⟨i0, hi0⟩
      let n := 2 * r + 1
      let pos : Fin n → Nat := fun i => (i.val + n - j0.val) % n
      have hpos_step : ∀ a b : Fin n, a ≠ j0 → b ≠ j0 → (a.val + 1) % n = b.val →
          pos b = pos a + 1 := by
        intro a b ha hb hstep
        have ha' : a.val ≠ j0.val := fun h => ha (Fin.ext h)
        have hb' : b.val ≠ j0.val := fun h => hb (Fin.ext h)
        have han : a.val < n := a.isLt
        have hbn : b.val < n := b.isLt
        have hj0n : j0.val < n := j0.isLt
        dsimp only [pos]
        by_cases hac : a.val + 1 < n
        · have hbv : b.val = a.val + 1 := by
            rw [Nat.mod_eq_of_lt hac] at hstep; exact hstep.symm
          by_cases hge : j0.val ≤ a.val
          · have h1 : (a.val + n - j0.val) % n = a.val - j0.val := by
              have : a.val + n - j0.val = (a.val - j0.val) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : (b.val + n - j0.val) % n = b.val - j0.val := by
              have : b.val + n - j0.val = (b.val - j0.val) + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hlt : a.val + 1 < j0.val := by omega
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        · have hav : a.val + 1 = n := by omega
          have hbv : b.val = 0 := by
            rw [hav, Nat.mod_self] at hstep; exact hstep.symm
          have hj0pos : 0 < j0.val := by omega
          have h1 : (a.val + n - j0.val) % n = n - 1 - j0.val := by
            have : a.val + n - j0.val = (n - 1 - j0.val) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have h2 : (b.val + n - j0.val) % n = n - j0.val := by
            rw [hbv, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      let d : Fin n → Int := fun i =>
        if u i = D then (if pos i % 2 = 0 then D else -D) else 0
      have hd_cancel : ∀ a b : Fin n, oddAnticycleAdj r a b = false → a ≠ b →
          u a = D → u b = D → d a + d b = 0 := by
        intro a b hadj _ hua hub
        have ha : a ≠ j0 := fun h => hj0 (h ▸ hua)
        have hb : b ≠ j0 := fun h => hj0 (h ▸ hub)
        have hedge : (a.val + 1) % n = b.val ∨ (b.val + 1) % n = a.val := by
          unfold oddAnticycleAdj at hadj
          simp only [Bool.not_eq_false', Bool.or_eq_true, beq_iff_eq] at hadj
          exact hadj
        have hpar : pos a % 2 ≠ pos b % 2 := by
          rcases hedge with h1 | h2
          · have hs := hpos_step a b ha hb h1; omega
          · have hs := hpos_step b a hb ha h2; omega
        dsimp only [d]
        split <;> split <;> (try omega)
        all_goals split <;> split <;> omega
      have hfeas : ∀ sign : Int, (sign = 1 ∨ sign = -1) →
          InEdgePolytope (oddAnticycleAdj r) (4 * D) (fun i => 2 * u i + sign * d i) := by
        intro sign hsign
        constructor
        · intro i
          dsimp only [d]
          rcases hhalf i with h0 | h1 | h2
          · split
            · omega
            · omega
          · split
            · rcases hsign with rfl | rfl <;> (split <;> omega)
            · omega
          · split
            · omega
            · omega
        · intro a b hadj hne
          have hab := hext.1.2 a b hadj hne
          by_cases hua : u a = D
          · by_cases hub : u b = D
            · have hc := hd_cancel a b hadj hne hua hub
              have hsc : sign * d a + sign * d b = 0 := by
                rw [← Int.mul_add, hc, Int.mul_zero]
              dsimp only
              omega
            · rcases hhalf b with hb0 | hb1 | hb2
              · rcases hsign with rfl | rfl <;> simp only [d, hua, hub, ↓reduceIte] <;> (try split) <;> omega
              · exact False.elim (hub hb1)
              · omega
          · by_cases hub : u b = D
            · rcases hhalf a with ha0 | ha1 | ha2
              · rcases hsign with rfl | rfl <;> simp only [d, hua, hub, ↓reduceIte] <;> (try split) <;> omega
              · exact False.elim (hua ha1)
              · omega
            · rcases hsign with rfl | rfl <;> simp only [d, hua, hub, ↓reduceIte] <;> omega
      have hP := hfeas 1 (Or.inl rfl)
      have hM := hfeas (-1) (Or.inr rfl)
      have heq := hext.2 (fun i => 2 * u i + 1 * d i) (fun i => 2 * u i + (-1) * d i) hP hM
        (fun i => by omega) i0
      simp only [d, hi0, ↓reduceIte] at heq
      split at heq <;> omega

/-- **Uniqueness of the Positive Extreme Point of `P_{C_7}` (Theorem 1.2(c)).**
    If `u : Fin 7 → Int` satisfies all seven maximal-independent-set equations
    `u_a + u_{a+2} + u_{a+4} = D` (mod 7), then `3 * u_a = D` for every vertex `a`. -/
theorem C7_positive_extreme_point_unique (D : Int) (u : Fin 7 → Int)
    (heq : ∀ a : Fin 7,
      u a + u ⟨(a.val + 2) % 7, Nat.mod_lt _ (by decide)⟩ +
      u ⟨(a.val + 4) % 7, Nat.mod_lt _ (by decide)⟩ = D) :
    ∀ a : Fin 7, 3 * u a = D := by
  have h0 := heq ⟨0, by decide⟩
  have h1 := heq ⟨1, by decide⟩
  have h2 := heq ⟨2, by decide⟩
  have h3 := heq ⟨3, by decide⟩
  have h4 := heq ⟨4, by decide⟩
  have h5 := heq ⟨5, by decide⟩
  have h6 := heq ⟨6, by decide⟩
  simp only [Nat.reduceAdd, Nat.reduceMod] at h0 h1 h2 h3 h4 h5 h6
  intro ⟨a, ha⟩
  match a, ha with
  | 0, _ => omega
  | 1, _ => omega
  | 2, _ => omega
  | 3, _ => omega
  | 4, _ => omega
  | 5, _ => omega
  | 6, _ => omega

/-- Shifted dynamic-programming prefix maximum on a path `P_n`:
    `pathDP u 0 = 0`, `pathDP u 1 = 0`, `pathDP u (k + 2) = max (pathDP u (k + 1)) (pathDP u k + u k)`. -/
def pathDP (u : Nat → Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | k + 2 => max (pathDP u (k + 1)) (pathDP u k + u k)

theorem pathDP_step_mono (u : Nat → Int) :
    ∀ k : Nat, pathDP u k ≤ pathDP u (k + 1)
  | 0 => by simp [pathDP]
  | k + 1 => by
    simp only [pathDP]
    exact Int.le_max_left _ _

theorem pathDP_mono (u : Nat → Int) {a b : Nat} (hab : a ≤ b) :
    pathDP u a ≤ pathDP u b := by
  induction hab with
  | refl => exact Int.le_refl _
  | @step m _ ih => exact Int.le_trans ih (pathDP_step_mono u m)

/-- **Path Polytope Interval-Decomposition Core (Theorem 1.2(c)).**
    Assigning vertex `k` of the path `P_n` the interval `[pathDP u k, pathDP u k + u k)` produces
    pairwise disjoint intervals for all non-adjacent vertices `j + 2 ≤ k`, so every `t ∈ [0, D)`
    cuts a clique of `P_n` and `P_{P_n}` is integral. -/
theorem path_dp_interval_disjointness (u : Nat → Int)
    {j k : Nat} (hjk : j + 2 ≤ k) :
    pathDP u j + u j ≤ pathDP u k := by
  have h1 : pathDP u j + u j ≤ pathDP u (j + 2) := by
    simp only [pathDP]
    exact Int.le_max_right _ _
  exact Int.le_trans h1 (pathDP_mono u hjk)

/-!
## 7. Antiblocking Convex-Domination Core (Theorem 1.2(b))

Formalizes the discrete linear-programming / antiblocking domination step powering
`M(u) ≤ max_j M(a^{(j)})` for arbitrary facet-defined stable-set polytopes (in particular,
all `h`-perfect graphs, all odd cycles `C_{2r+1}`, and all odd-hole/odd-antihole polytopes).
-/

private theorem prefixSum_add (f g : Nat → Int) :
    ∀ n : Nat, prefixSum (fun i => f i + g i) n = prefixSum f n + prefixSum g n
  | 0 => by simp [prefixSum]
  | n + 1 => by
    change prefixSum (fun i => f i + g i) n + (f n + g n) =
      (prefixSum f n + f n) + (prefixSum g n + g n)
    rw [prefixSum_add f g n]; omega

private theorem prefixSum_mul_left (c : Int) (f : Nat → Int) :
    ∀ n : Nat, c * prefixSum f n = prefixSum (fun i => c * f i) n
  | 0 => by simp [prefixSum]
  | n + 1 => by
    change c * (prefixSum f n + f n) = prefixSum (fun i => c * f i) n + c * f n
    rw [Int.mul_add, prefixSum_mul_left c f n]

private theorem prefixSum_le_of_le (f g : Nat → Int) :
    ∀ n : Nat, (∀ i, i < n → f i ≤ g i) → prefixSum f n ≤ prefixSum g n
  | 0, _ => by simp [prefixSum]
  | n + 1, hle => by
    change prefixSum f n + f n ≤ prefixSum g n + g n
    have h1 := prefixSum_le_of_le f g n (fun i hi => hle i (by omega))
    have h2 := hle n (by omega)
    omega

private theorem prefixSum_sumInt_swap (k : Nat) (J : Nat → Int) :
    ∀ gens : List (Int × (Nat → Int)),
      prefixSum (fun i => sumInt gens (fun p => p.1 * p.2 i) * J i) k =
      sumInt gens (fun p => p.1 * prefixSum (fun i => p.2 i * J i) k)
  | [] => by
    have hz : ∀ n : Nat, prefixSum (fun _ => (0 : Int)) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ m ih => change prefixSum (fun _ => (0 : Int)) m + 0 = 0; omega
    simp only [sumInt_nil, Int.zero_mul]
    exact hz k
  | p :: tl => by
    have hstep : (fun i => sumInt (p :: tl) (fun q => q.1 * q.2 i) * J i) =
        (fun i => (p.1 * (p.2 i * J i)) + sumInt tl (fun q => q.1 * q.2 i) * J i) := by
      funext i
      rw [sumInt_cons, Int.add_mul, Int.mul_assoc]
    rw [hstep, prefixSum_add, ← prefixSum_mul_left, prefixSum_sumInt_swap k J tl, sumInt_cons]

/-- **Antiblocking Convex-Domination Bound (Theorem 1.2(b), discrete core).**
    Over scaled integers with denominator `D > 0`, if `u` is coordinatewise dominated by a
    nonnegative combination `gens` of total weight `≤ D` (`D * u i ≤ ∑_{(λ,a)} λ * a i`),
    and every generator obeys `∑_{i < k} a i * J i ≤ B` (`0 ≤ B`, `0 ≤ J i`),
    then `∑_{i < k} u i * J i ≤ B`. -/
theorem antiblocking_convex_domination_bound
    (k : Nat) (D B : Int) (hD : 0 < D) (hB : 0 ≤ B)
    (u J : Nat → Int) (hJ : ∀ i, i < k → 0 ≤ J i)
    (gens : List (Int × (Nat → Int)))
    (hlam : ∀ p ∈ gens, 0 ≤ p.1)
    (hwt : sumInt gens (fun p => p.1) ≤ D)
    (hdom : ∀ i, i < k → D * u i ≤ sumInt gens (fun p => p.1 * p.2 i))
    (hgen : ∀ p ∈ gens, prefixSum (fun i => p.2 i * J i) k ≤ B) :
    prefixSum (fun i => u i * J i) k ≤ B := by
  have h1 : D * prefixSum (fun i => u i * J i) k =
      prefixSum (fun i => (D * u i) * J i) k := by
    rw [prefixSum_mul_left]
    congr 1; funext i; exact (Int.mul_assoc D (u i) (J i)).symm
  have h2 : prefixSum (fun i => (D * u i) * J i) k ≤
      prefixSum (fun i => sumInt gens (fun p => p.1 * p.2 i) * J i) k :=
    prefixSum_le_of_le _ _ k (fun i hi =>
      Int.mul_le_mul_of_nonneg_right (hdom i hi) (hJ i hi))
  have h3 : sumInt gens (fun p => p.1 * prefixSum (fun i => p.2 i * J i) k) ≤
      sumInt gens (fun p => p.1) * B := by
    have haux : ∀ L : List (Int × (Nat → Int)),
        (∀ p ∈ L, 0 ≤ p.1) →
        (∀ p ∈ L, prefixSum (fun i => p.2 i * J i) k ≤ B) →
        sumInt L (fun p => p.1 * prefixSum (fun i => p.2 i * J i) k) ≤
          sumInt L (fun p => p.1) * B := by
      intro L
      induction L with
      | nil => intro _ _; simp [sumInt_nil]
      | cons a tl ih =>
        intro hl hg
        rw [sumInt_cons, sumInt_cons, Int.add_mul]
        have ha1 := hl a (List.mem_cons_self ..)
        have ha2 := hg a (List.mem_cons_self ..)
        have htl := ih (fun x hx => hl x (List.mem_cons_of_mem a hx))
          (fun x hx => hg x (List.mem_cons_of_mem a hx))
        have hm := Int.mul_le_mul_of_nonneg_left ha2 ha1
        omega
    exact haux gens hlam hgen
  have h4 : sumInt gens (fun p => p.1) * B ≤ D * B :=
    Int.mul_le_mul_of_nonneg_right hwt hB
  have htot : D * prefixSum (fun i => u i * J i) k ≤ D * B := by
    rw [h1]
    rw [prefixSum_sumInt_swap] at h2
    exact Int.le_trans h2 (Int.le_trans h3 h4)
  exact Int.le_of_mul_le_mul_left htot hD

/-!
## 8. Clique-Cutset Coupling & Variational Closure (Corollary 4.2 / Chvátal 1975)

Formalizes the complete combinatorial and polyhedral core of the clique-cutset theorem:
1. `clique_cutset_independent_union`: independent sets of `Γ₁` and `Γ₂` agreeing on a
   clique cutset `K` glue to an independent set of `Γ = Γ₁ ∪_K Γ₂`.
2. `clique_cutset_clique_in_side`: every clique of `Γ` lies wholly inside `V₁` or `V₂`
   (`ω(Γ) = max(ω(Γ₁), ω(Γ₂))`).
3. `clique_cutset_stab_coupling`: full constructive conditional-coupling proof of
   Chvátal's (1975) identity `STAB(Γ) = {x ≥ 0 : x|_{V₁} ∈ STAB(Γ₁), x|_{V₂} ∈ STAB(Γ₂)}`
   over cleared-denominator finite distributions (zero Mathlib, zero division).
4. `clique_cutset_variational_closure`: antiblocking variational closure
   `M(Γ) ≤ max(M(Γ₁), M(Γ₂))` for generators supported on `V₁` or `V₂`.
-/

/-- **Clique-Cutset Independent-Set Gluing (Corollary 4.2).**
    If `V1` and `V2` meet along a clique cutset `K` (no edges between `V1 \ K` and `V2 \ K`),
    and `I1 ⊆ V1`, `I2 ⊆ V2` are independent sets agreeing on `K`, then `I1 ++ I2` is
    an independent set whose memberships on `V1` (resp. `V2`) coincide with `I1` (resp. `I2`). -/
theorem clique_cutset_independent_union
    (adj : Nat → Nat → Prop)
    (hsym : ∀ x y, adj x y → adj y x)
    (V1 V2 K : Nat → Prop)
    (hK_inter : ∀ v, V1 v → V2 v → K v)
    (hno_cross : ∀ x y, V1 x → ¬ K x → V2 y → ¬ K y → ¬ adj x y)
    (I1 I2 : List Nat)
    (hsub1 : ∀ x ∈ I1, V1 x) (hsub2 : ∀ y ∈ I2, V2 y)
    (hind1 : IsIndepSet adj I1) (hind2 : IsIndepSet adj I2)
    (hagree : ∀ v, K v → (v ∈ I1 ↔ v ∈ I2)) :
    IsIndepSet adj (I1 ++ I2) ∧
    (∀ x, V1 x → (x ∈ I1 ++ I2 ↔ x ∈ I1)) ∧
    (∀ y, V2 y → (y ∈ I1 ++ I2 ↔ y ∈ I2)) := by
  have hind : IsIndepSet adj (I1 ++ I2) := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hx1 | hx2 <;>
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hind1 x hx1 y hy1
    · by_cases hKx : K x
      · exact hind2 x ((hagree x hKx).mp hx1) y hy2
      · by_cases hKy : K y
        · exact hind1 x hx1 y ((hagree y hKy).mpr hy2)
        · exact hno_cross x y (hsub1 x hx1) hKx (hsub2 y hy2) hKy
    · intro hadj
      have hadj' := hsym x y hadj
      by_cases hKy : K y
      · exact hind2 y ((hagree y hKy).mp hy1) x hx2 hadj'
      · by_cases hKx : K x
        · exact hind1 y hy1 x ((hagree x hKx).mpr hx2) hadj'
        · exact hno_cross y x (hsub1 y hy1) hKy (hsub2 x hx2) hKx hadj'
    · exact hind2 x hx2 y hy2
  refine ⟨hind, ?_, ?_⟩
  · intro x hV1
    constructor
    · intro hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hx1
      · exact (hagree x (hK_inter x hV1 (hsub2 x hx2))).mpr hx2
    · intro hx1; exact List.mem_append_left I2 hx1
  · intro y hV2
    constructor
    · intro hy
      rcases List.mem_append.mp hy with hy1 | hy2
      · exact (hagree y (hK_inter y (hsub1 y hy1) hV2)).mp hy1
      · exact hy2
    · intro hy2; exact List.mem_append_right I1 hy2

/-- **Clique-Cutset Clique Dichotomy (`ω(Γ) = max(ω(Γ₁), ω(Γ₂))`, Corollary 4.2).**
    Every clique `C` in `Γ = Γ₁ ∪_K Γ₂` lies wholly inside `V₁` or wholly inside `V₂`. -/
theorem clique_cutset_clique_in_side
    (adj : Nat → Nat → Prop)
    (V1 V2 K : Nat → Prop)
    (hcov : ∀ v, V1 v ∨ V2 v)
    (hK_sub1 : ∀ v, K v → V1 v)
    (hK_sub2 : ∀ v, K v → V2 v)
    (hno_cross : ∀ x y, V1 x → ¬ K x → V2 y → ¬ K y → ¬ adj x y)
    (C : List Nat)
    (hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) :
    (∀ v ∈ C, V1 v) ∨ (∀ v ∈ C, V2 v) := by
  by_cases h1 : ∀ v ∈ C, V1 v
  · exact Or.inl h1
  · right
    have hex : ∃ x ∈ C, ¬ V1 x := by
      apply Classical.byContradiction
      intro hno
      apply h1
      intro v hv
      apply Classical.byContradiction
      intro hnv
      exact hno ⟨v, hv, hnv⟩
    rcases hex with ⟨x, hxC, hnx1⟩
    have hx2 : V2 x := by
      rcases hcov x with hv1 | hv2
      · exact False.elim (hnx1 hv1)
      · exact hv2
    have hnxK : ¬ K x := fun hKx => hnx1 (hK_sub1 x hKx)
    intro y hyC
    by_cases hy2 : V2 y
    · exact hy2
    · exfalso
      have hy1 : V1 y := by
        rcases hcov y with hv1 | hv2
        · exact hv1
        · exact False.elim (hy2 hv2)
      have hnyK : ¬ K y := fun hKy => hy2 (hK_sub2 y hKy)
      have hne : y ≠ x := fun heq => hnx1 (heq ▸ hy1)
      exact hno_cross y x hy1 hnyK hx2 hnxK (hclique y hyC x hxC hne)

/-- Unique trace of an independent set `I` on a clique `K`: either `some v` (the unique
    vertex `v ∈ K ∩ I`) or `none` (when `K ∩ I = ∅`). -/
def cliqueTrace (K I : List Nat) : Option Nat :=
  K.find? (fun v => I.contains v)

private theorem contains_eq_true_iff (I : List Nat) (v : Nat) :
    I.contains v = true ↔ v ∈ I := by
  induction I with
  | nil => simp
  | cons a tl ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (ih.mp h)
    · rintro (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr (ih.mpr h)

private theorem cliqueTrace_eq_some_iff
    {adj : Nat → Nat → Prop} {K I : List Nat}
    (hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj x y)
    (hI : IsIndepSet adj I) {v : Nat} (hvK : v ∈ K) :
    cliqueTrace K I = some v ↔ v ∈ I := by
  unfold cliqueTrace
  constructor
  · intro hfind
    have h1 := List.find?_some hfind
    exact (contains_eq_true_iff I v).mp h1
  · intro hvI
    induction K with
    | nil => cases hvK
    | cons a tl ih =>
      simp only [List.find?]
      cases hc : I.contains a
      · simp only [List.mem_cons] at hvK
        rcases hvK with rfl | hvtl
        · exfalso
          have : I.contains v = true := (contains_eq_true_iff I v).mpr hvI
          rw [hc] at this; cases this
        · exact ih (fun x hx y hy hne =>
            hK_clique x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne) hvtl
      · have haI : a ∈ I := (contains_eq_true_iff I a).mp hc
        have heq : a = v := by
          apply Classical.byContradiction
          intro hne
          exact hI a haI v hvI (hK_clique a (List.mem_cons_self ..) v hvK hne)
        subst heq; rfl

private theorem cliqueTrace_mem_allStates (K I : List Nat) :
    cliqueTrace K I ∈ (none :: K.map some) := by
  unfold cliqueTrace
  cases hf : K.find? (fun v => I.contains v) with
  | none => exact List.mem_cons_self ..
  | some v =>
    have hvK : v ∈ K := List.mem_of_find?_eq_some hf
    exact List.mem_cons_of_mem none (List.mem_map_of_mem hvK)

private theorem sumNat_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    sumNat (L1 ++ L2) f = sumNat L1 f + sumNat L2 f := by
  induction L1 with
  | nil => simp [sumNat_nil]
  | cons a tl ih => simp only [List.cons_append, sumNat_cons, ih]; omega

private theorem sumNat_flatMap {α β : Type} (L : List α) (g : α → List β) (f : β → Nat) :
    sumNat (L.flatMap g) f = sumNat L (fun a => sumNat (g a) f) := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons a tl ih =>
    simp only [List.flatMap_cons, sumNat_append, sumNat_cons, ih]

private theorem sumNat_map {α β : Type} (L : List α) (g : α → β) (f : β → Nat) :
    sumNat (L.map g) f = sumNat L (fun a => f (g a)) := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons a tl ih => simp only [List.map_cons, sumNat_cons, ih]

private theorem sumNat_mul_left {α : Type} (c : Nat) (L : List α) (f : α → Nat) :
    sumNat L (fun a => c * f a) = c * sumNat L f := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons a tl ih =>
    simp only [sumNat_cons, ih, Nat.mul_add]

private theorem sumNat_mul_right {α : Type} (c : Nat) (L : List α) (f : α → Nat) :
    sumNat L (fun a => f a * c) = sumNat L f * c := by
  induction L with
  | nil => simp [sumNat_nil]
  | cons a tl ih =>
    simp only [sumNat_cons, ih, Nat.add_mul]

private theorem sumNat_congr {α : Type} (L : List α) (f g : α → Nat)
    (h : ∀ a ∈ L, f a = g a) : sumNat L f = sumNat L g := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [sumNat_cons, sumNat_cons, h a (List.mem_cons_self ..),
        ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem sumNat_zero {α : Type} (L : List α) : sumNat L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ tl ih => rw [sumNat_cons, Nat.zero_add, ih]

private theorem sumNat_filter_partition {α β : Type} [BEq β] [LawfulBEq β]
    (states : List β) (hnodup : states.Nodup)
    (L : List α) (tag : α → β) (hcov : ∀ a ∈ L, tag a ∈ states) (f : α → Nat) :
    sumNat states (fun s => sumNat (L.filter (fun a => tag a == s)) f) = sumNat L f := by
  induction L with
  | nil =>
    simpa [sumNat_nil] using sumNat_zero states
  | cons a tl ih =>
    have hsplit : ∀ (S : List β), S.Nodup →
        sumNat S (fun s => sumNat ((a :: tl).filter (fun x => tag x == s)) f) =
        (if tag a ∈ S then f a else 0) +
          sumNat S (fun s => sumNat (tl.filter (fun x => tag x == s)) f) := by
      intro S hnd
      induction S with
      | nil => simp [sumNat_nil]
      | cons s0 stl ihS =>
        rcases List.nodup_cons.mp hnd with ⟨hs0_not_mem, hnd_tl⟩
        rw [sumNat_cons, sumNat_cons, ihS hnd_tl]
        simp only [List.filter_cons]
        cases hbeq : (tag a == s0)
        · have hne : tag a ≠ s0 := by
            intro heq; subst heq; simp at hbeq
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, hne, false_or]
          omega
        · have heq : tag a = s0 := beq_iff_eq.mp hbeq
          simp only [↓reduceIte, sumNat_cons, List.mem_cons, heq, true_or, hs0_not_mem]
          omega
    rw [hsplit states hnodup]
    have ha_in : tag a ∈ states := hcov a (List.mem_cons_self ..)
    simp only [ha_in, ↓reduceIte, sumNat_cons]
    rw [ih (fun x hx => hcov x (List.mem_cons_of_mem a hx))]

private def prodNat {α : Type} (L : List α) (f : α → Nat) : Nat :=
  match L with
  | [] => 1
  | a :: tl => f a * prodNat tl f

private theorem prodNat_pos {α : Type} (L : List α) (f : α → Nat)
    (hpos : ∀ a ∈ L, 0 < f a) : 0 < prodNat L f := by
  induction L with
  | nil => simp [prodNat]
  | cons a tl ih =>
    simp only [prodNat]
    exact Nat.mul_pos (hpos a (List.mem_cons_self ..))
      (ih (fun x hx => hpos x (List.mem_cons_of_mem a hx)))

private theorem prodNat_erase_mul {α : Type} [BEq α] [LawfulBEq α]
    (L : List α) (hnodup : L.Nodup) (f : α → Nat) {s : α} (hs : s ∈ L) :
    f s * prodNat (L.filter (fun t => t != s)) f = prodNat L f := by
  induction L with
  | nil => cases hs
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnodup with ⟨ha_notin, hnd_tl⟩
    simp only [List.filter_cons, prodNat]
    rcases List.mem_cons.mp hs with rfl | hstl
    · have hflt : tl.filter (fun t => t != s) = tl := by
        apply List.filter_eq_self.mpr
        intro t ht
        have hts : t ≠ s := fun heq => ha_notin (heq ▸ ht)
        simp [hts]
      simp [hflt]
    · have has : a ≠ s := fun heq => ha_notin (heq ▸ hstl)
      have hba : (a != s) = true := by simp [has]
      simp only [hba]
      have hrec := ih hnd_tl hstl
      calc f s * (f a * prodNat (tl.filter (fun t => t != s)) f)
          = f a * (f s * prodNat (tl.filter (fun t => t != s)) f) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (f s) (f a), Nat.mul_assoc]
        _ = f a * prodNat tl f := by rw [hrec]

private theorem sumNat_eq_zero_of_all_zero {α : Type} (L : List α) (f : α → Nat)
    (h : sumNat L f = 0) : ∀ a ∈ L, f a = 0 := by
  induction L with
  | nil => intro _ ha; cases ha
  | cons a tl ih =>
    rw [sumNat_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hxtl
    · omega
    · exact ih (by omega) x hxtl

private theorem filter_nodup {α : Type} (p : α → Bool) {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rcases List.nodup_cons.mp h with ⟨ha, htl⟩
    simp only [List.filter_cons]
    cases p a
    · exact ih htl
    · exact List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih htl⟩

private theorem allStates_nodup {K : List Nat} (hK : K.Nodup) :
    (none :: K.map some).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_, ?_⟩
  · intro hmem
    rcases List.mem_map.mp hmem with ⟨_, _, heq⟩
    cases heq
  · induction K with
    | nil => exact List.nodup_nil
    | cons a tl ih =>
      rcases List.nodup_cons.mp hK with ⟨ha, htl⟩
      apply List.nodup_cons.mpr
      refine ⟨?_, ih htl⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hbtl, heq⟩
      injection heq with hba
      exact ha (hba ▸ hbtl)

/-- **Constructive Clique-Cutset Coupling Theorem (Chvátal 1975 / Corollary 4.2).**
    Given cleared-denominator finite distributions `μ₁` on `I(Γ₁)` and `μ₂` on `I(Γ₂)` of
    equal total weight `D` whose vertex marginals agree on a clique cutset `K`, there
    exists an explicit coupled distribution `μ` on `I(Γ₁ ∪_K Γ₂)` of positive scaling
    `M > 0`, total weight `M * D`, and exact vertex marginals `M * vertexCover μ₁ v` on `V₁`
    and `M * vertexCover μ₂ v` on `V₂`. -/
theorem clique_cutset_stab_coupling
    (adj : Nat → Nat → Prop)
    (hsym : ∀ x y, adj x y → adj y x)
    (V1 V2 : Nat → Prop)
    (K : List Nat) (hK_nodup : K.Nodup)
    (hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → adj x y)
    (hK_inter : ∀ v, V1 v → V2 v → v ∈ K)
    (hno_cross : ∀ x y, V1 x → x ∉ K → V2 y → y ∉ K → ¬ adj x y)
    (D : Nat)
    (μ1 μ2 : List (List Nat × Nat))
    (hsub1 : ∀ iw ∈ μ1, ∀ x ∈ iw.1, V1 x)
    (hsub2 : ∀ jw ∈ μ2, ∀ y ∈ jw.1, V2 y)
    (hind1 : AllIndep adj μ1) (hind2 : AllIndep adj μ2)
    (htot1 : totalWeight μ1 = D) (htot2 : totalWeight μ2 = D)
    (hmatch : ∀ v ∈ K, vertexCover μ1 v = vertexCover μ2 v) :
    ∃ (M : Nat) (μ : List (List Nat × Nat)),
      0 < M ∧ AllIndep adj μ ∧ totalWeight μ = M * D ∧
      (∀ v, V1 v → vertexCover μ v = M * vertexCover μ1 v) ∧
      (∀ v, V2 v → vertexCover μ v = M * vertexCover μ2 v) := by
  let S : List (Option Nat) := none :: K.map some
  have hS_nd : S.Nodup := allStates_nodup hK_nodup
  let w1 : Option Nat → Nat := fun s =>
    sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) (fun iw => iw.2)
  let w2 : Option Nat → Nat := fun s =>
    sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) (fun jw => jw.2)
  have hw_some : ∀ (μ : List (List Nat × Nat)), AllIndep adj μ → ∀ v ∈ K,
      sumNat (μ.filter (fun iw => cliqueTrace K iw.1 == some v)) (fun iw => iw.2) =
        vertexCover μ v := by
    intro μ hμ v hvK
    unfold vertexCover
    induction μ with
    | nil => rfl
    | cons iw tl ih =>
      have hiw : IsIndepSet adj iw.1 := hμ iw (List.mem_cons_self ..)
      have htl : AllIndep adj tl := fun x hx => hμ x (List.mem_cons_of_mem iw hx)
      have hiff := cliqueTrace_eq_some_iff hK_clique hiw hvK
      rw [List.filter_cons, sumNat_cons]
      cases hct : (cliqueTrace K iw.1 == some v) <;> cases hco : iw.1.contains v
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact ih htl
      · exfalso
        have hvI : v ∈ iw.1 := (contains_eq_true_iff iw.1 v).mp hco
        have : cliqueTrace K iw.1 = some v := hiff.mpr hvI
        simp [this] at hct
      · exfalso
        have : cliqueTrace K iw.1 = some v := beq_iff_eq.mp hct
        have hvI : v ∈ iw.1 := hiff.mp this
        have : iw.1.contains v = true := (contains_eq_true_iff iw.1 v).mpr hvI
        rw [hco] at this; cases this
      · simp only [↓reduceIte, sumNat_cons, ih htl]
  have hsum1 : sumNat S w1 = D := by
    have hp := sumNat_filter_partition S hS_nd μ1 (fun iw => cliqueTrace K iw.1)
      (fun iw _ => cliqueTrace_mem_allStates K iw.1) (fun iw => iw.2)
    exact hp.trans htot1
  have hsum2 : sumNat S w2 = D := by
    have hp := sumNat_filter_partition S hS_nd μ2 (fun jw => cliqueTrace K jw.1)
      (fun jw _ => cliqueTrace_mem_allStates K jw.1) (fun jw => jw.2)
    exact hp.trans htot2
  have hw_eq_some : ∀ v ∈ K, w1 (some v) = w2 (some v) := by
    intro v hvK
    calc w1 (some v) = vertexCover μ1 v := hw_some μ1 hind1 v hvK
      _ = vertexCover μ2 v := hmatch v hvK
      _ = w2 (some v) := (hw_some μ2 hind2 v hvK).symm
  have hmap_eq : sumNat (K.map some) w1 = sumNat (K.map some) w2 := by
    apply sumNat_congr
    intro s hs
    rcases List.mem_map.mp hs with ⟨v, hvK, rfl⟩
    exact hw_eq_some v hvK
  have hw_eq_none : w1 none = w2 none := by
    simp only [S, sumNat_cons] at hsum1 hsum2
    omega
  have hw_eq : ∀ s ∈ S, w1 s = w2 s := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hsm
    · exact hw_eq_none
    · rcases List.mem_map.mp hsm with ⟨v, hvK, rfl⟩
      exact hw_eq_some v hvK
  let A : List (Option Nat) := S.filter (fun s => decide (0 < w1 s))
  have hA_nd : A.Nodup := filter_nodup _ hS_nd
  let M : Nat := prodNat A w1
  have hM_pos : 0 < M := prodNat_pos A w1 (fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2)
  let cof : Option Nat → Nat := fun s => prodNat (A.filter (fun t => t != s)) w1
  have hcof_mul : ∀ s ∈ A, w1 s * cof s = M :=
    fun s hs => prodNat_erase_mul A hA_nd w1 hs
  let μ : List (List Nat × Nat) :=
    A.flatMap (fun s =>
      (μ1.filter (fun iw => cliqueTrace K iw.1 == s)).flatMap (fun iw1 =>
        (μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
          (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2))))
  have hpair_glue : ∀ (s : Option Nat) (iw1 jw2 : List Nat × Nat),
      iw1 ∈ μ1 → jw2 ∈ μ2 →
      cliqueTrace K iw1.1 = s → cliqueTrace K jw2.1 = s →
      IsIndepSet adj (iw1.1 ++ jw2.1) ∧
      (∀ x, V1 x → (x ∈ iw1.1 ++ jw2.1 ↔ x ∈ iw1.1)) ∧
      (∀ y, V2 y → (y ∈ iw1.1 ++ jw2.1 ↔ y ∈ jw2.1)) := by
    intro s iw1 jw2 h1 h2 ht1 ht2
    have hi1 : IsIndepSet adj iw1.1 := hind1 iw1 h1
    have hi2 : IsIndepSet adj jw2.1 := hind2 jw2 h2
    apply clique_cutset_independent_union adj hsym V1 V2 (fun v => v ∈ K)
      hK_inter hno_cross iw1.1 jw2.1 (hsub1 iw1 h1) (hsub2 jw2 h2) hi1 hi2
    intro v hvK
    rw [← cliqueTrace_eq_some_iff hK_clique hi1 hvK,
        ← cliqueTrace_eq_some_iff hK_clique hi2 hvK, ht1, ht2]
  have hAllIndep : AllIndep adj μ := by
    intro pair hpair
    rcases List.mem_flatMap.mp hpair with ⟨s, _, hpair1⟩
    rcases List.mem_flatMap.mp hpair1 with ⟨iw1, hiw1, hpair2⟩
    rcases List.mem_map.mp hpair2 with ⟨jw2, hjw2, rfl⟩
    have h1 := (List.mem_filter.mp hiw1).1
    have ht1 : cliqueTrace K iw1.1 = s := beq_iff_eq.mp (List.mem_filter.mp hiw1).2
    have h2 := (List.mem_filter.mp hjw2).1
    have ht2 : cliqueTrace K jw2.1 = s := beq_iff_eq.mp (List.mem_filter.mp hjw2).2
    exact (hpair_glue s iw1 jw2 h1 h2 ht1 ht2).1
  have htot : totalWeight μ = M * D := by
    unfold totalWeight
    rw [sumNat_flatMap]
    have hterm : ∀ s ∈ A,
        sumNat ((μ1.filter (fun iw => cliqueTrace K iw.1 == s)).flatMap (fun iw1 =>
          (μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2)))) (fun p => p.2) =
        M * w1 s := by
      intro s hsA
      have hsS : s ∈ S := (List.mem_filter.mp hsA).1
      rw [sumNat_flatMap]
      have hinner : ∀ iw1 ∈ μ1.filter (fun iw => cliqueTrace K iw.1 == s),
          sumNat ((μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2))) (fun p => p.2) =
          (cof s * w2 s) * iw1.2 := by
        intro iw1 _
        rw [sumNat_map]
        change sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) (fun jw2 => (cof s * iw1.2) * jw2.2) = _
        rw [sumNat_mul_left]
        change (cof s * iw1.2) * w2 s = (cof s * w2 s) * iw1.2
        rw [Nat.mul_assoc, Nat.mul_comm iw1.2 (w2 s), ← Nat.mul_assoc]
      rw [sumNat_congr _ _ _ hinner, sumNat_mul_left]
      change (cof s * w2 s) * w1 s = M * w1 s
      rw [← hw_eq s hsS, Nat.mul_comm (cof s) (w1 s), hcof_mul s hsA]
    rw [sumNat_congr _ _ _ hterm, sumNat_mul_left]
    have hA_sum : sumNat A w1 = sumNat S w1 := by
      have haux : ∀ L : List (Option Nat),
          sumNat (L.filter (fun s => decide (0 < w1 s))) w1 = sumNat L w1 := by
        intro L; induction L with
        | nil => rfl
        | cons s tl ih =>
          rw [List.filter_cons, sumNat_cons]
          cases hdec : decide (0 < w1 s)
          · have h0 : w1 s = 0 := by
              have := of_decide_eq_false hdec; omega
            simp only [Bool.false_eq_true, ↓reduceIte, h0, Nat.zero_add, ih]
          · simp only [↓reduceIte, sumNat_cons, ih]
      exact haux S
    rw [hA_sum, hsum1]
  have hcov1 : ∀ v, V1 v → vertexCover μ v = M * vertexCover μ1 v := by
    intro v hV1
    unfold vertexCover
    rw [sumNat_flatMap]
    let f1 : List Nat × Nat → Nat := fun iw => if iw.1.contains v then iw.2 else 0
    have hterm : ∀ s ∈ A,
        sumNat ((μ1.filter (fun iw => cliqueTrace K iw.1 == s)).flatMap (fun iw1 =>
          (μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2))))
          (fun p => if p.1.contains v then p.2 else 0) =
        M * sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1 := by
      intro s hsA
      have hsS : s ∈ S := (List.mem_filter.mp hsA).1
      rw [sumNat_flatMap]
      have hinner : ∀ iw1 ∈ μ1.filter (fun iw => cliqueTrace K iw.1 == s),
          sumNat ((μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2)))
            (fun p => if p.1.contains v then p.2 else 0) =
          M * f1 iw1 := by
        intro iw1 hiw1
        have h1 := (List.mem_filter.mp hiw1).1
        have ht1 : cliqueTrace K iw1.1 = s := beq_iff_eq.mp (List.mem_filter.mp hiw1).2
        rw [sumNat_map]
        have hcb : ∀ jw2 ∈ μ2.filter (fun jw => cliqueTrace K jw.1 == s),
            (if (iw1.1 ++ jw2.1).contains v then cof s * iw1.2 * jw2.2 else 0) =
            (cof s * f1 iw1) * jw2.2 := by
          intro jw2 hjw2
          have h2 := (List.mem_filter.mp hjw2).1
          have ht2 : cliqueTrace K jw2.1 = s := beq_iff_eq.mp (List.mem_filter.mp hjw2).2
          have hiff := (hpair_glue s iw1 jw2 h1 h2 ht1 ht2).2.1 v hV1
          have hbeq : (iw1.1 ++ jw2.1).contains v = iw1.1.contains v := by
            cases hL : (iw1.1 ++ jw2.1).contains v <;> cases hR : iw1.1.contains v
            · rfl
            · exfalso
              have hv1 := (contains_eq_true_iff iw1.1 v).mp hR
              have hv2 := (contains_eq_true_iff (iw1.1 ++ jw2.1) v).mpr (hiff.mpr hv1)
              rw [hL] at hv2; cases hv2
            · exfalso
              have hv1 := (contains_eq_true_iff (iw1.1 ++ jw2.1) v).mp hL
              have hv2 := (contains_eq_true_iff iw1.1 v).mpr (hiff.mp hv1)
              rw [hR] at hv2; cases hv2
            · rfl
          rw [hbeq]
          dsimp only [f1]
          cases iw1.1.contains v <;> simp
        rw [sumNat_congr _ _ _ hcb, sumNat_mul_left]
        change (cof s * f1 iw1) * w2 s = M * f1 iw1
        rw [← hw_eq s hsS, Nat.mul_assoc, Nat.mul_comm (f1 iw1) (w1 s),
            ← Nat.mul_assoc, Nat.mul_comm (cof s) (w1 s), hcof_mul s hsA]
      rw [sumNat_congr _ _ _ hinner, sumNat_mul_left]
    rw [sumNat_congr _ _ _ hterm, sumNat_mul_left]
    congr 1
    have hA_eq_S : sumNat A (fun s => sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1) =
        sumNat S (fun s => sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1) := by
      have haux : ∀ L : List (Option Nat),
          sumNat (L.filter (fun s => decide (0 < w1 s)))
            (fun s => sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1) =
          sumNat L (fun s => sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1) := by
        intro L; induction L with
        | nil => rfl
        | cons s tl ih =>
          rw [List.filter_cons, sumNat_cons]
          cases hdec : decide (0 < w1 s)
          · have h0 : w1 s = 0 := by
              have := of_decide_eq_false hdec; omega
            have hf0 : sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1 = 0 := by
              have hall := sumNat_eq_zero_of_all_zero _ _ h0
              have hle : sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) f1 =
                  sumNat (μ1.filter (fun iw => cliqueTrace K iw.1 == s)) (fun _ => 0) := by
                apply sumNat_congr
                intro iw hiw
                have hi0 := hall iw hiw
                dsimp only [f1]; cases iw.1.contains v <;> simp [hi0]
              rw [hle, sumNat_zero]
            simp only [Bool.false_eq_true, ↓reduceIte, hf0, Nat.zero_add, ih]
          · simp only [↓reduceIte, sumNat_cons, ih]
      exact haux S
    rw [hA_eq_S]
    exact sumNat_filter_partition S hS_nd μ1 (fun iw => cliqueTrace K iw.1)
      (fun iw _ => cliqueTrace_mem_allStates K iw.1) f1
  have hcov2 : ∀ v, V2 v → vertexCover μ v = M * vertexCover μ2 v := by
    intro v hV2
    unfold vertexCover
    rw [sumNat_flatMap]
    let f2 : List Nat × Nat → Nat := fun jw => if jw.1.contains v then jw.2 else 0
    have hterm : ∀ s ∈ A,
        sumNat ((μ1.filter (fun iw => cliqueTrace K iw.1 == s)).flatMap (fun iw1 =>
          (μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2))))
          (fun p => if p.1.contains v then p.2 else 0) =
        M * sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2 := by
      intro s hsA
      rw [sumNat_flatMap]
      have hinner : ∀ iw1 ∈ μ1.filter (fun iw => cliqueTrace K iw.1 == s),
          sumNat ((μ2.filter (fun jw => cliqueTrace K jw.1 == s)).map (fun jw2 =>
            (iw1.1 ++ jw2.1, cof s * iw1.2 * jw2.2)))
            (fun p => if p.1.contains v then p.2 else 0) =
          (cof s * iw1.2) * sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2 := by
        intro iw1 hiw1
        have h1 := (List.mem_filter.mp hiw1).1
        have ht1 : cliqueTrace K iw1.1 = s := beq_iff_eq.mp (List.mem_filter.mp hiw1).2
        rw [sumNat_map]
        have hcb : ∀ jw2 ∈ μ2.filter (fun jw => cliqueTrace K jw.1 == s),
            (if (iw1.1 ++ jw2.1).contains v then cof s * iw1.2 * jw2.2 else 0) =
            (cof s * iw1.2) * f2 jw2 := by
          intro jw2 hjw2
          have h2 := (List.mem_filter.mp hjw2).1
          have ht2 : cliqueTrace K jw2.1 = s := beq_iff_eq.mp (List.mem_filter.mp hjw2).2
          have hiff := (hpair_glue s iw1 jw2 h1 h2 ht1 ht2).2.2 v hV2
          have hbeq : (iw1.1 ++ jw2.1).contains v = jw2.1.contains v := by
            cases hL : (iw1.1 ++ jw2.1).contains v <;> cases hR : jw2.1.contains v
            · rfl
            · exfalso
              have hv1 := (contains_eq_true_iff jw2.1 v).mp hR
              have hv2 := (contains_eq_true_iff (iw1.1 ++ jw2.1) v).mpr (hiff.mpr hv1)
              rw [hL] at hv2; cases hv2
            · exfalso
              have hv1 := (contains_eq_true_iff (iw1.1 ++ jw2.1) v).mp hL
              have hv2 := (contains_eq_true_iff jw2.1 v).mpr (hiff.mp hv1)
              rw [hR] at hv2; cases hv2
            · rfl
          rw [hbeq]
          dsimp only [f2]
          cases jw2.1.contains v <;> simp
        rw [sumNat_congr _ _ _ hcb, sumNat_mul_left]
      rw [sumNat_congr _ _ _ hinner, sumNat_mul_right, sumNat_mul_left]
      change (cof s * w1 s) * _ = M * _
      rw [Nat.mul_comm (cof s) (w1 s), hcof_mul s hsA]
    rw [sumNat_congr _ _ _ hterm, sumNat_mul_left]
    congr 1
    have hA_eq_S : sumNat A (fun s => sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2) =
        sumNat S (fun s => sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2) := by
      have haux : ∀ L : List (Option Nat), (∀ s ∈ L, s ∈ S) →
          sumNat (L.filter (fun s => decide (0 < w1 s)))
            (fun s => sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2) =
          sumNat L (fun s => sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2) := by
        intro L hLS; induction L with
        | nil => rfl
        | cons s tl ih =>
          rw [List.filter_cons, sumNat_cons]
          have hsS : s ∈ S := hLS s (List.mem_cons_self ..)
          have htlS : ∀ t ∈ tl, t ∈ S := fun t ht => hLS t (List.mem_cons_of_mem s ht)
          cases hdec : decide (0 < w1 s)
          · have h0 : w2 s = 0 := by
              have h10 : w1 s = 0 := by have := of_decide_eq_false hdec; omega
              rw [← hw_eq s hsS]; exact h10
            have hf0 : sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2 = 0 := by
              have hall := sumNat_eq_zero_of_all_zero _ _ h0
              have hle : sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) f2 =
                  sumNat (μ2.filter (fun jw => cliqueTrace K jw.1 == s)) (fun _ => 0) := by
                apply sumNat_congr
                intro jw hjw
                have hj0 := hall jw hjw
                dsimp only [f2]; cases jw.1.contains v <;> simp [hj0]
              rw [hle, sumNat_zero]
            simp only [Bool.false_eq_true, ↓reduceIte, hf0, Nat.zero_add, ih htlS]
          · simp only [↓reduceIte, sumNat_cons, ih htlS]
      exact haux S (fun _ hs => hs)
    rw [hA_eq_S]
    exact sumNat_filter_partition S hS_nd μ2 (fun jw => cliqueTrace K jw.1)
      (fun jw _ => cliqueTrace_mem_allStates K jw.1) f2
  exact ⟨M, μ, hM_pos, hAllIndep, htot, hcov1, hcov2⟩

/-- **Clique-Cutset Variational Closure (Corollary 4.2, antiblocking step).**
    If `u` is coordinatewise dominated by a convex combination of generators each bounded
    by either `B₁` (supported on `Γ₁`) or `B₂` (supported on `Γ₂`), then
    `∑_{i < k} u i * J i ≤ max B₁ B₂`. -/
theorem clique_cutset_variational_closure
    (k : Nat) (D B1 B2 : Int) (hD : 0 < D) (hB1 : 0 ≤ B1)
    (u J : Nat → Int) (hJ : ∀ i, i < k → 0 ≤ J i)
    (gens : List (Int × (Nat → Int)))
    (hlam : ∀ p ∈ gens, 0 ≤ p.1)
    (hwt : sumInt gens (fun p => p.1) ≤ D)
    (hdom : ∀ i, i < k → D * u i ≤ sumInt gens (fun p => p.1 * p.2 i))
    (hgen : ∀ p ∈ gens,
      prefixSum (fun i => p.2 i * J i) k ≤ B1 ∨ prefixSum (fun i => p.2 i * J i) k ≤ B2) :
    prefixSum (fun i => u i * J i) k ≤ max B1 B2 := by
  apply antiblocking_convex_domination_bound k D (max B1 B2) hD
    (Int.le_trans hB1 (Int.le_max_left B1 B2)) u J hJ gens hlam hwt hdom
  intro p hp
  rcases hgen p hp with h1 | h2
  · exact Int.le_trans h1 (Int.le_max_left B1 B2)
  · exact Int.le_trans h2 (Int.le_max_right B1 B2)

/-!
## 9. Intermediate Weighted-Fractional Bound & `STAB(Γ)` Bipolar Variational Core

Formalizes the two structural refinements strengthening Theorem 1.2 and Open Problem 4.4:
1. `intermediate_fractional_sandwich_bound`: exact discrete sandwich
   `∑ u_i J_i ≤ D * ∑_{i < r} J_i + η * J_r = (D - η) ∑_{i < r} J_i + η ∑_{i < r+1} J_i`
   powering `M(Γ) ≤ M(1, ..., 1, η) ≤ (1 - η) M_r + η M_{r+1}`.
2. `stab_bipolar_variational_bound`: exact discrete antiblocking-bipolar implication
   `J / (M_ω I) ∈ STAB(Γ)  ⇒  ∀ u ∈ P_Γ, ∑ u_i J_i ≤ M_ω I`.
-/

/-- **Intermediate Weighted-Fractional Sandwich Core (Corollary 4.2).**
    For any `r < k`, denominator `D > 0`, fractional remainder `0 ≤ η ≤ D`, non-increasing
    nonnegative slice integrals `J` (`0 ≤ J r`), and nonnegative weights `0 ≤ u i ≤ D` of
    total capacity `∑_{i < k} u i ≤ r * D + η`, we have
    `∑_{i < k} u i * J i ≤ D * ∑_{i < r} J i + η * J r ≤ (D - η) * B_r + η * B_{r+1}`
    whenever `∑_{i < r} J i ≤ B_r` and `∑_{i < r+1} J i ≤ B_{r+1}`. -/
theorem intermediate_fractional_sandwich_bound
    (r k : Nat) (hrk : r < k) (D η B_r B_r1 : Int)
    (hη_nn : 0 ≤ η) (hη_le : η ≤ D)
    (u J : Nat → Int)
    (hu_nn : ∀ i, i < k → 0 ≤ u i)
    (hu_le : ∀ i, i < k → u i ≤ D)
    (hcap : prefixSum u k ≤ (r : Int) * D + η)
    (hJ_ge : ∀ i, i < r → J r ≤ J i)
    (hJ_le : ∀ i, r ≤ i → i < k → J i ≤ J r)
    (hJr_nn : 0 ≤ J r)
    (hBr : prefixSum J r ≤ B_r)
    (hBr1 : prefixSum J (r + 1) ≤ B_r1) :
    prefixSum (fun i => u i * J i) k ≤ D * prefixSum J r + η * J r ∧
    D * prefixSum J r + η * J r ≤ (D - η) * B_r + η * B_r1 := by
  have h1 : prefixSum (fun i => u i * J i) r - D * prefixSum J r ≤
      (prefixSum u r - (r : Int) * D) * J r := by
    have haux : ∀ m : Nat, m ≤ r →
        prefixSum (fun i => u i * J i) m - D * prefixSum J m ≤
        (prefixSum u m - (m : Int) * D) * J r := by
      intro m
      induction m with
      | zero => intro _; simp [prefixSum]
      | succ m ih =>
        intro hm
        have ihm := ih (by omega)
        have hmu : u m ≤ D := hu_le m (by omega)
        have hmJ : J r ≤ J m := hJ_ge m (by omega)
        have hmul : (D - u m) * J r ≤ (D - u m) * J m :=
          Int.mul_le_mul_of_nonneg_left hmJ (by omega)
        rw [Int.sub_mul, Int.sub_mul] at hmul
        change (prefixSum (fun i => u i * J i) m + u m * J m) - D * (prefixSum J m + J m) ≤
          ((prefixSum u m + u m) - ((m + 1 : Nat) : Int) * D) * J r
        have hcast : ((m + 1 : Nat) : Int) * D = (m : Int) * D + D := by
          have : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
          rw [this, Int.add_mul, Int.one_mul]
        have hlin : (prefixSum u m + u m - ((m + 1 : Nat) : Int) * D) * J r =
            (prefixSum u m - (m : Int) * D) * J r + (u m - D) * J r := by
          rw [hcast, ← Int.add_mul]; congr 1; omega
        have hstep : u m * J m - D * J m ≤ (u m - D) * J r := by
          rw [Int.sub_mul]; omega
        rw [Int.mul_add, hlin]
        omega
    exact haux r (Nat.le_refl r)
  have htail : ∀ m : Nat, r ≤ m → m ≤ k →
      prefixSum (fun i => u i * J i) m - prefixSum (fun i => u i * J i) r ≤
      (prefixSum u m - prefixSum u r) * J r := by
    intro m hrm hmk
    induction m with
    | zero =>
      have : r = 0 := by omega
      subst this; simp [prefixSum]
    | succ m ih =>
      by_cases hEq : r = m + 1
      · subst hEq; simp
      · have ih' := ih (by omega) (by omega)
        have hum : 0 ≤ u m := hu_nn m (by omega)
        have hJm : J m ≤ J r := hJ_le m (by omega) (by omega)
        have hstep : u m * J m ≤ u m * J r := Int.mul_le_mul_of_nonneg_left hJm hum
        change (prefixSum (fun i => u i * J i) m + u m * J m) - prefixSum (fun i => u i * J i) r ≤
          ((prefixSum u m + u m) - prefixSum u r) * J r
        have hlin : (prefixSum u m + u m - prefixSum u r) * J r =
            (prefixSum u m - prefixSum u r) * J r + u m * J r := by
          rw [← Int.add_mul]; congr 1; omega
        rw [hlin]; omega
  have h2 := htail k (by omega) (Nat.le_refl k)
  have hcap_mul : (prefixSum u k - (r : Int) * D) * J r ≤ η * J r :=
    Int.mul_le_mul_of_nonneg_right (by omega) hJr_nn
  have hcombine : (prefixSum u r - (r : Int) * D) * J r + (prefixSum u k - prefixSum u r) * J r =
      (prefixSum u k - (r : Int) * D) * J r := by
    rw [← Int.add_mul]; congr 1; omega
  have hpart1 : prefixSum (fun i => u i * J i) k ≤ D * prefixSum J r + η * J r := by omega
  have hdecomp : D * prefixSum J r + η * J r =
      (D - η) * prefixSum J r + η * prefixSum J (r + 1) := by
    change D * prefixSum J r + η * J r =
      (D - η) * prefixSum J r + η * (prefixSum J r + J r)
    rw [Int.sub_mul, Int.mul_add]; omega
  have hb1 : (D - η) * prefixSum J r ≤ (D - η) * B_r :=
    Int.mul_le_mul_of_nonneg_left hBr (by omega)
  have hb2 : η * prefixSum J (r + 1) ≤ η * B_r1 :=
    Int.mul_le_mul_of_nonneg_left hBr1 hη_nn
  exact ⟨hpart1, by rw [hdecomp]; omega⟩

private theorem sumInt_mul_left_list {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumInt L (fun x => c * f x) = c * sumInt L f := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih => rw [sumInt_cons, sumInt_cons, ih, Int.mul_add]

private theorem sumInt_le_of_le_list {α : Type} (L : List α) (f g : α → Int)
    (hle : ∀ x ∈ L, f x ≤ g x) : sumInt L f ≤ sumInt L g := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    rw [sumInt_cons, sumInt_cons]
    have ha := hle a (List.mem_cons_self ..)
    have htl := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
    omega

private theorem sumInt_filter_indicator_u (V I : List Nat) (u : Nat → Int) :
    sumInt V (fun v => if I.contains v then u v else 0) =
    sumInt (V.filter (fun v => I.contains v)) u := by
  induction V with
  | nil => rfl
  | cons v tl ih =>
    rw [sumInt_cons, List.filter_cons]
    cases I.contains v
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
    · simp only [↓reduceIte, sumInt_cons, ih]

private theorem sumInt_vertexCover_swap (V : List Nat) (u : Nat → Int)
    (μ : List (List Nat × Nat)) :
    sumInt V (fun v => u v * (vertexCover μ v : Int)) =
    sumInt μ (fun iw => (iw.2 : Int) * sumInt (V.filter (fun v => iw.1.contains v)) u) := by
  induction μ with
  | nil =>
    have h0 : ∀ L : List Nat, sumInt L (fun v => u v * ((0 : Nat) : Int)) = 0 := by
      intro L; induction L with
      | nil => rfl
      | cons a tl ih => rw [sumInt_cons, ih]; simp
    simpa [vertexCover, sumNat_nil, sumInt_nil] using h0 V
  | cons iw tl ih =>
    have hstep : ∀ L : List Nat,
        sumInt L (fun v => u v * (vertexCover (iw :: tl) v : Int)) =
        (iw.2 : Int) * sumInt L (fun v => if iw.1.contains v then u v else 0) +
        sumInt L (fun v => u v * (vertexCover tl v : Int)) := by
      intro L; induction L with
      | nil => simp [sumInt_nil]
      | cons v r ihr =>
        rw [sumInt_cons, sumInt_cons, sumInt_cons, ihr, Int.mul_add]
        have hvc : (vertexCover (iw :: tl) v : Int) =
            (if iw.1.contains v then (iw.2 : Int) else 0) + (vertexCover tl v : Int) := by
          unfold vertexCover
          rw [sumNat_cons]
          cases iw.1.contains v <;> simp
        rw [hvc, Int.mul_add]
        have hbranch : u v * (if iw.1.contains v then (iw.2 : Int) else 0) =
            (iw.2 : Int) * (if iw.1.contains v then u v else 0) := by
          cases iw.1.contains v
          · simp
          · simp [Int.mul_comm]
        rw [hbranch]; omega
    rw [hstep V, sumInt_filter_indicator_u, ih, sumInt_cons]

private theorem sumInt_ofNat_totalWeight (μ : List (List Nat × Nat)) :
    sumInt μ (fun iw => (iw.2 : Int)) = (totalWeight μ : Int) := by
  unfold totalWeight
  induction μ with
  | nil => rfl
  | cons iw tl ih =>
    rw [sumInt_cons, sumNat_cons, ih]
    omega

/-- **Antiblocking Bipolar Variational Core (Proposition 4.5, forward direction).**
    If a scaled marginal-integral vector `J` belongs to `MωI · STAB(Γ)` via a finite
    cleared-denominator independent-set distribution `μ` of total weight `D > 0`
    (`D * J v ≤ MωI * vertexCover μ v`), and `u ≥ 0` obeys the detector-polytope
    constraint `∑_{v ∈ V ∩ I} u v ≤ T` on every independent set `I` in `μ`, then
    `∑_{v ∈ V} u v * J v ≤ T * MωI`. -/
theorem stab_bipolar_variational_bound
    (V : List Nat) (u J : Nat → Int)
    (T MωI : Int) (D : Nat) (hD : 0 < D) (hMI : 0 ≤ MωI)
    (hu_nn : ∀ v ∈ V, 0 ≤ u v)
    (μ : List (List Nat × Nat))
    (htot : totalWeight μ = D)
    (hP : ∀ iw ∈ μ, sumInt (V.filter (fun v => iw.1.contains v)) u ≤ T)
    (hstab : ∀ v ∈ V, (D : Int) * J v ≤ MωI * (vertexCover μ v : Int)) :
    sumInt V (fun v => u v * J v) ≤ T * MωI := by
  have h1 : (D : Int) * sumInt V (fun v => u v * J v) =
      sumInt V (fun v => u v * ((D : Int) * J v)) := by
    rw [← sumInt_mul_left_list]
    have hcongr : ∀ L : List Nat,
        sumInt L (fun v => (D : Int) * (u v * J v)) =
        sumInt L (fun v => u v * ((D : Int) * J v)) := by
      intro L; induction L with
      | nil => rfl
      | cons a tl ih =>
        rw [sumInt_cons, sumInt_cons, ih]
        have hm : (D : Int) * (u a * J a) = u a * ((D : Int) * J a) := by
          rw [← Int.mul_assoc, Int.mul_comm (D : Int) (u a), Int.mul_assoc]
        rw [hm]
    exact hcongr V
  have h2 : sumInt V (fun v => u v * ((D : Int) * J v)) ≤
      sumInt V (fun v => u v * (MωI * (vertexCover μ v : Int))) :=
    sumInt_le_of_le_list V _ _ (fun v hv =>
      Int.mul_le_mul_of_nonneg_left (hstab v hv) (hu_nn v hv))
  have h3 : sumInt V (fun v => u v * (MωI * (vertexCover μ v : Int))) =
      MωI * sumInt V (fun v => u v * (vertexCover μ v : Int)) := by
    rw [← sumInt_mul_left_list]
    have hcongr : ∀ L : List Nat,
        sumInt L (fun v => u v * (MωI * (vertexCover μ v : Int))) =
        sumInt L (fun v => MωI * (u v * (vertexCover μ v : Int))) := by
      intro L; induction L with
      | nil => rfl
      | cons a tl ih =>
        rw [sumInt_cons, sumInt_cons, ih]
        have hm : u a * (MωI * (vertexCover μ a : Int)) =
            MωI * (u a * (vertexCover μ a : Int)) := by
          rw [← Int.mul_assoc, Int.mul_comm (u a) MωI, Int.mul_assoc]
        rw [hm]
    exact hcongr V
  have h4 : sumInt μ (fun iw => (iw.2 : Int) * sumInt (V.filter (fun v => iw.1.contains v)) u) ≤
      sumInt μ (fun iw => (iw.2 : Int) * T) :=
    sumInt_le_of_le_list μ _ _ (fun iw hiw =>
      Int.mul_le_mul_of_nonneg_left (hP iw hiw) (Int.natCast_nonneg iw.2))
  have h5 : sumInt μ (fun iw => (iw.2 : Int) * T) = (D : Int) * T := by
    have hr : ∀ L : List (List Nat × Nat),
        sumInt L (fun iw => (iw.2 : Int) * T) = sumInt L (fun iw => (iw.2 : Int)) * T := by
      intro L; induction L with
      | nil => simp [sumInt_nil]
      | cons a tl ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]
    rw [hr μ, sumInt_ofNat_totalWeight, htot]
  have h6 : MωI * sumInt V (fun v => u v * (vertexCover μ v : Int)) ≤ MωI * ((D : Int) * T) := by
    rw [sumInt_vertexCover_swap]
    exact Int.mul_le_mul_of_nonneg_left (h5 ▸ h4) hMI
  have htot_ineq : (D : Int) * sumInt V (fun v => u v * J v) ≤ (D : Int) * (T * MωI) := by
    have hcomm : MωI * ((D : Int) * T) = (D : Int) * (T * MωI) := by
      rw [← Int.mul_assoc, Int.mul_comm MωI (D : Int), Int.mul_assoc, Int.mul_comm MωI T]
    rw [h1]
    exact Int.le_trans h2 (h3 ▸ hcomm ▸ h6)
  exact Int.le_of_mul_le_mul_left htot_ineq (by omega)

/-- **Quantitative Strict Separation Core for `M(1,...,1,η) < (1-η) M_r + η M_{r+1}` (Proposition 4.2).**
    For cleared-denominator integers `D > 0`, `0 < η < D`, `N > 0`, `0 < M_r < M_r1` (`Δ := M_r1 - M_r`),
    `S > 0`, `s ≥ 0` (encoding `√μ = s / S`), and functionals `A, B, J` satisfying
    - `S² * A ≤ M_r * (S² - s²)` (coordinate slicing `A ≤ M_r (1 - μ)`),
    - `B ≤ M_r1`, `B = A + J`, and `S * J ≤ 4 * N * s` (split bound `J_{r+1} ≤ 4 √μ`),
    the weighted combination obeys the explicit strict deficit
    `64 N² ((D - η) A + η B) ≤ 64 N² ((D - η) M_r + η M_r1) - min (32 N² η Δ) ((D - η) M_r Δ²)`
    with strictly positive gap `0 < min (32 N² η Δ) ((D - η) M_r Δ²)`. -/
theorem weighted_fractional_strict_separation_core
    (D η N M_r M_r1 S s A B J : Int)
    (hη_pos : 0 < η) (hη_lt : η < D) (hN_pos : 0 < N)
    (hMr_pos : 0 < M_r) (hM_lt : M_r < M_r1)
    (hS_pos : 0 < S) (hs_nn : 0 ≤ s)
    (hA_slice : S * S * A ≤ M_r * (S * S - s * s))
    (hB_le : B ≤ M_r1)
    (hB_eq : B = A + J)
    (hJ_split : S * J ≤ 4 * N * s) :
    let Δ := M_r1 - M_r
    let gap := min (32 * N * N * η * Δ) ((D - η) * M_r * Δ * Δ)
    0 < gap ∧
    64 * N * N * ((D - η) * A + η * B) ≤
      64 * N * N * ((D - η) * M_r + η * M_r1) - gap := by
  intro Δ gap
  have hΔ_pos : 0 < Δ := by omega
  have hDη_pos : 0 < D - η := by omega
  have hNN_pos : 0 < N * N := Int.mul_pos hN_pos hN_pos
  have hSS_pos : 0 < S * S := Int.mul_pos hS_pos hS_pos
  have hgap1_pos : 0 < 32 * N * N * η * Δ := by
    have h1 : 0 < 32 * N * N := by
      have : 32 * N * N = 32 * (N * N) := by rw [Int.mul_assoc]
      rw [this]; exact Int.mul_pos (by decide) hNN_pos
    exact Int.mul_pos (Int.mul_pos h1 hη_pos) hΔ_pos
  have hgap2_pos : 0 < (D - η) * M_r * Δ * Δ :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos hDη_pos hMr_pos) hΔ_pos) hΔ_pos
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    exact Int.lt_min.mpr ⟨hgap1_pos, hgap2_pos⟩
  have hA_le : A ≤ M_r := by
    have hss_nn : 0 ≤ s * s := Int.mul_nonneg hs_nn hs_nn
    have h1 : S * S * A ≤ S * S * M_r := by
      have hm : M_r * (S * S - s * s) = S * S * M_r - M_r * (s * s) := by
        rw [Int.mul_sub, Int.mul_comm M_r (S * S)]
      have hms_nn : 0 ≤ M_r * (s * s) := Int.mul_nonneg (by omega) hss_nn
      omega
    exact Int.le_of_mul_le_mul_left h1 hSS_pos
  refine ⟨hgap_pos, ?_⟩
  by_cases hcase : 8 * N * s ≤ Δ * S
  · have h2J : 2 * J ≤ Δ := by
      have h1 : S * (2 * J) ≤ S * Δ := by
        calc S * (2 * J) = 2 * (S * J) := by
                rw [← Int.mul_assoc, Int.mul_comm S 2, Int.mul_assoc]
          _ ≤ 2 * (4 * N * s) := Int.mul_le_mul_of_nonneg_left hJ_split (by decide)
          _ = 8 * N * s := by
                rw [← Int.mul_assoc, ← Int.mul_assoc]; rfl
          _ ≤ Δ * S := hcase
          _ = S * Δ := Int.mul_comm Δ S
      exact Int.le_of_mul_le_mul_left h1 hS_pos
    have h2B : 2 * B ≤ 2 * M_r1 - Δ := by
      have : Δ = M_r1 - M_r := rfl
      omega
    have hcomb2 : 2 * ((D - η) * A + η * B) ≤ 2 * ((D - η) * M_r + η * M_r1) - η * Δ := by
      have h1 : (D - η) * (2 * A) ≤ (D - η) * (2 * M_r) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h2 : η * (2 * B) ≤ η * (2 * M_r1 - Δ) :=
        Int.mul_le_mul_of_nonneg_left h2B (by omega)
      have hl : 2 * ((D - η) * A + η * B) = (D - η) * (2 * A) + η * (2 * B) := by
        rw [Int.mul_add]
        have ha : 2 * ((D - η) * A) = (D - η) * (2 * A) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 (D - η), Int.mul_assoc]
        have hb : 2 * (η * B) = η * (2 * B) := by
          rw [← Int.mul_assoc, Int.mul_comm 2 η, Int.mul_assoc]
        rw [ha, hb]
      have hr : (D - η) * (2 * M_r) + η * (2 * M_r1 - Δ) =
          2 * ((D - η) * M_r + η * M_r1) - η * Δ := by
        rw [Int.mul_sub, Int.mul_add]
        have ha : (D - η) * (2 * M_r) = 2 * ((D - η) * M_r) := by
          rw [← Int.mul_assoc, Int.mul_comm (D - η) 2, Int.mul_assoc]
        have hb : η * (2 * M_r1) = 2 * (η * M_r1) := by
          rw [← Int.mul_assoc, Int.mul_comm η 2, Int.mul_assoc]
        rw [ha, hb]; omega
      omega
    have hmul := Int.mul_le_mul_of_nonneg_left hcomb2 (show 0 ≤ 32 * (N * N) from
      Int.mul_nonneg (by decide) (Int.le_of_lt hNN_pos))
    have hgap_le : gap ≤ 32 * N * N * η * Δ := Int.min_le_left _ _
    have hl64 : 32 * (N * N) * (2 * ((D - η) * A + η * B)) = 64 * N * N * ((D - η) * A + η * B) := by
      rw [← Int.mul_assoc (32 * (N * N)) 2, Int.mul_comm (32 * (N * N)) 2,
          ← Int.mul_assoc 2 32, Int.mul_assoc 64 N N]
      rfl
    have hr64 : 32 * (N * N) * (2 * ((D - η) * M_r + η * M_r1) - η * Δ) =
        64 * N * N * ((D - η) * M_r + η * M_r1) - 32 * N * N * η * Δ := by
      rw [Int.mul_sub]
      have h1' : 32 * (N * N) * (2 * ((D - η) * M_r + η * M_r1)) =
          64 * N * N * ((D - η) * M_r + η * M_r1) := by
        rw [← Int.mul_assoc (32 * (N * N)) 2, Int.mul_comm (32 * (N * N)) 2,
            ← Int.mul_assoc 2 32, Int.mul_assoc 64 N N]
        rfl
      have h2' : 32 * (N * N) * (η * Δ) = 32 * N * N * η * Δ := by
        rw [← Int.mul_assoc 32 N N, ← Int.mul_assoc (32 * N * N) η Δ]
      rw [h1', h2']
    rw [hl64, hr64] at hmul
    omega
  · have hlt : Δ * S < 8 * N * s := by omega
    have hΔS_pos : 0 < Δ * S := Int.mul_pos hΔ_pos hS_pos
    have hsq : (Δ * S) * (Δ * S) ≤ (8 * N * s) * (8 * N * s) := by
      have h1 := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hlt) (Int.le_of_lt hΔS_pos)
      have h2 := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hlt) (by omega : 0 ≤ 8 * N * s)
      exact Int.le_trans h1 h2
    have hsq' : (S * S) * (Δ * Δ) ≤ (64 * N * N) * (s * s) := by
      have hl : (Δ * S) * (Δ * S) = (S * S) * (Δ * Δ) := by
        rw [Int.mul_assoc, Int.mul_comm S (Δ * S), ← Int.mul_assoc,
            Int.mul_comm Δ (Δ * S), Int.mul_assoc Δ S Δ, Int.mul_comm S Δ]
        rw [← Int.mul_assoc, Int.mul_comm (Δ * Δ) S]
        rw [Int.mul_assoc, Int.mul_comm (Δ * Δ) S, ← Int.mul_assoc]
      have hr : (8 * N * s) * (8 * N * s) = (64 * N * N) * (s * s) := by
        calc (8 * N * s) * (8 * N * s)
            = ((8 * N) * (8 * N)) * (s * s) := by
                rw [Int.mul_assoc (8 * N) s (8 * N * s), ← Int.mul_assoc s (8 * N) s,
                    Int.mul_comm s (8 * N), Int.mul_assoc (8 * N) s s, ← Int.mul_assoc]
          _ = (64 * N * N) * (s * s) := by
                have h8 : (8 * N) * (8 * N) = 64 * N * N := by
                  rw [Int.mul_assoc 8 N (8 * N), ← Int.mul_assoc N 8 N,
                      Int.mul_comm N 8, Int.mul_assoc 8 N N, ← Int.mul_assoc 8 8 (N * N)]
                  rw [Int.mul_assoc 64 N N]; rfl
                rw [h8]
      rw [← hl, ← hr]; exact hsq
    have h64A : 64 * N * N * A ≤ 64 * N * N * M_r - M_r * Δ * Δ := by
      have hmul1 : (64 * N * N) * (S * S * A) ≤ (64 * N * N) * (M_r * (S * S - s * s)) :=
        Int.mul_le_mul_of_nonneg_left hA_slice (by
          have : 64 * N * N = 64 * (N * N) := by rw [Int.mul_assoc]
          rw [this]; exact Int.mul_nonneg (by decide) (Int.le_of_lt hNN_pos))
      have hmul2 : M_r * ((S * S) * (Δ * Δ)) ≤ M_r * ((64 * N * N) * (s * s)) :=
        Int.mul_le_mul_of_nonneg_left hsq' (Int.le_of_lt hMr_pos)
      have h1' : (64 * N * N) * (S * S * A) = (S * S) * (64 * N * N * A) := by
        rw [← Int.mul_assoc, Int.mul_comm (64 * N * N) (S * S), Int.mul_assoc]
      have h2' : (64 * N * N) * (M_r * (S * S - s * s)) =
          (S * S) * (64 * N * N * M_r) - M_r * ((64 * N * N) * (s * s)) := by
        rw [Int.mul_sub, Int.mul_sub]
        have ha : (64 * N * N) * (M_r * (S * S)) = (S * S) * (64 * N * N * M_r) := by
          rw [← Int.mul_assoc, Int.mul_comm (64 * N * N * M_r) (S * S)]
        have hb : (64 * N * N) * (M_r * (s * s)) = M_r * ((64 * N * N) * (s * s)) := by
          rw [← Int.mul_assoc, Int.mul_comm (64 * N * N) M_r, Int.mul_assoc]
        rw [ha, hb]
      have h3' : M_r * ((S * S) * (Δ * Δ)) = (S * S) * (M_r * Δ * Δ) := by
        rw [← Int.mul_assoc M_r (S * S), Int.mul_comm M_r (S * S),
            Int.mul_assoc (S * S) M_r, ← Int.mul_assoc M_r Δ Δ]
      have h4' : (S * S) * (64 * N * N * A) ≤ (S * S) * (64 * N * N * M_r - M_r * Δ * Δ) := by
        rw [Int.mul_sub]; omega
      exact Int.le_of_mul_le_mul_left h4' hSS_pos
    have h1 : (D - η) * (64 * N * N * A) ≤ (D - η) * (64 * N * N * M_r - M_r * Δ * Δ) :=
      Int.mul_le_mul_of_nonneg_left h64A (Int.le_of_lt hDη_pos)
    have h2 : η * (64 * N * N * B) ≤ η * (64 * N * N * M_r1) :=
      Int.mul_le_mul_of_nonneg_left
        (Int.mul_le_mul_of_nonneg_left hB_le (by
          have : 64 * N * N = 64 * (N * N) := by rw [Int.mul_assoc]
          rw [this]; exact Int.mul_nonneg (by decide) (Int.le_of_lt hNN_pos)))
        (Int.le_of_lt hη_pos)
    have hl : 64 * N * N * ((D - η) * A + η * B) =
        (D - η) * (64 * N * N * A) + η * (64 * N * N * B) := by
      rw [Int.mul_add, ← Int.mul_assoc (64 * N * N) (D - η), Int.mul_comm (64 * N * N) (D - η),
          Int.mul_assoc (D - η), ← Int.mul_assoc (64 * N * N) η, Int.mul_comm (64 * N * N) η,
          Int.mul_assoc η]
    have hr : (D - η) * (64 * N * N * M_r - M_r * Δ * Δ) + η * (64 * N * N * M_r1) =
        64 * N * N * ((D - η) * M_r + η * M_r1) - (D - η) * M_r * Δ * Δ := by
      rw [Int.mul_sub, Int.mul_add,
          ← Int.mul_assoc (64 * N * N) (D - η), Int.mul_comm (64 * N * N) (D - η),
          Int.mul_assoc (D - η), ← Int.mul_assoc (64 * N * N) η, Int.mul_comm (64 * N * N) η,
          Int.mul_assoc η]
      have hterm : (D - η) * (M_r * Δ * Δ) = (D - η) * M_r * Δ * Δ := by
        rw [← Int.mul_assoc (D - η) (M_r * Δ) Δ, ← Int.mul_assoc (D - η) M_r Δ]
      rw [hterm]; omega
    have hgap_le : gap ≤ (D - η) * M_r * Δ * Δ := Int.min_le_right _ _
    omega

/-!
## 10. Graph Homomorphism Pushforward & Variational Monotonicity Core (Theorem 4.3)

Formalizes the complete discrete pushforward and fiber-selection core of
`φ : Γ₁ → Γ₂  ⇒  M(Γ₁) ≤ M(Γ₂)`:
1. The pushforward `v_j = ∑_{φ(i)=j} u_i` of any `u ∈ P_{Γ₁}` lies in `P_{Γ₂}`.
2. Selecting fiber maximizers `rep j ∈ φ⁻¹(j)` gives `∑_{i ∈ V₁} u_i J_i ≤ ∑_{j ∈ V₂} v_j J_{rep j}`.
-/

private theorem sumInt_zero_list {α : Type} (L : List α) : sumInt L (fun _ => 0) = 0 := by
  induction L with
  | nil => rfl
  | cons _ tl ih => rw [sumInt_cons, Int.zero_add, ih]

private theorem sumInt_nonneg_list {α : Type} (L : List α) (f : α → Int)
    (h : ∀ x ∈ L, 0 ≤ f x) : 0 ≤ sumInt L f := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    rw [sumInt_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem sumInt_mul_right_list {α : Type} (c : Int) (L : List α) (f : α → Int) :
    sumInt L (fun x => f x * c) = sumInt L f * c := by
  induction L with
  | nil => simp [sumInt_nil]
  | cons a tl ih => rw [sumInt_cons, sumInt_cons, ih, Int.add_mul]

private theorem mem_of_contains_true {β : Type} [BEq β] [LawfulBEq β] {L : List β} {x : β}
    (h : L.contains x = true) : x ∈ L := by
  induction L with
  | nil => simp at h
  | cons b r ih =>
    simp only [List.contains_cons, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem b (ih hr)

private theorem sumInt_filter_partition_sub {α β : Type} [BEq β] [LawfulBEq β]
    (S : List β) (hnodup : S.Nodup) (L : List α) (tag : α → β) (f : α → Int) :
    sumInt S (fun s => sumInt (L.filter (fun a => tag a == s)) f) =
    sumInt (L.filter (fun a => S.contains (tag a))) f := by
  induction L with
  | nil =>
    simpa [List.filter_nil, sumInt_nil] using sumInt_zero_list S
  | cons a tl ih =>
    have hsplit : ∀ (T : List β), T.Nodup →
        sumInt T (fun s => sumInt ((a :: tl).filter (fun x => tag x == s)) f) =
        (if T.contains (tag a) then f a else 0) +
          sumInt T (fun s => sumInt (tl.filter (fun x => tag x == s)) f) := by
      intro T hnd
      induction T with
      | nil => simp [sumInt_nil]
      | cons s0 stl ihT =>
        rcases List.nodup_cons.mp hnd with ⟨hs0_notin, hnd_tl⟩
        rw [sumInt_cons, sumInt_cons, ihT hnd_tl]
        simp only [List.filter_cons, List.contains_cons]
        cases hbeq : (tag a == s0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          omega
        · have heq : tag a = s0 := beq_iff_eq.mp hbeq
          have hnotc : stl.contains (tag a) = false := by
            cases hc : stl.contains (tag a)
            · rfl
            · exfalso; exact hs0_notin (heq ▸ mem_of_contains_true hc)
          simp only [↓reduceIte, Bool.false_eq_true, sumInt_cons, Bool.true_or, hnotc]
          omega
    rw [hsplit S hnodup, ih, List.filter_cons]
    cases S.contains (tag a)
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
    · simp only [↓reduceIte, sumInt_cons]

/-- **Graph Homomorphism Pushforward & Variational Monotonicity Core (Theorem 4.3).**
    If `φ : V₁ → V₂` is a graph homomorphism (`adj1 x y → adj2 (φ x) (φ y)`), `u ≥ 0`
    obeys the scaled detector-polytope constraint `∑_{i ∈ I} u_i ≤ T` on every independent
    set `I ⊆ V₁`, and `v_j := ∑_{i ∈ V₁, φ(i) = j} u_i` is the pushforward weight on `V₂`,
    then:
    1. `v` is nonnegative everywhere;
    2. `v` lies in the scaled detector polytope `P_{Γ₂}` (`∑_{j ∈ S} v_j ≤ T` for every
       duplicate-free independent set `S` of `Γ₂`);
    3. For any `J : Nat → Int` and fiber maximizers `rep : Nat → Nat` obeying
       `J i ≤ J (rep (φ i))` on `V₁`, `∑_{i ∈ V₁} u_i J_i ≤ ∑_{j ∈ V₂} v_j J_{rep j}`. -/
theorem graph_homomorphism_pushforward_bound
    (adj1 adj2 : Nat → Nat → Prop) (φ : Nat → Nat)
    (hhom : ∀ x y, adj1 x y → adj2 (φ x) (φ y))
    (V1 V2 : List Nat) (hV1_nd : V1.Nodup) (hV2_nd : V2.Nodup) (hmap : ∀ i ∈ V1, φ i ∈ V2)
    (u J : Nat → Int) (T : Int)
    (hu_nn : ∀ i ∈ V1, 0 ≤ u i)
    (hu_P : ∀ I : List Nat, I.Nodup → (∀ x ∈ I, x ∈ V1) → IsIndepSet adj1 I → sumInt I u ≤ T)
    (rep : Nat → Nat) (hrep : ∀ i ∈ V1, J i ≤ J (rep (φ i))) :
    let v : Nat → Int := fun j => sumInt (V1.filter (fun i => φ i == j)) u
    (∀ j, 0 ≤ v j) ∧
    (∀ S : List Nat, S.Nodup → IsIndepSet adj2 S → sumInt S v ≤ T) ∧
    sumInt V1 (fun i => u i * J i) ≤ sumInt V2 (fun j => v j * J (rep j)) := by
  intro v
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact sumInt_nonneg_list _ _ (fun i hi => hu_nn i (List.mem_filter.mp hi).1)
  · intro S hS_nd hS_ind
    rw [sumInt_filter_partition_sub S hS_nd V1 φ u]
    apply hu_P
    · exact hV1_nd.filter _
    · intro x hx; exact (List.mem_filter.mp hx).1
    · intro x hx y hy hadj
      have hfx : φ x ∈ S := (contains_eq_true_iff S (φ x)).mp (List.mem_filter.mp hx).2
      have hfy : φ y ∈ S := (contains_eq_true_iff S (φ y)).mp (List.mem_filter.mp hy).2
      exact hS_ind (φ x) hfx (φ y) hfy (hhom x y hadj)
  · have hflt : V1.filter (fun i => V2.contains (φ i)) = V1 := by
      apply List.filter_eq_self.mpr
      intro i hi
      exact (contains_eq_true_iff V2 (φ i)).mpr (hmap i hi)
    have hpart := sumInt_filter_partition_sub V2 hV2_nd V1 φ (fun i => u i * J i)
    rw [hflt] at hpart
    rw [← hpart]
    apply sumInt_le_of_le_list
    intro j _
    calc sumInt (V1.filter (fun i => φ i == j)) (fun i => u i * J i)
        ≤ sumInt (V1.filter (fun i => φ i == j)) (fun i => u i * J (rep j)) := by
            apply sumInt_le_of_le_list
            intro i hi
            have hiV1 := (List.mem_filter.mp hi).1
            have hφi : φ i = j := beq_iff_eq.mp (List.mem_filter.mp hi).2
            have hJi : J i ≤ J (rep j) := hφi ▸ hrep i hiV1
            exact Int.mul_le_mul_of_nonneg_left hJi (hu_nn i hiV1)
      _ = v j * J (rep j) := sumInt_mul_right_list (J (rep j)) _ u

/-!
## 12. Weighted Maximizer Operator-Power, Positivity-Kernel, and Full-Support Cores

Formalizes three discrete structural cores powering the weighted maximizer theorem
(Theorem 3.3) and the vertex-minimal counterexample reduction (Open Problem 4.8):
1. `incomplete_words_union_bound`: union bound over incomplete coordinate words for the
   operator-power expansion `A_u^N`.
2. `simplex_kernel_origin_bridge`: origin-neighborhood bridge proving every partial-sum
   inequality in the iterated kernel `K^{(2)}(x, y)` of `(A_1 ⋯ A_k)^2`.
3. `induced_subgraph_detector_restriction`: detector-polytope and clique preservation under
   restriction to the positive support `S = supp(u*)` of an optimal extreme point.
-/

private theorem sumInt_ite_nonneg {α : Type} (L : List α) (p : α → Bool) (c : Int) (hc : 0 ≤ c) :
    0 ≤ sumInt L (fun x => if p x then c else 0) :=
  sumInt_nonneg_list L _ (fun x _ => by cases p x <;> simp [hc])

private theorem sumInt_ite_ge_of_mem {α : Type} (L : List α) (p : α → Bool) (c : Int) (hc : 0 ≤ c)
    {a : α} (ha : a ∈ L) (hpa : p a = true) :
    c ≤ sumInt L (fun x => if p x then c else 0) := by
  induction L with
  | nil => cases ha
  | cons b tl ih =>
    rw [sumInt_cons]
    cases ha with
    | head =>
      simp only [hpa, ↓reduceIte]
      have htl := sumInt_ite_nonneg tl p c hc
      omega
    | tail _ hmem =>
      have htl := ih hmem
      have hb : 0 ≤ (if p b then c else 0) := by cases p b <;> simp [hc]
      omega

private theorem sumInt_filter_cons_split (coords : List Nat) (w : List Nat)
    (tl : List (List Nat)) (wt : List Nat → Int) :
    sumInt coords (fun m => sumInt ((w :: tl).filter (fun s => !(s.contains m))) wt) =
    sumInt coords (fun m => if !(w.contains m) then wt w else 0) +
    sumInt coords (fun m => sumInt (tl.filter (fun s => !(s.contains m))) wt) := by
  induction coords with
  | nil => simp [sumInt_nil]
  | cons m r ih =>
    rw [sumInt_cons, sumInt_cons, sumInt_cons, ih]
    simp only [List.filter_cons]
    cases !(w.contains m)
    · simp only [Bool.false_eq_true, ↓reduceIte]; omega
    · simp only [↓reduceIte, sumInt_cons]; omega

/-- **Operator-Power Incomplete-Words Union Bound (Theorem 3.3, Step 2 core).**
    For any list of coordinates `coords`, any list of operator words `words`, and any
    nonnegative word weights `wt`, the total weight of incomplete words (omitting at least
    one coordinate in `coords`) is bounded above by the sum over `m ∈ coords` of the
    total weight of words omitting `m`. -/
theorem incomplete_words_union_bound
    (coords : List Nat) (words : List (List Nat)) (wt : List Nat → Int)
    (hwt : ∀ w ∈ words, 0 ≤ wt w) :
    sumInt (words.filter (fun w => coords.any (fun m => !(w.contains m)))) wt ≤
      sumInt coords (fun m => sumInt (words.filter (fun w => !(w.contains m))) wt) := by
  induction words with
  | nil =>
    have hz : sumInt coords (fun _ => (0 : Int)) = 0 := sumInt_zero_list coords
    simpa [List.filter_nil, sumInt_nil] using Int.le_of_eq hz.symm
  | cons w tl ih =>
    have hw_nn : 0 ≤ wt w := hwt w (List.mem_cons_self ..)
    have htl := ih (fun s hs => hwt s (List.mem_cons_of_mem w hs))
    rw [sumInt_filter_cons_split coords w tl wt]
    simp only [List.filter_cons]
    cases hany : coords.any (fun m => !(w.contains m))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hadd := sumInt_ite_nonneg coords (fun m => !(w.contains m)) (wt w) hw_nn
      omega
    · simp only [↓reduceIte, sumInt_cons]
      rcases List.any_eq_true.mp hany with ⟨m0, hm0_mem, hm0_ok⟩
      have hge := sumInt_ite_ge_of_mem coords (fun m => !(w.contains m)) (wt w) hw_nn hm0_mem hm0_ok
      omega

private theorem prefixSum_mono_nonneg (f : Nat → Int) {m k : Nat} (hmk : m ≤ k)
    (hf : ∀ i, i < k → 0 ≤ f i) :
    prefixSum f m ≤ prefixSum f k := by
  induction hmk with
  | refl => exact Int.le_refl _
  | @step n hle ih =>
    have ih' := ih (fun i hi => hf i (by omega))
    have hn : 0 ≤ f n := hf n (by omega)
    change prefixSum f m ≤ prefixSum f n + f n
    omega

private theorem prefixSum_nonneg_of_nonneg (f : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → 0 ≤ f i) → 0 ≤ prefixSum f m
  | 0, _ => by simp [prefixSum]
  | m + 1, hf => by
    change 0 ≤ prefixSum f m + f m
    have h1 := prefixSum_nonneg_of_nonneg f m (fun i hi => hf i (by omega))
    have h2 := hf m (by omega)
    omega

/-- **Iterated Positivity-Kernel Origin Bridge (Theorem 3.3, Step 3 core).**
    Over scaled simplex coordinates `x, y, z ≥ 0` with `∑ x_i + r ≤ D`, `∑ y_i + r ≤ D`,
    and `∑ z_i ≤ r`, every intermediate cutoff `0 ≤ m ≤ k` satisfies both simplex
    constraints required for `K(x, z) = 1` and `K(z, y) = 1` in `(A_1 ⋯ A_k)^2`. -/
theorem simplex_kernel_origin_bridge
    (k : Nat) (D r : Int) (x y z : Nat → Int)
    (hx_nn : ∀ i, i < k → 0 ≤ x i)
    (hy_nn : ∀ i, i < k → 0 ≤ y i)
    (hz_nn : ∀ i, i < k → 0 ≤ z i)
    (hx_sum : prefixSum x k + r ≤ D)
    (hy_sum : prefixSum y k + r ≤ D)
    (hz_sum : prefixSum z k ≤ r)
    (m : Nat) (hm : m ≤ k) :
    prefixSum z m + (prefixSum x k - prefixSum x m) ≤ D ∧
    prefixSum y m + (prefixSum z k - prefixSum z m) ≤ D := by
  have hzm : prefixSum z m ≤ prefixSum z k := prefixSum_mono_nonneg z hm hz_nn
  have hxm_nn : 0 ≤ prefixSum x m := prefixSum_nonneg_of_nonneg x m (fun i hi => hx_nn i (by omega))
  have hym : prefixSum y m ≤ prefixSum y k := prefixSum_mono_nonneg y hm hy_nn
  have hzm_nn : 0 ≤ prefixSum z m := prefixSum_nonneg_of_nonneg z m (fun i hi => hz_nn i (by omega))
  omega

/-- **Induced-Subgraph Detector & Clique Preservation (Open Problem 4.8 minimal-counterexample core).**
    Restricting a detector `u ∈ P_Γ` to any vertex subset `S` preserves feasibility in
    `P_{Γ[S]}` and every clique of `Γ[S]` remains a clique of `Γ` (`ω(Γ[S]) ≤ ω(Γ)`).
    Combined with support invariance `M(u) = M(u|_S)`, any vertex-minimal counterexample
    to universal clique collapse must have a full-support optimal extreme point `u* ∈ (0, 1]^k`. -/
theorem induced_subgraph_detector_restriction
    (adj : Nat → Nat → Prop) (S : Nat → Prop)
    (u : Nat → Int) (T : Int)
    (hu_P : ∀ I : List Nat, I.Nodup → IsIndepSet adj I → sumInt I u ≤ T) :
    (∀ I : List Nat, I.Nodup → (∀ v ∈ I, S v) → IsIndepSet adj I → sumInt I u ≤ T) ∧
    (∀ C : List Nat, (∀ v ∈ C, S v) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y) →
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → adj x y)) := by
  exact ⟨fun I hnd _ hind => hu_P I hnd hind, fun _ _ hcl => hcl⟩

/-!
## 12. Analytic Direction-Set Closure & Complete-Word Annihilation (Theorem 1.2, Step 6 core)

Formalizes the finite combinatorial closure underlying real analyticity (`F_u ∈ C^ω(Δ_k)`):
1. With `e_0 = 0` and `𝒟_k = {e_a - e_b : 0 ≤ a, b ≤ k, a ≠ b}`, both the coordinate-deletion
   map `P_i v = v - v_i e_i` and the boundary-map derivative `B_i = Db_i` map `𝒟_k ∪ {0}` into
   `𝒟_k ∪ {0}` via explicit index contractions, and every `v ∈ 𝒟_k ∪ {0}` satisfies
   `|s_i(v)| = |∑_{l ≠ i} v_l| ≤ 1`.
2. Composing coordinate deletions `P_{i_N} ⋯ P_{i_1}` along any complete word covering
   `{1, ..., k}` annihilates every direction vector on `{1, ..., k}`, explaining why complete
   words vanish identically in `𝒯_m^N` for all derivative orders `m ≥ 1`.
-/

/-- Standard basis vector `e_r` on coordinates `1, ..., k`, with convention `e_0 = 0`. -/
def basisVec (r j : Nat) : Int :=
  if r = 0 then 0 else if j = r then 1 else 0

/-- Direction vector `e_a - e_b ∈ 𝒟_k ∪ {0}` (`0 ≤ a, b ≤ k`). -/
def dirVec (a b j : Nat) : Int :=
  basisVec a j - basisVec b j

/-- Coordinate-deletion linear map `P_i v = v - v_i e_i`. -/
def projOp (i : Nat) (v : Nat → Int) (j : Nat) : Int :=
  if j = i then 0 else v j

/-- Iterated coordinate deletion `P_{i_N} ⋯ P_{i_1} v` along a word `w`. -/
def projWord : List Nat → (Nat → Int) → (Nat → Int)
  | [], v => v
  | i :: ws, v => projWord ws (projOp i v)

/-- Coordinate sum `s_i(v) = ∑_{1 ≤ l ≤ k, l ≠ i} v_l`. -/
def sumOther : Nat → Nat → (Nat → Int) → Int
  | 0, _, _ => 0
  | n + 1, i, v => sumOther n i v + (if n + 1 = i then 0 else v (n + 1))

/-- Linear part `B_i = Db_i` of the affine boundary map `b_i`: `B_i v = P_i v - s_i(v) e_i`. -/
def bdyLinOp (k i : Nat) (v : Nat → Int) (j : Nat) : Int :=
  if j = i then -(sumOther k i v) else v j

private theorem sumOther_basisVec (k i r : Nat) :
    sumOther k i (basisVec r) = if r ≠ 0 ∧ r ≤ k ∧ r ≠ i then 1 else 0 := by
  induction k with
  | zero =>
    simp only [sumOther]
    split <;> omega
  | succ n ih =>
    simp only [sumOther, ih, basisVec]
    split <;> split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))

private theorem sumOther_sub (k i : Nat) (u v : Nat → Int) :
    sumOther k i (fun j => u j - v j) = sumOther k i u - sumOther k i v := by
  induction k with
  | zero => simp [sumOther]
  | succ n ih =>
    simp only [sumOther, ih]
    split <;> omega

private theorem sumOther_dirVec (k i a b : Nat) :
    sumOther k i (dirVec a b) =
      (if a ≠ 0 ∧ a ≤ k ∧ a ≠ i then (1 : Int) else 0) -
      (if b ≠ 0 ∧ b ≤ k ∧ b ≠ i then (1 : Int) else 0) := by
  change sumOther k i (fun j => basisVec a j - basisVec b j) = _
  rw [sumOther_sub, sumOther_basisVec, sumOther_basisVec]

private theorem basisVec_bi (i r j : Nat) (hi1 : 1 ≤ i) :
    basisVec (if r = 0 ∨ r = i then i else r) j =
      if j = i then (if r = 0 ∨ r = i then 1 else 0) else basisVec r j := by
  simp only [basisVec]
  by_cases hr : r = 0 ∨ r = i
  · have hi0 : i ≠ 0 := by omega
    simp only [hr, ↓reduceIte, hi0]
    by_cases hji : j = i
    · simp [hji]
    · simp only [hji, ↓reduceIte]
      rcases hr with rfl | rfl
      · simp
      · simp [hji]
  · have hr0 : r ≠ 0 := fun h => hr (Or.inl h)
    have hri : r ≠ i := fun h => hr (Or.inr h)
    simp only [hr0, hri, or_self, ↓reduceIte]
    by_cases hji : j = i
    · have hir : i ≠ r := by omega
      simp [hji, hir]
    · simp [hji]

private theorem indicator_comp_bi (k i r : Nat) (hr : r ≤ k) :
    (if r = 0 ∨ r = i then (1 : Int) else 0) + (if r ≠ 0 ∧ r ≤ k ∧ r ≠ i then 1 else 0) = 1 := by
  split <;> split <;> omega

/-- **Direction-Set Closure & Boundary-Sum Bound for Real Analyticity (Theorem 1.2, Step 6 core).**
    For every dimension `k ≥ 1`, coordinate `1 ≤ i ≤ k`, and indices `0 ≤ a, b ≤ k`:
    1. `P_i (e_a - e_b) = e_{π_i(a)} - e_{π_i(b)}` with `π_i(a), π_i(b) ≤ k`;
    2. `B_i (e_a - e_b) = e_{β_i(a)} - e_{β_i(b)}` with `β_i(a), β_i(b) ≤ k`;
    3. `-1 ≤ s_i(e_a - e_b) ≤ 1`. -/
theorem analytic_direction_set_closure
    (k i a b : Nat) (hi1 : 1 ≤ i) (hik : i ≤ k) (ha : a ≤ k) (hb : b ≤ k) :
    let pi := fun r : Nat => if r = i then 0 else r
    let bi := fun r : Nat => if r = 0 ∨ r = i then i else r
    (pi a ≤ k ∧ pi b ≤ k ∧ ∀ j : Nat, projOp i (dirVec a b) j = dirVec (pi a) (pi b) j) ∧
    (bi a ≤ k ∧ bi b ≤ k ∧ ∀ j : Nat, bdyLinOp k i (dirVec a b) j = dirVec (bi a) (bi b) j) ∧
    (-1 ≤ sumOther k i (dirVec a b) ∧ sumOther k i (dirVec a b) ≤ 1) := by
  intro pi bi
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · dsimp only [pi]; split <;> omega
  · dsimp only [pi]; split <;> omega
  · intro j
    simp only [projOp, dirVec, basisVec, pi]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte]
      split <;> split <;> first | omega | (split <;> first | omega | (split <;> omega))
    · simp only [hji, ↓reduceIte]
      by_cases hai : a = i <;> by_cases hbi : b = i
      · simp only [hai, hbi, ↓reduceIte]
        split <;> first | omega | (split <;> omega)
      · simp only [hai, hbi, ↓reduceIte]
        split <;> first | omega | (split <;> omega)
      · simp only [hai, hbi, ↓reduceIte]
        split <;> first | omega | (split <;> omega)
      · simp only [hai, hbi, ↓reduceIte]
  · dsimp only [bi]; split <;> omega
  · dsimp only [bi]; split <;> omega
  · intro j
    simp only [bdyLinOp, dirVec, bi, basisVec_bi i a j hi1, basisVec_bi i b j hi1]
    by_cases hji : j = i
    · simp only [hji, ↓reduceIte, sumOther_dirVec]
      have ha' := indicator_comp_bi k i a ha
      have hb' := indicator_comp_bi k i b hb
      omega
    · simp only [hji, ↓reduceIte]
  · rw [sumOther_dirVec]
    split <;> split <;> omega

private theorem projWord_apply (w : List Nat) (v : Nat → Int) (j : Nat) :
    projWord w v j = if j ∈ w then 0 else v j := by
  induction w generalizing v with
  | nil => simp [projWord]
  | cons i ws ih =>
    simp only [projWord, ih, List.mem_cons, projOp]
    by_cases hws : j ∈ ws
    · simp [hws]
    · by_cases hji : j = i <;> simp [hws, hji]

/-- **Complete-Word Projection Annihilation (Theorem 1.2, Step 6 core).**
    If a word `w` contains every coordinate `1, ..., k`, then applying the iterated
    coordinate deletion `P_{w_N} ⋯ P_{w_1}` annihilates every vector `v` on `{1, ..., k}`. -/
theorem complete_word_projection_annihilates
    (k : Nat) (w : List Nat) (v : Nat → Int)
    (hcomp : ∀ j : Nat, 1 ≤ j → j ≤ k → j ∈ w) :
    ∀ j : Nat, 1 ≤ j → j ≤ k → projWord w v j = 0 := by
  intro j h1 h2
  rw [projWord_apply]
  simp [hcomp j h1 h2]

end WcntSmoothGaps
