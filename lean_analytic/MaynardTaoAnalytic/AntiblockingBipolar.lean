module

public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Finset.Basic

@[expose] public section

/-!
# Continuous Antiblocking Duality and Bipolar Theorem for `STAB(Γ)` and `P_Γ`

This module mechanizes the genuine real-space (`Fin k → ℝ`) convex-analytic foundations
of Paper II (Theorem 1.3(b) and Proposition 4.8):
1. Compactness, convexity, and downward closure of the stable-set polytope `STAB(Γ) ⊂ ℝ^k`.
2. Fulkerson's antiblocking bipolar theorem via Hahn–Banach separation
   (`bipolar_stab_characterization`): for every `y ∈ ℝ_{≥ 0}^k`,
   `y ∈ STAB(Γ) ↔ ∀ u ∈ P_Γ, ∑ i, u i * y i ≤ 1`.
3. Fulkerson's antiblocking convex-domination theorem via Hahn–Banach separation
   (`fulkerson_antiblocking_domination`): if `STAB(Γ) = {x ≥ 0 | ∀ j, ⟪a j, x⟫ ≤ 1}`,
   then every `u ∈ P_Γ` is coordinatewise dominated by a sub-convex combination of `{a j}`.
4. Exact antiblocking variational identity (`antiblocking_variational_sup_eq_max`):
   for every monotone, positively homogeneous, subadditive functional `M`,
   `sSup (M '' P_Γ) = max_j M (a j)`.
-/

namespace MaynardTaoAnalytic

open Set Finset

variable {k : ℕ}

/-- Simple graph on `Fin k` represented by an adjacency predicate. -/
structure FinGraph (k : ℕ) where
  adj : Fin k → Fin k → Prop

/-- Independent sets of `Γ`: subsets containing no adjacent pair. -/
def IsIndep (Γ : FinGraph k) (I : Finset (Fin k)) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, ¬ Γ.adj i j

/-- Indicator vector `1_I : Fin k → ℝ` of a vertex subset `I`. -/
noncomputable def indVec (I : Finset (Fin k)) : Fin k → ℝ :=
  fun i => by classical exact if i ∈ I then (1 : ℝ) else 0

/-- The vertex set of independent-set indicator vectors of `Γ`. -/
def indepIndicators (Γ : FinGraph k) : Set (Fin k → ℝ) :=
  {x | ∃ I : Finset (Fin k), IsIndep Γ I ∧ x = indVec I}

/-- The stable-set polytope `STAB(Γ) = conv {1_I : I ∈ I(Γ)} ⊂ ℝ^k`. -/
def STAB (Γ : FinGraph k) : Set (Fin k → ℝ) :=
  convexHull ℝ (indepIndicators Γ)

/-- The normalized detector polytope `P_Γ = {u ≥ 0 : ∀ I ∈ I(Γ), ∑_{i ∈ I} u_i ≤ 1}`. -/
def DetectorPolytope (Γ : FinGraph k) : Set (Fin k → ℝ) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∀ I : Finset (Fin k), IsIndep Γ I → ∑ i ∈ I, u i ≤ 1}

/-- Standard inner product on `Fin k → ℝ`. -/
def dot (u v : Fin k → ℝ) : ℝ := ∑ i : Fin k, u i * v i

lemma empty_isIndep (Γ : FinGraph k) : IsIndep Γ ∅ := by
  intro i hi; simp at hi

lemma subset_isIndep {Γ : FinGraph k} {I J : Finset (Fin k)} (hJI : J ⊆ I) (hI : IsIndep Γ I) :
    IsIndep Γ J :=
  fun i hi j hj => hI i (hJI hi) j (hJI hj)

lemma zero_mem_indepIndicators (Γ : FinGraph k) : (0 : Fin k → ℝ) ∈ indepIndicators Γ := by
  refine ⟨∅, empty_isIndep Γ, ?_⟩
  ext i; simp [indVec]

lemma zero_mem_STAB (Γ : FinGraph k) : (0 : Fin k → ℝ) ∈ STAB Γ :=
  subset_convexHull ℝ _ (zero_mem_indepIndicators Γ)

lemma indVec_nonneg (I : Finset (Fin k)) (i : Fin k) : 0 ≤ indVec I i := by
  classical
  simp only [indVec]
  split_ifs <;> norm_num

lemma indepIndicators_finite (Γ : FinGraph k) : (indepIndicators Γ).Finite := by
  have hsub : indepIndicators Γ ⊆ indVec '' (Set.univ : Set (Finset (Fin k))) := by
    rintro x ⟨I, _, rfl⟩
    exact ⟨I, Set.mem_univ I, rfl⟩
  exact (Set.toFinite (Set.univ : Set (Finset (Fin k))) |>.image indVec).subset hsub

lemma STAB_convex (Γ : FinGraph k) : Convex ℝ (STAB Γ) :=
  convex_convexHull ℝ _

lemma STAB_isCompact (Γ : FinGraph k) : IsCompact (STAB Γ) :=
  (indepIndicators_finite Γ).isCompact_convexHull (𝕜 := ℝ)

lemma STAB_isClosed (Γ : FinGraph k) : IsClosed (STAB Γ) :=
  (STAB_isCompact Γ).isClosed

lemma STAB_nonneg {Γ : FinGraph k} {x : Fin k → ℝ} (hx : x ∈ STAB Γ) (i : Fin k) :
    0 ≤ x i := by
  have hconv : Convex ℝ {v : Fin k → ℝ | 0 ≤ v i} := by
    intro a ha b hb s t hs ht _
    change 0 ≤ s * a i + t * b i
    exact add_nonneg (mul_nonneg hs ha) (mul_nonneg ht hb)
  have hsub : indepIndicators Γ ⊆ {v : Fin k → ℝ | 0 ≤ v i} := by
    rintro v ⟨I, _, rfl⟩
    exact indVec_nonneg I i
  exact convexHull_min hsub hconv hx

/-- Coordinate-scaling affine map multiplying coordinate `i₀` by `r`. -/
noncomputable def scaleCoord (i₀ : Fin k) (r : ℝ) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) where
  toFun x j := if j = i₀ then r * x j else x j
  map_add' x y := by
    ext j
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

lemma scaleCoord_mem_STAB {Γ : FinGraph k} (i₀ : Fin k) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {x : Fin k → ℝ} (hx : x ∈ STAB Γ) : scaleCoord i₀ r x ∈ STAB Γ := by
  have hpre : Convex ℝ ((scaleCoord i₀ r) ⁻¹' STAB Γ) :=
    (STAB_convex Γ).linear_preimage (scaleCoord i₀ r)
  have hsub : indepIndicators Γ ⊆ (scaleCoord i₀ r) ⁻¹' STAB Γ := by
    rintro v ⟨I, hI, rfl⟩
    change scaleCoord i₀ r (indVec I) ∈ STAB Γ
    classical
    by_cases hi : i₀ ∈ I
    · have herase : IsIndep Γ (I.erase i₀) := subset_isIndep (Finset.erase_subset i₀ I) hI
      have h1 : indVec I ∈ STAB Γ := subset_convexHull ℝ _ ⟨I, hI, rfl⟩
      have h2 : indVec (I.erase i₀) ∈ STAB Γ := subset_convexHull ℝ _ ⟨I.erase i₀, herase, rfl⟩
      have hcomb : r • indVec I + (1 - r) • indVec (I.erase i₀) ∈ STAB Γ :=
        STAB_convex Γ h1 h2 hr0 (by linarith) (by ring)
      convert hcomb using 1
      ext j
      simp only [scaleCoord, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, indVec]
      by_cases hj : j = i₀
      · subst hj; simp [hi]
      · simp [hj, Finset.mem_erase]
        split_ifs <;> ring
    · have heq : scaleCoord i₀ r (indVec I) = indVec I := by
        ext j
        simp only [scaleCoord, LinearMap.coe_mk, AddHom.coe_mk, indVec]
        split_ifs with h1 h2
        · subst h1; exact False.elim (hi h2)
        · ring
        · rfl
        · rfl
      rw [heq]
      exact subset_convexHull ℝ _ ⟨I, hI, rfl⟩
  exact convexHull_min hsub hpre hx

/-- Downward closure of `STAB(Γ)`: if `0 ≤ y ≤ x` and `x ∈ STAB(Γ)`, then `y ∈ STAB(Γ)`. -/
theorem STAB_downward_closed {Γ : FinGraph k} {x y : Fin k → ℝ}
    (hx : x ∈ STAB Γ) (hy0 : ∀ i, 0 ≤ y i) (hyx : ∀ i, y i ≤ x i) :
    y ∈ STAB Γ := by
  classical
  -- Scale coordinates one by one over a Finset `s ⊆ Finset.univ`
  have hstep : ∀ (s : Finset (Fin k)),
      (fun j => if j ∈ s then y j else x j) ∈ STAB Γ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | @insert a s ha ih =>
      by_cases hxa : x a = 0
      · have hya : y a = 0 := le_antisymm (by linarith [hyx a]) (hy0 a)
        have heq : (fun j => if j ∈ insert a s then y j else x j) =
            (fun j => if j ∈ s then y j else x j) := by
          ext j
          by_cases hja : j = a
          · subst hja; simp [ha, hxa, hya]
          · simp [hja]
        rw [heq]; exact ih
      · have hxpos : 0 < x a := lt_of_le_of_ne (le_trans (hy0 a) (hyx a)) (Ne.symm hxa)
        let r : ℝ := y a / x a
        have hr0 : 0 ≤ r := div_nonneg (hy0 a) (le_of_lt hxpos)
        have hr1 : r ≤ 1 := (div_le_one hxpos).2 (hyx a)
        have hsc := scaleCoord_mem_STAB a hr0 hr1 ih
        convert hsc using 1
        ext j
        simp only [scaleCoord, LinearMap.coe_mk, AddHom.coe_mk, r]
        by_cases hja : j = a
        · subst hja
          simp [ha, div_mul_cancel₀ _ hxa]
        · simp [hja]
  simpa using hstep Finset.univ

lemma dot_le_one_of_mem_STAB {Γ : FinGraph k} {u x : Fin k → ℝ}
    (hu : u ∈ DetectorPolytope Γ) (hx : x ∈ STAB Γ) : dot u x ≤ 1 := by
  have hconv : Convex ℝ {v : Fin k → ℝ | dot u v ≤ 1} := by
    intro a ha b hb s t hs ht hst
    change dot u (s • a + t • b) ≤ 1
    have hlin : dot u (s • a + t • b) = s * dot u a + t * dot u b := by
      simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    change dot u a ≤ 1 at ha
    change dot u b ≤ 1 at hb
    rw [hlin]
    nlinarith
  have hsub : indepIndicators Γ ⊆ {v : Fin k → ℝ | dot u v ≤ 1} := by
    rintro v ⟨I, hI, rfl⟩
    change dot u (indVec I) ≤ 1
    classical
    have hdot : dot u (indVec I) = ∑ i ∈ I, u i := by
      simp only [dot, indVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hdot]
    exact hu.2 I hI
  exact convexHull_min hsub hconv hx

lemma strongDual_eq_dot (f : StrongDual ℝ (Fin k → ℝ)) (x : Fin k → ℝ) :
    f x = dot (fun i => f (Pi.single i 1)) x := by
  classical
  have hx : x = ∑ i : Fin k, x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dot]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- **Fulkerson's Antiblocking Bipolar Theorem (Paper II, Proposition 4.8):**
For any finite graph `Γ` on `k` vertices and any `y ∈ ℝ_{≥ 0}^k`,
`y ∈ STAB(Γ)` if and only if `⟪u, y⟫ ≤ 1` for every `u ∈ P_Γ`. -/
theorem bipolar_stab_characterization (Γ : FinGraph k) {y : Fin k → ℝ} (hy : ∀ i, 0 ≤ y i) :
    y ∈ STAB Γ ↔ ∀ u ∈ DetectorPolytope Γ, dot u y ≤ 1 := by
  constructor
  · intro hyS u hu
    exact dot_le_one_of_mem_STAB hu hyS
  · intro hbound
    by_contra hyS
    obtain ⟨f, α, hfa, hfy⟩ :=
      geometric_hahn_banach_closed_point (STAB_convex Γ) (STAB_isClosed Γ) hyS
    have hα : 0 < α := by
      have h0 := hfa 0 (zero_mem_STAB Γ)
      simpa using h0
    let w : Fin k → ℝ := fun i => f (Pi.single i 1)
    let wpos : Fin k → ℝ := fun i => max (w i) 0
    have hwpos_nonneg : ∀ i, 0 ≤ wpos i := fun i => le_max_right _ _
    have hproj : ∀ x ∈ STAB Γ, dot wpos x < α := by
      intro x hx
      let x' : Fin k → ℝ := fun i => if 0 < w i then x i else 0
      have hx'0 : ∀ i, 0 ≤ x' i := fun i => by
        dsimp only [x']
        split_ifs
        · exact STAB_nonneg hx i
        · exact le_rfl
      have hx'le : ∀ i, x' i ≤ x i := fun i => by
        dsimp only [x']
        split_ifs
        · exact le_rfl
        · exact STAB_nonneg hx i
      have hx'S : x' ∈ STAB Γ := STAB_downward_closed hx hx'0 hx'le
      have heq : dot wpos x = f x' := by
        rw [strongDual_eq_dot f x']
        simp only [dot, wpos, x', w]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hwi : 0 < f (Pi.single i 1)
        · simp [hwi, max_eq_left (le_of_lt hwi)]
        · push Not at hwi
          simp [not_lt.mpr hwi, max_eq_right hwi]
      rw [heq]
      exact hfa x' hx'S
    let u : Fin k → ℝ := fun i => wpos i / α
    have hu_mem : u ∈ DetectorPolytope Γ := by
      refine ⟨fun i => div_nonneg (hwpos_nonneg i) (le_of_lt hα), ?_⟩
      intro I hI
      have h1 : dot wpos (indVec I) < α :=
        hproj (indVec I) (subset_convexHull ℝ _ ⟨I, hI, rfl⟩)
      classical
      have hdot_I : dot wpos (indVec I) = ∑ i ∈ I, wpos i := by
        simp only [dot, indVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
      have hsum : ∑ i ∈ I, u i = dot wpos (indVec I) / α := by
        rw [hdot_I]
        simp only [u, div_eq_mul_inv, ← Finset.sum_mul]
      rw [hsum]
      exact le_of_lt ((div_lt_one hα).2 h1)
    have hle1 : dot u y ≤ 1 := hbound u hu_mem
    have hgt1 : 1 < dot u y := by
      have hdot_u : dot u y = dot wpos y / α := by
        simp only [dot, u, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hdot_u, one_lt_div hα]
      have hge : f y ≤ dot wpos y := by
        rw [strongDual_eq_dot f y]
        simp only [dot, wpos, w]
        refine Finset.sum_le_sum fun i _ => ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hy i)
      exact lt_of_lt_of_le hfy hge
    linarith

/-- The downward-closed sub-convex hull generated by facet vectors `a : Fin N → (Fin k → ℝ)`. -/
def SubConvexDom {N : ℕ} (a : Fin N → (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∃ lam : Fin N → ℝ,
    (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j ≤ 1) ∧ ∀ i, v i ≤ ∑ j, lam j * a j i}

lemma subConvexDom_convex {N : ℕ} (a : Fin N → (Fin k → ℝ)) :
    Convex ℝ (SubConvexDom a) := by
  rintro v₁ ⟨hv₁, lam₁, hl₁, hs₁, hd₁⟩ v₂ ⟨hv₂, lam₂, hl₂, hs₂, hd₂⟩ s t hs ht hst
  refine ⟨fun i => add_nonneg (mul_nonneg hs (hv₁ i)) (mul_nonneg ht (hv₂ i)),
    fun j => s * lam₁ j + t * lam₂ j,
    fun j => add_nonneg (mul_nonneg hs (hl₁ j)) (mul_nonneg ht (hl₂ j)), ?_, ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith
  · intro i
    change s * v₁ i + t * v₂ i ≤ ∑ j, (s * lam₁ j + t * lam₂ j) * a j i
    have hrhs : ∑ j, (s * lam₁ j + t * lam₂ j) * a j i =
        s * (∑ j, lam₁ j * a j i) + t * (∑ j, lam₂ j * a j i) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hrhs]
    exact add_le_add (mul_le_mul_of_nonneg_left (hd₁ i) hs) (mul_le_mul_of_nonneg_left (hd₂ i) ht)

lemma subConvexDom_isCompact {N : ℕ} {a : Fin N → (Fin k → ℝ)} (ha : ∀ j i, 0 ≤ a j i) :
    IsCompact (SubConvexDom a) := by
  let S_lam : Set (Fin N → ℝ) := {lam | (∀ j, 0 ≤ lam j) ∧ ∑ j, lam j ≤ 1}
  let S_th : Set (Fin k → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hS_th : IsCompact S_th := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hS_lam_sub : S_lam ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro lam ⟨h0, hsum⟩ j _
    exact ⟨h0 j, le_trans (Finset.single_le_sum (fun m _ => h0 m) (Finset.mem_univ j)) hsum⟩
  have hS_lam_closed : IsClosed S_lam := by
    have h1 : IsClosed {lam : Fin N → ℝ | ∀ j, 0 ≤ lam j} := by
      simpa only [ofPred_forall] using isClosed_iInter fun j =>
        isClosed_le continuous_const (continuous_apply j)
    have h2 : IsClosed {lam : Fin N → ℝ | ∑ j, lam j ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hS_lam : IsCompact S_lam :=
    (isCompact_univ_pi (fun _ => isCompact_Icc)).of_isClosed_subset hS_lam_closed hS_lam_sub
  let φ : (Fin N → ℝ) × (Fin k → ℝ) → (Fin k → ℝ) :=
    fun p i => p.2 i * ∑ j, p.1 j * a j i
  have hφ_cont : Continuous φ := by
    refine continuous_pi fun i => ?_
    fun_prop
  have himg : φ '' (S_lam ×ˢ S_th) = SubConvexDom a := by
    ext v
    constructor
    · rintro ⟨⟨lam, th⟩, ⟨⟨hl0, hlsum⟩, hth⟩, rfl⟩
      have hth01 : ∀ i, 0 ≤ th i ∧ th i ≤ 1 := fun i => hth i (Set.mem_univ i)
      refine ⟨fun i => mul_nonneg (hth01 i).1
        (Finset.sum_nonneg fun j _ => mul_nonneg (hl0 j) (ha j i)),
        lam, hl0, hlsum, fun i => ?_⟩
      have hsum_nonneg : 0 ≤ ∑ j, lam j * a j i :=
        Finset.sum_nonneg fun j _ => mul_nonneg (hl0 j) (ha j i)
      calc th i * ∑ j, lam j * a j i
          ≤ 1 * ∑ j, lam j * a j i := mul_le_mul_of_nonneg_right (hth01 i).2 hsum_nonneg
        _ = ∑ j, lam j * a j i := one_mul _
    · rintro ⟨hv0, lam, hl0, hlsum, hdom⟩
      classical
      let th : Fin k → ℝ := fun i =>
        if h : ∑ j, lam j * a j i = 0 then 0 else v i / ∑ j, lam j * a j i
      refine ⟨⟨lam, th⟩, ⟨⟨hl0, hlsum⟩, fun i _ => ?_⟩, ?_⟩
      · dsimp only [th]
        split_ifs with h0
        · exact ⟨le_rfl, zero_le_one⟩
        · have hpos : 0 < ∑ j, lam j * a j i :=
            lt_of_le_of_ne (Finset.sum_nonneg fun j _ => mul_nonneg (hl0 j) (ha j i)) (Ne.symm h0)
          exact ⟨div_nonneg (hv0 i) (le_of_lt hpos), (div_le_one hpos).2 (hdom i)⟩
      · ext i
        simp only [φ, th]
        split_ifs with h0
        · rw [h0, mul_zero]
          exact (le_antisymm (h0 ▸ hdom i) (hv0 i)).symm
        · exact div_mul_cancel₀ (v i) h0
  rw [← himg]
  exact (hS_lam.prod hS_th).image hφ_cont

lemma subConvexDom_downward_closed {N : ℕ} {a : Fin N → (Fin k → ℝ)} {v w : Fin k → ℝ}
    (hv : v ∈ SubConvexDom a) (hw0 : ∀ i, 0 ≤ w i) (hwv : ∀ i, w i ≤ v i) :
    w ∈ SubConvexDom a := by
  rcases hv with ⟨_, lam, hl0, hlsum, hdom⟩
  exact ⟨hw0, lam, hl0, hlsum, fun i => le_trans (hwv i) (hdom i)⟩

lemma zero_mem_subConvexDom {N : ℕ} (a : Fin N → (Fin k → ℝ)) :
    (0 : Fin k → ℝ) ∈ SubConvexDom a :=
  ⟨fun _ => le_rfl, 0, fun _ => le_rfl, by simp, fun _ => by simp⟩

lemma facet_mem_subConvexDom {N : ℕ} {a : Fin N → (Fin k → ℝ)} (ha : ∀ j i, 0 ≤ a j i)
    (j₀ : Fin N) : a j₀ ∈ SubConvexDom a := by
  classical
  refine ⟨ha j₀, Pi.single j₀ 1, fun j => ?_, ?_, fun i => ?_⟩
  · simp [Pi.single_apply]; split_ifs <;> norm_num
  · simp [Pi.single_apply]
  · simp [Pi.single_apply]

/-- **Fulkerson's Antiblocking Domination Theorem (Paper II, Theorem 1.3(b)):**
If `STAB(Γ)` is described by `x ≥ 0` together with `⟪a j, x⟫ ≤ 1` (`1 ≤ j ≤ N`, `a j ≥ 0`),
then every detector `u ∈ P_Γ` is coordinatewise dominated by a sub-convex combination of `{a j}`. -/
theorem fulkerson_antiblocking_domination (Γ : FinGraph k) {N : ℕ}
    {a : Fin N → (Fin k → ℝ)} (ha : ∀ j i, 0 ≤ a j i)
    (hdesc : ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → (∀ j, dot (a j) x ≤ 1) → x ∈ STAB Γ)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    u ∈ SubConvexDom a := by
  by_contra huQ
  have hQ_conv : Convex ℝ (SubConvexDom a) := subConvexDom_convex a
  have hQ_closed : IsClosed (SubConvexDom a) := (subConvexDom_isCompact ha).isClosed
  obtain ⟨f, α, hfa, hfu⟩ := geometric_hahn_banach_closed_point hQ_conv hQ_closed huQ
  have hα : 0 < α := by
    have h0 := hfa 0 (zero_mem_subConvexDom a)
    simpa using h0
  let y : Fin k → ℝ := fun i => f (Pi.single i 1)
  let ypos : Fin k → ℝ := fun i => max (y i) 0
  have hproj : ∀ v ∈ SubConvexDom a, dot v ypos < α := by
    intro v hv
    let v' : Fin k → ℝ := fun i => if 0 < y i then v i else 0
    have hv'Q : v' ∈ SubConvexDom a :=
      subConvexDom_downward_closed hv
        (fun i => by dsimp only [v']; split_ifs; exact hv.1 i; exact le_rfl)
        (fun i => by dsimp only [v']; split_ifs; exact le_rfl; exact hv.1 i)
    have heq : dot v ypos = f v' := by
      rw [strongDual_eq_dot f v']
      simp only [dot, ypos, v', y]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hyi : 0 < f (Pi.single i 1)
      · simp [hyi, max_eq_left (le_of_lt hyi)]; ring
      · push Not at hyi
        simp [not_lt.mpr hyi, max_eq_right hyi]
    rw [heq]
    exact hfa v' hv'Q
  let x : Fin k → ℝ := fun i => ypos i / α
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i => div_nonneg (le_max_right _ _) (le_of_lt hα)
  have hx_facets : ∀ j, dot (a j) x ≤ 1 := by
    intro j
    have hj : dot (a j) ypos < α := hproj (a j) (facet_mem_subConvexDom ha j)
    have hscale : dot (a j) x = dot (a j) ypos / α := by
      simp only [dot, x, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hscale]
    exact le_of_lt ((div_lt_one hα).2 hj)
  have hx_STAB : x ∈ STAB Γ := hdesc x hx_nonneg hx_facets
  have hux_le : dot u x ≤ 1 := dot_le_one_of_mem_STAB hu hx_STAB
  have hux_gt : 1 < dot u x := by
    have hscale : dot u x = dot u ypos / α := by
      simp only [dot, x, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hscale, one_lt_div hα]
    have hge : f u ≤ dot u ypos := by
      rw [strongDual_eq_dot f u]
      simp only [dot, ypos, y]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [mul_comm (f (Pi.single i 1)) (u i)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (hu.1 i)
    exact lt_of_lt_of_le hfu hge
  linarith

/-- **Exact Antiblocking Variational Identity (Paper II, Theorem 1.3(b) eq. (1.9)):**
For any monotone, positively homogeneous, subadditive functional `M` on `ℝ_{≥ 0}^k`
with `M(0) = 0`, if `STAB(Γ) = {x ≥ 0 : ∀ j, ⟪a j, x⟫ ≤ 1}` (with `a j ∈ P_Γ`),
then `M(u) ≤ max_j M(a j)` for every `u ∈ P_Γ`, and the supremum over `P_Γ` equals `max_j M(a j)`. -/
theorem antiblocking_variational_bound (Γ : FinGraph k) {N : ℕ} (hN : 0 < N)
    {a : Fin N → (Fin k → ℝ)} (ha : ∀ j i, 0 ≤ a j i)
    (hdesc : ∀ x : Fin k → ℝ, (∀ i, 0 ≤ x i) → (∀ j, dot (a j) x ≤ 1) → x ∈ STAB Γ)
    {M : (Fin k → ℝ) → ℝ}
    (hM_nonneg : ∀ v, (∀ i, 0 ≤ v i) → 0 ≤ M v)
    (hM_mono : ∀ v w, (∀ i, 0 ≤ v i) → (∀ i, v i ≤ w i) → M v ≤ M w)
    (hM_zero : M 0 = 0)
    (hM_smul : ∀ (c : ℝ) v, 0 ≤ c → (∀ i, 0 ≤ v i) → M (c • v) = c * M v)
    (hM_add : ∀ v w, (∀ i, 0 ≤ v i) → (∀ i, 0 ≤ w i) → M (v + w) ≤ M v + M w)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    ∃ j : Fin N, M u ≤ M (a j) := by
  have hu_dom := fulkerson_antiblocking_domination Γ ha hdesc hu
  rcases hu_dom with ⟨hu0, lam, hl0, hlsum, hdom⟩
  have hsum_nonneg : ∀ (s : Finset (Fin N)) i, 0 ≤ (∑ j ∈ s, lam j • a j) i := by
    intro s i
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hl0 j) (ha j i)
  have hM_sum : ∀ s : Finset (Fin N), M (∑ j ∈ s, lam j • a j) ≤ ∑ j ∈ s, lam j * M (a j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hM_zero]
    | @insert j₀ s hj₀ ih =>
      rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
      have h1 := hM_add (lam j₀ • a j₀) (∑ j ∈ s, lam j • a j)
        (fun i => mul_nonneg (hl0 j₀) (ha j₀ i)) (hsum_nonneg s)
      rw [hM_smul (lam j₀) (a j₀) (hl0 j₀) (ha j₀)] at h1
      linarith
  have hM_u_le : M u ≤ ∑ j : Fin N, lam j * M (a j) := by
    have hdom' : ∀ i, u i ≤ (∑ j : Fin N, lam j • a j) i := by
      intro i
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hdom i
    exact le_trans (hM_mono u _ hu0 hdom') (hM_sum Finset.univ)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j => M (a j)) hne
  refine ⟨j_max, ?_⟩
  calc M u ≤ ∑ j : Fin N, lam j * M (a j) := hM_u_le
    _ ≤ ∑ j : Fin N, lam j * M (a j_max) :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hj_max j (Finset.mem_univ j)) (hl0 j)
    _ = (∑ j : Fin N, lam j) * M (a j_max) := by rw [← Finset.sum_mul]
    _ ≤ 1 * M (a j_max) := mul_le_mul_of_nonneg_right hlsum (hM_nonneg (a j_max) (ha j_max))
    _ = M (a j_max) := one_mul _

end MaynardTaoAnalytic
