module

public import MaynardTaoAnalytic.AnalyticPerturbationHessian
public import MaynardTaoAnalytic.TwoDimCompleteSpectrum
public import MaynardTaoAnalytic.AntiblockingBipolar

@[expose] public section

/-!
# Top-Level Bridges: Strict Fractional-Chromatic Bounds, Complexified Essential Spectrum, Power-Iteration Optimality, and Complete 2D Operator Spectrum

This module establishes top-level Lean 4 theorems bridging the continuous-analysis library
directly to the main theorem statements of Paper I and Paper II:

1. **Strict Fractional-Chromatic Inequality & Integer-Clique Characterization (Paper II):**
   Using Paper I's strict subadditivity equality (`strict_subadditivity_iff_proportional`),
   strict coordinate monotonicity (`strict_coord_mono_all`), and permutation invariance (`M_var_perm`),
   we prove via a direct non-proportional coordinate perturbation on the capacity box `Q_{r+η}`:
   - `strict_fractional_chromatic_bound`: whenever a simple graph `Γ` admits a fractional coloring
     of non-integer total weight `r + η` (`r ≥ 1`, `0 < η < 1`), `M_graph Γ < M(1, ..., 1, η)` strictly.
   - `integer_fractional_chromatic_eq_iff_clique`: whenever `Γ` admits a fractional coloring of
     integer total weight `r ≥ 1`, `M_graph Γ ≤ M_r`, with equality `M_graph Γ = M_r` if and only if
     `Γ` contains an `r`-clique.

2. **Real-to-Complex Weyl Essential Spectrum Equivalence (Paper I Theorem 1.2(a)):**
   For any bounded symmetric operator `T : E →L[ℝ] E` on a real Hilbert space `E`, we define the
   canonical complexification `T_ℂ` on `E × E` with Hermitian inner product and prove:
   - `weylEssSpectrum_complexification_iff`: `z ∈ σ_ess(T_ℂ) ↔ z.im = 0 ∧ z.re ∈ σ_ess(T)`.
   - `weylEssSpectrum_complex_A_u`: `σ_ess(A_{u,ℂ}) = {z : ℂ | z.im = 0 ∧ z.re ∈ [0, B(u)]}`.

3. **Worst-Case Optimality of the Power-Iteration Contraction Factor (Paper I Theorem 1.2(b)):**
   We prove `‖T ^ m‖ = ‖T‖ ^ m` for every symmetric bounded operator `T` on a real Hilbert space
   (`symm_op_pow_norm_eq`), and deduce `power_iteration_rate_optimal`: `λ₂(u) / M(u)` is the
   worst-case optimal uniform exponential contraction factor over all `f ∈ L²(Δ_k)` with
   `⟪f, Fhat hu⟫ > 0` (no strictly smaller uniform rate `ρ < λ₂(u) / M(u)` can hold for any `C > 0`).

4. **Complete Two-Dimensional Operator Spectrum (Paper I Theorem 1.4):**
   Connecting `A_u ![a, b]` on `L2Simplex 2` directly to `TwoDimCompleteSpectrum.lean`:
   - `two_dim_complete_operator_spectrum`: `σ_ess(A_{(a,b)}) = [0, max(a,b)]` (real and complex),
     no eigenvalues in `(max(a,b), M(a,b))`, `M(a,b)` is the unique solution of the scalar
     transcendental equation `transFn a b λ = 0` in `(max(a,b), ∞)`, `λ₂(a,b) = max(a,b)`, and
     exact spectral gap `γ(a,b) = M(a,b) - max(a,b)`.
   - `classical_A2_complete_spectrum`: exact specialization to `A_2 = A_{(1,1)}`, recovering
     `σ_ess(A_2) = [0, 1]`, `γ(1,1) = M_2 - 1`, and `w = 1 - 1 / M_2` solving `w * exp w = exp (-1)`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal RealInnerProductSpace Pointwise

/-! ### Section 1: Strict Fractional-Chromatic Inequality & Integer-Clique Characterization (Paper II) -/

/-- A clique in a graph `Γ` on `Fin k`: every pair of distinct vertices is adjacent. -/
def IsClique {k : ℕ} (Γ : FinGraph k) (K : Finset (Fin k)) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Γ.adj i j

/-- A fractional coloring of `Γ` of total weight at most `χ`: nonnegative weights on independent sets
covering every vertex with total weight at least `1` and sum at most `χ`. -/
def HasFractionalColoring {k : ℕ} (Γ : FinGraph k) (χ : ℝ) : Prop :=
  ∃ w : Finset (Fin k) → ℝ,
    (∀ I, 0 ≤ w I) ∧
    (∀ I, w I ≠ 0 → IsIndep Γ I) ∧
    (∀ i : Fin k, 1 ≤ ∑ I ∈ Finset.univ.filter (fun I => i ∈ I), w I) ∧
    ∑ I : Finset (Fin k), w I ≤ χ

/-- The exact standard-simplex graph variational constant `M(Γ) := sup_{u ∈ P_Γ} M(u)`. -/
noncomputable def M_graph {n : ℕ} (Γ : FinGraph (n + 1)) : ℝ :=
  sSup (M_var '' DetectorPolytope Γ)

/-- The canonical extremal weight vector `(1, ..., 1, η, 0, ..., 0)` on `Fin (n + 1)` with `r` ones
followed by `η` at index `r` (when `r < n + 1`) and zeros thereafter. -/
def capWeight (n r : ℕ) (η : ℝ) : Fin (n + 1) → ℝ :=
  fun i => if (i : ℕ) < r then 1 else if (i : ℕ) = r then η else 0

/-- The capacity box `Q_χ = {u ∈ [0, 1]^{n+1} : ∑ i, u i ≤ χ}`. -/
def capacityBox (n : ℕ) (χ : ℝ) : Set (Fin (n + 1) → ℝ) :=
  {u | (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧ ∑ i : Fin (n + 1), u i ≤ χ}

lemma continuous_M_var (n : ℕ) : Continuous (M_var (n := n)) := by
  refine Metric.continuous_iff.mpr fun u ε hε => ?_
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  refine ⟨ε / (n + 1 : ℝ), div_pos hε hpos, fun v huv => ?_⟩
  rw [Real.dist_eq]
  have hdiff : A_u v - A_u u = ∑ i : Fin (n + 1), (v i - u i) • A_op i := by
    unfold A_u
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (sub_smul (v i) (u i) (A_op i)).symm
  have hbound : |M_var v - M_var u| ≤ ∑ i : Fin (n + 1), |v i - u i| := by
    calc |M_var v - M_var u|
        = |‖A_u v‖ - ‖A_u u‖| := rfl
      _ ≤ ‖A_u v - A_u u‖ := abs_norm_sub_norm_le _ _
      _ = ‖∑ i : Fin (n + 1), (v i - u i) • A_op i‖ := by rw [hdiff]
      _ ≤ ∑ i : Fin (n + 1), ‖(v i - u i) • A_op i‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin (n + 1), |v i - u i| := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul, Real.norm_eq_abs]
          calc |v i - u i| * ‖A_op i‖ ≤ |v i - u i| * 1 :=
                mul_le_mul_of_nonneg_left (A_op_norm_le_one i) (abs_nonneg _)
            _ = |v i - u i| := mul_one _
  have hsum_lt : ∑ i : Fin (n + 1), |v i - u i| < ε := by
    have hcoord : ∀ i : Fin (n + 1), |v i - u i| < ε / (n + 1 : ℝ) := fun i => by
      have h1 : dist (v i) (u i) ≤ dist v u := dist_le_pi_dist v u i
      rw [Real.dist_eq] at h1
      exact lt_of_le_of_lt h1 huv
    calc ∑ i : Fin (n + 1), |v i - u i|
        < ∑ _i : Fin (n + 1), (ε / (n + 1 : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => hcoord i
      _ = (n + 1 : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos)
  exact lt_of_le_of_lt hbound hsum_lt

lemma singleton_isIndep {k : ℕ} {Γ : FinGraph k} (hloop : ∀ i, ¬ Γ.adj i i) (i : Fin k) :
    IsIndep Γ {i} := by
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  rw [ha, hb]
  exact hloop i

lemma DetectorPolytope_subset_unitCube {n : ℕ} {Γ : FinGraph (n + 1)}
    (hloop : ∀ i, ¬ Γ.adj i i) :
    DetectorPolytope Γ ⊆ unitCube (n + 1) := by
  intro u hu i _
  refine ⟨hu.1 i, ?_⟩
  have h1 := hu.2 {i} (singleton_isIndep hloop i)
  simpa using h1

lemma DetectorPolytope_isClosed {n : ℕ} (Γ : FinGraph (n + 1)) :
    IsClosed (DetectorPolytope Γ) := by
  have heq : DetectorPolytope Γ =
      (⋂ i : Fin (n + 1), {u : Fin (n + 1) → ℝ | 0 ≤ u i}) ∩
      (⋂ I : {I : Finset (Fin (n + 1)) // IsIndep Γ I},
        {u : Fin (n + 1) → ℝ | ∑ i ∈ I.1, u i ≤ 1}) := by
    ext u
    simp only [DetectorPolytope, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  · exact isClosed_iInter fun I =>
      isClosed_le (by fun_prop) continuous_const

lemma DetectorPolytope_isCompact {n : ℕ} {Γ : FinGraph (n + 1)} (hloop : ∀ i, ¬ Γ.adj i i) :
    IsCompact (DetectorPolytope Γ) :=
  (unitCube_isCompact (n + 1)).of_isClosed_subset (DetectorPolytope_isClosed Γ)
    (DetectorPolytope_subset_unitCube hloop)

lemma zero_mem_DetectorPolytope {n : ℕ} (Γ : FinGraph (n + 1)) :
    (0 : Fin (n + 1) → ℝ) ∈ DetectorPolytope Γ :=
  ⟨fun _ => le_rfl, fun _ _ => by simp⟩

lemma M_graph_attained {n : ℕ} {Γ : FinGraph (n + 1)} (hloop : ∀ i, ¬ Γ.adj i i) :
    ∃ u ∈ DetectorPolytope Γ, M_var u = M_graph Γ ∧ ∀ v ∈ DetectorPolytope Γ, M_var v ≤ M_var u := by
  have hcomp := DetectorPolytope_isCompact hloop
  have hne : (DetectorPolytope Γ).Nonempty := ⟨0, zero_mem_DetectorPolytope Γ⟩
  obtain ⟨u, hu_mem, hu_max⟩ := hcomp.exists_isMaxOn hne (continuous_M_var n).continuousOn
  have hle : ∀ v ∈ DetectorPolytope Γ, M_var v ≤ M_var u := fun v hv => hu_max hv
  have hsup : M_var u = M_graph Γ := by
    unfold M_graph
    refine le_antisymm ?_ ?_
    · exact le_csSup ⟨M_var u, by rintro _ ⟨v, hv, rfl⟩; exact hle v hv⟩ ⟨u, hu_mem, rfl⟩
    · exact csSup_le (hne.image M_var) (by rintro _ ⟨v, hv, rfl⟩; exact hle v hv)
  exact ⟨u, hu_mem, hsup, hle⟩

lemma indVec_mem_DetectorPolytope_of_clique {n : ℕ} {Γ : FinGraph (n + 1)}
    {K : Finset (Fin (n + 1))} (hK : IsClique Γ K) :
    indVec K ∈ DetectorPolytope Γ := by
  refine ⟨indVec_nonneg K, fun I hI => ?_⟩
  have hcard : (I ∩ K).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hne
    rw [Finset.mem_inter] at ha hb
    exact hI a ha.1 b hb.1 (hK a ha.2 b hb.2 hne)
  have hsum : ∑ i ∈ I, indVec K i = ((I ∩ K).card : ℝ) := by
    classical
    simp only [indVec]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
  rw [hsum]
  exact_mod_cast hcard

lemma DetectorPolytope_subset_capacityBox {n : ℕ} {Γ : FinGraph (n + 1)} {χ : ℝ}
    (hloop : ∀ i, ¬ Γ.adj i i) (hfc : HasFractionalColoring Γ χ) :
    DetectorPolytope Γ ⊆ capacityBox n χ := by
  obtain ⟨w, hw0, hw_indep, hcov, htot⟩ := hfc
  intro u hu
  refine ⟨fun i => DetectorPolytope_subset_unitCube hloop hu i (Set.mem_univ i), ?_⟩
  have hstep1 : ∑ i : Fin (n + 1), u i ≤
      ∑ i : Fin (n + 1), u i * ∑ I ∈ Finset.univ.filter (fun I => i ∈ I), w I := by
    refine Finset.sum_le_sum fun i _ => ?_
    calc u i = u i * 1 := (mul_one _).symm
      _ ≤ u i * ∑ I ∈ Finset.univ.filter (fun I => i ∈ I), w I :=
          mul_le_mul_of_nonneg_left (hcov i) (hu.1 i)
  have hswap : ∑ i : Fin (n + 1), u i * ∑ I ∈ Finset.univ.filter (fun I => i ∈ I), w I =
      ∑ I : Finset (Fin (n + 1)), w I * ∑ i ∈ I, u i := by
    simp_rw [Finset.mul_sum]
    have h1 : ∀ i : Fin (n + 1),
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin (n + 1)) => i ∈ I), u i * w I =
        ∑ I : Finset (Fin (n + 1)), if i ∈ I then u i * w I else 0 := fun i =>
      Finset.sum_filter _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin (n + 1) => i ∈ I) = I := by
      ext i; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hstep2 : ∑ I : Finset (Fin (n + 1)), w I * ∑ i ∈ I, u i ≤ ∑ I : Finset (Fin (n + 1)), w I := by
    refine Finset.sum_le_sum fun I _ => ?_
    by_cases h0 : w I = 0
    · rw [h0, zero_mul]
    · calc w I * ∑ i ∈ I, u i ≤ w I * 1 := mul_le_mul_of_nonneg_left (hu.2 I (hw_indep I h0)) (hw0 I)
        _ = w I := mul_one _
  linarith

lemma capacityBox_isCompact (n : ℕ) (χ : ℝ) : IsCompact (capacityBox n χ) := by
  have hsub : capacityBox n χ ⊆ unitCube (n + 1) := fun u hu i _ => hu.1 i
  have hcl : IsClosed (capacityBox n χ) := by
    have heq : capacityBox n χ =
        (⋂ i : Fin (n + 1), {u : Fin (n + 1) → ℝ | 0 ≤ u i ∧ u i ≤ 1}) ∩
        {u : Fin (n + 1) → ℝ | ∑ i : Fin (n + 1), u i ≤ χ} := by
      ext u; simp [capacityBox]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i =>
        (isClosed_le continuous_const (continuous_apply i)).inter
          (isClosed_le (continuous_apply i) continuous_const)
    · exact isClosed_le (by fun_prop) continuous_const
  exact (unitCube_isCompact (n + 1)).of_isClosed_subset hcl hsub

lemma capWeight_mem_capacityBox {n r : ℕ} {η : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    capWeight n r η ∈ capacityBox n ((r : ℝ) + η) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold capWeight; split_ifs <;> constructor <;> linarith
  · unfold capWeight
    have hsplit : ∑ i : Fin (n + 1), (if (i : ℕ) < r then (1 : ℝ) else if (i : ℕ) = r then η else 0) =
        ∑ i : Fin (n + 1), (if (i : ℕ) < r then (1 : ℝ) else 0) +
        ∑ i : Fin (n + 1), (if (i : ℕ) = r then η else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : (i : ℕ) < r
      · have h2 : (i : ℕ) ≠ r := ne_of_lt h1
        simp [h1, h2]
      · simp [h1]
    rw [hsplit]
    have hcard1 : ∑ i : Fin (n + 1), (if (i : ℕ) < r then (1 : ℝ) else 0) ≤ (r : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hc : (Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)).card ≤ r := by
        have hsub : (Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)).image Fin.val ⊆ Finset.range r := by
          intro m hm
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        calc (Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)).card
            = ((Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range r).card := Finset.card_le_card hsub
          _ = r := Finset.card_range r
      exact_mod_cast hc
    have hcard2 : ∑ i : Fin (n + 1), (if (i : ℕ) = r then η else 0) ≤ η := by
      by_cases hr : r < n + 1
      · have heq : ∑ i : Fin (n + 1), (if (i : ℕ) = r then η else 0) = η := by
          rw [Finset.sum_eq_single (⟨r, hr⟩ : Fin (n + 1))]
          · simp
          · intro b _ hb
            have hne : (b : ℕ) ≠ r := fun h => hb (Fin.ext h)
            simp [hne]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        linarith
      · have h0 : ∑ i : Fin (n + 1), (if (i : ℕ) = r then η else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => by simp [show (i : ℕ) ≠ r by omega]
        linarith
    linarith

lemma M_var_capWeight_drop_zero :
    ∀ {m r : ℕ} {η : ℝ}, r + 1 ≤ m + 1 →
      (∀ i : Fin (m + 2), capWeight (m + 1) r η i =
        Fin.snoc (α := fun _ => ℝ) (capWeight m r η) 0 i) := by
  intro m r η hr i
  refine Fin.lastCases ?_ ?_ i
  · simp only [capWeight, Fin.val_last, Fin.snoc_last]
    have h1 : ¬ (m + 1 < r) := by omega
    have h2 : ¬ (m + 1 = r) := by omega
    simp [h1, h2]
  · intro j
    simp only [capWeight, Fin.val_castSucc, Fin.snoc_castSucc]

lemma M_var_capWeight_pos {n r : ℕ} {η : ℝ} (hη0 : 0 ≤ η) (hr : r + 1 ≤ n + 1) :
    M_var (capWeight n r η) = M_var (Fin.snoc (fun _ : Fin r => (1 : ℝ)) η) := by
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    congr 1; ext i; fin_cases i
    simp [capWeight, Fin.snoc]
  | succ m ih =>
    by_cases heq : r = m + 1
    · subst heq
      congr 1; ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [capWeight]
      · intro j; simp [capWeight, j.isLt]
    · have hle : r + 1 ≤ m + 1 := by omega
      have hfn : capWeight (m + 1) r η = Fin.snoc (capWeight m r η) 0 :=
        funext (M_var_capWeight_drop_zero hle)
      rw [hfn, M_var_snoc_zero (fun i => by unfold capWeight; split_ifs <;> linarith)]
      exact ih hle

lemma M_var_capWeight_zero {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r ≤ n + 1) :
    M_var (capWeight n r 0) = Mk r := by
  cases r with
  | zero => omega
  | succ r' =>
    have h1 := M_var_capWeight_pos (n := n) (r := r') (η := 1) zero_le_one hrn
    have heq : capWeight n (r' + 1) 0 = capWeight n r' 1 := by
      ext i; unfold capWeight
      by_cases hlt : (i : ℕ) < r'
      · have hlt' : (i : ℕ) < r' + 1 := by omega
        simp [hlt, hlt']
      · by_cases heqi : (i : ℕ) = r'
        · simp [heqi]
        · have hnot : ¬ (i : ℕ) < r' + 1 := by omega
          simp [hlt, heqi, hnot]
    rw [heq, h1]
    have hsnoc : Fin.snoc (fun _ : Fin r' => (1 : ℝ)) (1 : ℝ) = fun _ : Fin (r' + 1) => (1 : ℝ) := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp
    rw [hsnoc]; rfl

/-- Auxiliary combinatorial characterization: any maximizer `v` of `M_var` on `capacityBox n (r + η)`
has at most one fractional coordinate in `(0, 1)` and attains full sum `∑ i, v i = r + η`,
so `v` is necessarily a coordinate permutation of `capWeight n r η`. -/
theorem capacityBox_maximizer_is_perm {n r : ℕ} {η : ℝ}
    (_hr1 : 1 ≤ r) (hη0 : 0 ≤ η) (hη1 : η < 1) (hsum_le : (r : ℝ) + η ≤ (n + 1 : ℝ))
    {v : Fin (n + 1) → ℝ} (hv_mem : v ∈ capacityBox n ((r : ℝ) + η))
    (hv_max : ∀ u ∈ capacityBox n ((r : ℝ) + η), M_var u ≤ M_var v) :
    ∃ σ : Equiv.Perm (Fin (n + 1)), v = capWeight n r η ∘ σ := by
  -- Step 1: At most one coordinate of `v` lies in `(0, 1)`, by non-proportional perturbation + strict subadditivity!
  have hat_most_one : ∀ i j : Fin (n + 1),
      0 < v i → v i < 1 → 0 < v j → v j < 1 → i = j := by
    intro i j hi0 hi1 hj0 hj1
    by_contra hij
    let ε : ℝ := (1 / 2) * min (min (v i) (1 - v i)) (min (v j) (1 - v j))
    have hε_pos : 0 < ε := by
      have h1 : 0 < min (v i) (1 - v i) := lt_min hi0 (sub_pos.mpr hi1)
      have h2 : 0 < min (v j) (1 - v j) := lt_min hj0 (sub_pos.mpr hj1)
      have h3 : 0 < min (min (v i) (1 - v i)) (min (v j) (1 - v j)) := lt_min h1 h2
      dsimp only [ε]; linarith
    have hε_vi : ε < v i := by
      have h1 : min (min (v i) (1 - v i)) (min (v j) (1 - v j)) ≤ v i :=
        le_trans (min_le_left _ _) (min_le_left _ _)
      dsimp only [ε]; linarith [hε_pos]
    have hε_1vi : ε < 1 - v i := by
      have h1 : min (min (v i) (1 - v i)) (min (v j) (1 - v j)) ≤ 1 - v i :=
        le_trans (min_le_left _ _) (min_le_right _ _)
      dsimp only [ε]; linarith [hε_pos]
    have hε_vj : ε < v j := by
      have h1 : min (min (v i) (1 - v i)) (min (v j) (1 - v j)) ≤ v j :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      dsimp only [ε]; linarith [hε_pos]
    have hε_1vj : ε < 1 - v j := by
      have h1 : min (min (v i) (1 - v i)) (min (v j) (1 - v j)) ≤ 1 - v j :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      dsimp only [ε]; linarith [hε_pos]
    let vp : Fin (n + 1) → ℝ := fun k => if k = i then v i + ε else if k = j then v j - ε else v k
    let vm : Fin (n + 1) → ℝ := fun k => if k = i then v i - ε else if k = j then v j + ε else v k
    have hvp_sum : ∑ k : Fin (n + 1), vp k = ∑ k : Fin (n + 1), v k := by
      have hdiff : ∑ k : Fin (n + 1), (vp k - v k) = 0 := by
        have h1 : ∀ k : Fin (n + 1), vp k - v k = (if k = i then ε else 0) + (if k = j then -ε else 0) := by
          intro k; simp only [vp]
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    have hvm_sum : ∑ k : Fin (n + 1), vm k = ∑ k : Fin (n + 1), v k := by
      have hdiff : ∑ k : Fin (n + 1), (vm k - v k) = 0 := by
        have h1 : ∀ k : Fin (n + 1), vm k - v k = (if k = i then -ε else 0) + (if k = j then ε else 0) := by
          intro k; simp only [vm]
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkj : k = j
            · subst hkj; simp [hki]
            · simp [hki, hkj]
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    have hvp_mem : vp ∈ capacityBox n ((r : ℝ) + η) := by
      refine ⟨fun k => ?_, by rw [hvp_sum]; exact hv_mem.2⟩
      simp only [vp]; split_ifs
      · constructor <;> linarith
      · constructor <;> linarith
      · exact hv_mem.1 k
    have hvm_mem : vm ∈ capacityBox n ((r : ℝ) + η) := by
      refine ⟨fun k => ?_, by rw [hvm_sum]; exact hv_mem.2⟩
      simp only [vm]; split_ifs
      · constructor <;> linarith
      · constructor <;> linarith
      · exact hv_mem.1 k
    have hmid : v = ((1 / 2 : ℝ) • vp) + ((1 / 2 : ℝ) • vm) := by
      ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vp, vm]
      by_cases hki : k = i
      · subst hki; simp; ring
      · by_cases hkj : k = j
        · subst hkj; simp [hki]; ring
        · simp [hki, hkj]; ring
    have hnot_prop : ¬ ∃ c : ℝ, 0 < c ∧ (1 / 2 : ℝ) • vp = c • ((1 / 2 : ℝ) • vm) := by
      rintro ⟨c, hc0, hprop⟩
      have hji : j ≠ i := fun h => hij h.symm
      have hi_eq := congrFun hprop i
      have hj_eq := congrFun hprop j
      simp only [Pi.smul_apply, smul_eq_mul, vp, vm, ↓reduceIte, hji] at hi_eq hj_eq
      have hvi_m : 0 < v i - ε := by linarith
      have hvj_m : 0 < v j - ε := by linarith
      have hc_gt1 : 1 < c := by nlinarith
      have hc_lt1 : c < 1 := by nlinarith
      linarith
    have hle_sum : M_var v ≤ M_var ((1 / 2 : ℝ) • vp) + M_var ((1 / 2 : ℝ) • vm) := by
      conv_lhs => rw [hmid]
      exact M_var_add_le _ _
    have hne_sum : M_var v ≠ M_var ((1 / 2 : ℝ) • vp) + M_var ((1 / 2 : ℝ) • vm) := by
      intro heq
      rw [hmid] at heq
      have hsub := (strict_subadditivity_iff_proportional
        (fun k => mul_nonneg (by norm_num) (hvp_mem.1 k).1)
        (fun k => mul_nonneg (by norm_num) (hvm_mem.1 k).1)
        ⟨i, by simp only [vp, ↓reduceIte]; linarith⟩
        ⟨i, by simp only [vm, ↓reduceIte]; linarith⟩).mp heq
      exact hnot_prop hsub
    have hlt_sum : M_var v < (1 / 2 : ℝ) * M_var vp + (1 / 2 : ℝ) * M_var vm := by
      have h1 := lt_of_le_of_ne hle_sum hne_sum
      rwa [M_var_smul (by norm_num), M_var_smul (by norm_num)] at h1
    have hmax_p := hv_max vp hvp_mem
    have hmax_m := hv_max vm hvm_mem
    linarith
  -- Step 2: Full capacity `∑ i, v i = r + η`, by `strict_coord_mono_all`!
  have hsum_eq : ∑ i : Fin (n + 1), v i = (r : ℝ) + η := by
    refine le_antisymm hv_mem.2 ?_
    by_contra hlt; push Not at hlt
    have hex_lt1 : ∃ i₀ : Fin (n + 1), v i₀ < 1 := by
      by_contra hall; push Not at hall
      have hge : (n + 1 : ℝ) ≤ ∑ i : Fin (n + 1), v i := by
        calc (n + 1 : ℝ) = ∑ _i : Fin (n + 1), (1 : ℝ) := by simp
          _ ≤ ∑ i : Fin (n + 1), v i := Finset.sum_le_sum fun i _ => hall i
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_lt1
    let δ : ℝ := min (1 - v i₀) (((r : ℝ) + η) - ∑ i : Fin (n + 1), v i)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hi₀) (sub_pos.mpr hlt)
    let v' : Fin (n + 1) → ℝ := fun k => if k = i₀ then v i₀ + δ else v k
    have hv'_sum : ∑ k : Fin (n + 1), v' k = (∑ k : Fin (n + 1), v k) + δ := by
      have hdiff : ∑ k : Fin (n + 1), (v' k - v k) = δ := by
        have h1 : ∀ k : Fin (n + 1), v' k - v k = if k = i₀ then δ else 0 := fun k => by
          by_cases hk : k = i₀
          · subst hk; simp [v']
          · simp [v', hk]
        simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [Finset.sum_sub_distrib] at hdiff; linarith
    have hv'_mem : v' ∈ capacityBox n ((r : ℝ) + η) := by
      refine ⟨fun k => ?_, ?_⟩
      · by_cases hk : k = i₀
        · subst hk; simp only [v', ↓reduceIte]
          exact ⟨by linarith [(hv_mem.1 k).1], by linarith [min_le_left (1 - v k) (((r : ℝ) + η) - ∑ i, v i)]⟩
        · simp only [v', hk, ↓reduceIte]; exact hv_mem.1 k
      · rw [hv'_sum]; linarith [min_le_right (1 - v i₀) (((r : ℝ) + η) - ∑ i, v i)]
    have hstrict := strict_coord_mono_all (u := v) (v := v') (fun k => (hv_mem.1 k).1)
      (fun k => by
        by_cases hk : k = i₀
        · subst hk; simp only [v', ↓reduceIte]; linarith
        · simp only [v', hk, ↓reduceIte]; exact le_rfl)
      ⟨i₀, by simp only [v', ↓reduceIte]; linarith⟩
    linarith [hv_max v' hv'_mem]
  -- Step 3: Partition coordinates into `S1 = {i | v i = 1}`, `Sf = {i | 0 < v i ∧ v i < 1}`, `S0 = {i | v i = 0}`!
  let S1 : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => v i = 1)
  let Sf : Finset (Fin (n + 1)) := Finset.univ.filter (fun i => 0 < v i ∧ v i < 1)
  have hSf_card : Sf.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact hat_most_one a b ha'.1 ha'.2 hb'.1 hb'.2
  have hsum_decomp : ∑ i : Fin (n + 1), v i = (S1.card : ℝ) + ∑ i ∈ Sf, v i := by
    have hdisj : Disjoint S1 Sf := Finset.disjoint_filter.mpr fun i _ h1 h2 => ne_of_lt h2.2 h1
    rw [← Finset.sum_add_sum_compl (S1 ∪ Sf) v]
    have hzero : ∑ i ∈ (S1 ∪ Sf)ᶜ, v i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_compl, Finset.mem_union] at hi
      push Not at hi
      have h1 : v i ≠ 1 := fun h => hi.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have h2 : ¬ (0 < v i ∧ v i < 1) := fun h => hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      have hbounds := hv_mem.1 i
      have hlt1 : v i < 1 := lt_of_le_of_ne hbounds.2 h1
      by_contra hne0
      exact h2 ⟨lt_of_le_of_ne hbounds.1 (Ne.symm hne0), hlt1⟩
    rw [hzero, add_zero, Finset.sum_union hdisj]
    have hS1 : ∑ i ∈ S1, v i = (S1.card : ℝ) := by
      calc ∑ i ∈ S1, v i = ∑ _i ∈ S1, (1 : ℝ) :=
            Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2
        _ = (S1.card : ℝ) := by simp
    rw [hS1]
  have hSf_lt1 : ∑ i ∈ Sf, v i < 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSf_card with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty]; exact zero_lt_one
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
      rw [hj₀, Finset.sum_singleton]
      have hj : j₀ ∈ Sf := by rw [hj₀]; exact Finset.mem_singleton_self j₀
      exact (Finset.mem_filter.mp hj).2.2
  have hSf_nn : 0 ≤ ∑ i ∈ Sf, v i := Finset.sum_nonneg fun i hi => le_of_lt (Finset.mem_filter.mp hi).2.1
  have hS1_eq_r : S1.card = r := by
    have heq_real : (S1.card : ℝ) + ∑ i ∈ Sf, v i = (r : ℝ) + η := by linarith
    have hlt_up : (S1.card : ℝ) < (r : ℝ) + 1 := by linarith
    have hlt_dn : (r : ℝ) < (S1.card : ℝ) + 1 := by linarith
    have h1 : S1.card < r + 1 := by exact_mod_cast hlt_up
    have h2 : r < S1.card + 1 := by exact_mod_cast hlt_dn
    omega
  have hSf_sum_eq : ∑ i ∈ Sf, v i = η := by
    have hcast : (S1.card : ℝ) = (r : ℝ) := by exact_mod_cast hS1_eq_r
    linarith
  -- Construct permutation `σ : Equiv.Perm (Fin (n + 1))` mapping `S1` to `{i | i < r}` and `Sf` to `{r}` (if `η > 0`)!
  let T1 : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)
  have hr_le : r ≤ n + 1 := by
    have h1 : (r : ℝ) ≤ (n + 1 : ℝ) := by linarith
    exact_mod_cast h1
  have hT1_card : T1.card = r := by
    have himg : T1.image Fin.val = Finset.range r := by
      ext m; simp only [T1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
    rw [← Finset.card_image_of_injective T1 Fin.val_injective, himg, Finset.card_range]
  by_cases hη_zero : η = 0
  · subst hη_zero
    have hSf_empty : Sf = ∅ := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSf_card with hc0 | hc1
      · exact Finset.card_eq_zero.mp hc0
      · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
        rw [hj₀, Finset.sum_singleton] at hSf_sum_eq
        have hj : j₀ ∈ Sf := by rw [hj₀]; exact Finset.mem_singleton_self j₀
        linarith [(Finset.mem_filter.mp hj).2.1]
    have hcard_eq : S1.card = T1.card := by rw [hS1_eq_r, hT1_card]
    have hcard_compl : S1ᶜ.card = T1ᶜ.card := by
      rw [Finset.card_compl, Finset.card_compl, hcard_eq]
    let e1 : {i // i ∈ S1} ≃ {i // i ∈ T1} := Fintype.equivOfCardEq (by simp [hcard_eq])
    have hcard_not : ∀ A : Finset (Fin (n + 1)), Fintype.card {i // i ∉ A} = Aᶜ.card := fun A => by
      rw [← Fintype.card_coe Aᶜ]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mpr hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mp hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let e2 : {i // i ∉ S1} ≃ {i // i ∉ T1} := Fintype.equivOfCardEq (by
      rw [hcard_not S1, hcard_not T1, hcard_compl])
    let σ_eq : Equiv.Perm (Fin (n + 1)) :=
      (Equiv.sumCompl (· ∈ S1)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T1)))
    refine ⟨σ_eq, ?_⟩
    ext i
    simp only [Function.comp_apply, capWeight]
    by_cases hi : i ∈ S1
    · have hσi : σ_eq i ∈ T1 := by
        have h1 : σ_eq i = (e1 ⟨i, hi⟩).1 := by simp [σ_eq, Equiv.sumCompl, hi]
        rw [h1]; exact (e1 ⟨i, hi⟩).2
      have hlt : ((σ_eq i : Fin (n + 1)) : ℕ) < r := (Finset.mem_filter.mp hσi).2
      simp only [hlt, ↓reduceIte]
      exact (Finset.mem_filter.mp hi).2
    · have hσi : σ_eq i ∉ T1 := by
        have h1 : σ_eq i = (e2 ⟨i, hi⟩).1 := by simp [σ_eq, Equiv.sumCompl, hi]
        rw [h1]; exact (e2 ⟨i, hi⟩).2
      have hnot : ¬ ((σ_eq i : Fin (n + 1)) : ℕ) < r := fun h =>
        hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp only [hnot, ↓reduceIte]
      have hvi0 : v i = 0 := by
        have hne1 : v i ≠ 1 := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hnotf : i ∉ Sf := by rw [hSf_empty]; simp
        have hbounds := hv_mem.1 i
        by_contra hne0
        exact hnotf (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          lt_of_le_of_ne hbounds.1 (Ne.symm hne0), lt_of_le_of_ne hbounds.2 hne1⟩)
      rw [hvi0]; split_ifs <;> rfl
  · -- Case `η > 0`: `Sf = {j₀}` with `v j₀ = η`, and `r < n + 1`!
    have hη_pos : 0 < η := lt_of_le_of_ne hη0 (Ne.symm hη_zero)
    have hr_lt : r < n + 1 := by
      have h1 : (r : ℝ) < (n + 1 : ℝ) := by linarith
      exact_mod_cast h1
    have hSf_one : Sf.card = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hSf_card with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0, Finset.sum_empty] at hSf_sum_eq; linarith
      · exact hc1
    obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hSf_one
    have hvj₀ : v j₀ = η := by rwa [hj₀_eq, Finset.sum_singleton] at hSf_sum_eq
    have hj₀_not_S1 : j₀ ∉ S1 := by
      intro h; have h1 := (Finset.mem_filter.mp h).2; linarith
    let r_fin : Fin (n + 1) := ⟨r, hr_lt⟩
    have hr_not_T1 : r_fin ∉ T1 := by
      simp [T1, r_fin]
    let S0 : Finset (Fin (n + 1)) := (insert j₀ S1)ᶜ
    let T0 : Finset (Fin (n + 1)) := (insert r_fin T1)ᶜ
    have hcard_S1T1 : S1.card = T1.card := by rw [hS1_eq_r, hT1_card]
    have hcard_S0T0 : S0.card = T0.card := by
      simp only [S0, T0, Finset.card_compl, Finset.card_insert_of_notMem hj₀_not_S1,
        Finset.card_insert_of_notMem hr_not_T1, hcard_S1T1]
    let e1 : {i // i ∈ S1} ≃ {i // i ∈ T1} := Fintype.equivOfCardEq (by simp [hcard_S1T1])
    let e0 : {i // i ∈ S0} ≃ {i // i ∈ T0} := Fintype.equivOfCardEq (by simp [hcard_S0T0])
    -- Build explicit bijection `Fin (n + 1) ≃ Fin (n + 1)` mapping `S1 ↦ T1`, `j₀ ↦ r_fin`, `S0 ↦ T0`!
    let toF : Fin (n + 1) → Fin (n + 1) := fun i =>
      if h1 : i ∈ S1 then (e1 ⟨i, h1⟩).1
      else if h2 : i = j₀ then r_fin
      else (e0 ⟨i, by simp [S0, h1, h2]⟩).1
    let invF : Fin (n + 1) → Fin (n + 1) := fun k =>
      if h1 : k ∈ T1 then (e1.symm ⟨k, h1⟩).1
      else if h2 : k = r_fin then j₀
      else (e0.symm ⟨k, by simp [T0, h1, h2]⟩).1
    have hleft : Function.LeftInverse invF toF := fun i => by
      simp only [toF, invF]
      by_cases h1 : i ∈ S1
      · simp only [h1, ↓reduceDIte, (e1 ⟨i, h1⟩).2]
        exact congrArg Subtype.val (e1.symm_apply_apply ⟨i, h1⟩)
      · by_cases h2 : i = j₀
        · subst h2; simp [h1, hr_not_T1]
        · have hmem0 : i ∈ S0 := by simp [S0, h1, h2]
          have hT0 := (e0 ⟨i, hmem0⟩).2
          have hnot1 : (e0 ⟨i, hmem0⟩).1 ∉ T1 := by
            intro h; exact (Finset.mem_compl.mp hT0) (Finset.mem_insert_of_mem h)
          have hne_r : (e0 ⟨i, hmem0⟩).1 ≠ r_fin := by
            intro h; exact (Finset.mem_compl.mp hT0) (by rw [h]; exact Finset.mem_insert_self _ _)
          simp only [h1, h2, ↓reduceDIte, hnot1, hne_r]
          exact congrArg Subtype.val (e0.symm_apply_apply ⟨i, hmem0⟩)
    have hright : Function.RightInverse invF toF := fun k => by
      simp only [toF, invF]
      by_cases h1 : k ∈ T1
      · simp only [h1, ↓reduceDIte, (e1.symm ⟨k, h1⟩).2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨k, h1⟩)
      · by_cases h2 : k = r_fin
        · subst h2; simp [h1, hj₀_not_S1]
        · have hmem0 : k ∈ T0 := by simp [T0, h1, h2]
          have hS0 := (e0.symm ⟨k, hmem0⟩).2
          have hnot1 : (e0.symm ⟨k, hmem0⟩).1 ∉ S1 := by
            intro h; exact (Finset.mem_compl.mp hS0) (Finset.mem_insert_of_mem h)
          have hne_j : (e0.symm ⟨k, hmem0⟩).1 ≠ j₀ := by
            intro h; exact (Finset.mem_compl.mp hS0) (by rw [h]; exact Finset.mem_insert_self _ _)
          simp only [h1, h2, ↓reduceDIte, hnot1, hne_j]
          exact congrArg Subtype.val (e0.apply_symm_apply ⟨k, hmem0⟩)
    let σ : Equiv.Perm (Fin (n + 1)) := ⟨toF, invF, hleft, hright⟩
    refine ⟨σ, ?_⟩
    ext i
    simp only [Function.comp_apply, capWeight, σ, Equiv.coe_fn_mk, toF]
    by_cases h1 : i ∈ S1
    · simp only [h1, ↓reduceDIte]
      have hlt : ((e1 ⟨i, h1⟩).1 : ℕ) < r := (Finset.mem_filter.mp (e1 ⟨i, h1⟩).2).2
      simp only [hlt, ↓reduceIte]
      exact (Finset.mem_filter.mp h1).2
    · by_cases h2 : i = j₀
      · subst h2; simp [h1, r_fin, hvj₀]
      · simp only [h1, h2, ↓reduceDIte]
        have hmem0 : i ∈ S0 := by simp [S0, h1, h2]
        have hT0 := (e0 ⟨i, hmem0⟩).2
        have hnot1 : ¬ ((e0 ⟨i, hmem0⟩).1 : ℕ) < r := fun h =>
          (Finset.mem_compl.mp hT0) (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hne_r : ((e0 ⟨i, hmem0⟩).1 : ℕ) ≠ r := fun h =>
          (Finset.mem_compl.mp hT0) (by
            have heq : (e0 ⟨i, hmem0⟩).1 = r_fin := Fin.ext h
            rw [heq]; exact Finset.mem_insert_self _ _)
        simp only [hnot1, hne_r, ↓reduceIte]
        have hne1 : v i ≠ 1 := fun h => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
        have hnotf : i ∉ Sf := by rw [hj₀_eq, Finset.mem_singleton]; exact h2
        have hbounds := hv_mem.1 i
        by_contra hne0
        exact hnotf (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          lt_of_le_of_ne hbounds.1 (Ne.symm hne0), lt_of_le_of_ne hbounds.2 hne1⟩)

lemma M_var_le_capWeight_on_capacityBox {n r : ℕ} {η : ℝ}
    (hr1 : 1 ≤ r) (hη0 : 0 ≤ η) (hη1 : η < 1) (hsum_le : (r : ℝ) + η ≤ (n + 1 : ℝ)) :
    (∀ u ∈ capacityBox n ((r : ℝ) + η), M_var u ≤ M_var (capWeight n r η)) ∧
    (∀ u ∈ capacityBox n ((r : ℝ) + η),
      M_var u = M_var (capWeight n r η) → ∃ σ : Equiv.Perm (Fin (n + 1)), u = capWeight n r η ∘ σ) := by
  have hcomp := capacityBox_isCompact n ((r : ℝ) + η)
  have hcap_mem : capWeight n r η ∈ capacityBox n ((r : ℝ) + η) :=
    capWeight_mem_capacityBox hη0 (le_of_lt hη1)
  obtain ⟨v, hv_mem, hv_max⟩ := hcomp.exists_isMaxOn ⟨capWeight n r η, hcap_mem⟩
    (continuous_M_var n).continuousOn
  obtain ⟨σv, hσv⟩ := capacityBox_maximizer_is_perm hr1 hη0 hη1 hsum_le hv_mem (fun u hu => hv_max hu)
  have hcap_nn : ∀ i, 0 ≤ capWeight n r η i := fun i => by unfold capWeight; split_ifs <;> linarith
  have hMv_eq : M_var v = M_var (capWeight n r η) := by
    rw [hσv]; exact M_var_perm hcap_nn σv
  have hle : ∀ u ∈ capacityBox n ((r : ℝ) + η), M_var u ≤ M_var (capWeight n r η) := fun u hu => by
    rw [← hMv_eq]; exact hv_max hu
  refine ⟨hle, fun u hu heq => ?_⟩
  exact capacityBox_maximizer_is_perm hr1 hη0 hη1 hsum_le hu (fun w hw => by rw [heq]; exact hle w hw)

/-- **Paper II New Theorem (Strict Fractional-Chromatic Inequality):**
For every simple graph `Γ` on `n + 1` vertices admitting a fractional coloring of non-integer total
weight `r + η` (`r ≥ 1`, `0 < η < 1`, `r + 1 ≤ n + 1`), the exact graph variational constant obeys
the **strict** inequality `M_graph Γ < M(1, ..., 1, η)` (with `r` ones and one weight `η`). -/
theorem strict_fractional_chromatic_bound {n r : ℕ} {η : ℝ}
    {Γ : FinGraph (n + 1)} (hloop : ∀ i, ¬ Γ.adj i i) (hsymm : ∀ i j, Γ.adj i j → Γ.adj j i)
    (hr1 : 1 ≤ r) (hη0 : 0 < η) (hη1 : η < 1) (hr_lt : r + 1 ≤ n + 1)
    (hfc : HasFractionalColoring Γ ((r : ℝ) + η)) :
    M_graph Γ < M_var (Fin.snoc (fun _ : Fin r => (1 : ℝ)) η) := by
  have hsum_le : (r : ℝ) + η ≤ (n + 1 : ℝ) := by
    have h1 : (r : ℝ) + 1 ≤ (n + 1 : ℝ) := by exact_mod_cast hr_lt
    linarith
  rw [← M_var_capWeight_pos (le_of_lt hη0) hr_lt]
  obtain ⟨u, hu_mem, hu_sup, _⟩ := M_graph_attained hloop
  have hu_box : u ∈ capacityBox n ((r : ℝ) + η) :=
    DetectorPolytope_subset_capacityBox hloop hfc hu_mem
  have hcap := M_var_le_capWeight_on_capacityBox (n := n) hr1 (le_of_lt hη0) hη1 hsum_le
  rw [← hu_sup]
  refine lt_of_le_of_ne (hcap.1 u hu_box) fun heq => ?_
  obtain ⟨σ, hσ⟩ := hcap.2 u hu_box heq
  -- Support `K := {i | (σ i : ℕ) ≤ r}` has size `r + 1`, and every pair of vertices in `K` has sum ≥ 1 + η > 1!
  let K : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => (σ i : ℕ) ≤ r)
  have hK_clique : IsClique Γ K := by
    intro a ha b hb hab
    have hσa : (σ a : ℕ) ≤ r := (Finset.mem_filter.mp ha).2
    have hσb : (σ b : ℕ) ≤ r := (Finset.mem_filter.mp hb).2
    have hσne : (σ a : ℕ) ≠ (σ b : ℕ) := fun h => hab (σ.injective (Fin.ext h))
    have hsum_gt1 : 1 < u a + u b := by
      rw [hσ]; simp only [Function.comp_apply, capWeight]
      by_cases ha_lt : (σ a : ℕ) < r
      · by_cases hb_lt : (σ b : ℕ) < r
        · simp [ha_lt, hb_lt]
        · have hb_eq : (σ b : ℕ) = r := by omega
          simp [ha_lt, hb_eq]; linarith
      · have ha_eq : (σ a : ℕ) = r := by omega
        have hb_lt : (σ b : ℕ) < r := by omega
        simp [ha_eq, hb_lt]; linarith
    -- If `{a, b}` were independent, `u a + u b ≤ 1`, contradiction!
    by_contra hnot_adj
    have hind : IsIndep Γ {a, b} := by
      intro x hx y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hloop _
      · exact hnot_adj
      · exact fun h => hnot_adj (hsymm _ _ h)
      · exact hloop _
    have hle1 := hu_mem.2 {a, b} hind
    rw [Finset.sum_pair hab] at hle1
    linarith
  have hK_card : K.card = r + 1 := by
    have himg : K.image (fun i => (σ i : ℕ)) = Finset.range (r + 1) := by
      ext m; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hm
        refine ⟨σ.symm ⟨m, by omega⟩, ?_, ?_⟩
        · simp; omega
        · simp
    have hinj : Function.Injective (fun i : Fin (n + 1) => (σ i : ℕ)) :=
      Fin.val_injective.comp σ.injective
    rw [← Finset.card_image_of_injective K hinj, himg, Finset.card_range]
  -- Yet `indVec K ∈ DetectorPolytope Γ ⊆ capacityBox n (r + η)` forces `(K.card : ℝ) ≤ r + η`!
  have hind_box := DetectorPolytope_subset_capacityBox hloop hfc (indVec_mem_DetectorPolytope_of_clique hK_clique)
  have hsum_ind : ∑ i : Fin (n + 1), indVec K i = (K.card : ℝ) := by
    classical
    simp only [indVec]
    rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hle_chi : ((r + 1 : ℕ) : ℝ) ≤ (r : ℝ) + η := by
    rw [← hK_card, ← hsum_ind]; exact hind_box.2
  push_cast at hle_chi
  linarith

/-- **Paper II New Theorem (Integer Fractional-Chromatic Equality Criterion):**
For every simple graph `Γ` on `n + 1` vertices admitting a fractional coloring of integer total
weight `r` (`1 ≤ r ≤ n + 1`), we have `M_graph Γ ≤ M_r`, with equality `M_graph Γ = M_r` if and
only if `Γ` contains an `r`-clique (`ω(Γ) = r`). -/
theorem integer_fractional_chromatic_eq_iff_clique {n r : ℕ}
    {Γ : FinGraph (n + 1)} (hloop : ∀ i, ¬ Γ.adj i i) (hsymm : ∀ i j, Γ.adj i j → Γ.adj j i)
    (hr1 : 1 ≤ r) (hrn : r ≤ n + 1)
    (hfc : HasFractionalColoring Γ (r : ℝ)) :
    M_graph Γ ≤ Mk r ∧
      (M_graph Γ = Mk r ↔ ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = r) := by
  have hsum_le : (r : ℝ) + 0 ≤ (n + 1 : ℝ) := by rw [add_zero]; exact_mod_cast hrn
  have hfc' : HasFractionalColoring Γ ((r : ℝ) + 0) := by rwa [add_zero]
  obtain ⟨u, hu_mem, hu_sup, hu_max⟩ := M_graph_attained hloop
  have hu_box : u ∈ capacityBox n ((r : ℝ) + 0) :=
    DetectorPolytope_subset_capacityBox hloop hfc' hu_mem
  have hcap := M_var_le_capWeight_on_capacityBox (n := n) hr1 le_rfl zero_lt_one hsum_le
  have hM_cap : M_var (capWeight n r 0) = Mk r := M_var_capWeight_zero hr1 hrn
  have hle : M_graph Γ ≤ Mk r := by
    rw [← hu_sup, ← hM_cap]; exact hcap.1 u hu_box
  refine ⟨hle, ?_⟩
  constructor
  · intro heq
    rw [← hu_sup, ← hM_cap] at heq
    obtain ⟨σ, hσ⟩ := hcap.2 u hu_box heq
    let K : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => (σ i : ℕ) < r)
    refine ⟨K, ?_, ?_⟩
    · intro a ha b hb hab
      have hσa : (σ a : ℕ) < r := (Finset.mem_filter.mp ha).2
      have hσb : (σ b : ℕ) < r := (Finset.mem_filter.mp hb).2
      have hsum_gt1 : 1 < u a + u b := by
        rw [hσ]; simp only [Function.comp_apply, capWeight, hσa, hσb, ↓reduceIte]; norm_num
      by_contra hnot_adj
      have hind : IsIndep Γ {a, b} := by
        intro x hx y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact hloop _
        · exact hnot_adj
        · exact fun h => hnot_adj (hsymm _ _ h)
        · exact hloop _
      have hle1 := hu_mem.2 {a, b} hind
      rw [Finset.sum_pair hab] at hle1
      linarith
    · have himg : K.image (fun i => (σ i : ℕ)) = Finset.range r := by
        ext m; simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hm; exact ⟨σ.symm ⟨m, by omega⟩, by simp [hm], by simp⟩
      have hinj : Function.Injective (fun i : Fin (n + 1) => (σ i : ℕ)) :=
        Fin.val_injective.comp σ.injective
      rw [← Finset.card_image_of_injective K hinj, himg, Finset.card_range]
  · rintro ⟨K, hK_clique, hK_card⟩
    refine le_antisymm hle ?_
    have hind_mem : indVec K ∈ DetectorPolytope Γ := indVec_mem_DetectorPolytope_of_clique hK_clique
    -- `indVec K` is a coordinate permutation of `capWeight n r 0`, so `M_var (indVec K) = Mk r`!
    let T1 : Finset (Fin (n + 1)) := Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < r)
    have hT1_card : T1.card = r := by
      have himg : T1.image Fin.val = Finset.range r := by
        ext m; simp only [T1, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
      rw [← Finset.card_image_of_injective T1 Fin.val_injective, himg, Finset.card_range]
    have hcard_eq : K.card = T1.card := by rw [hK_card, hT1_card]
    have hcard_not : ∀ A : Finset (Fin (n + 1)), Fintype.card {i // i ∉ A} = Aᶜ.card := fun A => by
      rw [← Fintype.card_coe Aᶜ]
      exact Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mpr hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_compl.mp hx⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    let e1 : {i // i ∈ K} ≃ {i // i ∈ T1} := Fintype.equivOfCardEq (by simp [hcard_eq])
    let e2 : {i // i ∉ K} ≃ {i // i ∉ T1} := Fintype.equivOfCardEq (by
      rw [hcard_not K, hcard_not T1, Finset.card_compl, Finset.card_compl, hcard_eq])
    let σ : Equiv.Perm (Fin (n + 1)) :=
      (Equiv.sumCompl (· ∈ K)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ T1)))
    have hind_eq : indVec K = capWeight n r 0 ∘ σ := by
      classical
      ext i
      simp only [Function.comp_apply, indVec, capWeight]
      by_cases hi : i ∈ K
      · have hσi : σ i ∈ T1 := by
          have h1 : σ i = (e1 ⟨i, hi⟩).1 := by simp [σ, Equiv.sumCompl, hi]
          rw [h1]; exact (e1 ⟨i, hi⟩).2
        simp [hi, (Finset.mem_filter.mp hσi).2]
      · have hσi : σ i ∉ T1 := by
          have h1 : σ i = (e2 ⟨i, hi⟩).1 := by simp [σ, Equiv.sumCompl, hi]
          rw [h1]; exact (e2 ⟨i, hi⟩).2
        have hnot : ¬ ((σ i : Fin (n + 1)) : ℕ) < r := fun h =>
          hσi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        simp only [hi, ↓reduceIte, hnot]
        split_ifs <;> rfl
    have hcap_nn : ∀ i, 0 ≤ capWeight n r 0 i := fun i => by unfold capWeight; split_ifs <;> norm_num
    have hM_ind : M_var (indVec K) = Mk r := by
      rw [hind_eq, M_var_perm hcap_nn σ, hM_cap]
    rw [← hu_sup, ← hM_ind]
    exact hu_max (indVec K) hind_mem

/-! ### Section 2: Real-to-Complex Weyl Essential Spectrum Equivalence (Paper I Theorem 1.2(a)) -/

/-- Complex scalar multiplication `(a + bi) • (x, y) = (ax - by, bx + ay)` on the complexification
`E × E` of a real Hilbert space `E`. -/
def complexSmul {E : Type*} [AddCommGroup E] [Module ℝ E] (z : ℂ) (v : E × E) : E × E :=
  (z.re • v.1 - z.im • v.2, z.im • v.1 + z.re • v.2)

/-- Hermitian inner product (linear in the first argument, matching Paper I's convention) on the
complexification `E × E` of a real Hilbert space `E`. -/
def complexInner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v w : E × E) : ℂ :=
  ⟨⟪v.1, w.1⟫ + ⟪v.2, w.2⟫, ⟪v.2, w.1⟫ - ⟪v.1, w.2⟫⟩

/-- Squared Hermitian norm `‖(x, y)‖_ℂ² = ‖x‖² + ‖y‖²` on `E × E`. -/
def complexNormSq {E : Type*} [NormedAddCommGroup E] (v : E × E) : ℝ :=
  ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2

/-- The Weyl essential spectrum `σ_ess(T_ℂ) ⊆ ℂ` of the complexification `T_ℂ(x, y) = (T x, T y)`
of a bounded operator `T : E →L[ℝ] E` on a real Hilbert space `E`. -/
def complexWeylEssSpectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : Set ℂ :=
  {z : ℂ | ∃ v : ℕ → E × E,
    (∀ k, complexNormSq (v k) = 1) ∧
    (∀ w : E × E, Tendsto (fun k => complexInner (v k) w) atTop (𝓝 0)) ∧
    Tendsto (fun k => complexNormSq ((T (v k).1 - (complexSmul z (v k)).1,
      T (v k).2 - (complexSmul z (v k)).2))) atTop (𝓝 0)}

/-- Exact Pythagorean identity for symmetric operators on the complexification:
`‖T_ℂ v - z •_ℂ v‖_ℂ² = ‖T v₁ - Re(z) v₁‖² + ‖T v₂ - Re(z) v₂‖² + Im(z)² ‖v‖_ℂ²`. -/
lemma complexNormSq_symm_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) (z : ℂ) (v : E × E) :
    complexNormSq (T v.1 - (complexSmul z v).1, T v.2 - (complexSmul z v).2) =
      ‖T v.1 - z.re • v.1‖ ^ 2 + ‖T v.2 - z.re • v.2‖ ^ 2 + z.im ^ 2 * complexNormSq v := by
  have h1 : T v.1 - (complexSmul z v).1 = (T v.1 - z.re • v.1) + z.im • v.2 := by
    simp only [complexSmul]; abel
  have h2 : T v.2 - (complexSmul z v).2 = (T v.2 - z.re • v.2) - z.im • v.1 := by
    simp only [complexSmul]; abel
  unfold complexNormSq
  rw [h1, h2, norm_add_sq_real (T v.1 - z.re • v.1) (z.im • v.2),
    norm_sub_sq_real (T v.2 - z.re • v.2) (z.im • v.1),
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_smul_right]
  have hcross : ⟪T v.1 - z.re • v.1, v.2⟫ = ⟪T v.2 - z.re • v.2, v.1⟫ := by
    rw [inner_sub_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    have hs : ⟪T v.1, v.2⟫ = ⟪v.1, T v.2⟫ := hT v.1 v.2
    rw [hs, real_inner_comm v.1 (T v.2), real_inner_comm v.1 v.2]
  rw [hcross]; ring

/-- **Real-to-Complex Weyl Essential Spectrum Equivalence (Paper I Theorem 1.2(a)):**
For any bounded symmetric operator `T : E →L[ℝ] E` on a real Hilbert space `E`, the Weyl essential
spectrum of its complexification `T_ℂ` consists purely of real points and coincides identically
with `weylEssSpectrum T`: `z ∈ σ_ess(T_ℂ) ↔ z.im = 0 ∧ z.re ∈ σ_ess(T)`. -/
theorem weylEssSpectrum_complexification_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hT : T.IsSymmetric) (z : ℂ) :
    z ∈ complexWeylEssSpectrum T ↔ z.im = 0 ∧ z.re ∈ weylEssSpectrum T := by
  constructor
  · rintro ⟨v, hv_norm, hv_weak, hv_app⟩
    have hv_app' : Tendsto (fun k =>
        ‖T (v k).1 - z.re • (v k).1‖ ^ 2 + ‖T (v k).2 - z.re • (v k).2‖ ^ 2 + z.im ^ 2)
        atTop (𝓝 0) := by
      refine hv_app.congr fun k => ?_
      rw [complexNormSq_symm_sub_smul hT z (v k), hv_norm k, mul_one]
    have him0 : z.im = 0 := by
      have hle : z.im ^ 2 ≤ 0 := ge_of_tendsto' hv_app' (fun k => by
        linarith [sq_nonneg ‖T (v k).1 - z.re • (v k).1‖, sq_nonneg ‖T (v k).2 - z.re • (v k).2‖])
      nlinarith [sq_nonneg z.im]
    refine ⟨him0, ?_⟩
    -- Extract coordinatewise weak-nullness `v_k.1 ⇀ 0` and `v_k.2 ⇀ 0` via test vector `(ψ, 0)`!
    have hweak1 : ∀ ψ : E, Tendsto (fun k => ⟪(v k).1, ψ⟫) atTop (𝓝 0) := fun ψ => by
      have hre := Complex.continuous_re.continuousAt.tendsto.comp (hv_weak (ψ, 0))
      simpa [Function.comp_def, complexInner] using hre
    have hweak2 : ∀ ψ : E, Tendsto (fun k => ⟪(v k).2, ψ⟫) atTop (𝓝 0) := fun ψ => by
      have him := Complex.continuous_im.continuousAt.tendsto.comp (hv_weak (ψ, 0))
      simpa [Function.comp_def, complexInner] using him
    have hsum_sq0 : Tendsto (fun k => ‖T (v k).1 - z.re • (v k).1‖ ^ 2 +
        ‖T (v k).2 - z.re • (v k).2‖ ^ 2) atTop (𝓝 0) := by
      simpa [him0] using hv_app'
    -- Pick the larger component `v_k.1` or `v_k.2` (norm ≥ 1/√2 ≥ 1/2) and normalize!
    let f : ℕ → E := fun k =>
      if ‖(v k).2‖ ≤ ‖(v k).1‖ then (‖(v k).1‖)⁻¹ • (v k).1 else (‖(v k).2‖)⁻¹ • (v k).2
    have hmax_ge : ∀ k, (1 / 2 : ℝ) ≤ max ‖(v k).1‖ ‖(v k).2‖ := fun k => by
      have h1 : ‖(v k).1‖ ^ 2 + ‖(v k).2‖ ^ 2 = 1 := hv_norm k
      by_cases h : ‖(v k).2‖ ≤ ‖(v k).1‖
      · rw [max_eq_left h]
        have hsq : 1 / 2 ≤ ‖(v k).1‖ ^ 2 := by nlinarith [norm_nonneg (v k).1, norm_nonneg (v k).2]
        nlinarith [norm_nonneg (v k).1]
      · rw [max_eq_right (le_of_not_ge h)]
        have hsq : 1 / 2 ≤ ‖(v k).2‖ ^ 2 := by nlinarith [norm_nonneg (v k).1, norm_nonneg (v k).2]
        nlinarith [norm_nonneg (v k).2]
    refine ⟨f, ?_, ?_, ?_⟩
    · intro k
      simp only [f]
      by_cases h : ‖(v k).2‖ ≤ ‖(v k).1‖
      · have hpos : 0 < ‖(v k).1‖ := by have := hmax_ge k; rw [max_eq_left h] at this; linarith
        simp only [h, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
          inv_mul_cancel₀ (ne_of_gt hpos)]
      · have hpos : 0 < ‖(v k).2‖ := by
          have := hmax_ge k; rw [max_eq_right (le_of_not_ge h)] at this; linarith
        simp only [h, ↓reduceIte, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hpos)),
          inv_mul_cancel₀ (ne_of_gt hpos)]
    · intro ψ
      have habs : Tendsto (fun k => 2 * (|⟪(v k).1, ψ⟫| + |⟪(v k).2, ψ⟫|)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => |⟪(v k).1, ψ⟫|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp (hweak1 ψ)
        have h2 : Tendsto (fun k => |⟪(v k).2, ψ⟫|) atTop (𝓝 0) := by
          simpa only [Function.comp_def, abs_zero] using continuous_abs.continuousAt.tendsto.comp (hweak2 ψ)
        simpa using (h1.add h2).const_mul (2 : ℝ)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) habs
      rw [Real.norm_eq_abs]
      simp only [f]
      by_cases h : ‖(v k).2‖ ≤ ‖(v k).1‖
      · have hge : (1 / 2 : ℝ) ≤ ‖(v k).1‖ := by have := hmax_ge k; rwa [max_eq_left h] at this
        have hinv : (‖(v k).1‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        simp only [h, ↓reduceIte, real_inner_smul_left, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        nlinarith [abs_nonneg ⟪(v k).1, ψ⟫, abs_nonneg ⟪(v k).2, ψ⟫]
      · have hge : (1 / 2 : ℝ) ≤ ‖(v k).2‖ := by
          have := hmax_ge k; rwa [max_eq_right (le_of_not_ge h)] at this
        have hinv : (‖(v k).2‖)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        simp only [h, ↓reduceIte, real_inner_smul_left, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
        nlinarith [abs_nonneg ⟪(v k).1, ψ⟫, abs_nonneg ⟪(v k).2, ψ⟫]
    · have hsq_lim : Tendsto (fun k => 4 * (‖T (v k).1 - z.re • (v k).1‖ ^ 2 +
          ‖T (v k).2 - z.re • (v k).2‖ ^ 2)) atTop (𝓝 0) := by
        simpa using hsum_sq0.const_mul (4 : ℝ)
      have hsq0 : Tendsto (fun k => ‖T (f k) - z.re • f k‖ ^ 2) atTop (𝓝 0) := by
        refine squeeze_zero (fun _ => sq_nonneg _) (fun k => ?_) hsq_lim
        simp only [f]
        by_cases h : ‖(v k).2‖ ≤ ‖(v k).1‖
        · have hge : (1 / 2 : ℝ) ≤ ‖(v k).1‖ := by have := hmax_ge k; rwa [max_eq_left h] at this
          have hinv : (‖(v k).1‖)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          simp only [h, ↓reduceIte, map_smul, smul_comm z.re, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow]
          have hinv_sq : ((‖(v k).1‖)⁻¹) ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr (norm_nonneg (v k).1)]
          nlinarith [sq_nonneg ‖T (v k).1 - z.re • (v k).1‖, sq_nonneg ‖T (v k).2 - z.re • (v k).2‖]
        · have hge : (1 / 2 : ℝ) ≤ ‖(v k).2‖ := by
            have := hmax_ge k; rwa [max_eq_right (le_of_not_ge h)] at this
          have hinv : (‖(v k).2‖)⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
          simp only [h, ↓reduceIte, map_smul, smul_comm z.re, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), mul_pow]
          have hinv_sq : ((‖(v k).2‖)⁻¹) ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr (norm_nonneg (v k).2)]
          nlinarith [sq_nonneg ‖T (v k).1 - z.re • (v k).1‖, sq_nonneg ‖T (v k).2 - z.re • (v k).2‖]
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  · rintro ⟨him0, f, hf_norm, hf_weak, hf_app⟩
    refine ⟨fun k => (f k, 0), ?_, ?_, ?_⟩
    · intro k; simp [complexNormSq, hf_norm k]
    · intro w
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hsq : Tendsto (fun k => ‖complexInner (f k, (0 : E)) w‖ ^ 2) atTop (𝓝 0) := by
        have heq : (fun k => ‖complexInner (f k, (0 : E)) w‖ ^ 2) =
            fun k => ⟪f k, w.1⟫ ^ 2 + (-⟪f k, w.2⟫) ^ 2 := by
          funext k
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp [complexInner, sq]
        rw [heq]
        have h1 : Tendsto (fun k => ⟪f k, w.1⟫ ^ 2) atTop (𝓝 0) := by
          simpa only [zero_pow two_ne_zero] using (hf_weak w.1).pow 2
        have h2 : Tendsto (fun k => (-⟪f k, w.2⟫) ^ 2) atTop (𝓝 0) := by
          simpa only [neg_zero, zero_pow two_ne_zero] using (hf_weak w.2).neg.pow 2
        simpa only [add_zero] using h1.add h2
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    · have hcongr : (fun k => complexNormSq ((T (f k) - (complexSmul z (f k, (0 : E))).1,
          T 0 - (complexSmul z (f k, (0 : E))).2))) =
          fun k => ‖T (f k) - z.re • f k‖ ^ 2 := by
        funext k
        rw [complexNormSq_symm_sub_smul hT z (f k, 0)]
        simp [him0]
      rw [hcongr]
      simpa only [zero_pow two_ne_zero] using hf_app.pow 2

/-- **Complexified Exact Essential Spectrum of `A_u` (Paper I Theorem 1.2(a)):**
For every `n : ℕ` and strictly positive `u : Fin (n + 2) → ℝ`, the essential spectrum of the
complexified operator `A_{u,ℂ}` equals `{z : ℂ | z.im = 0 ∧ z.re ∈ [0, B(u)]}`. -/
theorem weylEssSpectrum_complex_A_u {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    complexWeylEssSpectrum (A_u u) = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc 0 (B_const u)} := by
  ext z
  rw [weylEssSpectrum_complexification_iff (A_u_isSymmetric u) z, weylEssSpectrum_A_u hu]
  rfl

/-! ### Section 3: Worst-Case Optimality of the Power-Iteration Contraction Factor (Paper I Theorem 1.2(b)) -/

lemma symm_op_sq_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) :
    ‖T ^ 2‖ = ‖T‖ ^ 2 := by
  refine le_antisymm (norm_pow_le' T (by norm_num)) ?_
  have hle : ‖T‖ ≤ Real.sqrt ‖T ^ 2‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x => ?_
    have hsq : ‖T x‖ ^ 2 ≤ ‖T ^ 2‖ * ‖x‖ ^ 2 := by
      calc ‖T x‖ ^ 2 = ⟪T x, T x⟫ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪x, T (T x)⟫ := hT x (T x)
        _ = ⟪x, (T ^ 2) x⟫ := by rw [pow_two]; rfl
        _ ≤ |⟪x, (T ^ 2) x⟫| := le_abs_self _
        _ = ‖⟪x, (T ^ 2) x⟫‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖x‖ * ‖(T ^ 2) x‖ := norm_inner_le_norm _ _
        _ ≤ ‖x‖ * (‖T ^ 2‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (T ^ 2) x) (norm_nonneg x)
        _ = ‖T ^ 2‖ * ‖x‖ ^ 2 := by ring
    have hsq2 : ‖T x‖ ^ 2 ≤ (Real.sqrt ‖T ^ 2‖ * ‖x‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]; exact hsq
    nlinarith [norm_nonneg (T x), mul_nonneg (Real.sqrt_nonneg ‖T ^ 2‖) (norm_nonneg x)]
  have h1 : ‖T‖ ^ 2 ≤ (Real.sqrt ‖T ^ 2‖) ^ 2 := by
    nlinarith [norm_nonneg T, Real.sqrt_nonneg ‖T ^ 2‖]
  rwa [Real.sq_sqrt (norm_nonneg _)] at h1

lemma symm_op_pow_isSymmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) : ∀ m : ℕ, (T ^ m).IsSymmetric
  | 0 => fun x y => by simp
  | m + 1 => fun x y => by
      rw [pow_succ']
      have hs1 : ⟪T ((T ^ m) x), y⟫ = ⟪(T ^ m) x, T y⟫ := hT ((T ^ m) x) y
      have hs2 : ⟪(T ^ m) x, T y⟫ = ⟪x, (T ^ m) (T y)⟫ := symm_op_pow_isSymmetric hT m x (T y)
      have hcomm : (T ^ m) (T y) = T ((T ^ m) y) := by
        change ((T ^ m) * T) y = (T * (T ^ m)) y
        rw [← pow_succ, ← pow_succ']
      change ⟪T ((T ^ m) x), y⟫ = ⟪x, T ((T ^ m) y)⟫
      rw [hs1, hs2, hcomm]

lemma symm_op_pow_two_pow_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) : ∀ r : ℕ, ‖T ^ (2 ^ r)‖ = ‖T‖ ^ (2 ^ r)
  | 0 => by simp
  | r + 1 => by
      have hpow : T ^ (2 ^ (r + 1)) = (T ^ (2 ^ r)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow, symm_op_sq_norm_eq (symm_op_pow_isSymmetric hT (2 ^ r)),
        symm_op_pow_two_pow_norm_eq hT r, ← pow_mul, pow_succ]

/-- For every bounded symmetric operator `T` on a real Hilbert space and every `m ≥ 1`,
`‖T ^ m‖ = ‖T‖ ^ m`. -/
theorem symm_op_pow_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hT : T.IsSymmetric) {m : ℕ} (hm : 1 ≤ m) :
    ‖T ^ m‖ = ‖T‖ ^ m := by
  refine le_antisymm (norm_pow_le' T hm) ?_
  by_cases h0 : ‖T‖ = 0
  · rw [h0, zero_pow (by omega)]; exact norm_nonneg _
  · have hpos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm h0)
    have hle_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self)
    set d : ℕ := 2 ^ m - m
    have hsum : m + d = 2 ^ m := Nat.add_sub_of_le hle_pow
    have hbound : ‖T‖ ^ (2 ^ m) ≤ ‖T ^ m‖ * ‖T‖ ^ d := by
      rw [← symm_op_pow_two_pow_norm_eq hT m, ← hsum, pow_add]
      calc ‖T ^ m * T ^ d‖ ≤ ‖T ^ m‖ * ‖T ^ d‖ := norm_mul_le _ _
        _ ≤ ‖T ^ m‖ * ‖T‖ ^ d := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            cases d with
            | zero =>
              rw [pow_zero, pow_zero]
              exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
            | succ d' => exact norm_pow_le' T (Nat.succ_pos d')
    rw [← hsum, pow_add] at hbound
    exact le_of_mul_le_mul_right hbound (pow_pos hpos d)

lemma A_u_perp_isSymmetric {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    (A_u_perp hu).IsSymmetric := fun x y => A_u_isSymmetric u x.1 y.1

private lemma real_unit_chord_lower {nv R d : ℝ}
    (hnv : 0 ≤ nv) (hnv1 : nv ≤ 1) (hd : 0 ≤ d) (hR_nn : 0 ≤ R)
    (hpyth : R ^ 2 = 1 + nv ^ 2) (hsq : d ^ 2 = 2 * (1 - R⁻¹)) :
    (1 / 2 : ℝ) * nv ≤ d := by
  have hR_pos : 0 < R := by nlinarith [sq_nonneg nv]
  have hR_ge1 : 1 ≤ R := by nlinarith [sq_nonneg nv]
  have hR_le2 : R ≤ 2 := by nlinarith [sq_nonneg nv]
  have hdiff : (R - 1) * (R + 1) = nv ^ 2 := by nlinarith
  have hRinv : 1 - R⁻¹ = (R - 1) / R := by field_simp [ne_of_gt hR_pos]
  have hsq_ge : (1 / 4 : ℝ) * nv ^ 2 ≤ 2 * (1 - R⁻¹) := by
    rw [hRinv, mul_div_assoc', le_div_iff₀ hR_pos]
    have hRR1 : R * (R + 1) ≤ 6 := by nlinarith
    nlinarith [sq_nonneg nv]
  nlinarith

/-- **Paper I Theorem 1.2(b): Worst-Case Optimality of the Power-Iteration Contraction Factor `λ₂(u)/M(u)`:**
1. For every `m ≥ 1` and every `θ < λ₂(u)/M(u)` (with `0 ≤ θ`), there exists `f ∈ L²(Δ_{n+2})` with
   `⟪f, Fhat hu⟫ = 1`, `‖f - Fhat hu‖ = 1`, and
   `‖(‖(A_u u)^m f‖)⁻¹ • ((A_u u)^m f) - Fhat hu‖ ≥ (1 / 2) * θ ^ m`.
2. Consequently, for every `C > 0` and every `0 ≤ ρ < λ₂(u)/M(u)`, there exist `m ≥ 1` and
   `f ∈ L²(Δ_{n+2})` with `0 < ⟪f, Fhat hu⟫` violating the uniform rate `C * (‖f_perp‖ / c) * ρ ^ m`. -/
theorem power_iteration_rate_optimal {n : ℕ} {u : Fin (n + 2) → ℝ} (hu : ∀ i, 0 < u i) :
    (∀ (m : ℕ), 1 ≤ m → ∀ θ : ℝ, 0 ≤ θ → θ < lambda2 hu / M_var u →
      ∃ f : L2Simplex (n + 2), ⟪f, Fhat hu⟫ = 1 ∧ ‖f - Fhat hu‖ = 1 ∧
        (1 / 2 : ℝ) * θ ^ m ≤ ‖(‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) - Fhat hu‖) ∧
    (∀ C : ℝ, 0 < C → ∀ ρ : ℝ, 0 ≤ ρ → ρ < lambda2 hu / M_var u →
      ∃ (m : ℕ) (f : L2Simplex (n + 2)), 1 ≤ m ∧ 0 < ⟪f, Fhat hu⟫ ∧
        C * (‖f - ⟪f, Fhat hu⟫ • Fhat hu‖ / ⟪f, Fhat hu⟫) * ρ ^ m <
          ‖(‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) - Fhat hu‖) := by
  have hM_pos : 0 < M_var u := lt_of_le_of_lt (norm_nonneg (A_u_perp hu)) (lambda2_lt_M_var hu)
  have hrat_lt1 : lambda2 hu / M_var u < 1 := (div_lt_one hM_pos).mpr (lambda2_lt_M_var hu)
  -- First prove part (1): sharp per-step witness at every `m ≥ 1`!
  have hpart1 : ∀ (m : ℕ), 1 ≤ m → ∀ θ : ℝ, 0 ≤ θ → θ < lambda2 hu / M_var u →
      ∃ f : L2Simplex (n + 2), ⟪f, Fhat hu⟫ = 1 ∧ ‖f - Fhat hu‖ = 1 ∧
        (1 / 2 : ℝ) * θ ^ m ≤ ‖(‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) - Fhat hu‖ := by
    intro m hm θ hθ0 hθ_lt
    have hpow_eq : ‖(A_u_perp hu) ^ m‖ = (lambda2 hu) ^ m :=
      symm_op_pow_norm_eq (A_u_perp_isSymmetric hu) hm
    have hθM_lt : θ * M_var u < lambda2 hu := (lt_div_iff₀ hM_pos).mp hθ_lt
    have hpow_lt : (θ * M_var u) ^ m < ‖(A_u_perp hu) ^ m‖ := by
      rw [hpow_eq]; exact pow_lt_pow_left₀ hθM_lt (mul_nonneg hθ0 (le_of_lt hM_pos)) (by omega)
    have hex_w : ∃ w : H_perp hu, (θ * M_var u) ^ m * ‖w‖ < ‖((A_u_perp hu) ^ m) w‖ := by
      by_contra hall; push Not at hall
      have hle := ContinuousLinearMap.opNorm_le_bound ((A_u_perp hu) ^ m)
        (pow_nonneg (mul_nonneg hθ0 (le_of_lt hM_pos)) m) hall
      linarith
    obtain ⟨w₀, hw₀⟩ := hex_w
    have hw₀_ne : w₀ ≠ 0 := fun h0 => by
      rw [h0, map_zero, norm_zero, mul_zero] at hw₀; exact lt_irrefl 0 hw₀
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    let w : H_perp hu := (‖w₀‖)⁻¹ • w₀
    have hw_norm : ‖w‖ = 1 := by
      simp only [w, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw₀_pos)),
        inv_mul_cancel₀ (ne_of_gt hw₀_pos)]
    have hw_app : (θ * M_var u) ^ m < ‖((A_u_perp hu) ^ m) w‖ := by
      simp only [w, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hw₀_pos))]
      rw [← div_eq_inv_mul, lt_div_iff₀ hw₀_pos]; exact hw₀
    let f : L2Simplex (n + 2) := Fhat hu + w.1
    have hf_inner : ⟪f, Fhat hu⟫ = 1 := by
      simp only [f, inner_add_left, real_inner_self_eq_norm_sq, (Fhat_spec hu).1, one_pow,
        (mem_H_perp_iff hu w.1).mp w.2, add_zero]
    have hf_sub : ‖f - Fhat hu‖ = 1 := by
      have : f - Fhat hu = w.1 := by simp [f]
      rw [this]; exact hw_norm
    refine ⟨f, hf_inner, hf_sub, ?_⟩
    -- Compute `((A_u u)^m) f = (M_var u)^m • (Fhat hu + v)` where `v ⊥ Fhat hu` and `‖v‖ ≤ 1`!
    let v : L2Simplex (n + 2) := ((M_var u) ^ m)⁻¹ • (((A_u_perp hu) ^ m) w).1
    have hv_orth : ⟪v, Fhat hu⟫ = 0 := by
      simp only [v, real_inner_smul_left, (mem_H_perp_iff hu _).mp (((A_u_perp hu) ^ m) w).2, mul_zero]
    have hMp_pos : 0 < (M_var u) ^ m := pow_pos hM_pos m
    have hpow_f : ((A_u u) ^ m) f = ((M_var u) ^ m) • (Fhat hu + v) := by
      simp only [f, map_add, A_u_pow_Fhat hu m, A_u_pow_H_perp hu m w, v, smul_add,
        smul_inv_smul₀ (ne_of_gt hMp_pos)]
    have hv_ge : θ ^ m ≤ ‖v‖ := by
      simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hMp_pos))]
      rw [← div_eq_inv_mul, le_div_iff₀ hMp_pos, ← mul_pow]
      exact le_of_lt hw_app
    have hv_le1 : ‖v‖ ≤ 1 := by
      simp only [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hMp_pos))]
      rw [← div_eq_inv_mul, div_le_one hMp_pos]
      have h1 : ‖((A_u_perp hu) ^ m) w‖ ≤ ‖(A_u_perp hu) ^ m‖ * ‖w‖ :=
        ContinuousLinearMap.le_opNorm _ _
      rw [hpow_eq, hw_norm, mul_one] at h1
      exact le_trans h1 (le_of_lt (pow_lt_pow_left₀ (lambda2_lt_M_var hu)
        (norm_nonneg (A_u_perp hu)) (by omega)))
    set nv : ℝ := ‖v‖
    have hnv_nn : 0 ≤ nv := norm_nonneg v
    set R : ℝ := ‖Fhat hu + v‖
    have hR_nn : 0 ≤ R := norm_nonneg (Fhat hu + v)
    have hpyth : R ^ 2 = 1 + nv ^ 2 := by
      change ‖Fhat hu + v‖ ^ 2 = 1 + ‖v‖ ^ 2
      rw [norm_add_sq_real, (Fhat_spec hu).1, one_pow, ← real_inner_comm (Fhat hu) v, hv_orth, mul_zero, add_zero]
    have hR_pos : 0 < R := by
      have h1 : 1 ≤ R ^ 2 := by linarith [hpyth, sq_nonneg nv]
      nlinarith [hR_nn]
    have hnorm_unit : (‖((A_u u) ^ m) f‖)⁻¹ • (((A_u u) ^ m) f) = R⁻¹ • (Fhat hu + v) := by
      rw [hpow_f, norm_smul, Real.norm_of_nonneg (le_of_lt hMp_pos), smul_smul]
      congr 1
      change (M_var u ^ m * R)⁻¹ * M_var u ^ m = R⁻¹
      field_simp [ne_of_gt hMp_pos, ne_of_gt hR_pos]
    rw [hnorm_unit]
    -- Exact identity: `‖R⁻¹ • (Fhat + v) - Fhat‖² = 2 * (1 - R⁻¹) ≥ nv² / 4`!
    set d : ℝ := ‖R⁻¹ • (Fhat hu + v) - Fhat hu‖
    have hd_nn : 0 ≤ d := norm_nonneg _
    have hsq_eq : d ^ 2 = 2 * (1 - R⁻¹) := by
      have hunit : ‖R⁻¹ • (Fhat hu + v)‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hR_pos))]
        exact inv_mul_cancel₀ (ne_of_gt hR_pos)
      change ‖R⁻¹ • (Fhat hu + v) - Fhat hu‖ ^ 2 = 2 * (1 - R⁻¹)
      rw [norm_sub_sq_real, hunit, (Fhat_spec hu).1, one_pow,
        real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, (Fhat_spec hu).1,
        one_pow, hv_orth, add_zero, mul_one]
      ring
    have hnorm_ge : (1 / 2 : ℝ) * nv ≤ d :=
      real_unit_chord_lower hnv_nn hv_le1 hd_nn hR_nn hpyth hsq_eq
    linarith [hv_ge]
  refine ⟨hpart1, ?_⟩
  intro C hC ρ hρ0 hρ_lt
  set θ : ℝ := (ρ + lambda2 hu / M_var u) / 2
  have hθ_gt_ρ : ρ < θ := by simp only [θ]; linarith
  have hθ_pos : 0 < θ := lt_of_le_of_lt hρ0 hθ_gt_ρ
  have hθ_lt : θ < lambda2 hu / M_var u := by simp only [θ]; linarith
  have hq_lt1 : ρ / θ < 1 := (div_lt_one hθ_pos).mpr hθ_gt_ρ
  have hq_nn : 0 ≤ ρ / θ := div_nonneg hρ0 (le_of_lt hθ_pos)
  have hlim : Tendsto (fun m : ℕ => (ρ / θ) ^ m) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / (2 * C)) (by positivity)
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hpow_small : (ρ / θ) ^ m < 1 / (2 * C) := by
    have h1 := hN m (le_max_left N 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nn m)] at h1
  obtain ⟨f, hf_in, hf_sub, hf_ge⟩ := hpart1 m hm1 θ (le_of_lt hθ_pos) hθ_lt
  refine ⟨m, f, hm1, by linarith, ?_⟩
  rw [hf_in, one_smul, hf_sub, div_one, mul_one]
  have hCρ : C * ρ ^ m < (1 / 2 : ℝ) * θ ^ m := by
    rw [div_pow, div_lt_iff₀ (pow_pos hθ_pos m)] at hpow_small
    have h2 : (2 * C) * ρ ^ m < (2 * C) * ((1 / (2 * C)) * θ ^ m) :=
      mul_lt_mul_of_pos_left hpow_small (by positivity)
    rw [← mul_assoc, mul_one_div_cancel (by positivity : (2 * C : ℝ) ≠ 0), one_mul] at h2
    linarith
  exact lt_of_lt_of_le hCρ hf_ge

/-! ### Section 4: Complete Two-Dimensional Operator Spectrum (Paper I Theorem 1.4) -/

/-- For two positive weights `a, b > 0`, `B_const ![a, b] = max a b`. -/
lemma B_const_two_dim {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    B_const (![a, b] : Fin 2 → ℝ) = max a b := by
  have h0 : M_var (delWeight (![a, b] : Fin 2 → ℝ) 0) = b := by
    have h := (M_var_dim1 (u := delWeight (![a, b] : Fin 2 → ℝ) 0) (by simp [delWeight, le_of_lt hb])).1
    simpa [delWeight] using h
  have h1 : M_var (delWeight (![a, b] : Fin 2 → ℝ) 1) = a := by
    have h := (M_var_dim1 (u := delWeight (![a, b] : Fin 2 → ℝ) 1) (by simp [delWeight, le_of_lt ha])).1
    simpa [delWeight] using h
  refine le_antisymm ?_ ?_
  · obtain ⟨m, hm⟩ := exists_delWeight_eq_B_const (![a, b] : Fin 2 → ℝ)
    rw [← hm]; fin_cases m
    · simp [h0]
    · simp [h1]
  · have h1' : a ≤ B_const (![a, b] : Fin 2 → ℝ) := by
      have := M_var_delWeight_le_B_const (![a, b] : Fin 2 → ℝ) 1; rwa [h1] at this
    have h0' : b ≤ B_const (![a, b] : Fin 2 → ℝ) := by
      have := M_var_delWeight_le_B_const (![a, b] : Fin 2 → ℝ) 0; rwa [h0] at this
    exact max_le h1' h0'

/-- Measure-preserving identification between `Fin 1 → ℝ` and `ℝ`. -/
private noncomputable def fin1EquivReal : (Fin 1 → ℝ) ≃ᵐ ℝ :=
  MeasurableEquiv.funUnique (Fin 1) ℝ

private lemma measurePreserving_fin1EquivReal :
    MeasurePreserving fin1EquivReal volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

/-- **L²-to-ODE Bridge in Dimension Two:**
Every nonzero `L²(Δ₂)` eigenfunction `F` of `A_u ![a, b]` with eigenvalue `lam > max a b`
forces `transFn a b lam = 0`. -/
theorem two_dim_L2_eigenvalue_solves_transcendental {a b lam : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hlam_a : a < lam) (hlam_b : b < lam)
    {F : L2Simplex 2} (hF_ne : F ≠ 0) (hF_eig : A_u ![a, b] F = lam • F) :
    transFn a b lam = 0 := by
  have hlam_pos : 0 < lam := lt_trans ha hlam_a
  have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
  -- Step 1: Define the 1D marginals `f_raw(x) = (b / lam) * T_1 F(x)` and `g_raw(y) = (a / lam) * T_0 F(y)`
  let f_raw : ℝ → ℝ := fun x => (b / lam) * T_op (1 : Fin 2) F (fun _ : Fin 1 => x)
  let g_raw : ℝ → ℝ := fun y => (a / lam) * T_op (0 : Fin 2) F (fun _ : Fin 1 => y)
  -- Step 2: `F(x) = f_raw (x 0) + g_raw (x 1)` for a.e. `x ∈ Δ₂`!
  have hA_ae : (A_u (![a, b] : Fin 2 → ℝ) F : (Fin 2 → ℝ) → ℝ) =ᵐ[μSimplex 2]
      fun x => a * T_op (0 : Fin 2) F (fun _ => x 1) + b * T_op (1 : Fin 2) F (fun _ => x 0) := by
    have hAu_eq : A_u (![a, b] : Fin 2 → ℝ) F = a • A_op (0 : Fin 2) F + b • A_op (1 : Fin 2) F := by
      unfold A_u; rw [Fin.sum_univ_two]; rfl
    rw [hAu_eq]
    filter_upwards [Lp.coeFn_add (a • A_op (0 : Fin 2) F) (b • A_op (1 : Fin 2) F),
      Lp.coeFn_smul a (A_op (0 : Fin 2) F), Lp.coeFn_smul b (A_op (1 : Fin 2) F),
      A_op_ae_eq (0 : Fin 2) F, A_op_ae_eq (1 : Fin 2) F] with x hadd hsm0 hsm1 hA0 hA1
    simp only [hadd, Pi.add_apply, hsm0, hsm1, Pi.smul_apply, smul_eq_mul, hA0, hA1, A_raw]
    have h0_arg : (fun j : Fin 1 => x ((0 : Fin 2).succAbove j)) = fun _ : Fin 1 => x 1 := by
      ext j; fin_cases j; rfl
    have h1_arg : (fun j : Fin 1 => x ((1 : Fin 2).succAbove j)) = fun _ : Fin 1 => x 0 := by
      ext j; fin_cases j; rfl
    rw [h0_arg, h1_arg]
  have hF_decomp : (F : (Fin 2 → ℝ) → ℝ) =ᵐ[μSimplex 2] fun x => f_raw (x 0) + g_raw (x 1) := by
    have hsm := Lp.coeFn_smul lam F
    rw [← hF_eig] at hsm
    filter_upwards [hA_ae, hsm] with x hA hs
    have heq : lam * (F : (Fin 2 → ℝ) → ℝ) x =
        a * T_op (0 : Fin 2) F (fun _ => x 1) + b * T_op (1 : Fin 2) F (fun _ => x 0) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using hs.symm.trans hA
    simp only [f_raw, g_raw]
    field_simp [hlam_ne]
    linarith
  -- Step 3: Integrability of `f_raw` and `g_raw` on `ℝ` (via `F ∈ L¹(Δ₂)` and Fubini)
  have hT_int : ∀ i : Fin 2, Integrable (fun z : ℝ => T_op i F (fun _ : Fin 1 => z)) volume := by
    intro i
    let ei := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) i
    have hmp_symm : MeasurePreserving ei.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
    have hprod1 : Integrable (fun p : (Fin 1 → ℝ) × ℝ => onSimplex 2 F (i.insertNth p.2 p.1))
        (volume.prod volume) := by
      have h1 : Integrable (fun p : ℝ × (Fin 1 → ℝ) => onSimplex 2 F (ei.symm p)) (volume.prod volume) := by
        rw [← Measure.volume_eq_prod]
        exact (hmp_symm.integrable_comp_emb ei.symm.measurableEmbedding).mpr (L2Simplex.integrable_onSimplex F)
      exact (Measure.measurePreserving_swap.integrable_comp_emb
        MeasurableEquiv.prodComm.measurableEmbedding).mpr h1
    have hT_fin1 : Integrable (T_op i F) volume := hprod1.integral_prod_left
    have hcomp : Integrable (T_op i F ∘ fin1EquivReal.symm) volume :=
      (measurePreserving_fin1EquivReal.symm.integrable_comp_emb
        fin1EquivReal.symm.measurableEmbedding).mpr hT_fin1
    exact hcomp
  have hf_raw_int : Integrable f_raw volume := (hT_int 1).const_mul (b / lam)
  have hg_raw_int : Integrable g_raw volume := (hT_int 0).const_mul (a / lam)
  -- Step 4: Derive the a.e. coupled integral equations on `[0, 1]`!
  have hF_vol : onSimplex 2 F =ᵐ[volume]
      (simplex 2).indicator (fun x : Fin 2 → ℝ => f_raw (x 0) + g_raw (x 1)) := by
    have h1 := (ae_restrict_iff' (simplex_measurableSet 2)).mp hF_decomp
    filter_upwards [h1] with x hx
    by_cases hm : x ∈ simplex 2
    · simp only [onSimplex, Set.indicator_of_mem hm, hx hm]
    · simp only [onSimplex, Set.indicator_of_notMem hm]
  have hf_ae_eq : ∀ᵐ x : ℝ ∂(volume.restrict (Icc 0 1)),
      (lam / b - 1 + x) * f_raw x = ∫ s in (0 : ℝ)..(1 - x), g_raw s := by
    let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (1 : Fin 2)
    have hmp_symm : MeasurePreserving e1.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (1 : Fin 2)).symm
    have hprod : ∀ᵐ p : ℝ × (Fin 1 → ℝ) ∂(volume.prod volume),
        onSimplex 2 F (e1.symm p) =
          (simplex 2).indicator (fun t : Fin 2 → ℝ => f_raw (t 0) + g_raw (t 1)) (e1.symm p) := by
      rw [← Measure.volume_eq_prod]; exact hmp_symm.quasiMeasurePreserving.ae hF_vol
    have hy_ae := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
    have hx_ae : ∀ᵐ x : ℝ ∂volume, ∀ᵐ s : ℝ ∂volume,
        onSimplex 2 F ((1 : Fin 2).insertNth s (fun _ : Fin 1 => x)) =
          (simplex 2).indicator (fun t : Fin 2 → ℝ => f_raw (t 0) + g_raw (t 1))
            ((1 : Fin 2).insertNth s (fun _ : Fin 1 => x)) :=
      measurePreserving_fin1EquivReal.symm.quasiMeasurePreserving.ae hy_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hx_ae] with x hx hxs
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    have hT1_eq : T_op (1 : Fin 2) F (fun _ : Fin 1 => x) =
        (1 - x) * f_raw x + ∫ s in (0 : ℝ)..(1 - x), g_raw s := by
      unfold T_op
      rw [integral_congr_ae hxs]
      have hind : (fun s : ℝ => (simplex 2).indicator (fun t : Fin 2 → ℝ => f_raw (t 0) + g_raw (t 1))
            ((1 : Fin 2).insertNth s (fun _ : Fin 1 => x))) =
          (Icc (0 : ℝ) (1 - x)).indicator (fun s => f_raw x + g_raw s) := by
        ext s
        have hmem_iff : (1 : Fin 2).insertNth s (fun _ : Fin 1 => x) ∈ simplex 2 ↔ s ∈ Icc (0 : ℝ) (1 - x) := by
          rw [mem_simplex_insertNth]
          have hx_simp : (fun _ : Fin 1 => x) ∈ simplex 1 := ⟨fun _ => hx.1, by simp [hx.2]⟩
          simp [hx_simp]
        have h0 : ((1 : Fin 2).insertNth (α := fun _ => ℝ) s (fun _ : Fin 1 => x)) 0 = x := by
          simpa using Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (1 : Fin 2) s (fun _ : Fin 1 => x) 0
        have h1 : ((1 : Fin 2).insertNth (α := fun _ => ℝ) s (fun _ : Fin 1 => x)) 1 = s :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) (1 : Fin 2) s (fun _ : Fin 1 => x)
        by_cases hs : s ∈ Icc (0 : ℝ) (1 - x)
        · simp only [Set.indicator_of_mem (hmem_iff.mpr hs), Set.indicator_of_mem hs, h0, h1]
        · simp only [Set.indicator_of_notMem (fun h => hs (hmem_iff.mp h)), Set.indicator_of_notMem hs]
      rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h1x,
        intervalIntegral.integral_add intervalIntegrable_const hg_raw_int.intervalIntegrable,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hfr : f_raw x = (b / lam) * ((1 - x) * f_raw x + ∫ s in (0 : ℝ)..(1 - x), g_raw s) :=
      congrArg ((b / lam) * ·) hT1_eq
    have hb_ne : b ≠ 0 := ne_of_gt hb
    field_simp [hb_ne, hlam_ne] at hfr ⊢
    linarith
  have hg_ae_eq : ∀ᵐ y : ℝ ∂(volume.restrict (Icc 0 1)),
      (lam / a - 1 + y) * g_raw y = ∫ t in (0 : ℝ)..(1 - y), f_raw t := by
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)
    have hmp_symm : MeasurePreserving e0.symm volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 2)).symm
    have hprod : ∀ᵐ p : ℝ × (Fin 1 → ℝ) ∂(volume.prod volume),
        onSimplex 2 F (e0.symm p) =
          (simplex 2).indicator (fun t : Fin 2 → ℝ => f_raw (t 0) + g_raw (t 1)) (e0.symm p) := by
      rw [← Measure.volume_eq_prod]; exact hmp_symm.quasiMeasurePreserving.ae hF_vol
    have hy_ae := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod)
    have hy_real : ∀ᵐ y : ℝ ∂volume, ∀ᵐ t : ℝ ∂volume,
        onSimplex 2 F ((0 : Fin 2).insertNth t (fun _ : Fin 1 => y)) =
          (simplex 2).indicator (fun z : Fin 2 → ℝ => f_raw (z 0) + g_raw (z 1))
            ((0 : Fin 2).insertNth t (fun _ : Fin 1 => y)) :=
      measurePreserving_fin1EquivReal.symm.quasiMeasurePreserving.ae hy_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hy_real] with y hy hyt
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    have hT0_eq : T_op (0 : Fin 2) F (fun _ : Fin 1 => y) =
        (∫ t in (0 : ℝ)..(1 - y), f_raw t) + (1 - y) * g_raw y := by
      unfold T_op
      rw [integral_congr_ae hyt]
      have hind : (fun t : ℝ => (simplex 2).indicator (fun z : Fin 2 → ℝ => f_raw (z 0) + g_raw (z 1))
            ((0 : Fin 2).insertNth t (fun _ : Fin 1 => y))) =
          (Icc (0 : ℝ) (1 - y)).indicator (fun t => f_raw t + g_raw y) := by
        ext t
        have hmem_iff : (0 : Fin 2).insertNth t (fun _ : Fin 1 => y) ∈ simplex 2 ↔ t ∈ Icc (0 : ℝ) (1 - y) := by
          rw [mem_simplex_insertNth]
          have hy_simp : (fun _ : Fin 1 => y) ∈ simplex 1 := ⟨fun _ => hy.1, by simp [hy.2]⟩
          simp [hy_simp]
        have h0 : ((0 : Fin 2).insertNth (α := fun _ => ℝ) t (fun _ : Fin 1 => y)) 0 = t :=
          Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 2) t (fun _ : Fin 1 => y)
        have h1 : ((0 : Fin 2).insertNth (α := fun _ => ℝ) t (fun _ : Fin 1 => y)) 1 = y := by
          simp
        by_cases ht : t ∈ Icc (0 : ℝ) (1 - y)
        · simp only [Set.indicator_of_mem (hmem_iff.mpr ht), Set.indicator_of_mem ht, h0, h1]
        · simp only [Set.indicator_of_notMem (fun h => ht (hmem_iff.mp h)), Set.indicator_of_notMem ht]
      rw [hind, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le h1y,
        intervalIntegral.integral_add hf_raw_int.intervalIntegrable intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hgr : g_raw y = (a / lam) * ((∫ t in (0 : ℝ)..(1 - y), f_raw t) + (1 - y) * g_raw y) :=
      congrArg ((a / lam) * ·) hT0_eq
    have ha_ne : a ≠ 0 := ne_of_gt ha
    field_simp [ha_ne, hlam_ne] at hgr ⊢
    linarith
  -- Step 5: Upgrade `(f_raw, g_raw)` to continuous representatives `(f, g)` on `[0, 1]`!
  let f : ℝ → ℝ := fun x => (∫ s in (0 : ℝ)..(1 - x), g_raw s) / (lam / b - 1 + x)
  let g : ℝ → ℝ := fun y => (∫ t in (0 : ℝ)..(1 - y), f_raw t) / (lam / a - 1 + y)
  have hden_f : ∀ x ∈ Icc (0 : ℝ) 1, 0 < lam / b - 1 + x := fun x hx => by
    have : 1 < lam / b := (one_lt_div hb).mpr hlam_b; linarith [hx.1]
  have hden_g : ∀ y ∈ Icc (0 : ℝ) 1, 0 < lam / a - 1 + y := fun y hy => by
    have : 1 < lam / a := (one_lt_div ha).mpr hlam_a; linarith [hy.1]
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hprim : Continuous (fun u : ℝ => ∫ s in (0 : ℝ)..u, g_raw s) :=
      intervalIntegral.continuous_primitive (fun _ _ => hg_raw_int.intervalIntegrable) 0
    exact (hprim.comp (continuous_const.sub continuous_id)).continuousOn.div
      ((continuousOn_const.sub continuousOn_const).add continuousOn_id)
      (fun x hx => ne_of_gt (hden_f x hx))
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    have hprim : Continuous (fun u : ℝ => ∫ t in (0 : ℝ)..u, f_raw t) :=
      intervalIntegral.continuous_primitive (fun _ _ => hf_raw_int.intervalIntegrable) 0
    exact (hprim.comp (continuous_const.sub continuous_id)).continuousOn.div
      ((continuousOn_const.sub continuousOn_const).add continuousOn_id)
      (fun y hy => ne_of_gt (hden_g y hy))
  have hf_raw_ae_f : f_raw =ᵐ[volume.restrict (Icc 0 1)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hf_ae_eq] with x hx heq
    simp only [f]
    rw [eq_div_iff (ne_of_gt (hden_f x hx)), mul_comm]; exact heq
  have hg_raw_ae_g : g_raw =ᵐ[volume.restrict (Icc 0 1)] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hg_ae_eq] with y hy heq
    simp only [g]
    rw [eq_div_iff (ne_of_gt (hden_g y hy)), mul_comm]; exact heq
  have hf_eq : ∀ x ∈ Icc (0 : ℝ) 1, (lam / b - 1 + x) * f x = ∫ s in (0 : ℝ)..(1 - x), g s := by
    intro x hx
    simp only [f, mul_div_cancel₀ _ (ne_of_gt (hden_f x hx))]
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [intervalIntegral.integral_of_le h1x, intervalIntegral.integral_of_le h1x]
    refine integral_congr_ae ?_
    exact ae_mono (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [hx.1]))) le_rfl) hg_raw_ae_g
  have hg_eq : ∀ y ∈ Icc (0 : ℝ) 1, (lam / a - 1 + y) * g y = ∫ t in (0 : ℝ)..(1 - y), f t := by
    intro y hy
    simp only [g, mul_div_cancel₀ _ (ne_of_gt (hden_g y hy))]
    have h1y : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
    rw [intervalIntegral.integral_of_le h1y, intervalIntegral.integral_of_le h1y]
    refine integral_congr_ae ?_
    exact ae_mono (Measure.restrict_mono (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by linarith [hy.1]))) le_rfl) hf_raw_ae_f
  have hnontriv : (∃ x ∈ Icc (0 : ℝ) 1, f x ≠ 0) ∨ (∃ y ∈ Icc (0 : ℝ) 1, g y ≠ 0) := by
    by_contra htriv
    push Not at htriv
    have hf0_ae : ∀ᵐ x : ℝ ∂(volume.restrict (Icc 0 1)), f_raw x = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hf_raw_ae_f] with x hx heq
      rw [heq, htriv.1 x hx]
    have hg0_ae : ∀ᵐ y : ℝ ∂(volume.restrict (Icc 0 1)), g_raw y = 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hg_raw_ae_g] with y hy heq
      rw [heq, htriv.2 y hy]
    -- Therefore `F = 0` a.e. on `Δ₂`, contradicting `F ≠ 0`!
    have hF0 : F = 0 := by
      apply Lp.ext
      have hcoord0 : ∀ᵐ t : Fin 2 → ℝ ∂(μSimplex 2), f_raw (t 0) = 0 := by
        have hvol0 : ∀ᵐ t : Fin 2 → ℝ ∂volume, t 0 ∈ Icc (0 : ℝ) 1 → f_raw (t 0) = 0 := by
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (0 : Fin 2)
          have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) (0 : Fin 2)
          have h1 : ∀ᵐ x : ℝ ∂volume, x ∈ Icc (0 : ℝ) 1 → f_raw x = 0 :=
            (ae_restrict_iff' measurableSet_Icc).mp hf0_ae
          have h2 : ∀ᵐ p : ℝ × (Fin 1 → ℝ) ∂volume, p.1 ∈ Icc (0 : ℝ) 1 → f_raw p.1 = 0 := by
            rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae h1
          exact hmp.quasiMeasurePreserving.ae h2
        filter_upwards [ae_restrict_mem (simplex_measurableSet 2), ae_restrict_of_ae hvol0] with t ht h0
        exact h0 (simplex_subset_unitCube 2 ht 0 (Set.mem_univ 0))
      have hcoord1 : ∀ᵐ t : Fin 2 → ℝ ∂(μSimplex 2), g_raw (t 1) = 0 := by
        have hvol1 : ∀ᵐ t : Fin 2 → ℝ ∂volume, t 1 ∈ Icc (0 : ℝ) 1 → g_raw (t 1) = 0 := by
          let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) (1 : Fin 2)
          have hmp : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ => ℝ) (1 : Fin 2)
          have h1 : ∀ᵐ y : ℝ ∂volume, y ∈ Icc (0 : ℝ) 1 → g_raw y = 0 :=
            (ae_restrict_iff' measurableSet_Icc).mp hg0_ae
          have h2 : ∀ᵐ p : ℝ × (Fin 1 → ℝ) ∂volume, p.1 ∈ Icc (0 : ℝ) 1 → g_raw p.1 = 0 := by
            rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst.ae h1
          exact hmp.quasiMeasurePreserving.ae h2
        filter_upwards [ae_restrict_mem (simplex_measurableSet 2), ae_restrict_of_ae hvol1] with t ht h1
        exact h1 (simplex_subset_unitCube 2 ht 1 (Set.mem_univ 1))
      filter_upwards [hF_decomp, hcoord0, hcoord1, Lp.coeFn_zero ℝ 2 (μSimplex 2)] with t ht h0 h1 hz
      rw [ht, h0, h1, add_zero, hz, Pi.zero_apply]
    exact hF_ne hF0
  exact (two_dim_eigenvalue_must_solve_transcendental ha hb hlam_a hlam_b hf_cont hg_cont hf_eq hg_eq hnontriv).1

/-- **Paper I Theorem 1.4 (Complete Two-Dimensional Operator Spectrum — Top-Level Theorem):**
For all `a, b > 0`, letting `u := ![a, b]` on `L2Simplex 2`:
1. Exact essential spectrum (both real and complexified): `σ_ess(A_{(a,b)}) = [0, max(a,b)]`.
2. `max(a,b) < M(a,b)`, and `M(a,b)` is the unique solution of `transFn a b λ = 0` in `(max(a,b), ∞)`.
3. No subleading eigenvalues in `(max(a,b), M(a,b))`: for every `λ > max(a,b)`,
   `λ` is an `L²(Δ₂)`-eigenvalue of `A_{(a,b)}` if and only if `λ = M(a,b)`.
4. Exact subleading spectral norm `λ₂(a,b) = max(a,b)` and exact spectral gap
   `γ(a,b) = M(a,b) - max(a,b)`. -/
theorem two_dim_complete_operator_spectrum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let u : Fin 2 → ℝ := ![a, b]
    have hu : ∀ i : Fin 2, 0 < u i := fun i => by fin_cases i <;> assumption
    weylEssSpectrum (A_u u) = Set.Icc 0 (max a b) ∧
    complexWeylEssSpectrum (A_u u) = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc 0 (max a b)} ∧
    max a b < M_var u ∧
    transFn a b (M_var u) = 0 ∧
    (∀ lam, max a b < lam → transFn a b lam = 0 → lam = M_var u) ∧
    (∀ lam, max a b < lam →
      ((∃ F : L2Simplex 2, F ≠ 0 ∧ A_u u F = lam • F) ↔ lam = M_var u)) ∧
    lambda2 hu = max a b ∧
    spectralGap hu = M_var u - max a b := by
  intro u hu
  have hB : B_const u = max a b := B_const_two_dim ha hb
  have hess_r : weylEssSpectrum (A_u u) = Set.Icc 0 (max a b) := by
    rw [weylEssSpectrum_A_u hu, hB]
  have hess_c : complexWeylEssSpectrum (A_u u) = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc 0 (max a b)} := by
    rw [weylEssSpectrum_complex_A_u hu, hB]
  have hM_gt : max a b < M_var u := by
    have h1 := lt_of_le_of_lt (B_const_le_lambda2 hu) (lambda2_lt_M_var hu)
    rwa [hB] at h1
  have hFhat_ne : Fhat hu ≠ 0 := by
    intro h0; have := (Fhat_spec hu).1; rw [h0, norm_zero] at this; norm_num at this
  have hM_root : transFn a b (M_var u) = 0 :=
    two_dim_L2_eigenvalue_solves_transcendental ha hb
      (lt_of_le_of_lt (le_max_left a b) hM_gt) (lt_of_le_of_lt (le_max_right a b) hM_gt)
      hFhat_ne (Fhat_spec hu).2.2
  have huniq : ∀ lam, max a b < lam → transFn a b lam = 0 → lam = M_var u := by
    obtain ⟨lam₀, _, huniq₀⟩ := transcendental_exists_unique_root ha hb
    intro lam hlam htr
    have h1 : lam = lam₀ := huniq₀ lam ⟨hlam, htr⟩
    have h2 : M_var u = lam₀ := huniq₀ (M_var u) ⟨hM_gt, hM_root⟩
    linarith
  have heig_iff : ∀ lam, max a b < lam →
      ((∃ F : L2Simplex 2, F ≠ 0 ∧ A_u u F = lam • F) ↔ lam = M_var u) := by
    intro lam hlam
    constructor
    · rintro ⟨F, hF_ne, hF_eig⟩
      exact huniq lam hlam (two_dim_L2_eigenvalue_solves_transcendental ha hb
        (lt_of_le_of_lt (le_max_left a b) hlam) (lt_of_le_of_lt (le_max_right a b) hlam)
        hF_ne hF_eig)
    · rintro rfl; exact ⟨Fhat hu, hFhat_ne, (Fhat_spec hu).2.2⟩
  -- Prove `lambda2 hu = max a b`: if `max a b < lambda2 hu`, Reid + `approx_eigen_is_eigen_above_B` produces an eigenvalue `lambda2 hu ∈ (max a b, M(a,b))`, contradiction!
  have hlam2_eq : lambda2 hu = max a b := by
    refine le_antisymm ?_ (hB ▸ B_const_le_lambda2 hu)
    by_contra hgt; push Not at hgt
    have hB_lt : B_const u < lambda2 hu := by rwa [hB]
    have hlam2_pos : 0 < lambda2 hu := lt_of_le_of_lt (B_const_nonneg u) hB_lt
    -- Extract unit sequence `h_k ∈ H_perp hu` with `‖A_u_perp hu h_k‖ → lambda2 hu`
    have hex_seq : ∀ k : ℕ, ∃ h : H_perp hu, ‖h‖ = 1 ∧
        lambda2 hu - 1 / ((k : ℝ) + 1) ≤ ‖A_u_perp hu h‖ := by
      intro k
      by_cases hneg : lambda2 hu - 1 / ((k : ℝ) + 1) < 0
      · have hne : ∃ v : H_perp hu, v ≠ 0 := by
          by_contra htriv; push Not at htriv
          have h0 : lambda2 hu = 0 := by
            unfold lambda2
            exact le_antisymm
              (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => by rw [htriv v, map_zero, norm_zero, zero_mul])
              (norm_nonneg (A_u_perp hu))
          linarith
        obtain ⟨v, hv⟩ := hne
        refine ⟨(‖v‖)⁻¹ • v, ?_, le_trans (le_of_lt hneg) (norm_nonneg _)⟩
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
      · push Not at hneg
        have hnot : ¬ ‖A_u_perp hu‖ ≤ lambda2 hu - 1 / ((k : ℝ) + 1) := by
          change ¬ lambda2 hu ≤ lambda2 hu - 1 / ((k : ℝ) + 1)
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          linarith
        have hex_v : ∃ v : H_perp hu, (lambda2 hu - 1 / ((k : ℝ) + 1)) * ‖v‖ < ‖A_u_perp hu v‖ := by
          by_contra hall; push Not at hall
          exact hnot (ContinuousLinearMap.opNorm_le_bound (A_u_perp hu) hneg hall)
        obtain ⟨v, hv⟩ := hex_v
        have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero, mul_zero] at hv; exact lt_irrefl 0 hv
        have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
        refine ⟨(‖v‖)⁻¹ • v, ?_, ?_⟩
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn)), inv_mul_cancel₀ (ne_of_gt hvn)]
        · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn))]
          have hlt := (lt_div_iff₀ hvn).mpr hv
          rw [div_eq_inv_mul ‖A_u_perp hu v‖ ‖v‖] at hlt; linarith
    choose hseq hh_norm hh_lb using hex_seq
    have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
    have hh_app : Tendsto (fun k => ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖) atTop (𝓝 0) := by
      have hsq_bd : ∀ k, ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖ ^ 2 ≤
          (lambda2 hu) ^ 2 - ‖A_u_perp hu (hseq k)‖ ^ 2 := fun k => by
        have hreid := symmetric_pos_norm_sq_le (A_u_perp_isSymmetric hu)
          (fun h => inner_A_u_nonneg hu_nn h.1) (le_rfl : ‖A_u_perp hu‖ ≤ lambda2 hu) (hseq k)
        change ‖A_u_perp hu (hseq k)‖ ^ 2 ≤ lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫ at hreid
        have hmid : ⟪A_u u (hseq k).1, lambda2 hu • (hseq k).1⟫ =
            lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫ := by
          rw [real_inner_smul_right, real_inner_comm]
        have hnorm_rhs : ‖lambda2 hu • (hseq k).1‖ = lambda2 hu := by
          rw [norm_smul, Real.norm_of_nonneg (le_of_lt hlam2_pos),
            show ‖(hseq k).1‖ = 1 from hh_norm k, mul_one]
        rw [norm_sub_sq_real, hmid, hnorm_rhs]
        change ‖A_u_perp hu (hseq k)‖ ^ 2 - 2 * (lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫) + (lambda2 hu) ^ 2 ≤ _
        linarith
      have hnorm_lim : Tendsto (fun k => ‖A_u_perp hu (hseq k)‖) atTop (𝓝 (lambda2 hu)) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by
            have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
              simpa only [Function.comp_def, one_div] using
                tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
            simpa only [sub_zero] using tendsto_const_nhds.sub hinv)
          tendsto_const_nhds (fun k => hh_lb k)
          (fun k => by
            have := ContinuousLinearMap.le_opNorm (A_u_perp hu) (hseq k)
            rwa [hh_norm k, mul_one] at this)
      have hrhs0 : Tendsto (fun k => (lambda2 hu) ^ 2 - ‖A_u_perp hu (hseq k)‖ ^ 2) atTop (𝓝 0) := by
        have h1 := (tendsto_const_nhds (x := (lambda2 hu) ^ 2)).sub (hnorm_lim.pow 2)
        rwa [sub_self] at h1
      have hsq0 : Tendsto (fun k => ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ => sq_nonneg _) hsq_bd hrhs0
      have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    obtain ⟨g, _, _, _, hg_ne, hg_eig⟩ :=
      approx_eigen_is_eigen_above_B hu hB_lt (f := fun k => (hseq k).1) (fun k => hh_norm k) hh_app
    have hlam2_eq_M := (heig_iff (lambda2 hu) hgt).mp ⟨g, hg_ne, hg_eig⟩
    linarith [lambda2_lt_M_var hu]
  have hgap_eq : spectralGap hu = M_var u - max a b := by
    unfold spectralGap; rw [hlam2_eq]
  exact ⟨hess_r, hess_c, hM_gt, hM_root, huniq, heig_iff, hlam2_eq, hgap_eq⟩

/-- **Paper I Theorem 1.4 (Classical Operator `A₂ = A_{(1,1)}` Complete Spectrum & Lambert-W Law):**
For `A₂ = A_u ![1, 1]` on `L2Simplex 2`:
- `σ_ess(A₂) = [0, 1]` (real and complexified),
- no eigenvalues in `(1, M₂)`, exact subleading norm `λ₂ = 1`, exact spectral gap `γ(1,1) = M₂ - 1`,
- `1 < M₂`, and `w := 1 - 1 / M₂ ∈ (0, 1)` satisfies `w * exp w = exp (-1)` (`M₂ = 1 / (1 - W(1/e))`). -/
theorem classical_A2_complete_spectrum :
    let u : Fin 2 → ℝ := ![1, 1]
    have hu : ∀ i : Fin 2, 0 < u i := fun i => by fin_cases i <;> exact zero_lt_one
    weylEssSpectrum (A_u u) = Set.Icc 0 1 ∧
    complexWeylEssSpectrum (A_u u) = {z : ℂ | z.im = 0 ∧ z.re ∈ Set.Icc 0 1} ∧
    1 < Mk 2 ∧
    (∀ lam, 1 < lam → ((∃ F : L2Simplex 2, F ≠ 0 ∧ A_u u F = lam • F) ↔ lam = Mk 2)) ∧
    lambda2 hu = 1 ∧
    spectralGap hu = Mk 2 - 1 ∧
    (0 < 1 - 1 / Mk 2 ∧ 1 - 1 / Mk 2 < 1 ∧ (1 - 1 / Mk 2) * Real.exp (1 - 1 / Mk 2) = Real.exp (-1)) := by
  intro u hu
  have h2d := two_dim_complete_operator_spectrum zero_lt_one zero_lt_one
  have hu_eq : u = fun _ : Fin 2 => (1 : ℝ) := by ext i; fin_cases i <;> rfl
  have hM2 : M_var u = Mk 2 := by rw [hu_eq]; rfl
  have hmax : max (1 : ℝ) 1 = 1 := max_self 1
  obtain ⟨hr, hc, hgt, htrans, _, heig, hlam2, hgap⟩ := h2d
  rw [hmax] at hr hc hgt heig hlam2 hgap
  rw [hM2] at hgt htrans heig hgap
  have hM2_pos : 0 < Mk 2 := lt_trans zero_lt_one hgt
  have hw0 : 0 < 1 - 1 / Mk 2 := sub_pos.mpr ((div_lt_one hM2_pos).mpr hgt)
  have hw1 : 1 - 1 / Mk 2 < 1 := sub_lt_self 1 (one_div_pos.mpr hM2_pos)
  have hlambert := (classical_A2_lambert_W_iff hgt).mp htrans
  exact ⟨hr, hc, hgt, heig, hlam2, hgap, hw0, hw1, hlambert⟩

end MaynardTaoAnalytic
