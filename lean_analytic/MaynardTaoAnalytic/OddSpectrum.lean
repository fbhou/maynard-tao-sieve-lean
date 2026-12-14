module

public import MaynardTaoAnalytic.BlockCompressionMain

@[expose] public section

/-! Paper IV, Proposition 4.1. We use the shrinking-slice sequence from Paper I.
One coordinate operator vanishes on this sequence. If its odd parts all went
to zero after relabelling, every coordinate operator would vanish, which is
impossible at a strictly positive spectral parameter. -/
namespace MaynardTaoAnalytic

open Filter Topology Set Finset
open scoped Classical RealInnerProductSpace

/-- A weakly null approximate eigenvector sequence can be normalized along
a subsequence unless its norms go to zero. -/
lemma norm_tendsto_zero_of_not_weyl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} {t : ℝ} (ht : t ∉ weylEssSpectrum T) (f : ℕ → E)
    (hw : ∀ y, Tendsto (fun k => ⟪f k, y⟫) atTop (𝓝 0))
    (ha : Tendsto (fun k => ‖T (f k) - t • f k‖) atTop (𝓝 0)) :
    Tendsto (fun k => ‖f k‖) atTop (𝓝 0) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h
  push Not at h
  obtain ⟨ε, hε, h⟩ := h
  choose u hu hbound using h
  have htu : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  simp only [dist_zero_right, Real.norm_eq_abs, abs_norm] at hbound
  let c : ℕ → ℝ := fun k => ‖f (u k)‖⁻¹
  have hpos (k : ℕ) : 0 < ‖f (u k)‖ := hε.trans_le (hbound k)
  have hc : IsBoundedUnder (· ≤ ·) atTop (fun k => ‖c k‖) :=
    isBoundedUnder_of_eventually_le (a := ε⁻¹) (Eventually.of_forall fun k => by
      simp only [c, norm_inv, Real.norm_eq_abs, abs_norm]
      exact inv_anti₀ hε (hbound k))
  apply ht
  refine ⟨fun k => c k • f (u k), fun k => ?_, fun y => ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (hpos k).ne'
  · simpa only [Function.comp_apply, real_inner_smul_left, mul_comm] using
      ((hw y).comp htu).zero_mul_isBoundedUnder_le (g := c) hc
  · refine ((ha.comp htu).zero_mul_isBoundedUnder_le (g := c) hc).congr ?_
    intro k
    simp only [Function.comp_apply, map_smul]
    rw [smul_comm t, ← smul_sub, norm_smul, Real.norm_of_nonneg
      (show 0 ≤ c k from inv_nonneg.mpr (norm_nonneg _)), mul_comm]

variable {n : ℕ}

/-- The closed subspace odd under one fixed coordinate transposition. -/
def oddSector (i j : Fin (n + 2)) : Submodule ℝ (L2Simplex (n + 2)) where
  carrier := {f | permL2 (Equiv.swap i j) f = -f}
  add_mem' := by
    intro f g hf hg
    simp only [mem_ofPred_eq] at hf hg ⊢
    rw [permL2_add, hf, hg, neg_add]
  zero_mem' := by simp [permL2_zero]
  smul_mem' := by
    intro c f hf
    simp only [mem_ofPred_eq] at hf ⊢
    rw [permL2_smul, hf, smul_neg]

instance oddSector_complete (i j : Fin (n + 2)) : CompleteSpace (oddSector i j) :=
  (show IsClosed (oddSector i j : Set (L2Simplex (n + 2))) from
    isClosed_eq (permL2_continuous (Equiv.swap i j)) continuous_neg).completeSpace_coe

/-- The unweighted operator on the odd sector, with both domain and codomain restricted. -/
noncomputable def oddOperator (i j : Fin (n + 2)) :
    oddSector i j →L[ℝ] oddSector i j :=
  (A_u (fun _ : Fin (n + 2) => (1 : ℝ))).restrict (by
    intro f hf
    change permL2 (Equiv.swap i j) f = -f at hf
    change permL2 (Equiv.swap i j) (A_u (fun _ => 1) f) = -A_u (fun _ => 1) f
    have h := A_u_permL2 (fun _ => 1) (Equiv.swap i j) f
    rw [hf, map_neg] at h
    exact h.symm)

lemma oddOperator_symmetric (i j : Fin (n + 2)) : (oddOperator i j).IsSymmetric :=
  fun x y => A_u_isSymmetric (fun _ => 1) x.val y.val

private lemma perm_weak_zero {f : ℕ → L2Simplex (n + 2)}
    (hw : ∀ ψ, Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0)) (σ : Equiv.Perm (Fin (n + 2))) :
    ∀ ψ, Tendsto (fun k => ⟪permL2 σ (f k), ψ⟫) atTop (𝓝 0) := by
  intro ψ
  refine (hw (permL2 σ.symm ψ)).congr ?_
  intro k
  conv_rhs => rw [← permL2_symm_apply σ ψ]
  exact (permL2_inner σ _ _).symm

private lemma perm_approx_zero {f : ℕ → L2Simplex (n + 2)} {t : ℝ}
    (ha : Tendsto (fun k => ‖A_u (fun _ => 1) (f k) - t • f k‖) atTop (𝓝 0))
    (σ : Equiv.Perm (Fin (n + 2))) :
    Tendsto (fun k => ‖A_u (fun _ => 1) (permL2 σ (f k)) - t • permL2 σ (f k)‖) atTop (𝓝 0) := by
  refine ha.congr ?_
  intro k
  rw [A_u_permL2, ← permL2_smul, ← permL2_sub, permL2_norm]
  rfl

private lemma odd_part_vanishes {i j : Fin (n + 2)} {t : ℝ} (ht : t ∉ weylEssSpectrum (oddOperator i j))
    (f : ℕ → L2Simplex (n + 2)) (hw : ∀ ψ, Tendsto (fun k => ⟪f k, ψ⟫) atTop (𝓝 0))
    (ha : Tendsto (fun k => ‖A_u (fun _ => 1) (f k) - t • f k‖) atTop (𝓝 0)) :
    Tendsto (fun k => f k - permL2 (Equiv.swap i j) (f k)) atTop (𝓝 0) := by
  let σ := Equiv.swap i j
  let g : ℕ → oddSector i j := fun k => ⟨f k - permL2 σ (f k), by
    change permL2 σ (f k - permL2 σ (f k)) = -(f k - permL2 σ (f k))
    rw [permL2_sub, permL2_mul, Equiv.swap_mul_self, permL2_one, neg_sub]⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply norm_tendsto_zero_of_not_weyl ht g
  · intro y
    change Tendsto (fun k => ⟪f k - permL2 σ (f k), y.val⟫) atTop (𝓝 0)
    simpa only [inner_sub_left, sub_zero] using (hw y.val).sub (perm_weak_zero hw σ y.val)
  · change Tendsto (fun k => ‖A_u (fun _ => 1) (f k - permL2 σ (f k)) -
        t • (f k - permL2 σ (f k))‖) atTop (𝓝 0)
    rw [← tendsto_zero_iff_norm_tendsto_zero] at ha ⊢
    have hσ := tendsto_zero_iff_norm_tendsto_zero.mpr
      (perm_approx_zero (tendsto_zero_iff_norm_tendsto_zero.mp ha) σ)
    refine (show Tendsto _ _ (𝓝 (0 : L2Simplex (n + 2))) from
      (sub_zero (0 : L2Simplex (n + 2))) ▸ ha.sub hσ).congr ?_
    intro k
    rw [map_sub, smul_sub]; abel


private lemma exists_relabelling {a b i j : Fin (n + 2)} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin (n + 2)), σ.symm i = a ∧ σ.symm j = b := by
  let ρ := Equiv.swap a i
  have hai : ρ a = i := Equiv.swap_apply_left _ _
  have hne : i ≠ ρ b := fun h => hab (ρ.injective (hai.trans h))
  refine ⟨Equiv.swap (ρ b) j * ρ, ?_, ?_⟩
  · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, hai, Equiv.swap_apply_of_ne_of_ne hne hij]
  · rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- Every interior point admits a singular sequence in the odd subspace itself. -/
theorem odd_weyl_interior {i j : Fin (n + 2)} (hij : i ≠ j)
    {t : ℝ} (ht : 0 < t) (htM : t < M_var (fun _ : Fin (n + 1) => 1)) :
    t ∈ weylEssSpectrum (oddOperator i j) := by
  obtain ⟨f, hn, hw, hlast, ha⟩ := exists_localized_weyl_sequence
    (w := fun _ : Fin (n + 1) => (1 : ℝ)) (fun _ => zero_lt_one) zero_le_one ht htM
  have hsnoc : Fin.snoc (fun _ : Fin (n + 1) => (1 : ℝ)) (1 : ℝ) = fun _ : Fin (n + 2) => (1 : ℝ) := by
    ext l; refine Fin.lastCases ?_ ?_ l <;> simp
  rw [hsnoc] at ha
  by_contra h
  have hcoord (a : Fin (n + 2)) : Tendsto (fun k => A_op a (f k)) atTop (𝓝 0) := by
    by_cases he : a = Fin.last (n + 1)
    · subst a; exact tendsto_zero_iff_norm_tendsto_zero.mpr hlast
    obtain ⟨σ, hi, hj⟩ := exists_relabelling (Ne.symm he) hij
    let p (k : ℕ) := permL2 σ (f k)
    have hodd := odd_part_vanishes h p (perm_weak_zero hw σ) (perm_approx_zero ha σ)
    have hsmall : Tendsto (fun k => A_op i (p k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [p, A_op_permL2, hi, permL2_norm] using hlast
    have hdiff := ((A_op i).continuous.tendsto 0).comp hodd
    have hswap := hsmall.sub hdiff
    rw [map_zero, sub_zero] at hswap
    rw [tendsto_zero_iff_norm_tendsto_zero] at hswap ⊢
    simpa only [Function.comp_apply, map_sub, sub_sub_cancel, A_op_permL2, Equiv.symm_swap,
      Equiv.swap_apply_left, permL2_norm, p, hj] using hswap
  have hsum : Tendsto (fun k => A_u (fun _ => 1) (f k)) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (f := fun a k => A_op a (f k)) (a := fun _ => 0)
      Finset.univ (fun a _ => hcoord a)
    simpa only [A_u, FunLike.coe_sum, Finset.sum_apply, one_smul, Finset.sum_const_zero] using h
  have hzero := hsum.sub (tendsto_zero_iff_norm_tendsto_zero.mpr ha)
  have hc : Tendsto (fun _ : ℕ => t) atTop (𝓝 0) := by
    simpa only [sub_sub_cancel, sub_zero, norm_smul, hn, mul_one, Real.norm_of_nonneg ht.le,
      norm_zero] using hzero.norm
  exact ht.ne' (tendsto_nhds_unique tendsto_const_nhds hc)

/-- A bounded inverse is incompatible with a unit approximate eigenvector sequence. -/
lemma weyl_subset_spectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) : weylEssSpectrum T ⊆ spectrum ℝ T := by
  rintro t ⟨f, hn, _, ha⟩
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hinv (k : ℕ) : (↑u⁻¹ : E →L[ℝ] E) (t • f k - T (f k)) = f k := by
    have h := DFunLike.congr_fun u.inv_val (f k)
    rw [hu, mul_apply_eq_comp, sub_apply,
      ContinuousLinearMap.algebraMap_apply, one_apply_eq_self] at h
    exact h
  have hle : (1 : ℝ) ≤ 0 := by
    have h := ha.const_mul ‖(↑u⁻¹ : E →L[ℝ] E)‖
    rw [mul_zero] at h
    refine ge_of_tendsto h (Eventually.of_forall fun k => ?_)
    have he := (↑u⁻¹ : E →L[ℝ] E).le_opNorm (t • f k - T (f k))
    rwa [hinv k, hn k, norm_sub_rev] at he
  exact one_pos.not_ge hle

/-- Spectral enclosure by centering the quadratic form at M/2. -/
lemma spectrum_subset_of_quadratic_bounds {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E]
    {T : E →L[ℝ] E} (hs : T.IsSymmetric) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, 0 ≤ ⟪x, T x⟫ ∧ ⟪x, T x⟫ ≤ M * ‖x‖ ^ 2) :
    spectrum ℝ T ⊆ Icc 0 M := by
  let S := T - algebraMap ℝ (E →L[ℝ] E) (M / 2)
  have hS (x : E) : S x = T x - (M / 2) • x := rfl
  have hn : ‖S‖ ≤ M / 2 := by
    apply opNorm_le_of_symm_inner_le _ (by positivity : 0 ≤ M / 2)
    · intro x
      rw [hS, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, abs_le]
      constructor <;> linarith [(hb x).1, (hb x).2]
    · intro x y
      rw [hS, hS, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      exact congrArg (fun z => z - M / 2 * ⟪x,y⟫) (hs x y)
  intro t ht
  have hmem : t - M / 2 ∈ spectrum ℝ S := by
    unfold S
    rw [spectrum.mem_iff, map_sub, sub_sub_sub_cancel_right]
    exact spectrum.mem_iff.mp ht
  have h := (spectrum.norm_le_norm_of_mem hmem).trans hn
  rw [Real.norm_eq_abs, abs_le] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma spectrum_eq_of_weyl_lower {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E}
    (hs : T.IsSymmetric) {M : ℝ} (hM : 0 < M)
    (hb : ∀ x, 0 ≤ ⟪x, T x⟫ ∧ ⟪x, T x⟫ ≤ M * ‖x‖ ^ 2)
    (hcl : Icc 0 M ⊆ weylEssSpectrum T) :
    weylEssSpectrum T = Icc 0 M ∧ spectrum ℝ T = Icc 0 M ∧
      complexWeylEssSpectrum T = {z : ℂ | z.im = 0 ∧ z.re ∈ Icc 0 M} ∧ ‖T‖ = M := by
  have : Nontrivial E := by
    obtain ⟨f, hf, _⟩ := hcl (left_mem_Icc.mpr hM.le)
    exact ⟨f 0, 0, norm_ne_zero_iff.mp (by rw [hf 0]; norm_num)⟩
  have hup := spectrum_subset_of_quadratic_bounds hs hM.le hb
  have he := Set.Subset.antisymm ((weyl_subset_spectrum T).trans hup) hcl
  have hsp := Set.Subset.antisymm hup (hcl.trans (weyl_subset_spectrum T))
  refine ⟨he, hsp, ?_, le_antisymm ?_ ?_⟩
  · ext z
    rw [weylEssSpectrum_complexification_iff hs, he]
    rfl
  · exact opNorm_le_of_symm_inner_le (fun x y => hs x y) hM.le
      (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2)
  · have hm : M ∈ spectrum ℝ T := by rw [hsp]; exact right_mem_Icc.mpr hM.le
    exact (Real.norm_of_nonneg hM.le).symm.le.trans (spectrum.norm_le_norm_of_mem hm)

/-- Paper IV, Proposition 4.1, including both endpoints and the operator norm. -/
theorem transposition_odd_complete_spectrum {i j : Fin (n + 2)} (hij : i ≠ j) :
    let M := M_var (fun _ : Fin (n + 1) => (1 : ℝ))
    let T := oddOperator i j
    weylEssSpectrum T = Icc 0 M ∧ spectrum ℝ T = Icc 0 M ∧
      complexWeylEssSpectrum T = {z : ℂ | z.im = 0 ∧ z.re ∈ Icc 0 M} ∧ ‖T‖ = M := by
  intro M T
  have hM : 0 < M := by
    exact lt_of_lt_of_le (by positivity) (Mk_ge_two_k_div n)
  have hcl : Icc 0 M ⊆ weylEssSpectrum T := by
    rw [← closure_Ioo hM.ne]
    exact closure_minimal (fun _ hx => odd_weyl_interior hij hx.1 hx.2) (weylEssSpectrum_isClosed T)
  have hb (x : oddSector i j) : 0 ≤ ⟪x, T x⟫ ∧ ⟪x, T x⟫ ≤ M * ‖x‖ ^ 2 :=
    ⟨inner_A_u_nonneg (fun _ => zero_le_one) x.val, transposition_antisymmetric_norm_le hij x.property⟩
  have hs : T.IsSymmetric := oddOperator_symmetric i j
  exact spectrum_eq_of_weyl_lower hs hM hb hcl

/-- Paper IV, strict spectral gap ceiling in all dimensions k ≥ 2. -/
theorem spectralGap_Mk_lt_inv (k : ℕ) :
    let γ := spectralGap (u := fun _ : Fin (k + 2) => (1 : ℝ)) (fun _ => zero_lt_one)
    let d := M_var (fun _ : Fin (k + 2) => (1 : ℝ)) - M_var (fun _ : Fin (k + 1) => (1 : ℝ))
    0 < γ ∧ γ ≤ d ∧ d < 1 / ((k + 2 : ℕ) : ℝ) := by
  intro γ d
  have h := spectralGap_pos (u := fun _ : Fin (k + 2) => (1 : ℝ)) (fun _ => zero_lt_one)
  refine ⟨h.1, ?_, (Mk_increment_lt_inv k).2⟩
  obtain ⟨m, hm⟩ := exists_delWeight_eq_B_const (fun _ : Fin (k + 2) => (1 : ℝ))
  rw [← hm] at h
  exact h.2

end MaynardTaoAnalytic
