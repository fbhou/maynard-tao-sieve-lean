module

public import MaynardTaoAnalytic.OddSpectrum

@[expose] public section

/-! Transposition symmetry for an entire closed invariant subspace above
the threshold. No uniform separation of its Rayleigh quotients is needed. -/
namespace MaynardTaoAnalytic
open scoped Classical RealInnerProductSpace
open Submodule

private lemma norm_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : E →L[ℝ] E} (hs : T.IsSymmetric) {x : E} {q : ℝ} (hq : 0 < q)
    (hx : q*‖x‖^2 ≤ ⟪x,T x⟫) (k : ℕ) :
    q^k * ‖x‖ ≤ ‖(T^k) x‖ := by
  let z (n : ℕ) := (T^n) x
  have hz (n) : z (n+1) = T (z n) := by unfold z; rw [pow_succ',mul_apply_eq_comp]
  have hstep (n : ℕ) : q * ‖z n‖ ≤ ‖z (n+1)‖ := by
    induction n with
    | zero =>
      change q*‖x‖ ≤ ‖T x‖
      by_cases h : x = 0
      · simp [h]
      have hb : ⟪x, T x⟫ ≤ ‖x‖ * ‖T x‖ := (le_abs_self _).trans
        ((Real.norm_eq_abs _).ge.trans (norm_inner_le_norm _ _))
      exact le_of_mul_le_mul_left (by linarith) (norm_pos_iff.mpr h)
    | succ n ih =>
      by_cases he : z n = 0
      · rw [hz n, he, map_zero, norm_zero, mul_zero]; exact norm_nonneg _
      have hh : ‖z (n+1)‖^2 ≤ ‖z n‖ * ‖z (n+1+1)‖ := by
        rw [← real_inner_self_eq_norm_sq, hz (n+1), hz n]
        have hsym : ⟪T (z n), T (z n)⟫ = ⟪z n,T (T (z n))⟫ := hs _ _
        rw [hsym]
        exact (le_abs_self _).trans ((Real.norm_eq_abs _).ge.trans (norm_inner_le_norm _ _))
      apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr he)
      linarith [mul_le_mul_of_nonneg_right ih (norm_nonneg (z (n+1)))]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih hq.le).trans (hstep k)

theorem invariant_subspaces_orthogonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : E →L[ℝ] E} (hs : T.IsSymmetric)
    {B : ℝ} (hB : 0 ≤ B)
    (V : Submodule ℝ E) [CompleteSpace V] (hi : ∀ x ∈ V, T x ∈ V)
    (hgt : ∀ x ∈ V, x ≠ 0 → B*‖x‖^2 < ⟪x,T x⟫)
    (x : E) (hx : ∀ k : ℕ, ‖(T^k) x‖ ≤ B^k * ‖x‖) : x ∈ Vᗮ := by
  let y := V.starProjection x
  have hy : y ∈ V := starProjection_apply_mem V x
  have ho : x-y ∈ Vᗮ := sub_starProjection_mem_orthogonal x
  by_cases hy0 : y = 0
  · simpa [hy0] using ho
  have hypos := norm_pos_iff.mpr hy0
  let q := ⟪y,T y⟫ / ‖y‖^2
  have hb : B < q := (lt_div_iff₀ (by positivity)).mpr (hgt y hy hy0)
  have hq := hB.trans_lt hb
  have hyy : q*‖y‖^2 ≤ ⟪y,T y⟫ := (div_mul_cancel₀ _ (by positivity : ‖y‖^2 ≠ 0)).le
  have hiter (k : ℕ) : (T^k) y ∈ V ∧ (T^k) (x-y) ∈ Vᗮ := by
    induction k with
    | zero => simpa using And.intro hy ho
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
      refine ⟨hi _ ih.1, ?_⟩
      rw [Submodule.mem_orthogonal]
      have horth := (Submodule.mem_orthogonal _ _).mp ih.2
      intro z hz
      have hsym : ⟪z, T ((T^k) (x-y))⟫ = ⟪T z, (T^k) (x-y)⟫ := (hs _ _).symm
      rw [hsym]
      exact horth _ (hi z hz)
  have hbound (k : ℕ) : ‖(T^k) y‖ ≤ ‖(T^k) x‖ := by
    obtain ⟨hy',ho'⟩ := hiter k
    have h := (Submodule.mem_orthogonal _ _).mp ho' _ hy'
    rw [map_sub, inner_sub_right, real_inner_self_eq_norm_sq] at h
    have h1 := norm_sub_sq_real ((T^k) y) ((T^k) x)
    nlinarith [sq_nonneg ‖(T^k) y - (T^k) x‖,norm_nonneg ((T^k) x),norm_nonneg ((T^k) y)]
  have hx0 : x ≠ 0 := by
    intro e
    apply hy0
    unfold y; rw [e,map_zero]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hypos (norm_pos_iff.mpr hx0)) ((div_lt_one hq).mpr hb)
  rw [div_pow, div_lt_div_iff₀ (by positivity) (norm_pos_iff.mpr hx0)] at hk
  exfalso
  linarith [(norm_growth hs hq hyy k).trans ((hbound k).trans (hx k))]

/-- Every closed invariant subspace with all nonzero Rayleigh quotients
above M_{k-1} consists of fully symmetric functions. -/
theorem upper_spectral_subspace_symmetric {n : ℕ}
    (V : Submodule ℝ (L2Simplex (n+2))) [CompleteSpace V]
    (hi : ∀ x ∈ V, A_u (fun _ => 1) x ∈ V)
    (hgt : ∀ x ∈ V, x ≠ 0 → M_var (fun _ : Fin (n+1) => 1)*‖x‖^2 < ⟪x,A_u (fun _ => 1) x⟫)
    {f : L2Simplex (n+2)} (hf : f ∈ V) (σ : Equiv.Perm (Fin (n+2))) :
    permL2 σ f = f := by
  let T := A_u (fun _ : Fin (n+2) => (1:ℝ))
  let B := M_var (fun _ : Fin (n+1) => 1)
  have hb : 0 ≤ B := M_var_nonneg _
  have hswap (i j : Fin (n+2)) : permL2 (Equiv.swap i j) f = f := by
    by_cases e : i = j
    · subst j; rw [Equiv.swap_self]; exact permL2_one f
    let ρ := Equiv.swap i j
    let g := f - permL2 ρ f
    have hg : g ∈ oddSector i j := by
      change permL2 ρ g = -g
      unfold g; rw [permL2_sub, permL2_mul, Equiv.swap_mul_self, permL2_one, neg_sub]
    have step (y : L2Simplex (n+2)) (hy : y ∈ oddSector i j) :
        T y ∈ oddSector i j ∧ ‖T y‖ ≤ B*‖y‖ := by
      let z : oddSector i j := ⟨y,hy⟩
      have hn := (oddOperator i j).le_opNorm z
      rw [(transposition_odd_complete_spectrum e).2.2.2] at hn
      exact ⟨(oddOperator i j z).property,hn⟩
    have hpow (k : ℕ) : (T^k) g ∈ oddSector i j ∧ ‖(T^k) g‖ ≤ B^k*‖g‖ := by
      induction k with
      | zero => simpa using hg
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
        have h := step _ ih.1
        exact ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ih.2 hb)⟩
    have ho := invariant_subspaces_orthogonal (T := T) (A_u_isSymmetric _) hb V hi hgt g
      (fun k => (hpow k).2)
    have h := (Submodule.mem_orthogonal _ _).mp ho f hf
    unfold g at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at h
    have h0 : ‖f - permL2 ρ f‖^2 = 0 := by
      rw [norm_sub_sq_real, permL2_norm]; linarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact permL2_one f
  | swap_mul ρ x y _ ih => rw [← permL2_mul, ih, hswap]

end MaynardTaoAnalytic
