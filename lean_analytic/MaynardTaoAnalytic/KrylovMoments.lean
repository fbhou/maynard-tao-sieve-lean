module

public import MaynardTaoAnalytic.KrylovCounting

@[expose] public section
/-! Moments of the actual unweighted simplex operator, and integer
Rayleigh tests on its polynomial Krylov subspaces. -/
namespace MaynardTaoAnalytic.Krylov
open Finset MeasureTheory
open scoped Classical RealInnerProductSpace

variable {n : ℕ}

noncomputable def ones (n : ℕ) : L2Simplex n := monoL 0 (fun _ => 0)
noncomputable def op (n : ℕ) : L2Simplex (n+1) →L[ℝ] L2Simplex (n+1) :=
  A_u (fun _ => 1)

lemma on_mono (a : ℕ) (v : Fin n → ℕ) :
    onSimplex n (monoL a v) =ᵐ[volume] extSimplex (monoC a v) := by
  have h := (ae_restrict_iff' (simplex_measurableSet n)).mp (toL2_ae_eq (monoC a v))
  filter_upwards [h] with x hx
  by_cases hxs : x ∈ simplex n
  · rw [onSimplex, Set.indicator_of_mem hxs]; exact hx hxs
  · rw [onSimplex, Set.indicator_of_notMem hxs, extSimplex_of_notMem _ hxs]

lemma inner_mono (a : ℕ) (v : Fin n → ℕ) :
    ⟪ones n, monoL a v⟫ = 1 / ((n+a+∑ i, v i).factorial:ℝ) := by
  rw [L2Simplex.inner_eq_integral_onSimplex, ← mono_integral]
  refine integral_congr_ae ?_
  filter_upwards [on_mono 0 (fun _ : Fin n => 0), on_mono a v] with x h₁ h₂
  unfold ones
  rw [h₁, h₂, ext_mono]
  by_cases hxs : x ∈ simplex n
  · rw [Set.indicator_of_mem hxs]
    simp [monoRaw, dp]
  · rw [Set.indicator_of_notMem hxs, extSimplex_of_notMem _ hxs, zero_mul]

lemma moment_recurrence (d a : ℕ) (v : Fin (n+1) → ℕ) :
    ⟪ones (n+1), (op n ^ d) (monoL a v)⟫ =
      (count d a v:ℝ) / ((n+1+degree a v+d).factorial:ℝ) := by
  induction d generalizing a v with
  | zero => simp [inner_mono, count, degree, Nat.add_assoc]
  | succ d ih =>
    have he : op n (monoL a v) = ∑ i, ∑ y ∈ range (a + v i + 1 + 1),
        monoL (a + v i + 1 - y) (Function.update v i y) := by
      simp only [op, A_u, sum_apply, one_smul, A_mono]
    rw [pow_succ, mul_apply_eq_comp, he, count]
    simp only [map_sum, inner_sum, Nat.cast_sum, Finset.sum_div]
    refine sum_congr rfl fun i _ => sum_congr rfl fun y hy => ?_
    rw [ih, degree_update a v i (Nat.le_of_lt_succ (mem_range.mp hy)),
      show n+1+(degree a v+1)+d = n+1+degree a v+(d+1) by omega]

theorem operator_moment (hn : CertifiedDim (n+1)) {d : ℕ} (hd : d ≤ 23) :
    ⟪ones (n+1), (op n ^ d) (ones (n+1))⟫ =
      (momentNum (n+1) d:ℝ) / ((n+1+d).factorial:ℝ) := by
  simpa [count_exact hn hd, degree, ones] using moment_recurrence (n := n) d 0 (fun _ => 0)

def scaledMoment (k d : ℕ) := momentNum k d * ((k+23).factorial / (k+d).factorial)

lemma scaledMoment_real (hn : CertifiedDim (n+1)) {d : ℕ} (hd : d ≤ 23) :
    (scaledMoment (n+1) d:ℝ) = ((n+1+23).factorial:ℝ) *
      ⟪ones (n+1), (op n ^ d) (ones (n+1))⟫ := by
  rw [operator_moment hn hd, scaledMoment, Nat.cast_mul,
    Nat.cast_div (Nat.factorial_dvd_factorial (by omega))]
  ring
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

def isum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | l+1 => isum f l + f l

lemma isum_real (f : ℕ → ℤ) (l : ℕ) :
    (isum f l:ℝ) = ∑ i ∈ range l, (f i:ℝ) := by
  induction l with
  | zero => simp [isum]
  | succ l ih => rw [isum, Int.cast_add, sum_range_succ, ih]

def gain (k L : ℕ) (c : ℕ → ℤ) : ℤ :=
  isum (fun i => isum (fun j => c i * c j *
    (10000 * (scaledMoment k (i+j+1) : ℤ) - (L:ℤ) * scaledMoment k (i+j))) 12) 12

noncomputable def trial (n : ℕ) (c : ℕ → ℤ) :=
  ∑ i ∈ range 12, (c i : ℝ) • (op n ^ i) (ones (n+1))

private lemma inner_powers (i j : ℕ) (f : L2Simplex (n+1)) :
    ⟪(op n ^ i) f, (op n ^ j) f⟫ = ⟪f, (op n ^ (i+j)) f⟫ := by
  rw [pow_add, mul_apply_eq_comp]
  exact symm_op_pow_isSymmetric (A_u_isSymmetric (fun _ => 1)) i _ _

lemma gain_formula (hn : CertifiedDim (n+1)) (L : ℕ) (c : ℕ → ℤ) :
    (gain (n+1) L c:ℝ) = ((n+1+23).factorial:ℝ) *
      (10000 * ⟪trial n c, op n (trial n c)⟫ - (L:ℝ) * ‖trial n c‖^2) := by
  rw [← real_inner_self_eq_norm_sq]
  unfold trial gain
  simp only [isum_real, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat,
    map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  have hij : i+j+1 ≤ 23 := by have := mem_range.mp hi; have := mem_range.mp hj; omega
  have he : op n ((op n ^ i) (ones (n+1))) = (op n ^ (i+1)) (ones (n+1)) := by
    rw [pow_succ', mul_apply_eq_comp]
  rw [he, inner_powers, inner_powers, scaledMoment_real hn hij, scaledMoment_real hn (d := i+j) (by omega)]
  rw [← Nat.add_assoc j i 1, Nat.add_comm j i]
  ring

theorem lower_of_gain (hn : CertifiedDim (n+1)) {L : ℕ} {c : ℕ → ℤ}
    (hg : 0 < gain (n+1) L c) :
    (L:ℝ) / 10000 < M_var (fun _ : Fin (n+1) => 1) := by
  have h : 0 < (gain (n+1) L c:ℝ) := by exact_mod_cast hg
  rw [gain_formula hn] at h
  have hp := pos_of_mul_pos_right h (Nat.cast_nonneg _)
  have hle : ⟪trial n c, op n (trial n c)⟫ ≤
      M_var (fun _ : Fin (n+1) => 1) * ‖trial n c‖^2 := inner_A_u_le_M_var _ _
  by_contra! hle'
  rw [le_div_iff₀ (by norm_num)] at hle'
  linarith [mul_le_mul_of_nonneg_right hle' (sq_nonneg ‖trial n c‖)]

end MaynardTaoAnalytic.Krylov
