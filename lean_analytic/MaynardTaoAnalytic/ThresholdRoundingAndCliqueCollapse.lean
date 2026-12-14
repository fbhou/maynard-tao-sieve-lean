module

public import MaynardTaoAnalytic.BlockCompressionMain
public import MaynardTaoAnalytic.RamseyAndThresholdRounding
public import MaynardTaoAnalytic.AsymptoticsAndIncrementLower
public import MaynardTaoAnalytic.TopLevelBridges

@[expose] public section

/-!
# Threshold Rounding, Small-Clique Collapse (`ω ≤ 4`), and Universal Clique Collapse

This module formalizes the core combinatorial-analytic clique-collapse theorems of Paper III:
1. `M_var_any` & `Mk_val`: dimension-uniform wrappers (`M_0 = 0`, `M_{n+1} = M_var (1^{n+1})`)
   with permutation invariance, zero padding, monotonicity, convexity, and `block_compression_any`.
2. `five_halves_join_strict_collapse`: unconditional strict inequality
   `M(1^r, (1/2)^5) < M_{r+2}` for every `r : ℕ`.
3. `threshold_rounding_bernoulli_bound` (Paper III, eq. (12)) and `bernoulli_chernoff_tail_bound`:
   exact Bernoulli-sum threshold rounding and Chernoff tail inequality for `M(1^r, u)`.
4. `unit_norm_partition_le_three`: unconditional unit-norm partition into at most `w` blocks
   for every graph of clique number `w ∈ {1, 2, 3}`, yielding `M(1^r, u) ≤ M_{r+w}` for all `r`.
5. `clique_collapse_omega_le_four`: unconditional Clique Collapse `M(Γ) = M_4` for every
   graph with clique number `4`.
6. `uniform_comparison_of_finite_caps`, `universal_clique_collapse_of_finite_caps`,
   `universal_stab_membership_of_finite_caps`, and `uniform_stability_and_maximizers_of_margins`:
   complete reduction of Universal Clique Collapse, `STAB(Γ)` membership, quantitative stability,
   and characterization of all maximizing detectors to `ResidualCapCertificate s` for `s ≥ 4`.
-/

namespace MaynardTaoAnalytic

open Set Finset MeasureTheory Filter Topology Real
open scoped Classical BigOperators

/-! ### Section 1: Dimension-Uniform `M_var_any`, `Mk_val`, and Block Compression Helpers -/

/-- Dimension-uniform Maynard–Tao variational constant (`0` for `k = 0`, `M_var u` for `k = n + 1`). -/
noncomputable def M_var_any : {k : ℕ} → (Fin k → ℝ) → ℝ
  | 0, _ => 0
  | _ + 1, u => M_var u

/-- Unweighted Maynard–Tao constant `M_k` with convention `M_0 = 0`. -/
noncomputable def Mk_val : ℕ → ℝ
  | 0 => 0
  | n + 1 => M_var (fun _ : Fin (n + 1) => (1 : ℝ))

lemma Mk_val_zero : Mk_val 0 = 0 := rfl
lemma Mk_val_one : Mk_val 1 = 1 := M1_eq_one

lemma M_var_any_ones (k : ℕ) : M_var_any (fun _ : Fin k => (1 : ℝ)) = Mk_val k := by
  cases k <;> rfl

lemma M_var_any_nonneg {k : ℕ} (u : Fin k → ℝ) : 0 ≤ M_var_any u := by
  cases k with
  | zero => exact le_rfl
  | succ n => exact M_var_nonneg u

lemma Mk_val_nonneg (k : ℕ) : 0 ≤ Mk_val k := by
  rw [← M_var_any_ones]; exact M_var_any_nonneg _

lemma M_var_any_dim1 (a : ℝ) (ha : 0 ≤ a) : M_var_any (fun _ : Fin 1 => a) = a :=
  (M_var_dim1 ha).1

lemma M_var_any_zero {k : ℕ} : M_var_any (fun _ : Fin k => (0 : ℝ)) = 0 := by
  cases k with
  | zero => rfl
  | succ n =>
    have h : (fun _ : Fin (n + 1) => (0 : ℝ)) = (0 : ℝ) • (fun _ : Fin (n + 1) => (1 : ℝ)) := by ext; simp
    change M_var (fun _ : Fin (n + 1) => (0 : ℝ)) = 0
    rw [h, M_var_smul le_rfl, zero_mul]

lemma M_var_any_mono {k : ℕ} {u v : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) :
    M_var_any u ≤ M_var_any v := by
  cases k with
  | zero => exact le_rfl
  | succ n => exact M_var_mono hu huv

lemma M_var_any_smul {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (u : Fin k → ℝ) :
    M_var_any (c • u) = c * M_var_any u := by
  cases k with
  | zero => simp [M_var_any]
  | succ n => exact M_var_smul hc u

lemma M_var_any_add_le {k : ℕ} (u v : Fin k → ℝ) :
    M_var_any (u + v) ≤ M_var_any u + M_var_any v := by
  cases k with
  | zero => simp [M_var_any]
  | succ n => exact M_var_add_le u v

lemma M_var_any_convex {k : ℕ} {u v : Fin k → ℝ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    M_var_any ((1 - t) • u + t • v) ≤ (1 - t) * M_var_any u + t * M_var_any v := by
  calc M_var_any ((1 - t) • u + t • v)
      ≤ M_var_any ((1 - t) • u) + M_var_any (t • v) := M_var_any_add_le _ _
    _ = (1 - t) * M_var_any u + t * M_var_any v := by
        rw [M_var_any_smul (sub_nonneg.mpr ht1), M_var_any_smul ht0]

lemma M_var_any_perm {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (σ : Equiv.Perm (Fin k)) :
    M_var_any (u ∘ σ) = M_var_any u := by
  cases k with
  | zero => rfl
  | succ n => exact M_var_perm hu σ

lemma M_var_any_congr_equiv {k₁ k₂ : ℕ} (e : Fin k₁ ≃ Fin k₂) {u : Fin k₂ → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var_any (u ∘ e) = M_var_any u := by
  have hk : k₁ = k₂ := by
    have := Fintype.card_congr e; simpa using this
  subst hk
  exact M_var_any_perm hu e

lemma M_var_any_snoc_zero {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var_any (Fin.snoc (α := fun _ => ℝ) u 0) = M_var_any u := by
  cases k with
  | zero =>
    have h : Fin.snoc (α := fun _ => ℝ) u 0 = fun _ : Fin 1 => (0 : ℝ) := by
      ext i; fin_cases i; dsimp only; rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
    rw [h, M_var_any_zero]; rfl
  | succ n => exact M_var_snoc_zero hu

lemma M_var_any_append_zero {k m : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var_any (Fin.append u (fun _ : Fin m => (0 : ℝ))) = M_var_any u := by
  induction m with
  | zero =>
    have h := M_var_any_congr_equiv (finCongr (Nat.add_zero k)) (u := u) hu
    have heq : Fin.append u (fun _ : Fin 0 => (0 : ℝ)) = u ∘ finCongr (Nat.add_zero k) := by
      ext l; refine Fin.addCases (fun j => by rw [Fin.append_left]; simp) (fun i => i.elim0) l
    rw [heq]; exact h
  | succ m ih =>
    have heq : Fin.append u (fun _ : Fin (m + 1) => (0 : ℝ)) =
        Fin.snoc (α := fun _ => ℝ) (Fin.append u (fun _ : Fin m => (0 : ℝ))) 0 := by
      ext l
      refine Fin.lastCases ?_ ?_ l
      · have hlast : Fin.last (k + m) = Fin.natAdd k (Fin.last m) := by ext; simp
        change Fin.append u (fun _ : Fin (m + 1) => (0 : ℝ)) (Fin.last (k + m)) =
          Fin.snoc (α := fun _ => ℝ) (Fin.append u (fun _ : Fin m => (0 : ℝ))) 0 (Fin.last (k + m))
        rw [hlast, Fin.append_right, ← hlast, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun b => ?_) j
        · have h1 : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := by ext; simp
          rw [h1, Fin.append_left, Fin.append_left]
        · have h1 : (Fin.natAdd k b).castSucc = Fin.natAdd k b.castSucc := by ext; simp
          rw [h1, Fin.append_right, Fin.append_right]
    rw [heq, M_var_any_snoc_zero]
    · exact ih
    · intro l; refine Fin.addCases (fun j => by rw [Fin.append_left]; exact hu j)
        (fun _ => by rw [Fin.append_right]) l

/-- Reusable coordinate equivalence `Fin ((r + m) + 1) ≃ Fin ((r + 1) + m)` moving the trailing
coordinate into position `r` (between the `r`-prefix and `m`-suffix). -/
def snocAppendEquiv (r m : ℕ) : Fin ((r + m) + 1) ≃ Fin ((r + 1) + m) where
  toFun l :=
    if hl : l.val < r then Fin.castAdd m (Fin.castSucc ⟨l.val, hl⟩)
    else if hl2 : l.val = r + m then Fin.castAdd m (Fin.last r)
    else Fin.natAdd (r + 1) ⟨l.val - r, by omega⟩
  invFun l :=
    if hl : l.val < r then Fin.castSucc (Fin.castAdd m ⟨l.val, hl⟩)
    else if hl2 : l.val = r then Fin.last (r + m)
    else Fin.castSucc (Fin.natAdd r ⟨l.val - (r + 1), by omega⟩)
  left_inv l := by
    ext; dsimp only
    by_cases h1 : l.val < r
    · simp [h1]
    · by_cases h2 : l.val = r + m
      · have hrm : ¬ (r + m < r) := by omega
        simp [h2, hrm]
      · have h3 : ¬ (r + 1 + (l.val - r) < r) := by omega
        have h4 : r + 1 + (l.val - r) ≠ r := by omega
        simp [h1, h2, h3, h4]; omega
  right_inv l := by
    ext; dsimp only
    by_cases h1 : l.val < r
    · simp [h1]
    · by_cases h2 : l.val = r
      · have h3 : ¬ (r + m < r) := by omega
        simp [h2, h3]
      · have h3 : ¬ (r + (l.val - (r + 1)) < r) := by omega
        have h4 : l.val - (r + 1) ≠ m := by omega
        simp [h1, h2, h3, h4]; omega

/-- Prepending an empty `Fin 0` prefix does not change `M_var_any`. -/
lemma M_var_any_append_zero_left {k : ℕ} {v : Fin 0 → ℝ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var_any (Fin.append v u) = M_var_any u := by
  have h := M_var_any_congr_equiv (finCongr (Nat.zero_add k)) (u := u) hu
  rw [← h]; congr 1; ext l
  refine Fin.addCases (fun j => j.elim0) (fun i => by
    rw [Fin.append_right]
    change u i = u (finCongr (Nat.zero_add k) (Fin.natAdd 0 i))
    congr 1; ext; simp) l

/-- Dimension-uniform upper bound `M_var_any u ≤ ∑ i, u i` for `u ≥ 0`. -/
lemma M_var_any_le_sum {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) :
    M_var_any u ≤ ∑ i : Fin k, u i := by
  cases k with
  | zero => simp [M_var_any]
  | succ n =>
    change M_var u ≤ ∑ i : Fin (n + 1), u i
    unfold M_var A_u
    calc ‖∑ i : Fin (n + 1), u i • A_op i‖
        ≤ ∑ i : Fin (n + 1), ‖u i • A_op i‖ := norm_sum_le _ _
      _ = ∑ i : Fin (n + 1), u i * ‖A_op i‖ :=
          Finset.sum_congr rfl fun i _ => by rw [norm_smul, Real.norm_of_nonneg (hu i)]
      _ ≤ ∑ i : Fin (n + 1), u i * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (A_op_norm_le_one i) (hu i)
      _ = ∑ i : Fin (n + 1), u i := by simp

/-- Dimension-uniform fiber block bound (handles `k = 0` automatically). -/
lemma M_var_any_le_of_fiber {k : ℕ} {u s : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    {L : ℝ} (hL : 0 ≤ L)
    (hs : ∀ i, 0 < u i → 0 < s i ∧ s i < 1)
    (hsum : ∑ i ∈ Finset.univ.filter (fun i => 0 < u i), s i ≤ 1)
    (hpt : ∀ i, 0 < u i → u i * (Real.log (1 / s i) / (1 - s i)) ≤ L) :
    M_var_any u ≤ L := by
  cases k with
  | zero => exact hL
  | succ m => exact fiber_block_norm_le hu hL hs hsum hpt

lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := le_trans hfa (hfg a (Finset.mem_insert_self a s))
    have hps : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hps hga

lemma Mk_val_strict_mono {a b : ℕ} (hab : a < b) : Mk_val a < Mk_val b := by
  have hstep : ∀ n : ℕ, Mk_val n < Mk_val (n + 1) := fun n => by
    cases n with
    | zero => rw [Mk_val_zero, Mk_val_one]; exact zero_lt_one
    | succ k => exact Mk_strict_mono k
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact lt_trans (ih hlt) (hstep b)
    · exact hstep a

lemma Mk_val_mono {a b : ℕ} (hab : a ≤ b) : Mk_val a ≤ Mk_val b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (Mk_val_strict_mono hlt)

lemma Mk_val_increment_le_inv (n : ℕ) :
    Mk_val (n + 1) - Mk_val n ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  cases n with
  | zero => rw [Mk_val_zero, Mk_val_one]; norm_num
  | succ m => exact (Mk_increment_le_inv m).2

/-- Multi-step upper bound on `Mk_val`: for `k ≥ s ≥ 1`,
`Mk_val (r + k) - Mk_val (r + s) ≤ (k - s) / (r + s + 1)`. -/
lemma Mk_val_add_sub_le (r s k : ℕ) (hsk : s ≤ k) :
    Mk_val (r + k) - Mk_val (r + s) ≤ ((k - s : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hsk
  rw [Nat.add_sub_cancel_left]
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep := Mk_val_increment_le_inv (r + (s + t))
    have hden : ((r + s + 1 : ℕ) : ℝ) ≤ ((r + (s + t) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : r + s + 1 ≤ r + (s + t) + 1)
    have hinv : 1 / ((r + (s + t) + 1 : ℕ) : ℝ) ≤ 1 / ((r + s + 1 : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) hden
    have heq : r + (s + (t + 1)) = r + (s + t) + 1 := by omega
    rw [heq]
    have hadd : ((t + 1 : ℕ) : ℝ) / ((r + s + 1 : ℕ) : ℝ) =
        (t : ℝ) / ((r + s + 1 : ℕ) : ℝ) + 1 / ((r + s + 1 : ℕ) : ℝ) := by
      push_cast; rw [add_div]
    have hih := ih (Nat.le_add_right s t)
    linarith

/-- Dimension-uniform Block Compression Lemma: for all `m, k : ℕ` and nonnegative `v, b`,
`M_var_any (Fin.append v b) ≤ M_var_any (Fin.snoc v (M_var_any b))`. -/
theorem block_compression_any {m k : ℕ} {v : Fin m → ℝ} (hv : ∀ j, 0 ≤ v j)
    {b : Fin k → ℝ} (hb : ∀ i, 0 ≤ b i) :
    M_var_any (Fin.append v b) ≤ M_var_any (Fin.snoc (α := fun _ => ℝ) v (M_var_any b)) := by
  cases k with
  | zero =>
    have hb0 : M_var_any b = 0 := rfl
    rw [hb0, M_var_any_snoc_zero hv]
    have heq : Fin.append v b = v ∘ finCongr (Nat.add_zero m) := by
      ext l; refine Fin.addCases (fun j => by rw [Fin.append_left]; simp) (fun i => i.elim0) l
    rw [heq]
    exact le_of_eq (M_var_any_congr_equiv (finCongr (Nat.add_zero m)) hv)
  | succ d =>
    exact block_compression_le hv hb

/-- Dimension-uniform Threshold Interpolation Lemma: for all `k : ℕ`, `a ≥ 0`, `0 ≤ b ≤ 1`, `T ≥ 0`,
`max 0 (M(a, b) - T) ≤ (1 - q_T(b)) * max 0 (M(a) - T) + q_T(b) * max 0 (M(a, 1) - T)`. -/
noncomputable def qThresh (T u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-T * (u⁻¹ - 1)) else 0

lemma qThresh_nonneg (T u : ℝ) : 0 ≤ qThresh T u := by
  unfold qThresh; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

lemma qThresh_le_one {T u : ℝ} (hT : 0 ≤ T) (hu1 : u ≤ 1) : qThresh T u ≤ 1 := by
  unfold qThresh; split_ifs with hu0
  · exact Real.exp_le_one_iff.mpr (by
      have : 0 ≤ u⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hu0).mpr hu1)
      nlinarith)
  · exact zero_le_one

lemma threshold_interpolation_any {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b T : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hT : 0 ≤ T) :
    max 0 (M_var_any (Fin.snoc (α := fun _ => ℝ) a b) - T) ≤
      (1 - qThresh T b) * max 0 (M_var_any a - T) +
        qThresh T b * max 0 (M_var_any (Fin.snoc (α := fun _ => ℝ) a 1) - T) := by
  rcases eq_or_lt_of_le hb0 with rfl | hb_pos
  · simp only [qThresh, lt_irrefl, ↓reduceIte, sub_zero, one_mul, zero_mul, add_zero]
    rw [M_var_any_snoc_zero ha]
  · cases k with
    | zero =>
      have hsnoc_b : Fin.snoc (α := fun _ => ℝ) a b = fun _ : Fin 1 => b := by
        ext i; fin_cases i; dsimp only; rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
      have hsnoc_1 : Fin.snoc (α := fun _ => ℝ) a 1 = fun _ : Fin 1 => 1 := by
        ext i; fin_cases i; dsimp only; rw [show (⟨0, by omega⟩ : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
      rw [hsnoc_b, hsnoc_1, M_var_any_dim1 b hb0, M_var_any_dim1 1 zero_le_one]
      have ha0 : M_var_any a = 0 := rfl
      rw [ha0]
      have h0T : max (0 : ℝ) (0 - T) = 0 := max_eq_left (by linarith)
      rw [h0T, mul_zero, zero_add]
      by_cases hbT : b ≤ T
      · rw [max_eq_left (by linarith)]
        exact mul_nonneg (qThresh_nonneg T b) (le_max_left 0 _)
      · push Not at hbT
        have hTlt1 : T < 1 := lt_of_lt_of_le hbT hb1
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]
        -- Need `b - T ≤ exp (-T * (b⁻¹ - 1)) * (1 - T)` for `0 ≤ T < b ≤ 1`.
        -- Wait: `log (1 - (1 - b)/(1 - T)) ≤ - (1 - b)/(1 - T)` vs `-T(b⁻¹ - 1)`:
        -- Even better: `(b - T) / (1 - T) = 1 - (1 - b) / (1 - T) ≤ exp (-(1 - b) / (1 - T)) ≤ exp (-T (1 - b) / b)`
        -- since `b ≤ 1` and `T < b` implies `T / b < 1 ≤ 1 / (1 - T)`!
        have h1mT : 0 < 1 - T := sub_pos.mpr hTlt1
        have hfrac_le : (b - T) / (1 - T) ≤ Real.exp (-(1 - b) / (1 - T)) := by
          have heq : (b - T) / (1 - T) = 1 + (-(1 - b) / (1 - T)) := by field_simp; ring
          rw [heq]; linarith [Real.add_one_le_exp (-(1 - b) / (1 - T))]
        have hexp_le : Real.exp (-(1 - b) / (1 - T)) ≤ qThresh T b := by
          unfold qThresh; simp only [hb_pos, ↓reduceIte]
          refine Real.exp_le_exp.mpr ?_
          have h1mb : 0 ≤ 1 - b := sub_nonneg.mpr hb1
          have hcomp : T * (b⁻¹ - 1) ≤ (1 - b) / (1 - T) := by
            have h1 : T * (b⁻¹ - 1) = (1 - b) * (T / b) := by field_simp [ne_of_gt hb_pos]
            have h2 : (1 - b) / (1 - T) = (1 - b) * (1 / (1 - T)) := by ring
            rw [h1, h2]
            refine mul_le_mul_of_nonneg_left ?_ h1mb
            have hTb : T / b ≤ 1 := (div_le_one hb_pos).mpr hbT.le
            have h1T : 1 ≤ 1 / (1 - T) := (one_le_div h1mT).mpr (by linarith)
            linarith
          have hneg : -(1 - b) / (1 - T) = -((1 - b) / (1 - T)) := neg_div _ _
          linarith
        have hle := le_trans hfrac_le hexp_le
        exact (div_le_iff₀ h1mT).mp hle
    | succ n =>
      unfold qThresh; simp only [hb_pos, ↓reduceIte]
      exact threshold_interpolation_le ha hb_pos hb1 hT

/-! ### Section 2: Elementary Rational Logarithm Bounds & Five-Halves Join Collapse -/

/-- Helper: `log x < t` whenever `x < ∑_{j=0}^N t^j / j!` (`x > 0, t ≥ 0`). -/
lemma log_lt_of_taylor {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (N : ℕ)
    (hsum : x < ∑ j ∈ Finset.range N, t ^ j / (Nat.factorial j : ℝ)) :
    Real.log x < t := by
  rw [Real.log_lt_iff_lt_exp hx]
  exact lt_of_lt_of_le hsum (Real.sum_le_exp_of_nonneg ht N)

lemma log_two_lt : Real.log 2 < 7 / 10 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 6 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_three_lt : Real.log 3 < 11 / 10 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 8 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_four_div_three_lt : Real.log (4 / 3 : ℝ) < 29 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 5 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_four_lt : Real.log 4 < 7 / 5 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt]

lemma log_five_div_two_lt : Real.log (5 / 2 : ℝ) < 92 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 7 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_three_div_two_lt : Real.log (3 / 2 : ℝ) < 41 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 5 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_five_lt : Real.log 5 < 33 / 20 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 9 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_twentyfive_div_two_lt : Real.log (25 / 2 : ℝ) < 13 / 5 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 12 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_100_div_21_lt : Real.log (100 / 21 : ℝ) < 158 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 9 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_50_div_3_lt : Real.log (50 / 3 : ℝ) < 282 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 12 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

lemma log_50_div_19_lt : Real.log (50 / 19 : ℝ) < 97 / 100 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 7 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- **Unconditional Strict Clique Collapse for the Five-Halves Join `K_r + C_5` (Paper III):**
For EVERY `r : ℕ`, `M(1^r, (1/2)^5) < M_{r+2}`. -/
theorem five_halves_join_strict_collapse (r : ℕ) :
    M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 5 => (1 / 2 : ℝ))) <
      Mk_val (r + 2) := by
  -- Step 1: Compress a pair `(1/2, 1/2)` (norm ≤ log 2 < 5/6) and a triple `(1/2, 1/2, 1/2)` (norm ≤ 3/4 log 3 < 5/6)
  have hpair_le : M_var_any (fun _ : Fin 2 => (1 / 2 : ℝ)) ≤ 5 / 6 := by
    have hsm : (fun _ : Fin 2 => (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (fun _ : Fin 2 => (1 : ℝ)) := by ext; simp
    rw [hsm, M_var_any_smul (by norm_num)]
    have h2 := Mk_le_k_log_k_div 0
    norm_num at h2
    change (1 / 2 : ℝ) * M_var (fun _ : Fin 2 => (1 : ℝ)) ≤ 5 / 6
    linarith [log_two_lt]
  have htriple_le : M_var_any (fun _ : Fin 3 => (1 / 2 : ℝ)) ≤ 5 / 6 := by
    have hsm : (fun _ : Fin 3 => (1 / 2 : ℝ)) = (1 / 2 : ℝ) • (fun _ : Fin 3 => (1 : ℝ)) := by ext; simp
    rw [hsm, M_var_any_smul (by norm_num)]
    have h3 := Mk_le_k_log_k_div 1
    norm_num at h3
    change (1 / 2 : ℝ) * M_var (fun _ : Fin 3 => (1 : ℝ)) ≤ 5 / 6
    linarith [log_three_lt]
  -- Split `Fin (r + 5)` as `((r + 2) + 3)` and compress the trailing 3 halves to `5/6`, then the next 2 halves to `5/6`
  have hrew1 : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 5 => (1 / 2 : ℝ))) =
      M_var_any (Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)))
        (fun _ : Fin 3 => (1 / 2 : ℝ))) := by
    let e : Fin (r + 5) ≃ Fin ((r + 2) + 3) := finCongr (by omega)
    have h1 := M_var_any_congr_equiv e (u := Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ))
      (fun _ : Fin 2 => (1 / 2 : ℝ))) (fun _ : Fin 3 => (1 / 2 : ℝ))) (fun l => by
        refine Fin.addCases (fun a => ?_) (fun _ => by rw [Fin.append_right]; norm_num) l
        rw [Fin.append_left]
        refine Fin.addCases (fun _ => by rw [Fin.append_left]; norm_num)
          (fun _ => by rw [Fin.append_right]; norm_num) a)
    rw [← h1]; congr 1; ext l
    simp only [Function.comp_apply, e]
    refine Fin.addCases (fun j => ?_) (fun i => ?_) l
    · rw [Fin.append_left]
      have hc1 : finCongr (by omega : r + 5 = r + 2 + 3) (Fin.castAdd 5 j) =
          Fin.castAdd 3 (Fin.castAdd 2 j) := by ext; simp
      rw [hc1, Fin.append_left, Fin.append_left]
    · rw [Fin.append_right]
      by_cases hi : i.val < 2
      · have hc1 : finCongr (by omega : r + 5 = r + 2 + 3) (Fin.natAdd r i) =
            Fin.castAdd 3 (Fin.natAdd r ⟨i.val, hi⟩) := by ext; simp
        rw [hc1, Fin.append_left, Fin.append_right]
      · have hc1 : finCongr (by omega : r + 5 = r + 2 + 3) (Fin.natAdd r i) =
            Fin.natAdd (r + 2) ⟨i.val - 2, by omega⟩ := by ext; simp; omega
        rw [hc1, Fin.append_right]
  rw [hrew1]
  have hcomp1 := block_compression_any
    (v := Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)))
    (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; norm_num)
      (fun _ => by rw [Fin.append_right]; norm_num) l)
    (b := fun _ : Fin 3 => (1 / 2 : ℝ)) (fun _ => by norm_num)
  have hmono1 : M_var_any (Fin.snoc (α := fun _ => ℝ)
      (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ)))
      (M_var_any (fun _ : Fin 3 => (1 / 2 : ℝ)))) ≤
      M_var_any (Fin.append (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6))
        (fun _ : Fin 2 => (1 / 2 : ℝ))) := by
    let e : Fin ((r + 2) + 1) ≃ Fin ((r + 1) + 2) := snocAppendEquiv r 2
    have hperm := M_var_any_congr_equiv e (u := Fin.append (Fin.snoc (α := fun _ => ℝ)
      (fun _ : Fin r => (1 : ℝ)) (5 / 6)) (fun _ : Fin 2 => (1 / 2 : ℝ))) (fun l => by
        refine Fin.addCases (fun a => ?_) (fun _ => by rw [Fin.append_right]; norm_num) l
        rw [Fin.append_left]; refine Fin.lastCases (by rw [Fin.snoc_last]; norm_num) (fun _ => by rw [Fin.snoc_castSucc]; norm_num) a)
    rw [← hperm]
    refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
      (fun j => by
        rw [Fin.snoc_castSucc]
        exact Fin.addCases (fun _ => by rw [Fin.append_left]; norm_num)
          (fun _ => by rw [Fin.append_right]; norm_num) j) l) fun l => ?_
    simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
    refine Fin.lastCases ?_ ?_ l
    · simp only [Fin.snoc_last, Fin.val_last, show ¬ (r + 2 < r) by omega, ↓reduceDIte, Fin.append_left]
      exact htriple_le
    · intro j; rw [Fin.snoc_castSucc]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) j
      · simp [Fin.append_left]
      · simp [ne_of_lt b.isLt, Fin.append_right]
  have hcomp2 := block_compression_any
    (v := Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6))
    (fun l => Fin.lastCases (by rw [Fin.snoc_last]; norm_num) (fun _ => by rw [Fin.snoc_castSucc]; norm_num) l)
    (b := fun _ : Fin 2 => (1 / 2 : ℝ)) (fun _ => by norm_num)
  have hmono2 : M_var_any (Fin.snoc (α := fun _ => ℝ)
      (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6))
      (M_var_any (fun _ : Fin 2 => (1 / 2 : ℝ)))) ≤
      M_var_any (Fin.snoc (α := fun _ => ℝ)
        (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6)) (5 / 6)) := by
    refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
      (fun j => by
        rw [Fin.snoc_castSucc]
        exact Fin.lastCases (by rw [Fin.snoc_last]; norm_num) (fun _ => by rw [Fin.snoc_castSucc]; norm_num) j) l) fun l => ?_
    refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hpair_le) (fun _ => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]) l
  -- Convexity: `(1^r, 5/6, 5/6) = (1/6) * (1^r, 0, 0) + (5/6) * (1^r, 1, 1)`!
  have hconv : M_var_any (Fin.snoc (α := fun _ => ℝ)
      (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6)) (5 / 6)) ≤
      (1 / 6 : ℝ) * Mk_val r + (5 / 6 : ℝ) * Mk_val (r + 2) := by
    let u0 : Fin (r + 2) → ℝ := Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) 0) 0
    let u1 : Fin (r + 2) → ℝ := fun _ => 1
    have heq_comb : Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) (fun _ : Fin r => (1 : ℝ)) (5 / 6)) (5 / 6) =
        (1 - (5 / 6 : ℝ)) • u0 + (5 / 6 : ℝ) • u1 := by
      ext l
      refine Fin.lastCases (by simp [u0, u1]) (fun j => ?_) l
      refine Fin.lastCases (by simp [u0, u1]) (fun i => by simp [u0, u1]) j
    rw [heq_comb]
    have h1 := M_var_any_convex (u := u0) (v := u1) (t := 5 / 6) (by norm_num) (by norm_num)
    have hu0 : M_var_any u0 = Mk_val r := by
      dsimp only [u0]
      rw [M_var_any_snoc_zero (fun j => Fin.lastCases (by simp) (fun _ => by simp) j),
        M_var_any_snoc_zero (fun _ => zero_le_one), M_var_any_ones]
    have hu1 : M_var_any u1 = Mk_val (r + 2) := M_var_any_ones (r + 2)
    rw [hu0, hu1] at h1
    linarith
  have hstrict : Mk_val r < Mk_val (r + 2) := Mk_val_strict_mono (by omega)
  linarith

/-! ### Section 3: Bernoulli Threshold Rounding (eq. (12)) and Chernoff Tail Bound -/

/-- Exact product weight `∏_{i ∈ S} p_i ∏_{i ∉ S} (1 - p_i)` of a subset `S ⊆ Fin m`
under independent Bernoulli(`p_i`) variables. -/
def bernoulliSubsetWeight {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) : ℝ :=
  (∏ i ∈ S, p i) * (∏ i ∈ Finset.univ \ S, (1 - p i))

lemma bernoulliSubsetWeight_nonneg {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (S : Finset (Fin m)) :
    0 ≤ bernoulliSubsetWeight p S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => hp0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp1 i))

/-- Exact Bernoulli MGF identity: `∑ S, w(S) * ∏_{i ∈ S} c_i = ∏_i (1 - p_i + p_i c_i)`. -/
lemma bernoulli_prod_sum {m : ℕ} (p c : Fin m → ℝ) :
    ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (∏ i ∈ S, c i) =
      ∏ i : Fin m, (1 - p i + p i * c i) := by
  have h1 : ∀ S : Finset (Fin m), bernoulliSubsetWeight p S * (∏ i ∈ S, c i) =
      (∏ i ∈ S, (p i * c i)) * (∏ i ∈ Finset.univ \ S, (1 - p i)) := fun S => by
    unfold bernoulliSubsetWeight
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [h1]
  have h2 := Finset.prod_add (fun i : Fin m => p i * c i) (fun i : Fin m => 1 - p i) Finset.univ
  have h3 : ∏ i : Fin m, (1 - p i + p i * c i) = ∏ i : Fin m, (p i * c i + (1 - p i)) :=
    Finset.prod_congr rfl fun i _ => add_comm _ _
  rw [h3, h2, Finset.powerset_univ]

/-- Exact Bernoulli total-probability identity: `∑ S, bernoulliSubsetWeight p S = 1`. -/
lemma bernoulli_sum_one {m : ℕ} (p : Fin m → ℝ) :
    ∑ S : Finset (Fin m), bernoulliSubsetWeight p S = 1 := by
  have h := bernoulli_prod_sum p (fun _ => 1)
  simp only [Finset.prod_const_one, mul_one, sub_add_cancel] at h
  exact h

/-- **Iterated Threshold Rounding Expectation Bound (Paper III, Lemma "Threshold rounding", Step 1):**
For any `r, m : ℕ`, `T ≥ 0`, and `u : Fin m → ℝ` with `0 ≤ u_i ≤ 1`,
`max 0 (M(1^r, u) - T) ≤ ∑_{S ⊆ Fin m} P(S) * max 0 (M_{r + |S|} - T)`. -/
theorem bernoulli_expectation_threshold_bound (r : ℕ) {m : ℕ} {u : Fin m → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) {T : ℝ} (hT : 0 ≤ T) :
    max 0 (M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) - T) ≤
      ∑ S : Finset (Fin m),
        bernoulliSubsetWeight (fun i => qThresh T (u i)) S *
          max 0 (Mk_val (r + S.card) - T) := by
  induction m generalizing r with
  | zero =>
    have heq : Fin.append (fun _ : Fin r => (1 : ℝ)) u = (fun _ : Fin r => (1 : ℝ)) ∘ finCongr (Nat.add_zero r) := by
      ext l; refine Fin.addCases (fun j => by rw [Fin.append_left]; rfl) (fun i => i.elim0) l
    rw [heq, M_var_any_congr_equiv (finCongr (Nat.add_zero r)) (fun _ => zero_le_one), M_var_any_ones]
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Finset.eq_empty_of_isEmpty S
    rw [huniv, Finset.sum_singleton, bernoulliSubsetWeight]
    simp
  | succ m ih =>
    let u_init : Fin m → ℝ := fun i => u i.castSucc
    let b : ℝ := u (Fin.last m)
    have hu_init0 : ∀ i, 0 ≤ u_init i := fun i => hu0 i.castSucc
    have hu_init1 : ∀ i, u_init i ≤ 1 := fun i => hu1 i.castSucc
    have happ_snoc : Fin.append (fun _ : Fin r => (1 : ℝ)) u =
        Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) u_init) b := by
      ext l
      refine Fin.lastCases ?_ ?_ l
      · have h1 : Fin.last (r + m) = Fin.natAdd r (Fin.last m) := by ext; simp
        change Fin.append (fun _ : Fin r => (1 : ℝ)) u (Fin.last (r + m)) =
          Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) u_init) b (Fin.last (r + m))
        rw [h1, Fin.append_right, ← h1, Fin.snoc_last]
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun i => ?_) j
        · have h1 : (Fin.castAdd m a).castSucc = Fin.castAdd (m + 1) a := by ext; simp
          rw [h1, Fin.append_left, Fin.append_left]
        · have h1 : (Fin.natAdd r i).castSucc = Fin.natAdd r i.castSucc := by ext; simp
          rw [h1, Fin.append_right, Fin.append_right]
    rw [happ_snoc]
    have hstep := threshold_interpolation_any
      (a := Fin.append (fun _ : Fin r => (1 : ℝ)) u_init)
      (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
        (fun i => by rw [Fin.append_right]; exact hu_init0 i) l)
      (hu0 (Fin.last m)) (hu1 (Fin.last m)) hT
    -- Permute `Fin.snoc (Fin.append (1^r) u_init) 1` to `Fin.append (1^{r+1}) u_init`!
    have hperm_one : M_var_any (Fin.snoc (α := fun _ => ℝ) (Fin.append (fun _ : Fin r => (1 : ℝ)) u_init) 1) =
        M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) u_init) := by
      let e : Fin ((r + m) + 1) ≃ Fin ((r + 1) + m) := snocAppendEquiv r m
      have h1 := M_var_any_congr_equiv e (u := Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) u_init)
        (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
          (fun i => by rw [Fin.append_right]; exact hu_init0 i) l)
      rw [← h1]; congr 1; ext l
      simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
      refine Fin.lastCases ?_ ?_ l
      · simp [show ¬ (r + m < r) by omega, Fin.append_left]
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun i => ?_) j
        · simp [Fin.append_left]
        · simp [ne_of_lt i.isLt, Fin.append_right]
    rw [hperm_one] at hstep
    have hih0 := ih r hu_init0 hu_init1
    have hih1 := ih (r + 1) hu_init0 hu_init1
    have hq0 : 0 ≤ qThresh T b := qThresh_nonneg T b
    have hq1 : 0 ≤ 1 - qThresh T b := sub_nonneg.mpr (qThresh_le_one hT (hu1 (Fin.last m)))
    -- Split `∑ S : Finset (Fin (m + 1))` by `Fin.last m ∉ S` vs `Fin.last m ∈ S`
    have hsplit_sum : ∑ S : Finset (Fin (m + 1)),
        bernoulliSubsetWeight (fun i => qThresh T (u i)) S * max 0 (Mk_val (r + S.card) - T) =
        (1 - qThresh T b) * (∑ S' : Finset (Fin m),
          bernoulliSubsetWeight (fun i => qThresh T (u_init i)) S' * max 0 (Mk_val (r + S'.card) - T)) +
        qThresh T b * (∑ S' : Finset (Fin m),
          bernoulliSubsetWeight (fun i => qThresh T (u_init i)) S' * max 0 (Mk_val ((r + 1) + S'.card) - T)) := by
      let p : Fin (m + 1) → ℝ := fun i => qThresh T (u i)
      let p' : Fin m → ℝ := fun i => qThresh T (u_init i)
      let castEmb : Fin m ↪ Fin (m + 1) := ⟨Fin.castSucc, Fin.castSucc_injective m⟩
      let embFun : Finset (Fin m) → Finset (Fin (m + 1)) := fun S' => S'.map castEmb
      let emb : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
        ⟨embFun, fun _ _ h => Finset.map_injective castEmb h⟩
      have hnot_last : ∀ T' : Finset (Fin m), Fin.last m ∉ embFun T' := fun T' hm => by
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
        exact Fin.castSucc_ne_last i hi
      have hmem_embFun : ∀ (T' : Finset (Fin m)) (i : Fin m), i.castSucc ∈ embFun T' ↔ i ∈ T' := fun T' i => by
        rw [show embFun T' = T'.map castEmb from rfl, Finset.mem_map]
        exact ⟨fun ⟨j, hj, hji⟩ => by rw [← Fin.castSucc_injective m hji]; exact hj, fun hi => ⟨i, hi, rfl⟩⟩
      let emb1Fun : Finset (Fin m) → Finset (Fin (m + 1)) := fun S' => insert (Fin.last m) (embFun S')
      let emb1 : Finset (Fin m) ↪ Finset (Fin (m + 1)) :=
        ⟨emb1Fun, fun S₁ S₂ h => by
          have h1 : embFun S₁ = embFun S₂ := by
            have := congrArg (fun T => T.erase (Fin.last m)) h
            rwa [Finset.erase_insert (hnot_last S₁), Finset.erase_insert (hnot_last S₂)] at this
          exact Finset.map_injective castEmb h1⟩
      have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.map emb1) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        simp only [Finset.mem_map, Finset.mem_univ, true_and] at h1 h2
        obtain ⟨S₁, rfl⟩ := h1; obtain ⟨S₂, h2eq⟩ := h2
        have hm : Fin.last m ∈ embFun S₁ := by
          change Fin.last m ∈ emb S₁
          rw [← h2eq]
          exact Finset.mem_insert_self _ _
        exact hnot_last S₁ hm
      have hunion : (Finset.univ : Finset (Finset (Fin (m + 1)))) =
          (Finset.univ.map emb) ∪ (Finset.univ.map emb1) := by
        ext S; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
        let S' : Finset (Fin m) := Finset.univ.filter (fun i => i.castSucc ∈ S)
        by_cases hm : Fin.last m ∈ S
        · right; refine ⟨S', ?_⟩
          change emb1Fun S' = S
          ext x; refine Fin.lastCases ?_ (fun i => ?_) x
          · simp [emb1Fun, hm]
          · simp only [emb1Fun, Finset.mem_insert, Fin.castSucc_ne_last, false_or, hmem_embFun,
              S', Finset.mem_filter, Finset.mem_univ, true_and]
        · left; refine ⟨S', ?_⟩
          change embFun S' = S
          ext x; refine Fin.lastCases ?_ (fun i => ?_) x
          · exact ⟨fun h => (hnot_last S' h).elim, fun h => (hm h).elim⟩
          · simp only [hmem_embFun, S', Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hunion, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun S' _ => ?_
        change bernoulliSubsetWeight p (embFun S') * max 0 (Mk_val (r + (embFun S').card) - T) = _
        have hcard : (embFun S').card = S'.card := Finset.card_map _
        have hw : bernoulliSubsetWeight p (embFun S') = (1 - qThresh T b) * bernoulliSubsetWeight p' S' := by
          unfold bernoulliSubsetWeight
          have hprod1 : ∏ i ∈ embFun S', p i = ∏ i ∈ S', p' i := Finset.prod_map _ _ _
          have hcompl : Finset.univ \ embFun S' = insert (Fin.last m) (embFun (Finset.univ \ S')) := by
            ext x; refine Fin.lastCases ?_ (fun i => ?_) x
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, true_or, iff_true]
              exact hnot_last S'
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.castSucc_ne_last, false_or, hmem_embFun]
          rw [hprod1, hcompl, Finset.prod_insert (hnot_last _)]
          have hprod2 : ∏ i ∈ embFun (Finset.univ \ S'), (1 - p i) = ∏ i ∈ Finset.univ \ S', (1 - p' i) :=
            Finset.prod_map _ _ _
          rw [hprod2]
          change (∏ i ∈ S', p' i) * ((1 - qThresh T b) * ∏ i ∈ Finset.univ \ S', (1 - p' i)) = _
          ring
        rw [hcard, hw]; ring
      · refine Finset.sum_congr rfl fun S' _ => ?_
        change bernoulliSubsetWeight p (emb1Fun S') * max 0 (Mk_val (r + (emb1Fun S').card) - T) = _
        have hcard : (emb1Fun S').card = S'.card + 1 := by
          dsimp only [emb1Fun]; rw [Finset.card_insert_of_notMem (hnot_last S'), Finset.card_map]
        have hw : bernoulliSubsetWeight p (emb1Fun S') = qThresh T b * bernoulliSubsetWeight p' S' := by
          unfold bernoulliSubsetWeight
          have hprod1 : ∏ i ∈ emb1Fun S', p i = qThresh T b * ∏ i ∈ S', p' i := by
            dsimp only [emb1Fun]; rw [Finset.prod_insert (hnot_last S'), Finset.prod_map]; rfl
          have hcompl : Finset.univ \ emb1Fun S' = embFun (Finset.univ \ S') := by
            ext x; refine Fin.lastCases ?_ (fun i => ?_) x
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, emb1Fun,
                Finset.mem_insert, true_or, not_true_eq_false, false_iff]
              exact hnot_last _
            · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, emb1Fun,
                Finset.mem_insert, Fin.castSucc_ne_last, false_or, hmem_embFun]
          have hprod2 : ∏ i ∈ embFun (Finset.univ \ S'), (1 - p i) = ∏ i ∈ Finset.univ \ S', (1 - p' i) :=
            Finset.prod_map _ _ _
          rw [hprod1, hcompl, hprod2]
          change qThresh T b * (∏ i ∈ S', p' i) * (∏ i ∈ Finset.univ \ S', (1 - p' i)) = _
          ring
        rw [hcard, hw, show r + (S'.card + 1) = (r + 1) + S'.card by omega]; ring
    rw [hsplit_sum]
    have hmul0 := mul_le_mul_of_nonneg_left hih0 hq1
    have hmul1 := mul_le_mul_of_nonneg_left hih1 hq0
    linarith

/-- **Threshold Rounding Criterion (Paper III, eq. (12)):**
Let `r : ℕ`, `s ≥ 1`, `w = r + s`, `T = M_{w-1}`, `g_w = (w + 1) * (M_w - M_{w-1})`.
If `∑_{S : |S| ≥ s} P(S) * (1 + (|S| - s) / g_w) < 1`, then `M(1^r, u) < M_w`!
More generally, for any `η ∈ [0, 1]`, if the expectation is `≤ 1 - η`, then
`M_w - M(1^r, u) ≥ η * (M_w - M_{w-1})`. -/
theorem threshold_rounding_bernoulli_bound {r s m : ℕ} (hs : 1 ≤ s)
    {u : Fin m → ℝ} (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {E : ℝ}
    (hE : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
        bernoulliSubsetWeight (fun i => qThresh (Mk_val (r + s - 1)) (u i)) S *
          (1 + ((S.card - s : ℕ) : ℝ) / (((r + s + 1 : ℕ) : ℝ) * (Mk_val (r + s) - Mk_val (r + s - 1)))) ≤ E) :
    M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤
      Mk_val (r + s - 1) + E * (Mk_val (r + s) - Mk_val (r + s - 1)) := by
  set w := r + s
  set T := Mk_val (w - 1)
  have hΔ_pos : 0 < Mk_val w - T := sub_pos.mpr (Mk_val_strict_mono (by omega))
  have hT_nn : 0 ≤ T := Mk_val_nonneg (w - 1)
  have hbern := bernoulli_expectation_threshold_bound r hu0 hu1 hT_nn
  -- Term-by-term bound: for `S.card < s`, `max 0 (Mk_val (r + S.card) - T) = 0`;
  -- for `S.card ≥ s`, `Mk_val (r + S.card) - T ≤ Δ * (1 + (S.card - s) / g_w)`!
  have hsum_le : ∑ S : Finset (Fin m),
      bernoulliSubsetWeight (fun i => qThresh T (u i)) S * max 0 (Mk_val (r + S.card) - T) ≤
      (Mk_val w - T) * E := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset (Fin m) => s ≤ S.card)]
    have hzero : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => ¬ s ≤ S.card),
        bernoulliSubsetWeight (fun i => qThresh T (u i)) S * max 0 (Mk_val (r + S.card) - T) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hlt : S.card < s := not_le.mp (Finset.mem_filter.mp hS).2
      have hle : Mk_val (r + S.card) ≤ T := Mk_val_mono (by omega)
      rw [max_eq_left (by linarith), mul_zero]
    rw [hzero, add_zero]
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
            bernoulliSubsetWeight (fun i => qThresh T (u i)) S * max 0 (Mk_val (r + S.card) - T)
        ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
            bernoulliSubsetWeight (fun i => qThresh T (u i)) S *
              ((Mk_val w - T) * (1 + ((S.card - s : ℕ) : ℝ) / (((w + 1 : ℕ) : ℝ) * (Mk_val w - T)))) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hge : s ≤ S.card := (Finset.mem_filter.mp hS).2
          refine mul_le_mul_of_nonneg_left ?_ (bernoulliSubsetWeight_nonneg
            (fun i => qThresh_nonneg T (u i)) (fun i => qThresh_le_one hT_nn (hu1 i)) S)
          have hinc := Mk_val_add_sub_le r s S.card hge
          have hpos_val : 0 ≤ Mk_val (r + S.card) - T := sub_nonneg.mpr (Mk_val_mono (by omega))
          rw [max_eq_right hpos_val]
          have halg : (Mk_val w - T) * (1 + ((S.card - s : ℕ) : ℝ) / (((w + 1 : ℕ) : ℝ) * (Mk_val w - T))) =
              (Mk_val w - T) + ((S.card - s : ℕ) : ℝ) / ((w + 1 : ℕ) : ℝ) := by
            have hne : Mk_val w - T ≠ 0 := ne_of_gt hΔ_pos
            field_simp [hne]
          rw [halg]; linarith
      _ = (Mk_val w - T) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
            bernoulliSubsetWeight (fun i => qThresh T (u i)) S *
              (1 + ((S.card - s : ℕ) : ℝ) / (((w + 1 : ℕ) : ℝ) * (Mk_val w - T))) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by ring
      _ ≤ (Mk_val w - T) * E := mul_le_mul_of_nonneg_left hE hΔ_pos.le
  have h1 := le_trans (le_max_right 0 _) (le_trans hbern hsum_le)
  linarith

/-- **Chernoff Tail Bound for Independent Bernoulli Sums (Paper III, eq. at line 3206):**
For independent Bernoullis `p : Fin m → ℝ` (`0 ≤ p_i ≤ 1`) with mean `μ = ∑ p_i` satisfying
`0 < μ < s` (`s ≥ 1`) and `g > 0`,
`∑_{|S| ≥ s} P(S) * (1 + (|S| - s) / g) ≤ (1 + s / g) * exp (-s * (μ / s - 1 - log (μ / s)))`. -/
theorem bernoulli_chernoff_tail_bound {m s : ℕ} (hs : 1 ≤ s)
    {p : Fin m → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    {g : ℝ} (hg : 0 < g)
    (hμ_pos : 0 < ∑ i : Fin m, p i) (hμ_lt : ∑ i : Fin m, p i < (s : ℝ)) :
    let μ := ∑ i : Fin m, p i
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
      bernoulliSubsetWeight p S * (1 + ((S.card - s : ℕ) : ℝ) / g) ≤
      (1 + (s : ℝ) / g) * Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) := by
  intro μ
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  let τ : ℝ := Real.log ((s : ℝ) / μ)
  have hτ_pos : 0 < τ := Real.log_pos ((one_lt_div hμ_pos).mpr hμ_lt)
  have hexp_τ : Real.exp τ = (s : ℝ) / μ := Real.exp_log (div_pos hs_pos hμ_pos)
  -- Step 1: MGF upper bound `∑ S, w(S) * exp (τ * |S|) ≤ exp (μ * (exp τ - 1))`
  have hmgf : ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) ≤
      Real.exp (μ * (Real.exp τ - 1)) := by
    have hprod_eq : ∀ S : Finset (Fin m), Real.exp (τ * (S.card : ℝ)) = ∏ _i ∈ S, Real.exp τ := fun S => by
      rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
    simp_rw [hprod_eq]
    rw [bernoulli_prod_sum p (fun _ => Real.exp τ)]
    calc ∏ i : Fin m, (1 - p i + p i * Real.exp τ)
        ≤ ∏ i : Fin m, Real.exp (p i * (Real.exp τ - 1)) := by
          refine finset_prod_le_prod_nonneg Finset.univ (fun i _ => ?_) (fun i _ => ?_)
          · have : 0 ≤ 1 - p i := sub_nonneg.mpr (hp1 i)
            have : 0 ≤ p i * Real.exp τ := mul_nonneg (hp0 i) (Real.exp_pos _).le
            linarith
          · have h1 := Real.add_one_le_exp (p i * (Real.exp τ - 1))
            linarith
      _ = Real.exp (∑ i : Fin m, p i * (Real.exp τ - 1)) := (Real.exp_sum Finset.univ _).symm
      _ = Real.exp (μ * (Real.exp τ - 1)) := by rw [← Finset.sum_mul]
  -- Step 2: Weighted MGF bound `∑ S, w(S) * |S| * exp (τ * |S|) ≤ μ * exp τ * exp (μ * (exp τ - 1))`
  have hwmgf : ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ)) ≤
      μ * Real.exp τ * Real.exp (μ * (Real.exp τ - 1)) := by
    -- Write `|S| = ∑_{i ∈ S} 1` and swap the sum over `i` and `S`!
    have hswap : ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ)) =
        ∑ i : Fin m, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S),
          bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) := by
      have hcard : ∀ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ)) =
          ∑ i : Fin m, if i ∈ S then bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) else 0 := fun S => by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hflt : Finset.univ.filter (fun i : Fin m => i ∈ S) = S := by ext i; simp
        rw [hflt]; ring
      simp_rw [hcard]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_filter]
    rw [hswap, show μ * Real.exp τ * Real.exp (μ * (Real.exp τ - 1)) =
        ∑ i : Fin m, p i * Real.exp τ * Real.exp (μ * (Real.exp τ - 1)) by
      dsimp only [μ]; rw [Finset.sum_mul, Finset.sum_mul]]
    refine Finset.sum_le_sum fun i _ => ?_
    -- For fixed `i`, pull out `p i * exp τ` and bound the remaining product over `j ≠ i`!
    have hi_le : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S),
        bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) ≤
        p i * Real.exp τ * ∏ j ∈ Finset.univ.erase i, (1 - p j + p j * Real.exp τ) := by
      have hprod_eq : ∀ S : Finset (Fin m), i ∈ S →
          bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) =
          p i * Real.exp τ * ((∏ j ∈ S.erase i, (p j * Real.exp τ)) *
            (∏ j ∈ (Finset.univ.erase i) \ (S.erase i), (1 - p j))) := fun S hiS => by
        unfold bernoulliSubsetWeight
        have h1 : ∏ j ∈ S, p j = p i * ∏ j ∈ S.erase i, p j := (Finset.mul_prod_erase S p hiS).symm
        have h2 : Real.exp (τ * (S.card : ℝ)) = Real.exp τ * ∏ _j ∈ S.erase i, Real.exp τ := by
          rw [Finset.prod_const, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          have hc : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hiS
          have hcr : ((S.erase i).card : ℝ) + 1 = (S.card : ℝ) := by exact_mod_cast hc
          rw [← hcr]; ring
        have h3 : Finset.univ \ S = (Finset.univ.erase i) \ (S.erase i) := by
          ext j; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase]
          by_cases hji : j = i
          · subst hji; simp [hiS]
          · simp [hji]
        rw [h1, h2, h3, Finset.prod_mul_distrib]; ring
      have hsum_er : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => i ∈ S),
          bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ)) =
          p i * Real.exp τ * ∑ T ∈ (Finset.univ.erase i).powerset,
            (∏ j ∈ T, (p j * Real.exp τ)) * (∏ j ∈ (Finset.univ.erase i) \ T, (1 - p j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.erase i) ?_ ?_ ?_ ?_
        · intro S _; exact Finset.mem_powerset.mpr (Finset.erase_subset_erase i (Finset.subset_univ S))
        · intro S₁ h₁ S₂ h₂ heq
          have hi1 : i ∈ S₁ := (Finset.mem_filter.mp h₁).2
          have hi2 : i ∈ S₂ := (Finset.mem_filter.mp h₂).2
          rw [← Finset.insert_erase hi1, ← Finset.insert_erase hi2, heq]
        · intro T hT
          have hsub : T ⊆ Finset.univ.erase i := Finset.mem_powerset.mp hT
          have hni : i ∉ T := fun hm => (Finset.mem_erase.mp (hsub hm)).1 rfl
          exact ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i T⟩,
            Finset.erase_insert hni⟩
        · intro S hS; exact hprod_eq S (Finset.mem_filter.mp hS).2
      rw [hsum_er]
      have hpa := Finset.prod_add (fun j : Fin m => p j * Real.exp τ) (fun j : Fin m => 1 - p j)
        (Finset.univ.erase i)
      have hcomm : ∏ j ∈ Finset.univ.erase i, (1 - p j + p j * Real.exp τ) =
          ∏ j ∈ Finset.univ.erase i, (p j * Real.exp τ + (1 - p j)) :=
        Finset.prod_congr rfl fun j _ => add_comm _ _
      rw [hcomm, hpa]
    refine le_trans hi_le (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hp0 i) (Real.exp_pos _).le))
    calc ∏ j ∈ Finset.univ.erase i, (1 - p j + p j * Real.exp τ)
        ≤ ∏ j ∈ Finset.univ.erase i, Real.exp (p j * (Real.exp τ - 1)) := by
          refine finset_prod_le_prod_nonneg (Finset.univ.erase i) (fun j _ => by
            have : 0 ≤ 1 - p j := sub_nonneg.mpr (hp1 j)
            have : 0 ≤ p j * Real.exp τ := mul_nonneg (hp0 j) (Real.exp_pos _).le
            linarith) (fun j _ => by linarith [Real.add_one_le_exp (p j * (Real.exp τ - 1))])
      _ = Real.exp (∑ j ∈ Finset.univ.erase i, p j * (Real.exp τ - 1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (∑ j : Fin m, p j * (Real.exp τ - 1)) := by
          refine Real.exp_le_exp.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) ?_)
          intro j _ _
          exact mul_nonneg (hp0 j) (sub_nonneg.mpr (Real.one_le_exp hτ_pos.le))
      _ = Real.exp (μ * (Real.exp τ - 1)) := by rw [← Finset.sum_mul]
  -- Step 3: Markov with `exp (τ * (|S| - s)) ≥ 1` on `|S| ≥ s`!
  have hmarkov : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => s ≤ S.card),
      bernoulliSubsetWeight p S * (1 + ((S.card - s : ℕ) : ℝ) / g) ≤
      Real.exp (-(τ * (s : ℝ))) *
        ((∑ S : Finset (Fin m), bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ))) +
          g⁻¹ * ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ))) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun S hS => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => by
        have hw := bernoulliSubsetWeight_nonneg hp0 hp1 S
        have he1 := (Real.exp_pos (-(τ * (s : ℝ)))).le
        have he2 := (Real.exp_pos (τ * (S.card : ℝ))).le
        exact add_nonneg (mul_nonneg he1 (mul_nonneg hw he2))
          (mul_nonneg he1 (mul_nonneg (inv_nonneg.mpr hg.le)
            (mul_nonneg (mul_nonneg hw (Nat.cast_nonneg _)) he2)))))
    have hge : s ≤ S.card := (Finset.mem_filter.mp hS).2
    have hcard_le : ((S.card - s : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Nat.sub_le S.card s
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (τ * ((S.card : ℝ) - (s : ℝ))) :=
      Real.one_le_exp (mul_nonneg hτ_pos.le (sub_nonneg.mpr (by exact_mod_cast hge)))
    have hexp_split : Real.exp (τ * ((S.card : ℝ) - (s : ℝ))) =
        Real.exp (-(τ * (s : ℝ))) * Real.exp (τ * (S.card : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hw := bernoulliSubsetWeight_nonneg hp0 hp1 S
    have hbr_le : 1 + ((S.card - s : ℕ) : ℝ) / g ≤ (1 + (S.card : ℝ) / g) *
        (Real.exp (-(τ * (s : ℝ))) * Real.exp (τ * (S.card : ℝ))) := by
      have hlin : 1 + ((S.card - s : ℕ) : ℝ) / g ≤ 1 + (S.card : ℝ) / g := by
        linarith [div_le_div_of_nonneg_right hcard_le hg.le]
      have hnn : 0 ≤ 1 + (S.card : ℝ) / g := by positivity
      calc 1 + ((S.card - s : ℕ) : ℝ) / g ≤ (1 + (S.card : ℝ) / g) * 1 := by linarith
        _ ≤ (1 + (S.card : ℝ) / g) * (Real.exp (-(τ * (s : ℝ))) * Real.exp (τ * (S.card : ℝ))) :=
            mul_le_mul_of_nonneg_left (by rw [← hexp_split]; exact h1_le_exp) hnn
    calc bernoulliSubsetWeight p S * (1 + ((S.card - s : ℕ) : ℝ) / g)
        ≤ bernoulliSubsetWeight p S * ((1 + (S.card : ℝ) / g) *
            (Real.exp (-(τ * (s : ℝ))) * Real.exp (τ * (S.card : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbr_le hw
      _ = Real.exp (-(τ * (s : ℝ))) * (bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ))) +
          Real.exp (-(τ * (s : ℝ))) * (g⁻¹ * (bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ)))) := by
          rw [div_eq_mul_inv]; ring
  -- Step 4: Simplify the exponent `μ * (s/μ - 1) - s * log(s/μ) = -s * (μ/s - 1 - log(μ/s))`!
  have hcomb : Real.exp (-(τ * (s : ℝ))) *
      ((∑ S : Finset (Fin m), bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ))) +
        g⁻¹ * ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ))) ≤
      (1 + (s : ℝ) / g) * Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) := by
    have hsum_bd : (∑ S : Finset (Fin m), bernoulliSubsetWeight p S * Real.exp (τ * (S.card : ℝ))) +
        g⁻¹ * ∑ S : Finset (Fin m), bernoulliSubsetWeight p S * (S.card : ℝ) * Real.exp (τ * (S.card : ℝ)) ≤
        (1 + (s : ℝ) / g) * Real.exp (μ * (Real.exp τ - 1)) := by
      have h1 := add_le_add hmgf (mul_le_mul_of_nonneg_left hwmgf (inv_nonneg.mpr hg.le))
      have hμe : μ * Real.exp τ = (s : ℝ) := by rw [hexp_τ, mul_div_cancel₀ _ (ne_of_gt hμ_pos)]
      rw [hμe] at h1
      calc _ ≤ Real.exp (μ * (Real.exp τ - 1)) + g⁻¹ * ((s : ℝ) * Real.exp (μ * (Real.exp τ - 1))) := h1
        _ = (1 + (s : ℝ) / g) * Real.exp (μ * (Real.exp τ - 1)) := by rw [div_eq_mul_inv]; ring
    have hmul := mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos (-(τ * (s : ℝ)))).le
    have hexp_comb : Real.exp (-(τ * (s : ℝ))) * ((1 + (s : ℝ) / g) * Real.exp (μ * (Real.exp τ - 1))) =
        (1 + (s : ℝ) / g) * Real.exp (-(s : ℝ) * (μ / (s : ℝ) - 1 - Real.log (μ / (s : ℝ)))) := by
      rw [← mul_assoc, mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
      congr 2
      have hlog_inv : Real.log (μ / (s : ℝ)) = -τ := by
        dsimp only [τ]
        rw [Real.log_div (ne_of_gt hμ_pos) (ne_of_gt hs_pos),
          Real.log_div (ne_of_gt hs_pos) (ne_of_gt hμ_pos)]
        ring
      rw [hexp_τ, hlog_inv, mul_sub, mul_div_cancel₀ _ (ne_of_gt hμ_pos), mul_one]
      field_simp [ne_of_gt hs_pos]; ring
    linarith
  exact le_trans hmarkov hcomb

/-! ### Section 4: Unconditional Small-Clique Collapse (`ω ≤ 3` and `ω = 4`) -/

/-- Simple graph hypotheses for a `FinGraph k` (symmetry and irreflexivity). -/
def IsSimpleFinGraph {k : ℕ} (Γ : FinGraph k) : Prop :=
  (∀ x y, Γ.adj x y → Γ.adj y x) ∧ (∀ x, ¬ Γ.adj x x)

/-- Restrict a graph `Γ` and detector `u` to a vertex subset `S : Finset (Fin k)`, indexed by `Fin S.card`. -/
noncomputable def restrictGraph {k : ℕ} (Γ : FinGraph k) (S : Finset (Fin k)) : FinGraph S.card where
  adj a b := Γ.adj ((S.equivFin.symm a : S) : Fin k) ((S.equivFin.symm b : S) : Fin k)

lemma restrictGraph_simple {k : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ) (S : Finset (Fin k)) :
    IsSimpleFinGraph (restrictGraph Γ S) :=
  ⟨fun _ _ h => hΓ.1 _ _ h, fun _ => hΓ.2 _⟩

lemma restrictGraph_cliqueBound {k t : ℕ} {Γ : FinGraph k} (hcl : CliqueBound Γ.adj t)
    (S : Finset (Fin k)) : CliqueBound (restrictGraph Γ S).adj t := by
  intro K hK
  let K' : Finset (Fin k) := K.image fun a => ((S.equivFin.symm a : S) : Fin k)
  have hcard : K'.card = K.card := by
    refine Finset.card_image_of_injective K fun a b h => ?_
    exact S.equivFin.symm.injective (Subtype.ext h)
  rw [← hcard]
  refine hcl K' ?_
  intro x hx y hy hxy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  exact hK a ha b hb (fun hab => hxy (congrArg (fun x => ((S.equivFin.symm x : S) : Fin k)) hab))

/-- Neighborhood of vertex `v` in `Γ` has clique bound `t - 1` when `Γ` has clique bound `t`. -/
lemma neighborhood_cliqueBound {k t : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj (t + 1)) (v : Fin k) :
    CliqueBound (restrictGraph Γ (Finset.univ.filter (fun x => Γ.adj v x))).adj t := by
  let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
  intro K hK
  let K' : Finset (Fin k) := K.image fun a => ((N.equivFin.symm a : N) : Fin k)
  have hv_not : v ∉ K' := by
    intro hm; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    have hadj : Γ.adj v ((N.equivFin.symm a : N) : Fin k) := (Finset.mem_filter.mp (N.equivFin.symm a).2).2
    rw [ha] at hadj; exact hΓ.2 v hadj
  have hcl_ins : FinsetIsClique Γ.adj (insert v K') := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact (hxy rfl).elim
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
      exact (Finset.mem_filter.mp (N.equivFin.symm b).2).2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
      exact hΓ.1 _ _ (Finset.mem_filter.mp (N.equivFin.symm a).2).2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
      exact hK a ha b hb (fun hab => hxy (congrArg (fun x => ((N.equivFin.symm x : N) : Fin k)) hab))
  have hle := hcl (insert v K') hcl_ins
  rw [Finset.card_insert_of_notMem hv_not] at hle
  have hcard : K'.card = K.card := Finset.card_image_of_injective K fun a b h =>
    N.equivFin.symm.injective (Subtype.ext h)
  omega

/-- Detector restriction onto any subset `S : Finset (Fin k)`. -/
noncomputable def restrictWeight {k : ℕ} (u : Fin k → ℝ) (S : Finset (Fin k)) : Fin S.card → ℝ :=
  fun a => u ((S.equivFin.symm a : S) : Fin k)

lemma restrictWeight_mem_detector {k : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}
    (hu : u ∈ DetectorPolytope Γ) (S : Finset (Fin k)) :
    restrictWeight u S ∈ DetectorPolytope (restrictGraph Γ S) := by
  refine ⟨fun a => hu.1 _, fun I hI => ?_⟩
  let I' : Finset (Fin k) := I.image fun a => ((S.equivFin.symm a : S) : Fin k)
  have hI'_ind : IsIndep Γ I' := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hI a ha b hb
  have hsum : ∑ a ∈ I, restrictWeight u S a = ∑ x ∈ I', u x := by
    dsimp only [I', restrictWeight]
    rw [Finset.sum_image (fun a _ b _ h => S.equivFin.symm.injective (Subtype.ext h))]
  rw [hsum]; exact hu.2 I' hI'_ind

/-- On the nonneighbors `B` of a vertex `v` with `u v = a < 1`, the scaled vector `(1 - a)⁻¹ • u|_B`
is feasible in `DetectorPolytope (restrictGraph Γ B)`! -/
lemma nonneighbors_scaled_detector {k : ℕ} {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) (v : Fin k) (huv : u v < 1) :
    let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
    (1 - u v)⁻¹ • restrictWeight u B ∈ DetectorPolytope (restrictGraph Γ B) := by
  intro B
  have h1ma : 0 < 1 - u v := sub_pos.mpr huv
  refine ⟨fun a => mul_nonneg (inv_nonneg.mpr h1ma.le) (hu.1 _), fun I hI => ?_⟩
  let I' : Finset (Fin k) := I.image fun a => ((B.equivFin.symm a : B) : Fin k)
  have hv_not : v ∉ I' := by
    intro hm; obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_filter.mp (B.equivFin.symm a).2).2.1 ha
  have hI'_ins : IsIndep Γ (insert v I') := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hΓ.2 _
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy'
      exact (Finset.mem_filter.mp (B.equivFin.symm b).2).2.2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx'
      exact fun hadj => (Finset.mem_filter.mp (B.equivFin.symm a).2).2.2 (hΓ.1 _ _ hadj)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy'
      exact hI a ha b hb
  have hsum_ins := hu.2 (insert v I') hI'_ins
  rw [Finset.sum_insert hv_not] at hsum_ins
  have hsum : ∑ a ∈ I, ((1 - u v)⁻¹ • restrictWeight u B) a = (1 - u v)⁻¹ * ∑ x ∈ I', u x := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    congr 1; dsimp only [I', restrictWeight]
    rw [Finset.sum_image (fun a _ b _ h => B.equivFin.symm.injective (Subtype.ext h))]
  rw [hsum, inv_mul_le_iff₀ h1ma]
  linarith

/-- Splitting a weight vector `u : Fin k → ℝ` along a subset `S : Finset (Fin k)` and its complement `Sᶜ`
preserves `M_var_any`. -/
lemma M_var_any_split_subset {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (S : Finset (Fin k)) :
    M_var_any u = M_var_any (Fin.append (restrictWeight u S) (restrictWeight u Sᶜ)) := by
  let e : Fin k ≃ Fin (S.card + Sᶜ.card) :=
    { toFun := fun i =>
        if hi : i ∈ S then Fin.castAdd Sᶜ.card (S.equivFin ⟨i, hi⟩)
        else Fin.natAdd S.card (Sᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩)
      invFun := fun l =>
        Fin.addCases (fun a => (S.equivFin.symm a).1)
          (fun b => (Sᶜ.equivFin.symm b).1) l
      left_inv := fun i => by
        dsimp only; split_ifs with hi <;> simp
      right_inv := fun l => by
        refine Fin.addCases (fun a => ?_) (fun b => ?_) l
        · have hm : (S.equivFin.symm a).1 ∈ S := (S.equivFin.symm a).2
          simp [hm]
        · have hm : (Sᶜ.equivFin.symm b).1 ∉ S :=
            Finset.mem_compl.mp (Sᶜ.equivFin.symm b).2
          simp [hm] }
  have h1 := M_var_any_congr_equiv e (u := Fin.append (restrictWeight u S) (restrictWeight u Sᶜ))
    (fun l => Fin.addCases (fun a => by rw [Fin.append_left]; exact hu _)
      (fun b => by rw [Fin.append_right]; exact hu _) l)
  rw [← h1]; congr 1; ext i
  simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
  split_ifs with hi
  · rw [Fin.append_left]; simp [restrictWeight]
  · rw [Fin.append_right]; simp [restrictWeight]

/-- Generalized block-partition compression for ANY nonnegative prefix `v : Fin r → ℝ`. -/
lemma M_var_any_compress_partition_gen {r k w : ℕ} {v : Fin r → ℝ} (hv : ∀ j, 0 ≤ v j)
    {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    (bin : Fin k → Fin w) {c : Fin w → ℝ} (hc : ∀ b, 0 ≤ c b)
    (hblock : ∀ b : Fin w, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ c b) :
    M_var_any (Fin.append v u) ≤ M_var_any (Fin.append v c) := by
  induction w generalizing r k with
  | zero =>
    have hk : k = 0 := by
      by_contra hne
      exact (bin ⟨0, Nat.pos_of_ne_zero hne⟩).elim0
    subst hk
    have h1 : Fin.append v u = Fin.append v c := by
      ext l; refine Fin.addCases (fun j => by rw [Fin.append_left, Fin.append_left]) (fun i => i.elim0) l
    rw [h1]
  | succ w ih =>
    let S_last : Finset (Fin k) := Finset.univ.filter (fun i => bin i = Fin.last w)
    let S_rest : Finset (Fin k) := S_lastᶜ
    let u_last := restrictWeight u S_last
    let u_rest := restrictWeight u S_rest
    have hrew : M_var_any (Fin.append v u) =
        M_var_any (Fin.append (Fin.append v u_rest) u_last) := by
      let e0 : Fin k ≃ Fin (S_rest.card + S_last.card) :=
        { toFun := fun i =>
            if hi : i ∈ S_rest then Fin.castAdd S_last.card (S_rest.equivFin ⟨i, hi⟩)
            else Fin.natAdd S_rest.card (S_last.equivFin ⟨i, by simpa [S_rest] using hi⟩)
          invFun := fun l =>
            Fin.addCases (fun a => (S_rest.equivFin.symm a).1)
              (fun b => (S_last.equivFin.symm b).1) l
          left_inv := fun i => by dsimp only; split_ifs <;> simp
          right_inv := fun l => by
            refine Fin.addCases (fun a => ?_) (fun b => ?_) l
            · have hm := (S_rest.equivFin.symm a).2; simp [hm]
            · have hm : (S_last.equivFin.symm b).1 ∉ S_rest := by
                simp [S_rest, (S_last.equivFin.symm b).2]
              simp [hm] }
      let e : Fin (r + k) ≃ Fin ((r + S_rest.card) + S_last.card) :=
        { toFun := fun l =>
            Fin.addCases (fun j => Fin.castAdd S_last.card (Fin.castAdd S_rest.card j))
              (fun i => Fin.addCases (fun a => Fin.castAdd S_last.card (Fin.natAdd r a))
                (fun b => Fin.natAdd (r + S_rest.card) b) (e0 i)) l
          invFun := fun l =>
            Fin.addCases (fun m => Fin.addCases (fun j => Fin.castAdd k j)
                (fun a => Fin.natAdd r (e0.symm (Fin.castAdd S_last.card a))) m)
              (fun b => Fin.natAdd r (e0.symm (Fin.natAdd S_rest.card b))) l
          left_inv := fun l => by
            refine Fin.addCases (fun j => by simp) (fun i => ?_) l
            simp only [Fin.addCases_right]
            by_cases hi : i ∈ S_rest <;> simp [e0, hi]
          right_inv := fun l => by
            refine Fin.addCases (fun m => ?_) (fun b => ?_) l
            · refine Fin.addCases (fun j => by simp) (fun a => by simp) m
            · simp }
      have h1 := M_var_any_congr_equiv e
        (u := Fin.append (Fin.append v u_rest) u_last)
        (fun l => Fin.addCases (fun m => by
          rw [Fin.append_left]
          exact Fin.addCases (fun j => by rw [Fin.append_left]; exact hv j)
            (fun _ => by rw [Fin.append_right]; exact hu _) m)
          (fun _ => by rw [Fin.append_right]; exact hu _) l)
      rw [← h1]; congr 1; ext l
      refine Fin.addCases (fun j => by simp [e, Fin.append_left]) (fun i => ?_) l
      simp only [Function.comp_apply, Fin.append_right, e, Equiv.coe_fn_mk, Fin.addCases_right]
      by_cases hi : i ∈ S_rest
      · simp [e0, hi, Fin.append_left, Fin.append_right, u_rest, restrictWeight]
      · simp [e0, hi, Fin.append_right, u_last, restrictWeight]
    rw [hrew]
    have hcomp := block_compression_any
      (v := Fin.append v u_rest)
      (fun l => Fin.addCases (fun j => by rw [Fin.append_left]; exact hv j)
        (fun _ => by rw [Fin.append_right]; exact hu _) l)
      (b := u_last) (fun _ => hu _)
    have hmono : M_var_any (Fin.snoc (α := fun _ => ℝ) (Fin.append v u_rest) (M_var_any u_last)) ≤
        M_var_any (Fin.snoc (α := fun _ => ℝ) (Fin.append v u_rest) (c (Fin.last w))) := by
      refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
        (fun j => by
          rw [Fin.snoc_castSucc]
          exact Fin.addCases (fun a => by rw [Fin.append_left]; exact hv a)
            (fun _ => by rw [Fin.append_right]; exact hu _) j) l) fun l => ?_
      refine Fin.lastCases (by rw [Fin.snoc_last, Fin.snoc_last]; exact hblock (Fin.last w))
        (fun _ => by rw [Fin.snoc_castSucc, Fin.snoc_castSucc]) l
    -- Swap `Fin.snoc (Fin.append v u_rest) c_last` to `Fin.append (Fin.snoc v c_last) u_rest`
    let v' : Fin (r + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) v (c (Fin.last w))
    have hv' : ∀ j, 0 ≤ v' j := fun j =>
      Fin.lastCases (by dsimp only [v']; rw [Fin.snoc_last]; exact hc _)
        (fun a => by dsimp only [v']; rw [Fin.snoc_castSucc]; exact hv a) j
    have hswap1 : M_var_any (Fin.snoc (α := fun _ => ℝ) (Fin.append v u_rest) (c (Fin.last w))) =
        M_var_any (Fin.append v' u_rest) := by
      let e : Fin ((r + S_rest.card) + 1) ≃ Fin ((r + 1) + S_rest.card) := snocAppendEquiv r S_rest.card
      have h1 := M_var_any_congr_equiv e (u := Fin.append v' u_rest)
        (fun l => Fin.addCases (fun a => by rw [Fin.append_left]; exact hv' a)
          (fun _ => by rw [Fin.append_right]; exact hu _) l)
      rw [← h1]; congr 1; ext l
      simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
      refine Fin.lastCases ?_ ?_ l
      · simp [show ¬ (r + S_rest.card < r) by omega, Fin.append_left, v']
      · intro j; rw [Fin.snoc_castSucc]
        refine Fin.addCases (fun a => ?_) (fun i => ?_) j
        · simp [Fin.append_left, v']
        · simp [ne_of_lt i.isLt, Fin.append_right]
    -- Induct on `w` with `v'`, `u_rest`, `bin_rest`, `c_init`
    let bin_rest : Fin S_rest.card → Fin w := fun a =>
      have hne : bin ((S_rest.equivFin.symm a : S_rest) : Fin k) ≠ Fin.last w := by
        have hm := (S_rest.equivFin.symm a).2
        simp only [S_rest, S_last, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact hm
      ⟨(bin ((S_rest.equivFin.symm a : S_rest) : Fin k)).val, by
        have hlt := (bin ((S_rest.equivFin.symm a : S_rest) : Fin k)).isLt
        have hne' : (bin ((S_rest.equivFin.symm a : S_rest) : Fin k)).val ≠ w := fun h => hne (Fin.ext h)
        omega⟩
    have hih := ih hv' (fun _ => hu _) bin_rest (fun b => hc b.castSucc) (fun b => by
      let Sb : Finset (Fin S_rest.card) := Finset.univ.filter (fun a => bin_rest a = b)
      let Sbig : Finset (Fin k) := Finset.univ.filter (fun i => bin i = b.castSucc)
      have heq_m : M_var_any (restrictWeight u_rest Sb) = M_var_any (restrictWeight u Sbig) := by
        let f : Sb → Sbig := fun ⟨a, ha⟩ =>
          ⟨((S_rest.equivFin.symm a : S_rest) : Fin k), by
            have hba : bin_rest a = b := (Finset.mem_filter.mp ha).2
            have hval : (bin ((S_rest.equivFin.symm a : S_rest) : Fin k)).val = b.val := congrArg Fin.val hba
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simpa using hval)⟩⟩
        have hf_bij : Function.Bijective f := by
          refine ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
              have hv := congrArg (fun x => x.1) h
              dsimp only [f] at hv
              exact Subtype.ext (S_rest.equivFin.symm.injective (Subtype.ext hv)),
            fun ⟨i, hi⟩ => ?_⟩
          have hbi : bin i = b.castSucc := (Finset.mem_filter.mp hi).2
          have hi_rest : i ∈ S_rest := by
            simp only [S_rest, S_last, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, hbi]
            exact Fin.castSucc_ne_last b
          let a : Fin S_rest.card := S_rest.equivFin ⟨i, hi_rest⟩
          refine ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext (by simp [bin_rest, a, hbi])⟩⟩,
            Subtype.ext (by simp [f, a])⟩
        let e : Fin Sb.card ≃ Fin Sbig.card :=
          Sb.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Sbig.equivFin)
        have h1 := M_var_any_congr_equiv e (u := restrictWeight u Sbig) (fun _ => hu _)
        rw [← h1]; congr 1; ext x; simp [e, f, restrictWeight, u_rest]
      change M_var_any (restrictWeight u_rest Sb) ≤ c b.castSucc
      rw [heq_m]; exact hblock b.castSucc)
    -- Swap `Fin.append v' (fun b => c b.castSucc)` back to `Fin.append v c`!
    have hswap2 : M_var_any (Fin.append v' (fun b : Fin w => c b.castSucc)) = M_var_any (Fin.append v c) := by
      let e : Fin ((r + 1) + w) ≃ Fin (r + (w + 1)) := (snocAppendEquiv r w).symm.trans (finCongr (by omega))
      have h1 := M_var_any_congr_equiv e (u := Fin.append v c)
        (fun l => Fin.addCases (fun a => by rw [Fin.append_left]; exact hv a)
          (fun b => by rw [Fin.append_right]; exact hc b) l)
      rw [← h1]; congr 1; ext l
      simp only [Function.comp_apply, e, Equiv.trans_apply, snocAppendEquiv, Equiv.coe_fn_symm_mk]
      refine Fin.addCases (fun a => ?_) (fun b => ?_) l
      · rw [Fin.append_left]
        refine Fin.lastCases ?_ (fun j => ?_) a
        · have h1 : ¬ (r < r) := lt_irrefl r
          simp only [Fin.val_castAdd, Fin.val_last, h1, ↓reduceDIte, v', Fin.snoc_last]
          have hlast : finCongr (by omega : (r + w) + 1 = r + (w + 1)) (Fin.last (r + w)) =
              Fin.natAdd r (Fin.last w) := by ext; simp
          rw [hlast, Fin.append_right]
        · have hlt : (Fin.castAdd w j.castSucc).val < r := j.isLt
          simp only [hlt, ↓reduceDIte, v', Fin.snoc_castSucc]
          have hc : finCongr (by omega : (r + w) + 1 = r + (w + 1)) (Fin.castSucc (Fin.castAdd w ⟨(Fin.castAdd w j.castSucc).val, hlt⟩)) =
              Fin.castAdd (w + 1) j := by ext; simp
          rw [hc, Fin.append_left]
      · rw [Fin.append_right]
        have hnlt : ¬ ((Fin.natAdd (r + 1) b).val < r) := by simp; omega
        have hne : (Fin.natAdd (r + 1) b).val ≠ r := by simp; omega
        simp only [hnlt, hne, ↓reduceDIte]
        have hc : finCongr (by omega : (r + w) + 1 = r + (w + 1)) (Fin.castSucc (Fin.natAdd r ⟨(Fin.natAdd (r + 1) b).val - (r + 1), by simp⟩)) =
            Fin.natAdd r b.castSucc := by ext; simp
        rw [hc, Fin.append_right]
    change M_var_any (Fin.append v' u_rest) ≤ M_var_any (Fin.append v' (fun b : Fin w => c b.castSucc)) at hih
    linarith [hcomp, hmono, hswap1, hih, hswap2]

/-- Block compression for `S = insert v B` (`v ∉ B`): if `M(u|_B) ≤ C`, then
`M(u|_S) ≤ M(u v, C)`. -/
lemma M_var_any_insert_subset_le {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    {S B : Finset (Fin k)} {v : Fin k} (hSB : S = insert v B) (hvB : v ∉ B)
    {C : ℝ} (hC : M_var_any (restrictWeight u B) ≤ C) :
    M_var_any (restrictWeight u S) ≤ M_var ![u v, C] := by
  let toF : S → Fin (1 + B.card) := fun ⟨x, hx⟩ =>
    if hxv : x = v then Fin.castAdd B.card 0
    else Fin.natAdd 1 (B.equivFin ⟨x, by
      rw [hSB] at hx; rcases Finset.mem_insert.mp hx with rfl | hB
      · exact (hxv rfl).elim
      · exact hB⟩)
  let invF : Fin (1 + B.card) → S := fun l =>
    Fin.addCases (motive := fun _ => S)
      (fun _ => ⟨v, by rw [hSB]; exact Finset.mem_insert_self v B⟩)
      (fun a => ⟨(B.equivFin.symm a).1, by
        rw [hSB]; exact Finset.mem_insert_of_mem (B.equivFin.symm a).2⟩) l
  let e : Fin S.card ≃ Fin (1 + B.card) :=
    S.equivFin.symm.trans
      ({ toFun := toF
         invFun := invF
         left_inv := fun ⟨x, hx⟩ => by
          dsimp only [toF, invF]
          by_cases hxv : x = v
          · subst hxv; simp only [↓reduceDIte, Fin.addCases_left]
          · simp only [hxv, ↓reduceDIte, Fin.addCases_right, Equiv.symm_apply_apply]
         right_inv := fun l => by
          refine Fin.addCases (fun j => ?_) (fun a => ?_) l
          · fin_cases j; simp [toF, invF]
          · have hne : (B.equivFin.symm a).1 ≠ v := fun h => hvB (h ▸ (B.equivFin.symm a).2)
            simp [toF, invF, hne] })
  have h1 := M_var_any_congr_equiv e (u := Fin.append (fun _ : Fin 1 => u v) (restrictWeight u B))
    (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact hu v)
      (fun _ => by rw [Fin.append_right]; exact hu _) l)
  have hfun : Fin.append (fun _ : Fin 1 => u v) (restrictWeight u B) ∘ e = restrictWeight u S := by
    ext x
    change Fin.append (fun _ : Fin 1 => u v) (restrictWeight u B) (toF (S.equivFin.symm x)) = u (S.equivFin.symm x).1
    dsimp only [toF]
    split_ifs with hxv
    · rw [Fin.append_left, hxv]
    · rw [Fin.append_right]; simp [restrictWeight]
  rw [← hfun, h1]
  have hcomp := block_compression_any (v := fun _ : Fin 1 => u v) (fun _ => hu v)
    (b := restrictWeight u B) (fun _ => hu _)
  have hsnoc_eq : Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => u v) (M_var_any (restrictWeight u B)) =
      ![u v, M_var_any (restrictWeight u B)] := by
    ext i; fin_cases i
    · dsimp only; rw [show (⟨0, by omega⟩ : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]; rfl
    · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; rfl
  rw [hsnoc_eq] at hcomp
  have hmono : M_var ![u v, M_var_any (restrictWeight u B)] ≤ M_var ![u v, C] :=
    M_var_mono
      (fun i => by
        fin_cases i
        · exact hu v
        · change 0 ≤ M_var_any (restrictWeight u B); exact M_var_any_nonneg _)
      (fun i => by
        fin_cases i
        · exact le_rfl
        · change M_var_any (restrictWeight u B) ≤ C; exact hC)
  exact le_trans hcomp hmono

/-! ### Section 5: Complementary Block Bounds & Unconditional `ω ≤ 3` and `ω = 4` Collapse -/

/-- Helper: for `0 ≤ a ≤ 1`, `M_var ![a, (1 - a) * C] ≤ 1` follows from convexity once it holds at `a₀ ≤ a`. -/
lemma complementary_block_of_endpoint {a₀ a C : ℝ} (_ha0 : 0 ≤ a₀) (ha_ge : a₀ ≤ a) (ha1 : a ≤ 1)
    (_hC : 0 ≤ C) (hend : M_var ![a₀, (1 - a₀) * C] ≤ 1) :
    M_var ![a, (1 - a) * C] ≤ 1 := by
  rcases eq_or_lt_of_le ha1 with rfl | ha_lt1
  · have heq : ![(1 : ℝ), (1 - 1) * C] = Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (1 : ℝ)) 0 := by
      ext i; fin_cases i
      · simp
      · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; simp
    rw [heq, M_var_snoc_zero (fun _ => zero_le_one), M1_eq_one]
  · have h1ma0 : 0 < 1 - a₀ := by linarith
    let t : ℝ := (a - a₀) / (1 - a₀)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h1ma0.le
    have ht1 : t ≤ 1 := (div_le_one h1ma0).mpr (by linarith)
    have hcomb : ![a, (1 - a) * C] = (1 - t) • ![a₀, (1 - a₀) * C] + t • ![(1 : ℝ), 0] := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt h1ma0]; ring
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t]
        field_simp [ne_of_gt h1ma0]; ring
    have h10 : M_var ![(1 : ℝ), 0] = 1 := by
      have heq : ![(1 : ℝ), 0] = Fin.snoc (α := fun _ => ℝ) (fun _ : Fin 1 => (1 : ℝ)) 0 := by
        ext i; fin_cases i
        · simp
        · dsimp only; rw [show (⟨1, by omega⟩ : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]; rfl
      rw [heq, M_var_snoc_zero (fun _ => zero_le_one), M1_eq_one]
    change M_var_any ![a, (1 - a) * C] ≤ 1
    rw [hcomb]
    have hconv := M_var_any_convex (u := ![a₀, (1 - a₀) * C]) (v := ![(1 : ℝ), 0]) ht0 ht1
    change M_var_any ((1 - t) • ![a₀, (1 - a₀) * C] + t • ![(1 : ℝ), 0]) ≤
      (1 - t) * M_var ![a₀, (1 - a₀) * C] + t * M_var ![(1 : ℝ), 0] at hconv
    rw [h10] at hconv
    nlinarith

/-- Two-coordinate fiber test: if `0 < s < 1`, `a * log (1 / s) / (1 - s) ≤ L`, and
`b * log (1 / (1 - s)) / s ≤ L`, then `M_var ![a, b] ≤ L`. -/
lemma M_var_two_le_of_fiber {a b s L : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L)
    (hs0 : 0 < s) (hs1 : s < 1)
    (h1 : a * (Real.log (1 / s) / (1 - s)) ≤ L)
    (h2 : b * (Real.log (1 / (1 - s)) / s) ≤ L) :
    M_var ![a, b] ≤ L := by
  refine fiber_block_norm_le (u := ![a, b]) (s := ![s, 1 - s])
    (fun i => by fin_cases i <;> simpa) hL
    (fun i _ => by fin_cases i <;> simp [hs0, hs1, sub_pos.mpr hs1, sub_lt_self _ hs0])
    ?_ (fun i _ => by
      fin_cases i
      · simpa using h1
      · simpa [sub_sub_cancel] using h2)
  calc ∑ i ∈ Finset.univ.filter (fun i : Fin 2 => 0 < (![a, b] : Fin 2 → ℝ) i), (![s, 1 - s] : Fin 2 → ℝ) i
      ≤ ∑ i : Fin 2, (![s, 1 - s] : Fin 2 → ℝ) i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => by fin_cases i <;> simp [hs0.le, sub_nonneg.mpr hs1.le])
    _ = 1 := by rw [Fin.sum_univ_two]; simp

/-- Abel summation by parts for positive tiers `q_i = ⌊1 / u_i⌋ ≥ q₀`:
if `N_q = #{i | q_i ≤ q} ≤ A q` for all `q ≥ q₀`, `b : ℕ → ℝ` is antitone (`0 ≤ b q`), and
`∀ i, q₀ ≤ q i ∧ q i ≤ Q`, then `∑ i, b (q i) ≤ A q₀ * b q₀ + ∑_{q=q₀+1}^Q (A q - A (q - 1)) * b q`. -/
lemma abel_tier_sum_le {k : ℕ} {q : Fin k → ℕ} {q₀ Q : ℕ} (hq₀Q : q₀ ≤ Q)
    (hq_rng : ∀ i, q₀ ≤ q i ∧ q i ≤ Q)
    {A : ℕ → ℝ} {b : ℕ → ℝ}
    (hb_nn : ∀ n, 0 ≤ b n) (hb_anti : ∀ n, b (n + 1) ≤ b n)
    (hN : ∀ n, q₀ ≤ n → n ≤ Q →
      ((Finset.univ.filter (fun i : Fin k => q i ≤ n)).card : ℝ) ≤ A n) :
    ∑ i : Fin k, b (q i) ≤
      A q₀ * b q₀ + ∑ n ∈ Finset.Icc (q₀ + 1) Q, (A n - A (n - 1)) * b n := by
  -- Express `∑ i, b (q i) = ∑_{n=q₀}^Q (#{q i = n}) * b n` and sum by parts!
  let N : ℕ → ℝ := fun n => ((Finset.univ.filter (fun i : Fin k => q i ≤ n)).card : ℝ)
  have htier : ∀ n, q₀ + 1 ≤ n →
      ((Finset.univ.filter (fun i : Fin k => q i = n)).card : ℝ) = N n - N (n - 1) := fun n hn => by
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin k => q i ≤ n - 1))
        (Finset.univ.filter (fun i : Fin k => q i = n)) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hunion : Finset.univ.filter (fun i : Fin k => q i ≤ n) =
        Finset.univ.filter (fun i : Fin k => q i ≤ n - 1) ∪
        Finset.univ.filter (fun i : Fin k => q i = n) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]; omega
    have hc : (Finset.univ.filter (fun i : Fin k => q i ≤ n)).card =
        (Finset.univ.filter (fun i : Fin k => q i ≤ n - 1)).card +
        (Finset.univ.filter (fun i : Fin k => q i = n)).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcr : N n = N (n - 1) + ((Finset.univ.filter (fun i : Fin k => q i = n)).card : ℝ) := by
      dsimp only [N]; exact_mod_cast hc
    linarith
  have hsum_eq : ∑ i : Fin k, b (q i) =
      N q₀ * b q₀ + ∑ n ∈ Finset.Icc (q₀ + 1) Q, (N n - N (n - 1)) * b n := by
    have hpart : ∑ i : Fin k, b (q i) =
        ∑ n ∈ Finset.Icc q₀ Q, ((Finset.univ.filter (fun i : Fin k => q i = n)).card : ℝ) * b n := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.Icc q₀ Q)
        (g := q) (f := fun i => b (q i)) (fun i _ => Finset.mem_Icc.mpr (hq_rng i))
      rw [← h1]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hpart]
    have hsplit : Finset.Icc q₀ Q = insert q₀ (Finset.Icc (q₀ + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : q₀ ∉ Finset.Icc (q₀ + 1) Q := by simp
    rw [hsplit, Finset.sum_insert hnot]
    congr 1
    · congr 1; congr 1; congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := (hq_rng i).1; omega
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [htier n (Finset.mem_Icc.mp hn).1]
  rw [hsum_eq]
  -- Telescoping identity: for ANY sequence `X : ℕ → ℝ`,
  -- `X q₀ * b q₀ + ∑_{n=q₀+1}^M (X n - X (n - 1)) * b n = X M * b M + ∑_{n=q₀}^{M-1} X n * (b n - b (n + 1))`!
  have htel : ∀ (X : ℕ → ℝ) (M : ℕ), q₀ ≤ M →
      X q₀ * b q₀ + ∑ n ∈ Finset.Icc (q₀ + 1) M, (X n - X (n - 1)) * b n =
      X M * b M + ∑ n ∈ Finset.Ico q₀ M, X n * (b n - b (n + 1)) := fun X M hqM => by
    induction M, hqM using Nat.le_induction with
    | base => simp
    | succ M hM ih =>
      have hIcc : Finset.Icc (q₀ + 1) (M + 1) = insert (M + 1) (Finset.Icc (q₀ + 1) M) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hIco : Finset.Ico q₀ (M + 1) = insert M (Finset.Ico q₀ M) := by
        ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), hIco, Finset.sum_insert (by simp)]
      have hsub : M + 1 - 1 = M := by omega
      rw [hsub]; linarith
  rw [htel N Q hq₀Q, htel A Q hq₀Q]
  refine add_le_add (mul_le_mul_of_nonneg_right (hN Q hq₀Q le_rfl) (hb_nn Q)) ?_
  refine Finset.sum_le_sum fun n hn => ?_
  have h1 := Finset.mem_Ico.mp hn
  exact mul_le_mul_of_nonneg_right (hN n h1.1 (le_of_lt h1.2)) (sub_nonneg.mpr (hb_anti n))

/-- Finite geometric series helper: `∑_{n=m}^Q x^n ≤ x^m / (1 - x)` for `0 ≤ x < 1`. -/
lemma geom_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m Q : ℕ) :
    ∑ n ∈ Finset.Icc m Q, x ^ n ≤ x ^ m / (1 - x) := by
  by_cases hmQ : m ≤ Q
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmQ
    have hrew : ∑ n ∈ Finset.Icc m (m + t), x ^ n = x ^ m * ∑ j ∈ Finset.range (t + 1), x ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n - m) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · intro n₁ h₁ n₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨m + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn; simp only [Finset.mem_Icc] at hn
        rw [← pow_add, Nat.add_sub_of_le hn.1]
    rw [hrew, geom_sum_eq (ne_of_lt hx1)]
    have h1mx : 0 < 1 - x := sub_pos.mpr hx1
    have hle : (x ^ (t + 1) - 1) / (x - 1) ≤ 1 / (1 - x) := by
      have heq : (x ^ (t + 1) - 1) / (x - 1) = (1 - x ^ (t + 1)) / (1 - x) := by
        field_simp [ne_of_gt h1mx, ne_of_lt (sub_neg.mpr hx1)]; ring
      rw [heq]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hx0 (t + 1)]) h1mx.le
    calc x ^ m * ((x ^ (t + 1) - 1) / (x - 1)) ≤ x ^ m * (1 / (1 - x)) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hx0 m)
      _ = x ^ m / (1 - x) := by ring
  · have hemp : Finset.Icc m Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    exact div_nonneg (pow_nonneg hx0 m) (sub_nonneg.mpr hx1.le)

/-- Weighted geometric tail: `∑_{n=m}^Q (n + 1) x^n ≤ x^m * (m + 1 - m x) / (1 - x)^2` for `0 ≤ x < 1`. -/
lemma linear_geom_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m Q : ℕ) :
    ∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ n ≤
      x ^ m * (((m + 1 : ℕ) : ℝ) - (m : ℝ) * x) / (1 - x) ^ 2 := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  by_cases hmQ : m ≤ Q
  · -- Multiply by `(1 - x)` and telescope!
    suffices hmul : (1 - x) * ∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ n ≤
        ((m + 1 : ℕ) : ℝ) * x ^ m + x ^ (m + 1) / (1 - x) by
      have heq : (((m + 1 : ℕ) : ℝ) * x ^ m + x ^ (m + 1) / (1 - x)) / (1 - x) =
          x ^ m * (((m + 1 : ℕ) : ℝ) - (m : ℝ) * x) / (1 - x) ^ 2 := by
        rw [pow_succ]; field_simp [ne_of_gt h1mx]; push_cast; ring
      rw [← heq]
      exact (le_div_iff₀' h1mx).mpr hmul
    have hsplit : (1 - x) * ∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ n =
        (∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ (n + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
    rw [hsplit]
    have hshift : ∑ n ∈ Finset.Icc m Q, ((n + 1 : ℕ) : ℝ) * x ^ (n + 1) =
        ∑ n ∈ Finset.Icc (m + 1) (Q + 1), (n : ℝ) * x ^ n := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn
        exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    rw [hshift]
    have hI1 : Finset.Icc m Q = insert m (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (m + 1) (Q + 1) = insert (Q + 1) (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
    have hsub_sum : (∑ n ∈ Finset.Icc (m + 1) Q, ((n + 1 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc (m + 1) Q, (n : ℝ) * x ^ n) = ∑ n ∈ Finset.Icc (m + 1) Q, x ^ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    have htail := geom_tail_le hx0 hx1 (m + 1) Q
    have hQnn : 0 ≤ ((Q + 1 : ℕ) : ℝ) * x ^ (Q + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)
    linarith
  · have hemp : Finset.Icc m Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hnum : 0 ≤ ((m + 1 : ℕ) : ℝ) - (m : ℝ) * x := by
      have : (m : ℝ) * x ≤ (m : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg m)
      push_cast; linarith
    exact div_nonneg (mul_nonneg (pow_nonneg hx0 m) hnum) (sq_nonneg _)

/-- Quadratic geometric tail: `∑_{n=m}^Q (n + 2) * (n + 1) / 2 * x^n ≤ ...` for `0 ≤ x < 1`,
proved directly from `(1 - x) * ∑ C(n+2, 2) x^n ≤ C(m+2, 2) x^m + ∑_{n=m+1}^Q (n+1) x^n`. -/
lemma quad_geom_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m Q : ℕ) :
    ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ n ≤
      (((Nat.choose (m + 2) 2 : ℕ) : ℝ) * x ^ m +
        x ^ (m + 1) * (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * x) / (1 - x) ^ 2) / (1 - x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  by_cases hmQ : m ≤ Q
  · refine (le_div_iff₀' h1mx).mpr ?_
    have hsplit : (1 - x) * ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ n =
        (∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ (n + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
    rw [hsplit]
    have hshift : ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ (n + 1) =
        ∑ n ∈ Finset.Icc (m + 1) (Q + 1), ((Nat.choose (n + 1) 2 : ℕ) : ℝ) * x ^ n := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn
        exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    rw [hshift]
    have hI1 : Finset.Icc m Q = insert m (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (m + 1) (Q + 1) = insert (Q + 1) (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
    have hsub_sum : (∑ n ∈ Finset.Icc (m + 1) Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc (m + 1) Q, ((Nat.choose (n + 1) 2 : ℕ) : ℝ) * x ^ n) =
        ∑ n ∈ Finset.Icc (m + 1) Q, ((n + 1 : ℕ) : ℝ) * x ^ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hpas : Nat.choose (n + 2) 2 = Nat.choose (n + 1) 2 + (n + 1) := by
        change Nat.choose (n + 1 + 1) (Nat.succ 1) = Nat.choose (n + 1) (Nat.succ 1) + (n + 1)
        rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
      have hpas_r : ((Nat.choose (n + 2) 2 : ℕ) : ℝ) = ((Nat.choose (n + 1) 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast hpas
      rw [hpas_r]; ring
    have htail := linear_geom_tail_le hx0 hx1 (m + 1) Q
    have hQnn : 0 ≤ ((Nat.choose (Q + 2) 2 : ℕ) : ℝ) * x ^ (Q + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)
    linarith
  · have hemp : Finset.Icc m Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hnum : 0 ≤ ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * x := by
      have : ((m + 1 : ℕ) : ℝ) * x ≤ ((m + 1 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg _)
      push_cast at this ⊢; linarith
    have h2 : 0 ≤ x ^ (m + 1) * (((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * x) / (1 - x) ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg hx0 _) hnum) (sq_nonneg _)
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m)) h2) h1mx.le

/-- Cubic geometric tail: `∑_{n=m}^Q C(n+3, 3) x^n ≤ (C(m+3, 3) x^m + quad_tail(m+1)) / (1 - x)` for `0 ≤ x < 1`. -/
lemma cubic_geom_tail_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m Q : ℕ) :
    ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ n ≤
      (((Nat.choose (m + 3) 3 : ℕ) : ℝ) * x ^ m +
        (((Nat.choose (m + 3) 2 : ℕ) : ℝ) * x ^ (m + 1) +
          x ^ (m + 2) * (((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * x) / (1 - x) ^ 2) / (1 - x)) / (1 - x) := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  by_cases hmQ : m ≤ Q
  · refine (le_div_iff₀' h1mx).mpr ?_
    have hsplit : (1 - x) * ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ n =
        (∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ (n + 1)) := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ => by rw [pow_succ]; ring
    rw [hsplit]
    have hshift : ∑ n ∈ Finset.Icc m Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ (n + 1) =
        ∑ n ∈ Finset.Icc (m + 1) (Q + 1), ((Nat.choose (n + 2) 3 : ℕ) : ℝ) * x ^ n := by
      refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
      · intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      · intro a _ b _ h; omega
      · intro n hn; simp only [Finset.mem_Icc] at hn
        exact ⟨n - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n _; rfl
    rw [hshift]
    have hI1 : Finset.Icc m Q = insert m (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (m + 1) (Q + 1) = insert (Q + 1) (Finset.Icc (m + 1) Q) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hI1, Finset.sum_insert (by simp), hI2, Finset.sum_insert (by simp)]
    have hsub_sum : (∑ n ∈ Finset.Icc (m + 1) Q, ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * x ^ n) -
        (∑ n ∈ Finset.Icc (m + 1) Q, ((Nat.choose (n + 2) 3 : ℕ) : ℝ) * x ^ n) =
        ∑ n ∈ Finset.Icc (m + 1) Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * x ^ n := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hpas : Nat.choose (n + 3) 3 = Nat.choose (n + 2) 3 + Nat.choose (n + 2) 2 := by
        change Nat.choose (n + 2 + 1) (Nat.succ 2) = Nat.choose (n + 2) (Nat.succ 2) + Nat.choose (n + 2) 2
        rw [Nat.choose_succ_succ]; ring
      have hpas_r : ((Nat.choose (n + 3) 3 : ℕ) : ℝ) =
          ((Nat.choose (n + 2) 3 : ℕ) : ℝ) + ((Nat.choose (n + 2) 2 : ℕ) : ℝ) := by
        exact_mod_cast hpas
      rw [hpas_r]; ring
    have htail := quad_geom_tail_le hx0 hx1 (m + 1) Q
    have hQnn : 0 ≤ ((Nat.choose (Q + 3) 3 : ℕ) : ℝ) * x ^ (Q + 1) := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)
    linarith
  · have hemp : Finset.Icc m Q = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hnum : 0 ≤ ((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * x := by
      have : ((m + 2 : ℕ) : ℝ) * x ≤ ((m + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hx1.le (Nat.cast_nonneg _)
      push_cast at this ⊢; linarith
    have h2 : 0 ≤ x ^ (m + 2) * (((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * x) / (1 - x) ^ 2 :=
      div_nonneg (mul_nonneg (pow_nonneg hx0 _) hnum) (sq_nonneg _)
    have h3 : 0 ≤ (((Nat.choose (m + 3) 2 : ℕ) : ℝ) * x ^ (m + 1) +
        x ^ (m + 2) * (((m + 3 : ℕ) : ℝ) - ((m + 2 : ℕ) : ℝ) * x) / (1 - x) ^ 2) / (1 - x) :=
      div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 _)) h2) h1mx.le
    exact div_nonneg (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0 m)) h3) h1mx.le

/-- Any subset of vertices with detector weights `> 1 / (q + 1)` has `IndepBound Γ.adj q`. -/
lemma indepBound_of_weight_gt {k : ℕ} {Γ : FinGraph k} {u : Fin k → ℝ}
    (hu : u ∈ DetectorPolytope Γ) (q : ℕ) (S : Finset (Fin k))
    (hgt : ∀ x ∈ S, (1 : ℝ) / ((q + 1 : ℕ) : ℝ) < u x) :
    IndepBound (restrictGraph Γ S).adj q := by
  intro I hI
  by_contra hlt; push Not at hlt
  have hge : q + 1 ≤ I.card := hlt
  let I' : Finset (Fin k) := I.image fun a => ((S.equivFin.symm a : S) : Fin k)
  have hI'_ind : IsIndep Γ I' := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact hI a ha b hb
  have hcard : I'.card = I.card := Finset.card_image_of_injective I fun a b h =>
    S.equivFin.symm.injective (Subtype.ext h)
  have hsum_le := hu.2 I' hI'_ind
  have hsum_gt : (I'.card : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) < ∑ x ∈ I', u x := by
    have hne : I'.Nonempty := Finset.card_pos.mp (by omega)
    calc (I'.card : ℝ) * (1 / ((q + 1 : ℕ) : ℝ))
        = ∑ _x ∈ I', (1 / ((q + 1 : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < ∑ x ∈ I', u x := Finset.sum_lt_sum_of_nonempty hne fun x hx => by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          exact hgt _ (S.equivFin.symm a).2
  have hge_r : ((q + 1 : ℕ) : ℝ) ≤ (I'.card : ℝ) := by exact_mod_cast (by omega : q + 1 ≤ I'.card)
  have h1_le : (1 : ℝ) ≤ (I'.card : ℝ) * (1 / ((q + 1 : ℕ) : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < ((q + 1 : ℕ) : ℝ)), one_mul]; exact hge_r
  linarith

private lemma log_100_div_21_margin : Real.log (100 / 21 : ℝ) < 1579 / 1000 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 10 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

private lemma log_50_div_3_margin : Real.log (50 / 3 : ℝ) < 2819 / 1000 := by
  refine log_lt_of_taylor (by norm_num) (by norm_num) 12 ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- For w = 2 or 3 and weights at most 1/2, every bin can be kept
below 9999/10000. Unrestricted detector weights still give unit bins. -/
theorem partition_with_light_margin :
    ∀ w : ℕ, 1 ≤ w → w ≤ 3 →
    ∀ {k : ℕ} {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj w →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      ∀ C : ℝ, (C = 1 ∨ (2 ≤ w ∧ C = 9999/10000 ∧ ∀ i, u i ≤ 1/2)) →
      ∃ bin : Fin k → Fin w,
        ∀ b : Fin w, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ C := by
  -- Prove for `w = 1`, then `w = 2`, then `w = 3` by strong induction on `k`!
  have hw1 : ∀ {k : ℕ} {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj 1 →
      ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
        ∃ bin : Fin k → Fin 1,
          ∀ b : Fin 1, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ 1 := by
    intro k Γ hΓ hcl u hu
    refine ⟨fun _ => 0, fun b => ?_⟩
    have hflt : Finset.univ.filter (fun _ : Fin k => (0 : Fin 1) = b) = Finset.univ := by
      ext i; simp [Subsingleton.elim b 0]
    rw [hflt]
    have hind : IsIndep Γ Finset.univ := by
      intro x _ y _ hadj
      have hne : x ≠ y := fun h => hΓ.2 x (h ▸ hadj)
      have hcl2 : FinsetIsClique Γ.adj ({x, y} : Finset (Fin k)) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hΓ.1 _ _ hadj
        · exact (hab rfl).elim
      have hle := hcl {x, y} hcl2
      rw [Finset.card_pair hne] at hle; omega
    have hsum_le : ∑ i : Fin k, u i ≤ 1 := hu.2 Finset.univ hind
    -- By `M_var_any_le_sum` (`M(u) ≤ ∑ u_i`):
    have hsum_res : ∑ a : Fin (Finset.univ : Finset (Fin k)).card, restrictWeight u Finset.univ a ≤ 1 := by
      have heq : ∑ a : Fin (Finset.univ : Finset (Fin k)).card, restrictWeight u Finset.univ a = ∑ i : Fin k, u i := by
        refine Fintype.sum_equiv ((Finset.univ : Finset (Fin k)).equivFin.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)) _ _ (fun _ => rfl)
      rw [heq]; exact hsum_le
    exact le_trans (M_var_any_le_sum (fun _ => hu.1 _)) hsum_res
  -- Helper: reducing a partition of a smaller graph on `S` + one extra block `Sᶜ` of norm ≤ 1
  have hcombine_block : ∀ {k w : ℕ} {u : Fin k → ℝ} (S : Finset (Fin k)),
      (∀ i, 0 ≤ u i) →
      M_var_any (restrictWeight u Sᶜ) ≤ 1 →
      (∃ binS : Fin S.card → Fin w, ∀ b : Fin w,
        M_var_any (restrictWeight (restrictWeight u S) (Finset.univ.filter (fun a => binS a = b))) ≤ 1) →
      ∃ bin : Fin k → Fin (w + 1), ∀ b : Fin (w + 1),
        M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ 1 := by
    intro k w u S hu hSc ⟨binS, hbinS⟩
    refine ⟨fun i => if hi : i ∈ S then (binS (S.equivFin ⟨i, hi⟩)).castSucc else Fin.last w, fun b => ?_⟩
    refine Fin.lastCases ?_ (fun b₀ => ?_) b
    · have hflt : Finset.univ.filter (fun i =>
          (if hi : i ∈ S then (binS (S.equivFin ⟨i, hi⟩)).castSucc else Fin.last w) = Fin.last w) = Sᶜ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        split_ifs with hi
        · simp [Fin.castSucc_ne_last, hi]
        · simp [hi]
      rw [hflt]; exact hSc
    · let Tbig := Finset.univ.filter (fun i : Fin k =>
          (if hi : i ∈ S then (binS (S.equivFin ⟨i, hi⟩)).castSucc else Fin.last w) = b₀.castSucc)
      let Tsm := Finset.univ.filter (fun a : Fin S.card => binS a = b₀)
      let f : Tsm → Tbig := fun ⟨a, ha⟩ =>
        ⟨((S.equivFin.symm a : S) : Fin k), by
          have hm := (S.equivFin.symm a).2
          have hba : binS a = b₀ := (Finset.mem_filter.mp ha).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hm, hba]⟩⟩
      have hf_bij : Function.Bijective f := by
        refine ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
            have hv := congrArg (fun x => x.1) h
            dsimp only [f] at hv
            exact Subtype.ext (S.equivFin.symm.injective (Subtype.ext hv)),
          fun ⟨i, hi⟩ => ?_⟩
        have hcond := (Finset.mem_filter.mp hi).2
        have hiS : i ∈ S := by
          by_contra hnot; simp [hnot, (Fin.castSucc_ne_last b₀).symm] at hcond
        simp only [hiS, ↓reduceDIte] at hcond
        let a := S.equivFin ⟨i, hiS⟩
        refine ⟨⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.castSucc_injective w hcond⟩⟩,
          Subtype.ext (by simp [f, a])⟩
      let e : Fin Tsm.card ≃ Fin Tbig.card :=
        Tsm.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tbig.equivFin)
      have heq_m := M_var_any_congr_equiv e (u := restrictWeight u Tbig) (fun _ => hu _)
      rw [← heq_m]
      have hfun : restrictWeight u Tbig ∘ e = restrictWeight (restrictWeight u S) Tsm := by
        ext x; simp [e, f, restrictWeight]
      rw [hfun]; exact hbinS b₀
  -- Helper: complementary block for `w = 2` (`a ≥ 1/2`) and `w = 3` (`a ≥ 1/2`)
  have hcomp_w2 : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → M_var ![a, (1 - a) * Mk_val 2] ≤ 1 := fun a ha0 ha1 => by
    refine complementary_block_of_endpoint (a₀ := 1 / 2) (by norm_num) ha0 ha1 (Mk_val_nonneg 2) ?_
    have hM2_le : Mk_val 2 ≤ 2 * Real.log 2 := by
      have h := Mk_le_k_log_k_div 0; norm_num at h; exact h
    have hM2_lt : Mk_val 2 < 7 / 5 := by linarith [log_two_lt]
    have h1 : M_var ![1 / 2, (1 - 1 / 2) * Mk_val 2] ≤ M_var ![(1 / 2) * Mk_val 2, (1 / 2) * Mk_val 2] := by
      refine M_var_mono (fun i => by
        fin_cases i
        · norm_num
        · change 0 ≤ (1 - 1 / 2) * Mk_val 2; linarith [Mk_val_nonneg 2]) fun i => ?_
      fin_cases i
      · simp; have : 1 ≤ Mk_val 2 := le_trans (le_of_eq Mk_val_one.symm) (Mk_val_mono (by omega)); linarith
      · simp; ring_nf; exact le_rfl
    have h2 : M_var ![(1 / 2) * Mk_val 2, (1 / 2) * Mk_val 2] = ((1 / 2) * Mk_val 2) * Mk_val 2 := by
      have heq : ![(1 / 2) * Mk_val 2, (1 / 2) * Mk_val 2] = ((1 / 2) * Mk_val 2) • (fun _ : Fin 2 => (1 : ℝ)) := by
        ext i; fin_cases i <;> simp
      rw [heq, M_var_smul (by linarith [Mk_val_nonneg 2])]; rfl
    nlinarith [Mk_val_nonneg 2]
  have hcomp_w3 : ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → M_var ![a, (1 - a) * Mk_val 3] ≤ 1 := fun a ha0 ha1 => by
    refine complementary_block_of_endpoint (a₀ := 1 / 2) (by norm_num) ha0 ha1 (Mk_val_nonneg 3) ?_
    have hM3_le : Mk_val 3 ≤ 3 * Real.log 3 / 2 := by
      have h := Mk_le_k_log_k_div 1; norm_num at h; exact h
    refine M_var_two_le_of_fiber (s := 1 / 4) (by norm_num) (by linarith [Mk_val_nonneg 3]) zero_le_one
      (by norm_num) (by norm_num) ?_ ?_
    · rw [show (1 : ℝ) / (1 / 4) = 4 by norm_num, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      linarith [log_four_lt]
    · rw [show (1 : ℝ) / (1 - 1 / 4) = 4 / 3 by norm_num]
      have h1 : (1 - 1 / 2 : ℝ) * Mk_val 3 ≤ (3 / 4 : ℝ) * (11 / 10) := by linarith [log_three_lt]
      have h2 : (1 - 1 / 2 : ℝ) * Mk_val 3 * (Real.log (4 / 3) / (1 / 4)) ≤
          ((3 / 4 : ℝ) * (11 / 10)) * ((29 / 100) / (1 / 4)) := by
        refine mul_le_mul h1 (div_le_div_of_nonneg_right (le_of_lt log_four_div_three_lt) (by norm_num))
          (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
      linarith
  -- Step 2: Prove `w = 2` by strong induction on `k`!
  have hw2 : ∀ (k : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj 2 →
      ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
        ∀ C : ℝ, (C = 1 ∨ (C = 9999/10000 ∧ ∀ i, u i ≤ 1/2)) →
        ∃ bin : Fin k → Fin 2,
          ∀ b : Fin 2, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Γ hΓ hcl u hu C hC
      have hmin : 9999/10000 ≤ C := by rcases hC with rfl|⟨rfl, _⟩ <;> norm_num
      have hC0 : 0 ≤ C := by linarith
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨fun i => i.elim0, fun _ => le_trans (M_var_any_le_sum (fun _ => hu.1 _)) (by simpa using hC0)⟩
      -- If some `u i = 0`, drop it by induction!
      by_cases hex0 : ∃ v : Fin k, u v = 0
      · obtain ⟨v, hv0⟩ := hex0
        let S := (Finset.univ.erase v : Finset (Fin k))
        have hScard : S.card < k := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨binS, hbinS⟩ := ih S.card hScard (restrictGraph_simple hΓ S) (restrictGraph_cliqueBound hcl S)
          (restrictWeight_mem_detector hu S) C (hC.imp_right fun h => ⟨h.1, fun _ => h.2 _⟩)
        refine ⟨fun i => if hi : i ∈ S then binS (S.equivFin ⟨i, hi⟩) else 0, fun b => ?_⟩
        -- Adding a zero weight `u v = 0` to bin `0` does not change `M_var_any`!
        let Tb := Finset.univ.filter (fun i : Fin k => (if hi : i ∈ S then binS (S.equivFin ⟨i, hi⟩) else 0) = b)
        let Tsm := Finset.univ.filter (fun a : Fin S.card => binS a = b)
        -- Map `Tb` to `Tsm` (plus possibly `v` with weight `0`)
        by_cases hvb : v ∈ Tb
        · let Tb' := Tb.erase v
          have hdrop : M_var_any (restrictWeight u Tb) = M_var_any (restrictWeight u Tb') := by
            let S1 := Finset.univ.filter (fun a : Fin Tb.card => ((Tb.equivFin.symm a : Tb) : Fin k) ≠ v)
            have heq := M_var_any_split_subset (u := restrictWeight u Tb) (fun _ => hu.1 _) S1
            rw [heq]
            have hS1c_zero : restrictWeight (restrictWeight u Tb) S1ᶜ = fun _ => 0 := by
              ext a; simp only [restrictWeight]
              have hm := (S1ᶜ.equivFin.symm a).2
              simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
              rw [hm, hv0]
            rw [hS1c_zero, M_var_any_append_zero (u := restrictWeight (restrictWeight u Tb) S1) (fun _ => hu.1 _)]
            -- Biject `S1` with `Tb'`
            let f : S1 → Tb' := fun ⟨a, ha⟩ =>
              ⟨((Tb.equivFin.symm a : Tb) : Fin k), Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, (Tb.equivFin.symm a).2⟩⟩
            have hf_bij : Function.Bijective f :=
              ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
              have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
              exact Subtype.ext (Tb.equivFin.symm.injective (Subtype.ext hv)),
               fun ⟨i, hi⟩ => ⟨⟨Tb.equivFin ⟨i, Finset.mem_of_mem_erase hi⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.ne_of_mem_erase hi]⟩⟩,
                 Subtype.ext (by simp [f])⟩⟩
            let e : Fin S1.card ≃ Fin Tb'.card := S1.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb'.equivFin)
            have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb') (fun _ => hu.1 _)
            rw [← h1]; congr 1; ext x; simp [e, f, restrictWeight]
          rw [hdrop]
          -- Biject `Tsm` with `Tb'`
          let f : Tsm → Tb' := fun ⟨a, ha⟩ =>
            ⟨((S.equivFin.symm a : S) : Fin k), Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (S.equivFin.symm a).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(S.equivFin.symm a).2, (Finset.mem_filter.mp ha).2]⟩⟩⟩
          have hf_bij : Function.Bijective f :=
            ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
               have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
               exact Subtype.ext (S.equivFin.symm.injective (Subtype.ext hv)),
             fun ⟨i, hi⟩ => by
               have hne : i ≠ v := Finset.ne_of_mem_erase hi
               have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
               have hcond := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
               simp only [hiS, ↓reduceDIte] at hcond
               exact ⟨⟨S.equivFin ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩, Subtype.ext (by simp [f])⟩⟩
          let e : Fin Tsm.card ≃ Fin Tb'.card := Tsm.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb'.equivFin)
          have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb') (fun _ => hu.1 _)
          rw [← h1]
          have hfun : restrictWeight u Tb' ∘ e = restrictWeight (restrictWeight u S) Tsm := by
            ext x; simp [e, f, restrictWeight]
          rw [hfun]; exact hbinS b
        · -- `v ∉ Tb`, so `Tsm ≃ Tb` directly!
          let f : Tsm → Tb := fun ⟨a, ha⟩ =>
            ⟨((S.equivFin.symm a : S) : Fin k),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(S.equivFin.symm a).2, (Finset.mem_filter.mp ha).2]⟩⟩
          have hf_bij : Function.Bijective f :=
            ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
               have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
               exact Subtype.ext (S.equivFin.symm.injective (Subtype.ext hv)),
             fun ⟨i, hi⟩ => by
               have hne : i ≠ v := fun heq => hvb (heq ▸ hi)
               have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
               have hcond := (Finset.mem_filter.mp hi).2
               simp only [hiS, ↓reduceDIte] at hcond
               exact ⟨⟨S.equivFin ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩, Subtype.ext (by simp [f])⟩⟩
          let e : Fin Tsm.card ≃ Fin Tb.card := Tsm.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb.equivFin)
          have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb) (fun _ => hu.1 _)
          rw [← h1]
          have hfun : restrictWeight u Tb ∘ e = restrictWeight (restrictWeight u S) Tsm := by
            ext x; simp [e, f, restrictWeight]
          rw [hfun]; exact hbinS b
      -- Now every `u i > 0`!
      push Not at hex0
      have hu_pos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu.1 i) (Ne.symm (hex0 i))
      -- Case A: some vertex has weight `> 1/2`
      by_cases hheavy : ∃ v : Fin k, (1 / 2 : ℝ) < u v
      · obtain ⟨v, hv_gt⟩ := hheavy
        have hv_ge := hv_gt.le
        have hC1 : C = 1 := hC.resolve_right (fun h => hv_gt.not_ge (h.2 v))
        subst C
        have hv_le1 : u v ≤ 1 := by
          have := hu.2 {v} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
          simpa using this
        let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
        let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
        have hNc : Nᶜ = insert v B := by
          ext x; simp only [N, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hxv : x = v
          · subst hxv; simp [hΓ.2 x]
          · simp [hxv]
        -- Bound `M(u|_{Nᶜ}) ≤ M(u v, (1 - u v) * Mk_val 2) ≤ 1`!
        have hB_card_lt : B.card < k := by
          have hv_not : v ∉ B := by simp [B]
          have hsub : B ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1; omega
        have hMB : M_var_any (restrictWeight u B) ≤ (1 - u v) * Mk_val 2 := by
          rcases eq_or_lt_of_le hv_le1 with hveq | hvlt
          · have hB0 : restrictWeight u B = fun _ => 0 := by
              ext a; simp only [restrictWeight]
              have hmem := (Finset.mem_filter.mp (B.equivFin.symm a).2).2
              have hind : IsIndep Γ {v, ((B.equivFin.symm a : B) : Fin k)} := by
                intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact hΓ.2 _
                · exact hmem.2
                · exact fun h => hmem.2 (hΓ.1 _ _ h)
                · exact hΓ.2 _
              have hsum := hu.2 _ hind
              rw [Finset.sum_pair hmem.1.symm] at hsum
              linarith [hu.1 ((B.equivFin.symm a : B) : Fin k)]
            rw [hB0, M_var_any_zero, hveq]; ring_nf; exact le_rfl
          · obtain ⟨binB, hbinB⟩ := ih B.card hB_card_lt (restrictGraph_simple hΓ B) (restrictGraph_cliqueBound hcl B)
              (nonneighbors_scaled_detector hΓ hu v hvlt) 1 (Or.inl rfl)
            have hcompB := M_var_any_compress_partition_gen (r := 0) (v := Fin.elim0) (fun j => j.elim0)
              (u := (1 - u v)⁻¹ • restrictWeight u B) (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _))
              binB (c := fun _ => 1) (fun _ => zero_le_one) hbinB
            have heq1 : M_var_any (Fin.append (Fin.elim0 : Fin 0 → ℝ) ((1 - u v)⁻¹ • restrictWeight u B)) =
                (1 - u v)⁻¹ * M_var_any (restrictWeight u B) := by
              rw [M_var_any_append_zero_left (u := (1 - u v)⁻¹ • restrictWeight u B)
                  (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _)),
                M_var_any_smul (inv_nonneg.mpr (sub_pos.mpr hvlt).le)]
            have heq2 : M_var_any (Fin.append (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 2 => (1 : ℝ))) = Mk_val 2 := by
              rw [M_var_any_append_zero_left (fun _ => zero_le_one), M_var_any_ones]
            rw [heq1, heq2] at hcompB
            exact (inv_mul_le_iff₀ (sub_pos.mpr hvlt)).mp hcompB
        have hMNc : M_var_any (restrictWeight u Nᶜ) ≤ 1 := by
          have hv_not : v ∉ B := by simp [B]
          exact le_trans (M_var_any_insert_subset_le hu.1 hNc hv_not hMB) (hcomp_w2 (u v) hv_ge hv_le1)
        exact hcombine_block N hu.1 hMNc (hw1 (restrictGraph_simple hΓ N) (neighborhood_cliqueBound hΓ hcl v)
          (restrictWeight_mem_detector hu N))
      -- Case B: every vertex has `0 < u i ≤ 1/2`, so `q_i = ⌊1 / u_i⌋ ≥ 2`!
      push Not at hheavy
      let q : Fin k → ℕ := fun i => ⌊(u i)⁻¹⌋₊
      have hq_ge2 : ∀ i, 2 ≤ q i := fun i => by
        dsimp only [q]
        refine Nat.le_floor ?_
        have h1 : (2 : ℝ) ≤ (u i)⁻¹ := (le_inv_comm₀ (by norm_num) (hu_pos i)).mpr (by simpa using hheavy i)
        linarith
      have hu_le_invq : ∀ i, u i ≤ 1 / (q i : ℝ) := fun i => by
        have hqpos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by have := hq_ge2 i; omega : 0 < q i)
        rw [le_div_iff₀ hqpos]
        have hfl := Nat.floor_le (inv_nonneg.mpr (hu.1 i))
        have := mul_le_mul_of_nonneg_left hfl (hu.1 i)
        rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this
        linarith
      have hinvq_lt : ∀ i, (1 : ℝ) / ((q i + 1 : ℕ) : ℝ) < u i := fun i => by
        have hlt := Nat.lt_floor_add_one (u i)⁻¹
        have hpos : (0 : ℝ) < ((q i + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have := mul_lt_mul_of_pos_left hlt (hu_pos i)
        rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this
        push_cast; linarith
      let b : ℕ → ℝ := fun n => if n ≤ 2 then 1 / 4 else (2 / 5 : ℝ) ^ n
      have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp only [b]; split_ifs <;> positivity
      have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n => by
        dsimp only [b]; split_ifs with h1 h2 h2
        · exact le_rfl
        · omega
        · have hn : n = 2 := by omega
          subst hn; norm_num
        · rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 / 5 by norm_num) n]
      let Q := max 3 (Finset.univ.sup q)
      have hq_rng : ∀ i, 2 ≤ q i ∧ q i ≤ Q := fun i =>
        ⟨hq_ge2 i, le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 3 _)⟩
      -- Ramsey bound `N_n ≤ C(n+2, 2) - 1` for `w = 2`!
      let A : ℕ → ℝ := fun n => ((Nat.choose (n + 2) 2 : ℕ) : ℝ) - 1
      have hN : ∀ n, 2 ≤ n → n ≤ Q → ((Finset.univ.filter (fun i : Fin k => q i ≤ n)).card : ℝ) ≤ A n := fun n _ _ => by
        let S := Finset.univ.filter (fun i : Fin k => q i ≤ n)
        have hind : IndepBound (restrictGraph Γ S).adj n :=
          indepBound_of_weight_gt hu n S fun x hx => by
            have hqn : q x ≤ n := (Finset.mem_filter.mp hx).2
            have hden : ((q x + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q x + 1 ≤ n + 1)
            exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hden) (hinvq_lt x)
        have hrb := ramsey_binomial_bound (2 + n) 2 n rfl (V := Fin S.card) (adj := (restrictGraph Γ S).adj)
          (restrictGraph_simple hΓ S).1 (restrictGraph_simple hΓ S).2
          (restrictGraph_cliqueBound hcl S) hind
        rw [Fintype.card_fin] at hrb
        have hpas : Nat.choose (2 + n) 2 = Nat.choose (n + 2) 2 := by rw [add_comm]
        rw [hpas] at hrb
        have hcast : (S.card : ℝ) + 1 ≤ ((Nat.choose (n + 2) 2 : ℕ) : ℝ) := by exact_mod_cast hrb
        change (S.card : ℝ) ≤ ((Nat.choose (n + 2) 2 : ℕ) : ℝ) - 1
        linarith
      have hsum_b : ∑ i : Fin k, b (q i) < 7 / 4 := by
        have hab := abel_tier_sum_le (q := q) (q₀ := 2) (Q := Q) (le_trans (by omega) (le_max_left 3 _))
          hq_rng hb_nn hb_anti hN
        have hdiff : ∀ n ∈ Finset.Icc 3 Q, (A n - A (n - 1)) * b n = ((n + 1 : ℕ) : ℝ) * (2 / 5 : ℝ) ^ n := fun n hn => by
          have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
          have hpas : Nat.choose (n + 2) 2 = Nat.choose (n - 1 + 2) 2 + (n + 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            change Nat.choose (m + 2 + 1) (Nat.succ 1) = Nat.choose (m + 2) (Nat.succ 1) + (m + 2)
            rw [Nat.choose_succ_succ, Nat.choose_one_right]; ring
          have hpas_r : ((Nat.choose (n + 2) 2 : ℕ) : ℝ) =
              ((Nat.choose (n - 1 + 2) 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hpas
          have hb_n : b n = (2 / 5 : ℝ) ^ n := by dsimp only [b]; simp only [show ¬ (n ≤ 2) by omega, ↓reduceIte]
          dsimp only [A]; rw [hpas_r, hb_n]; ring
        rw [Finset.sum_congr rfl hdiff] at hab
        have htail := linear_geom_tail_le (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num) 3 Q
        have htail_num : (2 / 5 : ℝ) ^ 3 * (((3 + 1 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) * (2 / 5)) / (1 - 2 / 5) ^ 2 = 112 / 225 := by norm_num
        rw [htail_num] at htail
        have hA2 : A 2 * b 2 = 5 / 4 := by dsimp only [A, b]; norm_num [Nat.choose]
        linarith
      -- Bin-pack `{b (q i)}` into 2 bins of total size ≤ 1!
      obtain ⟨bin, hbin⟩ := bin_pack_two_of_sum_lt (fun i => b (q i))
        (fun i => hb_nn (q i))
        (fun i => by
          have h1 : b (q i) ≤ b 2 := by
            have : ∀ d : ℕ, b (2 + d) ≤ b 2 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (2 + d)) ih
            have heq : q i = 2 + (q i - 2) := by have := hq_ge2 i; omega
            rw [heq]; exact this (q i - 2)
          simpa [b] using h1)
        hsum_b
      refine ⟨bin, fun idx => ?_⟩
      let S := Finset.univ.filter (fun i : Fin k => bin i = idx)
      refine M_var_any_le_of_fiber
        (u := restrictWeight u S)
        (s := fun a => b (q (S.equivFin.symm a).1))
        (fun _ => hu.1 _) hC0
        (fun a _ => by
          let i := (S.equivFin.symm a).1
          refine ⟨by dsimp only [b]; split_ifs <;> positivity, ?_⟩
          have hle : b (q i) ≤ 1 / 4 := by
            have : ∀ d : ℕ, b (2 + d) ≤ b 2 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (2 + d)) ih
            have heq : q i = 2 + (q i - 2) := by have := hq_ge2 i; omega
            rw [heq]; simpa [b] using this (q i - 2)
          linarith)
        ?_ (fun a _ => ?_)
      · calc ∑ a ∈ Finset.univ.filter (fun a : Fin S.card => 0 < restrictWeight u S a),
                b (q (S.equivFin.symm a).1)
            ≤ ∑ a : Fin S.card, b (q (S.equivFin.symm a).1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hb_nn _)
          _ = ∑ i ∈ S, b (q i) :=
              Finset.sum_bij (fun a _ => (S.equivFin.symm a).1)
                (fun a _ => (S.equivFin.symm a).2)
                (fun a₁ _ a₂ _ h => S.equivFin.symm.injective (Subtype.ext h))
                (fun i hi => ⟨S.equivFin ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
                (fun _ _ => rfl)
          _ ≤ 1 := hbin idx
      · -- Coefficient bound `u i * log (1 / b (q i)) / (1 - b (q i)) ≤ 1`!
        let i := (S.equivFin.symm a).1
        change u i * (Real.log (1 / b (q i)) / (1 - b (q i))) ≤ C
        by_cases hq2 : q i = 2
        · have hb2 : b (q i) = 1 / 4 := by simp [b, hq2]
          rw [hb2, show (1 : ℝ) / (1 / 4) = 4 by norm_num, show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
          have hui : u i ≤ 1 / 2 := hheavy i
          have hmul : u i * (Real.log 4 / (3 / 4)) ≤ (1 / 2) * ((7 / 5) / (3 / 4)) :=
            mul_le_mul hui (div_le_div_of_nonneg_right (le_of_lt log_four_lt) (by norm_num))
              (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
          linarith
        · have hq3 : 3 ≤ q i := by have := hq_ge2 i; omega
          have hbn : b (q i) = (2 / 5 : ℝ) ^ (q i) := by dsimp only [b]; simp only [show ¬ (q i ≤ 2) by omega, ↓reduceIte]
          rw [hbn]
          have hlog_pow : Real.log (1 / (2 / 5 : ℝ) ^ (q i)) = (q i : ℝ) * Real.log (5 / 2) := by
            rw [one_div, ← inv_pow, show ((2 / 5 : ℝ)⁻¹) = 5 / 2 by norm_num, Real.log_pow]
          rw [hlog_pow]
          have hden_ge : 1 - (2 / 5 : ℝ) ^ 3 ≤ 1 - (2 / 5 : ℝ) ^ (q i) :=
            sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq3) 1
          have h1 : u i * (((q i : ℝ) * Real.log (5 / 2)) / (1 - (2 / 5 : ℝ) ^ (q i))) ≤
              Real.log (5 / 2) / (1 - (2 / 5 : ℝ) ^ 3) := by
            have huq : u i * (q i : ℝ) ≤ 1 := by
              have := hu_le_invq i
              have hqp : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by omega : 0 < q i)
              rwa [le_div_iff₀ hqp] at this
            calc u i * (((q i : ℝ) * Real.log (5 / 2)) / (1 - (2 / 5 : ℝ) ^ (q i)))
                = (u i * (q i : ℝ)) * (Real.log (5 / 2) / (1 - (2 / 5 : ℝ) ^ (q i))) := by ring
              _ ≤ 1 * (Real.log (5 / 2) / (1 - (2 / 5 : ℝ) ^ 3)) :=
                  mul_le_mul huq (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hden_ge)
                    (div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)) zero_le_one
              _ = Real.log (5 / 2) / (1 - (2 / 5 : ℝ) ^ 3) := one_mul _
          have h2 : Real.log (5 / 2) / (1 - (2 / 5 : ℝ) ^ 3) ≤ C := by
            rw [div_le_iff₀ (by norm_num)]; linarith [log_five_div_two_lt]
          exact le_trans h1 h2
  -- Step 3: Prove `w = 3` by strong induction on `k` (using `hw2`, `hcomp_w3`, `ramsey_omega3_bound`, `bin_pack_three_of_sum_lt`)!
  have hw3 : ∀ (k : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj 3 →
      ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
        ∀ C : ℝ, (C = 1 ∨ (C = 9999/10000 ∧ ∀ i, u i ≤ 1/2)) →
        ∃ bin : Fin k → Fin 3,
          ∀ b : Fin 3, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ C := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro Γ hΓ hcl u hu C hC
      have hmin : 9999/10000 ≤ C := by rcases hC with rfl|⟨rfl, _⟩ <;> norm_num
      have hC0 : 0 ≤ C := by linarith
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨fun i => i.elim0, fun _ => le_trans (M_var_any_le_sum (fun _ => hu.1 _)) (by simpa using hC0)⟩
      by_cases hex0 : ∃ v : Fin k, u v = 0
      · obtain ⟨v, hv0⟩ := hex0
        let S := (Finset.univ.erase v : Finset (Fin k))
        have hScard : S.card < k := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨binS, hbinS⟩ := ih S.card hScard (restrictGraph_simple hΓ S) (restrictGraph_cliqueBound hcl S)
          (restrictWeight_mem_detector hu S) C (hC.imp_right fun h => ⟨h.1, fun _ => h.2 _⟩)
        refine ⟨fun i => if hi : i ∈ S then binS (S.equivFin ⟨i, hi⟩) else 0, fun b => ?_⟩
        let Tb := Finset.univ.filter (fun i : Fin k => (if hi : i ∈ S then binS (S.equivFin ⟨i, hi⟩) else 0) = b)
        let Tsm := Finset.univ.filter (fun a : Fin S.card => binS a = b)
        by_cases hvb : v ∈ Tb
        · let Tb' := Tb.erase v
          have hdrop : M_var_any (restrictWeight u Tb) = M_var_any (restrictWeight u Tb') := by
            let S1 := Finset.univ.filter (fun a : Fin Tb.card => ((Tb.equivFin.symm a : Tb) : Fin k) ≠ v)
            have heq := M_var_any_split_subset (u := restrictWeight u Tb) (fun _ => hu.1 _) S1
            rw [heq]
            have hS1c_zero : restrictWeight (restrictWeight u Tb) S1ᶜ = fun _ => 0 := by
              ext a; simp only [restrictWeight]
              have hm := (S1ᶜ.equivFin.symm a).2
              simp only [S1, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hm
              rw [hm, hv0]
            rw [hS1c_zero, M_var_any_append_zero (u := restrictWeight (restrictWeight u Tb) S1) (fun _ => hu.1 _)]
            let f : S1 → Tb' := fun ⟨a, ha⟩ =>
              ⟨((Tb.equivFin.symm a : Tb) : Fin k), Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp ha).2, (Tb.equivFin.symm a).2⟩⟩
            have hf_bij : Function.Bijective f :=
              ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
              have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
              exact Subtype.ext (Tb.equivFin.symm.injective (Subtype.ext hv)),
               fun ⟨i, hi⟩ => ⟨⟨Tb.equivFin ⟨i, Finset.mem_of_mem_erase hi⟩,
                 Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Finset.ne_of_mem_erase hi]⟩⟩,
                 Subtype.ext (by simp [f])⟩⟩
            let e : Fin S1.card ≃ Fin Tb'.card := S1.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb'.equivFin)
            have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb') (fun _ => hu.1 _)
            rw [← h1]; congr 1; ext x; simp [e, f, restrictWeight]
          rw [hdrop]
          let f : Tsm → Tb' := fun ⟨a, ha⟩ =>
            ⟨((S.equivFin.symm a : S) : Fin k), Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase (S.equivFin.symm a).2,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(S.equivFin.symm a).2, (Finset.mem_filter.mp ha).2]⟩⟩⟩
          have hf_bij : Function.Bijective f :=
            ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
               have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
               exact Subtype.ext (S.equivFin.symm.injective (Subtype.ext hv)),
             fun ⟨i, hi⟩ => by
               have hne : i ≠ v := Finset.ne_of_mem_erase hi
               have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
               have hcond := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hi)).2
               simp only [hiS, ↓reduceDIte] at hcond
               exact ⟨⟨S.equivFin ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩, Subtype.ext (by simp [f])⟩⟩
          let e : Fin Tsm.card ≃ Fin Tb'.card := Tsm.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb'.equivFin)
          have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb') (fun _ => hu.1 _)
          rw [← h1]
          have hfun : restrictWeight u Tb' ∘ e = restrictWeight (restrictWeight u S) Tsm := by
            ext x; simp [e, f, restrictWeight]
          rw [hfun]; exact hbinS b
        · let f : Tsm → Tb := fun ⟨a, ha⟩ =>
            ⟨((S.equivFin.symm a : S) : Fin k),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [(S.equivFin.symm a).2, (Finset.mem_filter.mp ha).2]⟩⟩
          have hf_bij : Function.Bijective f :=
            ⟨fun ⟨a₁, _⟩ ⟨a₂, _⟩ h => by
               have hv := congrArg (fun x => x.1) h; dsimp only [f] at hv
               exact Subtype.ext (S.equivFin.symm.injective (Subtype.ext hv)),
             fun ⟨i, hi⟩ => by
               have hne : i ≠ v := fun heq => hvb (heq ▸ hi)
               have hiS : i ∈ S := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
               have hcond := (Finset.mem_filter.mp hi).2
               simp only [hiS, ↓reduceDIte] at hcond
               exact ⟨⟨S.equivFin ⟨i, hiS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcond⟩⟩, Subtype.ext (by simp [f])⟩⟩
          let e : Fin Tsm.card ≃ Fin Tb.card := Tsm.equivFin.symm.trans ((Equiv.ofBijective f hf_bij).trans Tb.equivFin)
          have h1 := M_var_any_congr_equiv e (u := restrictWeight u Tb) (fun _ => hu.1 _)
          rw [← h1]
          have hfun : restrictWeight u Tb ∘ e = restrictWeight (restrictWeight u S) Tsm := by
            ext x; simp [e, f, restrictWeight]
          rw [hfun]; exact hbinS b
      push Not at hex0
      have hu_pos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu.1 i) (Ne.symm (hex0 i))
      by_cases hheavy : ∃ v : Fin k, (1 / 2 : ℝ) < u v
      · obtain ⟨v, hv_gt⟩ := hheavy
        have hv_ge := hv_gt.le
        have hC1 : C = 1 := hC.resolve_right (fun h => hv_gt.not_ge (h.2 v))
        subst C
        have hv_le1 : u v ≤ 1 := by
          have := hu.2 {v} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
          simpa using this
        let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
        let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
        have hNc : Nᶜ = insert v B := by
          ext x; simp only [N, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hxv : x = v
          · subst hxv; simp [hΓ.2 x]
          · simp [hxv]
        have hB_card_lt : B.card < k := by
          have hsub : B ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
          have h1 := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1; omega
        have hMB : M_var_any (restrictWeight u B) ≤ (1 - u v) * Mk_val 3 := by
          rcases eq_or_lt_of_le hv_le1 with hveq | hvlt
          · have hB0 : restrictWeight u B = fun _ => 0 := by
              ext a; simp only [restrictWeight]
              have hmem := (Finset.mem_filter.mp (B.equivFin.symm a).2).2
              have hind : IsIndep Γ {v, ((B.equivFin.symm a : B) : Fin k)} := by
                intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
                rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
                · exact hΓ.2 _
                · exact hmem.2
                · exact fun h => hmem.2 (hΓ.1 _ _ h)
                · exact hΓ.2 _
              have hsum := hu.2 _ hind
              rw [Finset.sum_pair hmem.1.symm] at hsum
              linarith [hu.1 ((B.equivFin.symm a : B) : Fin k)]
            rw [hB0, M_var_any_zero, hveq]; ring_nf; exact le_rfl
          · obtain ⟨binB, hbinB⟩ := ih B.card hB_card_lt (restrictGraph_simple hΓ B) (restrictGraph_cliqueBound hcl B)
              (nonneighbors_scaled_detector hΓ hu v hvlt) 1 (Or.inl rfl)
            have hcompB := M_var_any_compress_partition_gen (r := 0) (v := Fin.elim0) (fun j => j.elim0)
              (u := (1 - u v)⁻¹ • restrictWeight u B) (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _))
              binB (c := fun _ => 1) (fun _ => zero_le_one) hbinB
            have heq1 : M_var_any (Fin.append (Fin.elim0 : Fin 0 → ℝ) ((1 - u v)⁻¹ • restrictWeight u B)) =
                (1 - u v)⁻¹ * M_var_any (restrictWeight u B) := by
              rw [M_var_any_append_zero_left (u := (1 - u v)⁻¹ • restrictWeight u B)
                  (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _)),
                M_var_any_smul (inv_nonneg.mpr (sub_pos.mpr hvlt).le)]
            have heq2 : M_var_any (Fin.append (Fin.elim0 : Fin 0 → ℝ) (fun _ : Fin 3 => (1 : ℝ))) = Mk_val 3 := by
              rw [M_var_any_append_zero_left (fun _ => zero_le_one), M_var_any_ones]
            rw [heq1, heq2] at hcompB
            exact (inv_mul_le_iff₀ (sub_pos.mpr hvlt)).mp hcompB
        have hMNc : M_var_any (restrictWeight u Nᶜ) ≤ 1 := by
          have hv_not : v ∉ B := by simp [B]
          exact le_trans (M_var_any_insert_subset_le hu.1 hNc hv_not hMB) (hcomp_w3 (u v) hv_ge hv_le1)
        exact hcombine_block N hu.1 hMNc (hw2 N.card (restrictGraph_simple hΓ N) (neighborhood_cliqueBound hΓ hcl v)
          (restrictWeight_mem_detector hu N) 1 (Or.inl rfl))
      -- Case B for `w = 3`: every `u i ≤ 1/2`, so `q_i ≥ 2`; use `omega3RamseyCap` and `bin_pack_three_of_sum_lt`!
      push Not at hheavy
      let q : Fin k → ℕ := fun i => ⌊(u i)⁻¹⌋₊
      have hq_ge2 : ∀ i, 2 ≤ q i := fun i => by
        dsimp only [q]; refine Nat.le_floor ?_
        have h1 : (2 : ℝ) ≤ (u i)⁻¹ := (le_inv_comm₀ (by norm_num) (hu_pos i)).mpr (by simpa using hheavy i)
        linarith
      have hu_le_invq : ∀ i, u i ≤ 1 / (q i : ℝ) := fun i => by
        have hqpos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by have := hq_ge2 i; omega : 0 < q i)
        rw [le_div_iff₀ hqpos]
        have := mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr (hu.1 i))) (hu.1 i)
        rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this; linarith
      have hinvq_lt : ∀ i, (1 : ℝ) / ((q i + 1 : ℕ) : ℝ) < u i := fun i => by
        have hpos : (0 : ℝ) < ((q i + 1 : ℕ) : ℝ) := by positivity
        rw [div_lt_iff₀ hpos]
        have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (u i)⁻¹) (hu_pos i)
        rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this; push_cast; linarith
      let b : ℕ → ℝ := fun n => if n ≤ 2 then 21 / 100 else if n = 3 then 3 / 50 else (19 / 50 : ℝ) ^ n
      have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp only [b]; split_ifs <;> positivity
      have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n => by
        dsimp only [b]; split_ifs with h1 h2 h3 h4 h5 <;> try omega
        · exact le_rfl
        · norm_num
        · have hn : n = 3 := by omega
          subst hn; norm_num
        · rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 19 / 50 by norm_num) n]
      let Q := max 4 (Finset.univ.sup q)
      have hq_rng : ∀ i, 2 ≤ q i ∧ q i ≤ Q := fun i =>
        ⟨hq_ge2 i, le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 4 _)⟩
      let A : ℕ → ℝ := fun n => (omega3RamseyCap n : ℝ)
      have hN : ∀ n, 2 ≤ n → n ≤ Q → ((Finset.univ.filter (fun i : Fin k => q i ≤ n)).card : ℝ) ≤ A n := fun n hn2 _ => by
        let S := Finset.univ.filter (fun i : Fin k => q i ≤ n)
        have hind : IndepBound (restrictGraph Γ S).adj n :=
          indepBound_of_weight_gt hu n S fun x hx => by
            have hqn : q x ≤ n := (Finset.mem_filter.mp hx).2
            have hden : ((q x + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q x + 1 ≤ n + 1)
            exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hden) (hinvq_lt x)
        have hrb := ramsey_omega3_bound n hn2 (V := Fin S.card) (adj := (restrictGraph Γ S).adj)
          (restrictGraph_simple hΓ S).1 (restrictGraph_simple hΓ S).2
          (restrictGraph_cliqueBound hcl S) hind
        rw [Fintype.card_fin] at hrb
        change (S.card : ℝ) ≤ (omega3RamseyCap n : ℝ)
        exact_mod_cast hrb
      have hsum_b : ∑ i : Fin k, b (q i) < 72 / 25 := by
        have hab := abel_tier_sum_le (q := q) (q₀ := 2) (Q := Q) (le_trans (by omega) (le_max_left 4 _))
          hq_rng hb_nn hb_anti hN
        have hIcc_split : Finset.Icc 3 Q = insert 3 (Finset.Icc 4 Q) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_split, Finset.sum_insert (by simp)] at hab
        have hdiff_le : ∑ n ∈ Finset.Icc 4 Q, (A n - A (n - 1)) * b n ≤
            ∑ n ∈ Finset.Icc 4 Q, ((Nat.choose (n + 2) 2 : ℕ) : ℝ) * (19 / 50 : ℝ) ^ n := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn4 : 4 ≤ n := (Finset.mem_Icc.mp hn).1
          have hstep : omega3RamseyCap n = omega3RamseyCap (n - 1) + (Nat.choose (n + 2) 2 - 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
            simp [omega3RamseyCap]
          have hstep_r : A n - A (n - 1) ≤ ((Nat.choose (n + 2) 2 : ℕ) : ℝ) := by
            dsimp only [A]; rw [hstep, Nat.cast_add]
            have hle : ((Nat.choose (n + 2) 2 - 1 : ℕ) : ℝ) ≤ ((Nat.choose (n + 2) 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le _ 1
            linarith
          have hb_n : b n = (19 / 50 : ℝ) ^ n := by
            dsimp only [b]; simp only [show ¬ (n ≤ 2) by omega, show n ≠ 3 by omega, ↓reduceIte]
          rw [hb_n]
          exact mul_le_mul_of_nonneg_right hstep_r (pow_nonneg (by norm_num) n)
        have htail := quad_geom_tail_le (x := (19 / 50 : ℝ)) (by norm_num) (by norm_num) 4 Q
        have htail_num : (((Nat.choose (4 + 2) 2 : ℕ) : ℝ) * (19 / 50 : ℝ) ^ 4 +
            (19 / 50 : ℝ) ^ (4 + 1) * (((4 + 2 : ℕ) : ℝ) - ((4 + 1 : ℕ) : ℝ) * (19 / 50)) /
              (1 - 19 / 50) ^ 2) / (1 - 19 / 50) ≤ 65 / 100 := by
          norm_num [Nat.choose]
        have hc2 : omega3RamseyCap 2 = 8 := rfl
        have hc3 : omega3RamseyCap 3 = 17 := rfl
        have hA2 : A 2 * b 2 = 8 * (21 / 100 : ℝ) := by
          dsimp only [A, b]; rw [hc2]; norm_num
        have hA3 : (A 3 - A 2) * b 3 = 9 * (3 / 50 : ℝ) := by
          dsimp only [A, b]; rw [hc3, hc2]; norm_num
        linarith
      have hheavy_cnt : (Finset.univ.filter (fun i : Fin k => (3 / 50 : ℝ) < b (q i))).card ≤ 8 := by
        have hsub : Finset.univ.filter (fun i : Fin k => (3 / 50 : ℝ) < b (q i)) ⊆
            Finset.univ.filter (fun i : Fin k => q i ≤ 2) := by
          intro i hi
          have hlt := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
          by_contra hgt; push Not at hgt
          have hle : b (q i) ≤ b 3 := by
            have : ∀ d : ℕ, b (3 + d) ≤ b 3 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (3 + d)) ih
            have heq : q i = 3 + (q i - 3) := by omega
            rw [heq]; exact this (q i - 3)
          simp only [b] at hle; norm_num at hle; linarith
        have hN2 := hN 2 le_rfl (le_trans (by omega) (le_max_left 4 _))
        dsimp only [A, omega3RamseyCap] at hN2
        have hnat : (Finset.univ.filter (fun i : Fin k => q i ≤ 2)).card ≤ 8 := by exact_mod_cast hN2
        exact le_trans (Finset.card_le_card hsub) hnat
      obtain ⟨bin, hbin⟩ := bin_pack_three_of_sum_lt (fun i => b (q i))
        (fun i => hb_nn (q i))
        (fun i => by
          have h1 : b (q i) ≤ b 2 := by
            have : ∀ d : ℕ, b (2 + d) ≤ b 2 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (2 + d)) ih
            have heq : q i = 2 + (q i - 2) := by have := hq_ge2 i; omega
            rw [heq]; exact this (q i - 2)
          simpa [b] using h1)
        hheavy_cnt hsum_b
      refine ⟨bin, fun idx => ?_⟩
      let S := Finset.univ.filter (fun i : Fin k => bin i = idx)
      refine M_var_any_le_of_fiber
        (u := restrictWeight u S)
        (s := fun a => b (q (S.equivFin.symm a).1))
        (fun _ => hu.1 _) hC0
        (fun a _ => by
          let i := (S.equivFin.symm a).1
          refine ⟨by dsimp only [b]; split_ifs <;> positivity, ?_⟩
          have hle : b (q i) ≤ 21 / 100 := by
            have : ∀ d : ℕ, b (2 + d) ≤ b 2 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (2 + d)) ih
            have heq : q i = 2 + (q i - 2) := by have := hq_ge2 i; omega
            rw [heq]; simpa [b] using this (q i - 2)
          linarith)
        ?_ (fun a _ => ?_)
      · calc ∑ a ∈ Finset.univ.filter (fun a : Fin S.card => 0 < restrictWeight u S a),
                b (q (S.equivFin.symm a).1)
            ≤ ∑ a : Fin S.card, b (q (S.equivFin.symm a).1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hb_nn _)
          _ = ∑ i ∈ S, b (q i) :=
              Finset.sum_bij (fun a _ => (S.equivFin.symm a).1)
                (fun a _ => (S.equivFin.symm a).2)
                (fun a₁ _ a₂ _ h => S.equivFin.symm.injective (Subtype.ext h))
                (fun i hi => ⟨S.equivFin ⟨i, hi⟩, Finset.mem_univ _, by simp⟩)
                (fun _ _ => rfl)
          _ ≤ 1 := hbin idx
      · let i := (S.equivFin.symm a).1
        change u i * (Real.log (1 / b (q i)) / (1 - b (q i))) ≤ C
        by_cases hq2 : q i = 2
        · have hb2 : b (q i) = 21 / 100 := by simp [b, hq2]
          rw [hb2, show (1 : ℝ) / (21 / 100) = 100 / 21 by norm_num, show (1 : ℝ) - 21 / 100 = 79 / 100 by norm_num]
          have hmul : u i * (Real.log (100 / 21) / (79 / 100)) ≤ (1 / 2) * ((1579 / 1000) / (79 / 100)) :=
            mul_le_mul (hheavy i) (div_le_div_of_nonneg_right (le_of_lt log_100_div_21_margin) (by norm_num))
              (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
          linarith
        · by_cases hq3 : q i = 3
          · have hb3 : b (q i) = 3 / 50 := by simp [b, hq3]
            rw [hb3, show (1 : ℝ) / (3 / 50) = 50 / 3 by norm_num, show (1 : ℝ) - 3 / 50 = 47 / 50 by norm_num]
            have hui : u i ≤ 1 / 3 := by simpa [hq3] using hu_le_invq i
            have hmul : u i * (Real.log (50 / 3) / (47 / 50)) ≤ (1 / 3) * ((2819 / 1000) / (47 / 50)) :=
              mul_le_mul hui (div_le_div_of_nonneg_right (le_of_lt log_50_div_3_margin) (by norm_num))
                (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
            linarith
          · have hq4 : 4 ≤ q i := by have := hq_ge2 i; omega
            have hbn : b (q i) = (19 / 50 : ℝ) ^ (q i) := by
              dsimp only [b]; simp only [show ¬ (q i ≤ 2) by omega, show q i ≠ 3 by omega, ↓reduceIte]
            rw [hbn]
            have hlog_pow : Real.log (1 / (19 / 50 : ℝ) ^ (q i)) = (q i : ℝ) * Real.log (50 / 19) := by
              rw [one_div, ← inv_pow, show ((19 / 50 : ℝ)⁻¹) = 50 / 19 by norm_num, Real.log_pow]
            rw [hlog_pow]
            have hden_ge : 1 - (19 / 50 : ℝ) ^ 4 ≤ 1 - (19 / 50 : ℝ) ^ (q i) :=
              sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq4) 1
            have h1 : u i * (((q i : ℝ) * Real.log (50 / 19)) / (1 - (19 / 50 : ℝ) ^ (q i))) ≤
                Real.log (50 / 19) / (1 - (19 / 50 : ℝ) ^ 4) := by
              have huq : u i * (q i : ℝ) ≤ 1 := by
                have := hu_le_invq i
                have hqp : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by omega : 0 < q i)
                rwa [le_div_iff₀ hqp] at this
              calc u i * (((q i : ℝ) * Real.log (50 / 19)) / (1 - (19 / 50 : ℝ) ^ (q i)))
                  = (u i * (q i : ℝ)) * (Real.log (50 / 19) / (1 - (19 / 50 : ℝ) ^ (q i))) := by ring
                _ ≤ 1 * (Real.log (50 / 19) / (1 - (19 / 50 : ℝ) ^ 4)) :=
                    mul_le_mul huq (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hden_ge)
                      (div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)) zero_le_one
                _ = Real.log (50 / 19) / (1 - (19 / 50 : ℝ) ^ 4) := one_mul _
            have h2 : Real.log (50 / 19) / (1 - (19 / 50 : ℝ) ^ 4) ≤ C := by
              rw [div_le_iff₀ (by norm_num)]; linarith [log_50_div_19_lt]
            exact le_trans h1 h2
  intro w hw1' hw3' k Γ hΓ hcl u hu C hC
  interval_cases w
  · have he : C = 1 := hC.resolve_right (fun h => by omega)
    subst C; exact hw1 hΓ hcl hu
  · exact hw2 k hΓ hcl hu C (hC.imp_right fun h => h.2)
  · exact hw3 k hΓ hcl hu C (hC.imp_right fun h => h.2)

/-- **Unconditional Unit-Norm Partitions for Clique Number at Most Three (Paper III, Proposition):**
For `w ∈ {1, 2, 3}`, any finite simple graph `Γ` with `CliqueBound Γ.adj w`, and any
`u ∈ DetectorPolytope Γ`, there is a partition `bin : Fin k → Fin w` into at most `w` blocks
each having `M_var_any ≤ 1`. Consequently `M(1^r, u) ≤ M_{r+w}` for every `r : ℕ`. -/
theorem unit_norm_partition_le_three :
    ∀ w : ℕ, 1 ≤ w → w ≤ 3 →
    ∀ {k : ℕ} {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj w →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      ∃ bin : Fin k → Fin w,
        ∀ b : Fin w, M_var_any (restrictWeight u (Finset.univ.filter (fun i => bin i = b))) ≤ 1 := by
  intro w hw hw' k Γ hΓ hcl u hu
  exact partition_with_light_margin w hw hw' hΓ hcl hu 1 (Or.inl rfl)

/-- Immediate corollary of `unit_norm_partition_le_three`: for `w ≤ 3`,
`M(1^r, u) ≤ M_{r + w}` unconditionally for EVERY `r : ℕ`! -/
theorem uniform_comparison_clique_le_three {r w k : ℕ} (hw : w ≤ 3)
    {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ) (hcl : CliqueBound Γ.adj w)
    {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + w) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw_pos
  · have hk : k = 0 := by
      by_contra hne
      have h1 := hcl {⟨0, Nat.pos_of_ne_zero hne⟩} (fun x hx y hy hxy => by simp at hx hy; exact (hxy (hx.trans hy.symm)).elim)
      simp at h1
    subst hk
    have h1 : Fin.append (fun _ : Fin r => (1 : ℝ)) u = (fun _ : Fin r => (1 : ℝ)) ∘ finCongr (Nat.add_zero r) := by
      ext l; refine Fin.addCases (fun j => by rw [Fin.append_left]; rfl) (fun i => i.elim0) l
    rw [h1, M_var_any_congr_equiv (finCongr (Nat.add_zero r)) (fun _ => zero_le_one), M_var_any_ones, add_zero]
  · obtain ⟨bin, hbin⟩ := unit_norm_partition_le_three w hw_pos hw hΓ hcl hu
    have hcomp := M_var_any_compress_partition_gen (v := fun _ : Fin r => (1 : ℝ)) (fun _ => zero_le_one)
      hu.1 bin (c := fun _ => 1) (fun _ => zero_le_one) hbin
    have hones : Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin w => (1 : ℝ)) = fun _ => 1 := by
      ext l; refine Fin.addCases (fun _ => by simp [Fin.append_left]) (fun _ => by simp [Fin.append_right]) l
    rw [hones, M_var_any_ones] at hcomp
    exact hcomp

/-- The light case retains the 7/4 bound needed for the stability margin. -/
theorem clique_four_with_light_bound :
    ∀ (k : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj 4 →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      ∀ L : ℝ, (L = Mk_val 4 ∨ L = 7/4 ∧ ∀ i, u i < 3/5) → M_var_any u ≤ L := by
  have hcomp_w4 : ∀ a : ℝ, 3 / 5 ≤ a → a ≤ 1 → M_var ![a, (1 - a) * Mk_val 4] ≤ 1 := fun a ha0 ha1 => by
    refine complementary_block_of_endpoint (a₀ := 3 / 5) (by norm_num) ha0 ha1 (Mk_val_nonneg 4) ?_
    have hM4_le : Mk_val 4 ≤ 4 * Real.log 4 / 3 := by
      have h := Mk_le_k_log_k_div 2; norm_num at h; exact h
    refine M_var_two_le_of_fiber (s := 1 / 3) (by norm_num) (by linarith [Mk_val_nonneg 4]) zero_le_one
      (by norm_num) (by norm_num) ?_ ?_
    · rw [show (1 : ℝ) / (1 / 3) = 3 by norm_num, show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
      linarith [log_three_lt]
    · rw [show (1 : ℝ) / (1 - 1 / 3) = 3 / 2 by norm_num]
      have h1 : (1 - 3 / 5 : ℝ) * Mk_val 4 ≤ (8 / 15 : ℝ) * (7 / 5) := by linarith [log_four_lt]
      have h2 : (1 - 3 / 5 : ℝ) * Mk_val 4 * (Real.log (3 / 2) / (1 / 3)) ≤
          ((8 / 15 : ℝ) * (7 / 5)) * ((41 / 100) / (1 / 3)) :=
        mul_le_mul h1 (div_le_div_of_nonneg_right (le_of_lt log_three_div_two_lt) (by norm_num))
          (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
      linarith
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro Γ hΓ hcl u hu L hL
    by_cases hk0 : k = 0
    · subst hk0; change 0 ≤ L
      rcases hL with rfl|⟨rfl, _⟩
      · exact Mk_val_nonneg 4
      · norm_num
    by_cases hex0 : ∃ v : Fin k, u v = 0
    · obtain ⟨v, hv0⟩ := hex0
      let S := (Finset.univ.erase v : Finset (Fin k))
      have hScard : S.card < k := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]; omega
      have hdrop : M_var_any u = M_var_any (restrictWeight u S) := by
        rw [M_var_any_split_subset hu.1 S]
        have hSc0 : restrictWeight u Sᶜ = fun _ => 0 := by
          ext a; simp only [restrictWeight]
          have hm := (Sᶜ.equivFin.symm a).2
          simp only [S, Finset.mem_compl, Finset.mem_erase, Finset.mem_univ, and_true, not_not] at hm
          rw [hm, hv0]
        rw [hSc0, M_var_any_append_zero (u := restrictWeight u S) (fun _ => hu.1 _)]
      rw [hdrop]
      exact ih S.card hScard (restrictGraph_simple hΓ S) (restrictGraph_cliqueBound hcl S)
        (restrictWeight_mem_detector hu S) L (hL.imp_right fun h => ⟨h.1, fun _ => h.2 _⟩)
    push Not at hex0
    have hu_pos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu.1 i) (Ne.symm (hex0 i))
    by_cases hheavy : ∃ v : Fin k, (3 / 5 : ℝ) ≤ u v
    · obtain ⟨v, hv_ge⟩ := hheavy
      have heL : L = Mk_val 4 := hL.resolve_right (fun h => hv_ge.not_gt (h.2 v))
      subst L
      have hv_le1 : u v ≤ 1 := by
        have := hu.2 {v} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
        simpa using this
      let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
      let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
      have hNc : Nᶜ = insert v B := by
        ext x; simp only [N, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hΓ.2 x]
        · simp [hxv]
      have hB_card_lt : B.card < k := by
        have hsub : B ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1; omega
      have hMB : M_var_any (restrictWeight u B) ≤ (1 - u v) * Mk_val 4 := by
        rcases eq_or_lt_of_le hv_le1 with hveq | hvlt
        · have hB0 : restrictWeight u B = fun _ => 0 := by
            ext a; simp only [restrictWeight]
            have hmem := (Finset.mem_filter.mp (B.equivFin.symm a).2).2
            have hind : IsIndep Γ {v, ((B.equivFin.symm a : B) : Fin k)} := by
              intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact hΓ.2 _
              · exact hmem.2
              · exact fun h => hmem.2 (hΓ.1 _ _ h)
              · exact hΓ.2 _
            have hsum := hu.2 _ hind
            rw [Finset.sum_pair hmem.1.symm] at hsum
            linarith [hu.1 ((B.equivFin.symm a : B) : Fin k)]
          rw [hB0, M_var_any_zero, hveq]; ring_nf; exact le_rfl
        · have hih := ih B.card hB_card_lt (restrictGraph_simple hΓ B) (restrictGraph_cliqueBound hcl B)
            (nonneighbors_scaled_detector hΓ hu v hvlt) (Mk_val 4) (Or.inl rfl)
          rw [M_var_any_smul (inv_nonneg.mpr (sub_pos.mpr hvlt).le)] at hih
          exact (inv_mul_le_iff₀ (sub_pos.mpr hvlt)).mp hih
      have hMNc : M_var_any (restrictWeight u Nᶜ) ≤ 1 := by
        have hv_not : v ∉ B := by simp [B]
        exact le_trans (M_var_any_insert_subset_le hu.1 hNc hv_not hMB) (hcomp_w4 (u v) hv_ge hv_le1)
      -- Compress `Nᶜ` to `≤ 1` and apply `uniform_comparison_clique_le_three` to `N` (which has clique bound 3)!
      rw [M_var_any_split_subset hu.1 N]
      have hcompN := block_compression_any (v := restrictWeight u N) (fun _ => hu.1 _)
        (b := restrictWeight u Nᶜ) (fun _ => hu.1 _)
      have hmonoN : M_var_any (Fin.snoc (α := fun _ => ℝ) (restrictWeight u N) (M_var_any (restrictWeight u Nᶜ))) ≤
          M_var_any (Fin.append (fun _ : Fin 1 => (1 : ℝ)) (restrictWeight u N)) := by
        let e : Fin (N.card + 1) ≃ Fin (1 + N.card) :=
          { toFun := fun l => Fin.lastCases (Fin.castAdd N.card 0) (fun j => Fin.natAdd 1 j) l
            invFun := fun l => Fin.addCases (fun _ => Fin.last N.card) (fun j => j.castSucc) l
            left_inv := fun l => Fin.lastCases (by simp) (fun j => by simp) l
            right_inv := fun l => Fin.addCases (fun j => by fin_cases j; simp) (fun j => by simp) l }
        have h1 := M_var_any_congr_equiv e (u := Fin.append (fun _ : Fin 1 => (1 : ℝ)) (restrictWeight u N))
          (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]
        refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
          (fun _ => by rw [Fin.snoc_castSucc]; exact hu.1 _) l) fun l => ?_
        refine Fin.lastCases (by simp [e, Fin.append_left, hMNc]) (fun j => by simp [e, Fin.append_right]) l
      have hN3 := uniform_comparison_clique_le_three (r := 1) (w := 3) le_rfl
        (restrictGraph_simple hΓ N) (neighborhood_cliqueBound hΓ hcl v) (restrictWeight_mem_detector hu N)
      exact le_trans hcompN (le_trans hmonoN hN3)
    -- Case B: every `u i < 3/5`; prove `M(u) ≤ 7/4 < M_4` via `fiber_block_norm_le` and `M4_gt_seven_fourths`!
    push Not at hheavy
    let q : Fin k → ℕ := fun i => ⌊(u i)⁻¹⌋₊
    have hq_ge1 : ∀ i, 1 ≤ q i := fun i => by
      dsimp only [q]; refine Nat.le_floor ?_
      have h1 : (5 / 3 : ℝ) < (u i)⁻¹ := (lt_inv_comm₀ (by norm_num) (hu_pos i)).mpr (by simpa using hheavy i)
      linarith
    have hu_le_invq : ∀ i, u i ≤ 1 / (q i : ℝ) := fun i => by
      have hqpos : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by have := hq_ge1 i; omega : 0 < q i)
      rw [le_div_iff₀ hqpos]
      have := mul_le_mul_of_nonneg_left (Nat.floor_le (inv_nonneg.mpr (hu.1 i))) (hu.1 i)
      rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this; linarith
    have hinvq_lt : ∀ i, (1 : ℝ) / ((q i + 1 : ℕ) : ℝ) < u i := fun i => by
      have hpos : (0 : ℝ) < ((q i + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (u i)⁻¹) (hu_pos i)
      rw [mul_inv_cancel₀ (ne_of_gt (hu_pos i))] at this; push_cast; linarith
    let b : ℕ → ℝ := fun n => if n ≤ 1 then 2 / 25 else (1 / 5 : ℝ) ^ n
    have hb_nn : ∀ n, 0 ≤ b n := fun n => by dsimp only [b]; split_ifs <;> positivity
    have hb_anti : ∀ n, b (n + 1) ≤ b n := fun n => by
      dsimp only [b]; split_ifs with h1 h2 h2
      · exact le_rfl
      · omega
      · have hn : n = 1 := by omega
        subst hn; norm_num
      · rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 5 by norm_num) n]
    let Q := max 3 (Finset.univ.sup q)
    have hq_rng : ∀ i, 1 ≤ q i ∧ q i ≤ Q := fun i =>
      ⟨hq_ge1 i, le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right 3 _)⟩
    let A : ℕ → ℝ := fun n => ((Nat.choose (n + 4) 4 : ℕ) : ℝ) - 1
    have hN : ∀ n, 1 ≤ n → n ≤ Q → ((Finset.univ.filter (fun i : Fin k => q i ≤ n)).card : ℝ) ≤ A n := fun n _ _ => by
      let S := Finset.univ.filter (fun i : Fin k => q i ≤ n)
      have hind : IndepBound (restrictGraph Γ S).adj n :=
        indepBound_of_weight_gt hu n S fun x hx => by
          have hqn : q x ≤ n := (Finset.mem_filter.mp hx).2
          have hden : ((q x + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : q x + 1 ≤ n + 1)
          exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hden) (hinvq_lt x)
      have hrb := ramsey_binomial_bound (4 + n) 4 n rfl (V := Fin S.card) (adj := (restrictGraph Γ S).adj)
        (restrictGraph_simple hΓ S).1 (restrictGraph_simple hΓ S).2
        (restrictGraph_cliqueBound hcl S) hind
      rw [Fintype.card_fin] at hrb
      have hpas : Nat.choose (4 + n) 4 = Nat.choose (n + 4) 4 := by rw [add_comm]
      rw [hpas] at hrb
      have hcast : (S.card : ℝ) + 1 ≤ ((Nat.choose (n + 4) 4 : ℕ) : ℝ) := by exact_mod_cast hrb
      change (S.card : ℝ) ≤ ((Nat.choose (n + 4) 4 : ℕ) : ℝ) - 1
      linarith
    have hsum_b : ∑ i : Fin k, b (q i) ≤ 1 := by
      have hab := abel_tier_sum_le (q := q) (q₀ := 1) (Q := Q) (le_trans (by omega) (le_max_left 3 _))
        hq_rng hb_nn hb_anti hN
      have hIcc_split : Finset.Icc 2 Q = insert 2 (Finset.Icc 3 Q) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_split, Finset.sum_insert (by simp)] at hab
      have hdiff : ∀ n ∈ Finset.Icc 3 Q, (A n - A (n - 1)) * b n =
          ((Nat.choose (n + 3) 3 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ n := fun n hn => by
        have hn3 : 3 ≤ n := (Finset.mem_Icc.mp hn).1
        have hpas : Nat.choose (n + 4) 4 = Nat.choose (n - 1 + 4) 4 + Nat.choose (n + 3) 3 := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          change Nat.choose (m + 4 + 1) (Nat.succ 3) = Nat.choose (m + 4) (Nat.succ 3) + Nat.choose (m + 4) 3
          rw [Nat.choose_succ_succ]; ring
        have hpas_r : ((Nat.choose (n + 4) 4 : ℕ) : ℝ) =
            ((Nat.choose (n - 1 + 4) 4 : ℕ) : ℝ) + ((Nat.choose (n + 3) 3 : ℕ) : ℝ) := by exact_mod_cast hpas
        have hb_n : b n = (1 / 5 : ℝ) ^ n := by dsimp only [b]; simp only [show ¬ (n ≤ 1) by omega, ↓reduceIte]
        dsimp only [A]; rw [hpas_r, hb_n]; ring
      rw [Finset.sum_congr rfl hdiff] at hab
      have htail := cubic_geom_tail_le (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num) 3 Q
      have htail_num : (((Nat.choose (3 + 3) 3 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ 3 +
          (((Nat.choose (3 + 3) 2 : ℕ) : ℝ) * (1 / 5 : ℝ) ^ (3 + 1) +
            (1 / 5 : ℝ) ^ (3 + 2) * (((3 + 3 : ℕ) : ℝ) - ((3 + 2 : ℕ) : ℝ) * (1 / 5)) /
              (1 - 1 / 5) ^ 2) / (1 - 1 / 5)) / (1 - 1 / 5) ≤ 28 / 100 := by
        norm_num [Nat.choose]
      have hA1 : A 1 * b 1 = 4 * (2 / 25 : ℝ) := by dsimp only [A, b]; norm_num [Nat.choose]
      have hA2 : (A 2 - A 1) * b 2 = 10 * (1 / 25 : ℝ) := by dsimp only [A, b]; norm_num [Nat.choose]
      linarith
    -- Apply `M_var_any_le_of_fiber` with `L = 7/4 < Mk_val 4`!
    have hMu_le : M_var_any u ≤ 7 / 4 := by
      refine M_var_any_le_of_fiber (u := u) (s := fun i => b (q i)) hu.1 (by norm_num)
        (fun i _ => ⟨by dsimp only [b]; split_ifs <;> positivity, by
          have h1 : b (q i) ≤ b 1 := by
            have : ∀ d : ℕ, b (1 + d) ≤ b 1 := fun d => by
              induction d with | zero => exact le_rfl | succ d ih => exact le_trans (hb_anti (1 + d)) ih
            have heq : q i = 1 + (q i - 1) := by have := hq_ge1 i; omega
            rw [heq]; exact this (q i - 1)
          simp only [b] at h1; norm_num at h1; linarith⟩)
        (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hb_nn _)) hsum_b)
        (fun i _ => by
          by_cases hq1 : q i = 1
          · have hb1 : b (q i) = 2 / 25 := by simp [b, hq1]
            rw [hb1, show (1 : ℝ) / (2 / 25) = 25 / 2 by norm_num, show (1 : ℝ) - 2 / 25 = 23 / 25 by norm_num]
            have hmul : u i * (Real.log (25 / 2) / (23 / 25)) ≤ (3 / 5) * ((13 / 5) / (23 / 25)) :=
              mul_le_mul (le_of_lt (hheavy i)) (div_le_div_of_nonneg_right (le_of_lt log_twentyfive_div_two_lt) (by norm_num))
                (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
            linarith
          · have hq2 : 2 ≤ q i := by have := hq_ge1 i; omega
            have hbn : b (q i) = (1 / 5 : ℝ) ^ (q i) := by
              dsimp only [b]; simp only [show ¬ (q i ≤ 1) by omega, ↓reduceIte]
            rw [hbn]
            have hlog_pow : Real.log (1 / (1 / 5 : ℝ) ^ (q i)) = (q i : ℝ) * Real.log 5 := by
              rw [one_div, ← inv_pow, show ((1 / 5 : ℝ)⁻¹) = 5 by norm_num, Real.log_pow]
            rw [hlog_pow]
            have hden_ge : 1 - (1 / 5 : ℝ) ^ 2 ≤ 1 - (1 / 5 : ℝ) ^ (q i) :=
              sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hq2) 1
            have huq : u i * (q i : ℝ) ≤ 1 := by
              have := hu_le_invq i
              have hqp : (0 : ℝ) < (q i : ℝ) := by exact_mod_cast (by omega : 0 < q i)
              rwa [le_div_iff₀ hqp] at this
            have h1 : u i * (((q i : ℝ) * Real.log 5) / (1 - (1 / 5 : ℝ) ^ (q i))) ≤
                Real.log 5 / (1 - (1 / 5 : ℝ) ^ 2) := by
              calc u i * (((q i : ℝ) * Real.log 5) / (1 - (1 / 5 : ℝ) ^ (q i)))
                  = (u i * (q i : ℝ)) * (Real.log 5 / (1 - (1 / 5 : ℝ) ^ (q i))) := by ring
                _ ≤ 1 * (Real.log 5 / (1 - (1 / 5 : ℝ) ^ 2)) :=
                    mul_le_mul huq (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hden_ge)
                      (div_nonneg (Real.log_nonneg (by norm_num)) (by linarith)) zero_le_one
                _ = Real.log 5 / (1 - (1 / 5 : ℝ) ^ 2) := one_mul _
            have h2 : Real.log 5 / (1 - (1 / 5 : ℝ) ^ 2) ≤ 7 / 4 := by
              rw [div_le_iff₀ (by norm_num)]; linarith [log_five_lt]
            exact le_trans h1 h2)
    have hM4 : (7 : ℝ) / 4 < Mk_val 4 := M4_gt_seven_fourths
    rcases hL with rfl|⟨rfl, _⟩ <;> linarith

/-- **Unconditional Clique Collapse for Clique Number Four (Paper III, Corollary):**
For EVERY finite simple graph `Γ` with `CliqueBound Γ.adj 4` and EVERY `u ∈ DetectorPolytope Γ`,
`M_var_any u ≤ Mk_val 4`. -/
theorem clique_collapse_omega_le_four :
    ∀ (k : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj 4 →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      M_var_any u ≤ Mk_val 4 := by
  intro k Γ hΓ hcl u hu
  exact clique_four_with_light_bound k hΓ hcl hu _ (Or.inl rfl)

/-! ### Section 6: Universal Clique Collapse, `STAB(Γ)` Membership, and Stability Reduction -/

/-- **Residual Cap Certificate at Clique Bound `s`:**
A threshold `a₀ ∈ [0, 1)` such that:
1. Complementary block estimate: `M_var ![a₀, (1 - a₀) * Mk_val s] ≤ 1` (hence `M(a, (1 - a) M_s) ≤ 1`
   for all `a ∈ [a₀, 1]` by convexity).
2. Sub-cap comparison: for every `r : ℕ`, every finite simple graph `Γ` with `CliqueBound Γ.adj s`,
   and every `u ∈ DetectorPolytope Γ` with `∀ i, u i ≤ a₀`, `M(1^r, u) ≤ M_{r + s}`.

In Paper III, `ResidualCapCertificate s` holds unconditionally for `s ≤ 3` (`unit_norm_partition_le_three`)
and `s ≥ 10000` (`LargeResidualCliqueBounds.residual_cap_ge_10000`), while the finite numerical checks for `4 ≤ s ≤ 9999` require additional
analytic arguments. See `ResidualCapAt` for prefix-dependent caps. -/
def ResidualCapCertificate (s : ℕ) : Prop :=
  ∃ cap : ℝ, 0 ≤ cap ∧ cap < 1 ∧
    M_var ![cap, (1 - cap) * Mk_val s] ≤ 1 ∧
    ∀ (r k : ℕ) (Γ : FinGraph k), IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
      ∀ u : Fin k → ℝ, u ∈ DetectorPolytope Γ → (∀ i, u i ≤ cap) →
        M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + s)

/-- A cap may depend on the prefix length: the two certificate regimes
use different caps for the same s on either side of r+s = 37. -/
def ResidualCapAt (s r : ℕ) : Prop :=
  ∃ cap : ℝ, 0 ≤ cap ∧ cap < 1 ∧ M_var ![cap, (1-cap)*Mk_val s] ≤ 1 ∧
    ∀ (k : ℕ) (Γ : FinGraph k), IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
      ∀ u : Fin k → ℝ, u ∈ DetectorPolytope Γ → (∀ i, u i ≤ cap) →
        M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) ≤ Mk_val (r+s)

lemma ResidualCapCertificate.atPrefix {s : ℕ} (h : ResidualCapCertificate s) (r : ℕ) :
    ResidualCapAt s r := by
  obtain ⟨a, ha, ha', hm, hsub⟩ := h
  exact ⟨a, ha, ha', hm, hsub r⟩

/-- **Uniform Comparison Theorem (Paper III, Theorem "Uniform comparison with a unit prefix"):**
Given `ResidualCapAt s r` for each prefix length for every `s ≥ 4` (with `s ≤ 3` already proved unconditionally above),
for EVERY `r, s : ℕ`, EVERY finite simple graph `Γ` with `CliqueBound Γ.adj s`, and EVERY
`u ∈ DetectorPolytope Γ`, `M(1^r, u) ≤ M_{r + s}`! -/
theorem uniform_comparison_of_prefix_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ∀ r, ResidualCapAt s r) :
    ∀ (k r s : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + s) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r s Γ hΓ hcl u hu
    by_cases hs3 : s ≤ 3
    · exact uniform_comparison_clique_le_three hs3 hΓ hcl hu
    · have hs4 : 4 ≤ s := by omega
      obtain ⟨a₀, ha₀0, ha₀1, hcomp_end, hsub_cap⟩ := hcaps s hs4 r
      -- Case 1: every `u i ≤ a₀`
      by_cases hall : ∀ i : Fin k, u i ≤ a₀
      · exact hsub_cap k Γ hΓ hcl u hu hall
      -- Case 2: some vertex `v` has `a₀ < u v ≤ 1`
      push Not at hall
      obtain ⟨v, hv_gt⟩ := hall
      have hk_pos : 0 < k := Fin.pos v
      have hv_le1 : u v ≤ 1 := by
        have := hu.2 {v} (fun x hx y hy => by simp at hx hy; subst hx; subst hy; exact hΓ.2 _)
        simpa using this
      let N : Finset (Fin k) := Finset.univ.filter (fun x => Γ.adj v x)
      let B : Finset (Fin k) := Finset.univ.filter (fun x => x ≠ v ∧ ¬ Γ.adj v x)
      have hNc : Nᶜ = insert v B := by
        ext x; simp only [N, B, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hxv : x = v
        · subst hxv; simp [hΓ.2 x]
        · simp [hxv]
      have hB_lt : B.card < k := by
        have hsub : B ⊆ Finset.univ.erase v := fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.1, Finset.mem_univ x⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1; omega
      have hN_lt : N.card < k := by
        have hsub : N ⊆ Finset.univ.erase v := fun x hx =>
          Finset.mem_erase.mpr ⟨fun hxv => hΓ.2 v (hxv ▸ (Finset.mem_filter.mp hx).2), Finset.mem_univ x⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at h1; omega
      -- Induction on `B` with `r = 0`: `M(u|_B) ≤ (1 - u v) * Mk_val s`
      have hMB : M_var_any (restrictWeight u B) ≤ (1 - u v) * Mk_val s := by
        rcases eq_or_lt_of_le hv_le1 with hveq | hvlt
        · have hB0 : restrictWeight u B = fun _ => 0 := by
            ext a; simp only [restrictWeight]
            have hmem := (Finset.mem_filter.mp (B.equivFin.symm a).2).2
            have hind : IsIndep Γ {v, ((B.equivFin.symm a : B) : Fin k)} := by
              intro x hx y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact hΓ.2 _
              · exact hmem.2
              · exact fun h => hmem.2 (hΓ.1 _ _ h)
              · exact hΓ.2 _
            have hsum := hu.2 _ hind
            rw [Finset.sum_pair hmem.1.symm] at hsum
            linarith [hu.1 ((B.equivFin.symm a : B) : Fin k)]
          rw [hB0, M_var_any_zero, hveq]; ring_nf; exact le_rfl
        · have hihB := ih B.card hB_lt 0 s (restrictGraph_simple hΓ B) (restrictGraph_cliqueBound hcl B)
            (nonneighbors_scaled_detector hΓ hu v hvlt)
          rw [M_var_any_append_zero_left (u := (1 - u v)⁻¹ • restrictWeight u B)
              (fun a => mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hvlt).le) (hu.1 _)),
            M_var_any_smul (inv_nonneg.mpr (sub_pos.mpr hvlt).le), zero_add] at hihB
          exact (inv_mul_le_iff₀ (sub_pos.mpr hvlt)).mp hihB
      -- Complementary block on `Nᶜ = {v} ∪ B` has `M(u|_{Nᶜ}) ≤ 1`!
      have hMNc : M_var_any (restrictWeight u Nᶜ) ≤ 1 := by
        have hv_not : v ∉ B := by simp [B]
        exact le_trans (M_var_any_insert_subset_le hu.1 hNc hv_not hMB)
          (complementary_block_of_endpoint ha₀0 (le_of_lt hv_gt) hv_le1 (Mk_val_nonneg s) hcomp_end)
      -- Compress `Nᶜ` to `≤ 1` and apply induction to `N` with `(r + 1, s - 1)`!
      have hrew : M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) =
          M_var_any (Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (restrictWeight u Nᶜ)) := by
        let e0 : Fin k ≃ Fin (N.card + Nᶜ.card) :=
          { toFun := fun i =>
              if hi : i ∈ N then Fin.castAdd Nᶜ.card (N.equivFin ⟨i, hi⟩)
              else Fin.natAdd N.card (Nᶜ.equivFin ⟨i, Finset.mem_compl.mpr hi⟩)
            invFun := fun l =>
              Fin.addCases (fun a => (N.equivFin.symm a).1)
                (fun b => (Nᶜ.equivFin.symm b).1) l
            left_inv := fun i => by dsimp only; split_ifs <;> simp
            right_inv := fun l => by
              refine Fin.addCases (fun a => ?_) (fun b => ?_) l
              · simp [(N.equivFin.symm a).2]
              · have hm : (Nᶜ.equivFin.symm b).1 ∉ N := Finset.mem_compl.mp (Nᶜ.equivFin.symm b).2
                simp [hm] }
        let e : Fin (r + k) ≃ Fin ((r + N.card) + Nᶜ.card) :=
          { toFun := fun l =>
              Fin.addCases (fun j => Fin.castAdd Nᶜ.card (Fin.castAdd N.card j))
                (fun i => Fin.addCases (fun a => Fin.castAdd Nᶜ.card (Fin.natAdd r a))
                  (fun b => Fin.natAdd (r + N.card) b) (e0 i)) l
            invFun := fun l =>
              Fin.addCases (fun m => Fin.addCases (fun j => Fin.castAdd k j)
                  (fun a => Fin.natAdd r (e0.symm (Fin.castAdd Nᶜ.card a))) m)
                (fun b => Fin.natAdd r (e0.symm (Fin.natAdd N.card b))) l
            left_inv := fun l => by
              refine Fin.addCases (fun j => by simp) (fun i => ?_) l
              simp only [Fin.addCases_right]
              by_cases hi : i ∈ N <;> simp [e0, hi]
            right_inv := fun l => by
              refine Fin.addCases (fun m => ?_) (fun b => ?_) l
              · refine Fin.addCases (fun j => by simp) (fun a => by simp) m
              · simp }
        have h1 := M_var_any_congr_equiv e
          (u := Fin.append (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (restrictWeight u Nᶜ))
          (fun l => Fin.addCases (fun m => by
            rw [Fin.append_left]
            exact Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
              (fun _ => by rw [Fin.append_right]; exact hu.1 _) m)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]; congr 1; ext l
        refine Fin.addCases (fun j => by simp [e, Fin.append_left]) (fun i => ?_) l
        simp only [Function.comp_apply, Fin.append_right, e]
        by_cases hi : i ∈ N
        · simp [e0, hi, Fin.append_left, Fin.append_right, restrictWeight]
        · simp [e0, hi, Fin.append_right, restrictWeight]
      rw [hrew]
      have hcomp := block_compression_any
        (v := Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N))
        (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
          (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        (b := restrictWeight u Nᶜ) (fun _ => hu.1 _)
      have hmono : M_var_any (Fin.snoc (α := fun _ => ℝ)
          (Fin.append (fun _ : Fin r => (1 : ℝ)) (restrictWeight u N)) (M_var_any (restrictWeight u Nᶜ))) ≤
          M_var_any (Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N)) := by
        let e : Fin ((r + N.card) + 1) ≃ Fin ((r + 1) + N.card) := snocAppendEquiv r N.card
        have h1 := M_var_any_congr_equiv e
          (u := Fin.append (fun _ : Fin (r + 1) => (1 : ℝ)) (restrictWeight u N))
          (fun l => Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
            (fun _ => by rw [Fin.append_right]; exact hu.1 _) l)
        rw [← h1]
        refine M_var_any_mono (fun l => Fin.lastCases (by rw [Fin.snoc_last]; exact M_var_any_nonneg _)
          (fun j => by
            rw [Fin.snoc_castSucc]
            exact Fin.addCases (fun _ => by rw [Fin.append_left]; exact zero_le_one)
              (fun _ => by rw [Fin.append_right]; exact hu.1 _) j) l) fun l => ?_
        simp only [Function.comp_apply, e, snocAppendEquiv, Equiv.coe_fn_mk]
        refine Fin.lastCases ?_ ?_ l
        · simp [show ¬ (r + N.card < r) by omega, Fin.append_left, hMNc]
        · intro j; rw [Fin.snoc_castSucc]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) j
          · simp [Fin.append_left]
          · simp [ne_of_lt b.isLt, Fin.append_right]
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hihN := ih N.card hN_lt (r + 1) s' (restrictGraph_simple hΓ N)
        (neighborhood_cliqueBound hΓ hcl v) (restrictWeight_mem_detector hu N)
      rw [show (r + 1) + s' = r + (s' + 1) by omega] at hihN
      exact le_trans hcomp (le_trans hmono hihN)

/-- **Universal Clique-Collapse Theorem (`M(Γ) = M_{ω(Γ)}`, Paper III Main Theorem):**
Given `ResidualCapAt s r` for each prefix length for `s ≥ 4`, for EVERY finite simple graph `Γ` on `n + 1` vertices
with clique number `w` (`CliqueBound Γ.adj w` and containing a `w`-clique `K`),
`M_graph Γ = Mk_val w`! -/
theorem universal_clique_collapse_of_prefix_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ∀ r, ResidualCapAt s r)
    {n w : ℕ} {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w) :
    M_graph Γ = Mk_val w := by
  have hle : M_graph Γ ≤ Mk_val w := by
    unfold M_graph
    refine csSup_le ?_ ?_
    · exact ⟨M_var 0, 0, ⟨fun _ => le_rfl, fun I _ => by simp⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hcomp := uniform_comparison_of_prefix_caps hcaps (n + 1) 0 w hΓ hcl hu
      rw [M_var_any_append_zero_left hu.1, zero_add] at hcomp
      exact hcomp
  have hge : Mk_val w ≤ M_graph Γ := by
    obtain ⟨K, hK_cl, hK_card⟩ := hex
    have hind_mem : indVec K ∈ DetectorPolytope Γ := by
      refine ⟨fun i => by dsimp only [indVec]; split_ifs <;> norm_num, fun I hI => ?_⟩
      -- Any independent set `I` intersects the clique `K` in at most 1 vertex!
      have hcard_inter : (I ∩ K).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy => ?_
        by_contra hxy
        exact hI x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1
          (hK_cl x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy)
      have hsum : ∑ i ∈ I, indVec K i = ((I ∩ K).card : ℝ) := by
        dsimp only [indVec]
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter]
      rw [hsum]; exact_mod_cast hcard_inter
    have hM_ind : M_var (indVec K) = Mk_val w := by
      change M_var_any (indVec K) = Mk_val w
      rw [M_var_any_split_subset hind_mem.1 K]
      have hKc0 : restrictWeight (indVec K) Kᶜ = fun _ => 0 := by
        ext a; simp only [restrictWeight, indVec]
        have hm : (Kᶜ.equivFin.symm a).1 ∉ K := Finset.mem_compl.mp (Kᶜ.equivFin.symm a).2
        simp [hm]
      have hK1 : restrictWeight (indVec K) K = fun _ => 1 := by
        ext a; simp only [restrictWeight, indVec, (K.equivFin.symm a).2, ↓reduceIte]
      rw [hKc0, hK1, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones, hK_card]
    rw [← hM_ind]
    unfold M_graph
    refine le_csSup ?_ ⟨indVec K, hind_mem, rfl⟩
    refine ⟨Mk_val w, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hcomp := uniform_comparison_of_prefix_caps hcaps (n + 1) 0 w hΓ hcl hu
    rw [M_var_any_append_zero_left hu.1, zero_add] at hcomp
    exact hcomp
  exact le_antisymm hle hge

/-- **Universal Stable-Set Polytope Membership (Paper III, Corollary):**
For EVERY finite simple graph `Γ` on `n + 1` vertices with `CliqueBound Γ.adj w` (`1 ≤ w`)
and EVERY nonzero trial `F ∈ L²(Δ_{n+1})`, the normalized marginal-energy vector
`y_i = J_i(F) / (M_w * ‖F‖²)` belongs to `STAB(Γ)`! -/
theorem universal_stab_membership_of_prefix_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ∀ r, ResidualCapAt s r)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    {F : L2Simplex (n + 1)} (hF : F ≠ 0) :
    (fun i : Fin (n + 1) => J_func i F / (Mk_val w * ‖F‖ ^ 2)) ∈ STAB Γ := by
  have hMw_pos : 0 < Mk_val w := lt_of_lt_of_le (show (0 : ℝ) < 1 by norm_num)
    (by rw [← Mk_val_one]; exact Mk_val_mono hw)
  have hI_pos : 0 < ‖F‖ ^ 2 := pow_pos (norm_pos_iff.mpr hF) 2
  have hden_pos : 0 < Mk_val w * ‖F‖ ^ 2 := mul_pos hMw_pos hI_pos
  have hJnn : ∀ i : Fin (n + 1), 0 ≤ J_func i F / (Mk_val w * ‖F‖ ^ 2) := fun i =>
    div_nonneg (by unfold J_func; exact integral_nonneg fun _ => sq_nonneg _) hden_pos.le
  rw [bipolar_stab_characterization Γ hJnn]
  intro u hu
  unfold dot
  have hsum_eq : ∑ i : Fin (n + 1), u i * (J_func i F / (Mk_val w * ‖F‖ ^ 2)) =
      inner ℝ F (A_u u F) / (Mk_val w * ‖F‖ ^ 2) := by
    rw [inner_A_u_self, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum_eq, div_le_one hden_pos]
  have hcomp := uniform_comparison_of_prefix_caps hcaps (n + 1) 0 w hΓ hcl hu
  rw [M_var_any_append_zero_left hu.1, zero_add] at hcomp
  exact le_trans (inner_A_u_le_M_var u F) (mul_le_mul_of_nonneg_right hcomp hI_pos.le)

theorem uniform_comparison_of_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ResidualCapCertificate s) :
    ∀ (k r s : ℕ) {Γ : FinGraph k}, IsSimpleFinGraph Γ → CliqueBound Γ.adj s →
    ∀ {u : Fin k → ℝ}, u ∈ DetectorPolytope Γ →
      M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) u) ≤ Mk_val (r + s) :=
  uniform_comparison_of_prefix_caps (fun s hs => (hcaps s hs).atPrefix)

theorem universal_clique_collapse_of_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ResidualCapCertificate s)
    {n w : ℕ} {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n + 1)), IsClique Γ K ∧ K.card = w) :
    M_graph Γ = Mk_val w :=
  universal_clique_collapse_of_prefix_caps (fun s hs => (hcaps s hs).atPrefix) hΓ hcl hex

theorem universal_stab_membership_of_caps
    (hcaps : ∀ s : ℕ, 4 ≤ s → ResidualCapCertificate s)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n + 1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    {F : L2Simplex (n + 1)} (hF : F ≠ 0) :
    (fun i : Fin (n + 1) => J_func i F / (Mk_val w * ‖F‖ ^ 2)) ∈ STAB Γ :=
  universal_stab_membership_of_prefix_caps (fun s hs => (hcaps s hs).atPrefix) hw hΓ hcl hF

end MaynardTaoAnalytic
