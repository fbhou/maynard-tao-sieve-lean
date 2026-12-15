module

public import SignedTest

@[expose] public section

namespace XorOpenProblems.Bridge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Marked XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Nonasymptotic bounds on the marked threshold in every dimension,
including the case where there is no subleading isolated eigenvalue. -/
open Real
variable {n : ℕ} {q : ℝ}

lemma upper_core (k : ℕ) : Mk_val (k+1) ≤ 1+log (↑(k+1:ℕ):ℝ) := by
  have ht (n : ℕ) : Mk_val n ≤ harmonicSum n := by
    induction n with
    | zero => simp [Mk_val,harmonicSum]
    | succ n ih =>
      rw [harmonicSum_succ]
      linarith only [Mk_val_increment_le_inv n,ih]
  exact (ht _).trans (harmonicSum_le_one_add_log k)

lemma long_harmonic (n : ℕ) :
    harmonicSum (516*(n+2))+1 ≤ log (↑(n+2:ℕ):ℝ)+9 := by
  have h : ∀ n : ℕ,0 < n → harmonicSum n ≤ 1 + log n := by
    rintro (_|k) hk
    · omega
    exact harmonicSum_le_one_add_log k
  have he := h (516*(n+2)) (by positivity)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)] at he
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<516) (show (516:ℝ) ≤ 2^10 by norm_num)
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [he,hl,Real.log_two_lt_d9]

lemma isolated_cost (ht : Stable n q) (hx : Mk_val (n+1) < second n) :
    log (1+Mk_val (n+2)/gap n) ≤ Mk_val (n+2)/q+harmonicSum (516*(n+2))+1 := by
  let m := Mk_val (n+2)
  let g := gap n
  have hm : 0 < m := Marked.cost_pos (units_pos (n+2))
  have hg : 0 < g := gap_pos n
  have hl : m-g=second n := by unfold m g;rw [gap_eq];ring
  obtain ⟨f,hf,ho,he⟩ := continuous_second hx
  rw [←hl] at he
  have hu : Signed.Above (m-g) f := ⟨hf,he,hx.trans_eq hl.symm⟩
  let k := 516*(n+2)
  have hk : (k:ℝ) = 516*(↑(n+2:ℕ):ℝ) := by unfold k;rw [Nat.cast_mul,Nat.cast_ofNat]
  have h₁ := universal_integral hu hm hg hk
  obtain ⟨hq,hs⟩ := ht
  have h₂ := dual_bound (units_pos (n+2)) hq hs hf ho (tilted_fit k hg hm f)
  have h₃ := h₁.trans h₂
  change log (1+m/g) ≤ m/q + harmonicSum k + 1
  rw [←sub_div,div_le_iff₀ hm] at h₃
  rw [one_div,inv_mul_eq_div] at h₃
  linarith only [h₃]

lemma edge_cost (hx : second n ≤ Mk_val (n+1)) :
    log (Mk_val (n+2)/gap n) ≤ Mk_val (n+1)+harmonicSum (n+1) := by
  let a := Mk_val (n+1)
  have ha : 0 < a := (Mk_val_nonneg n).trans_lt (Mk_val_strict_mono (Nat.lt_succ_self _))
  have hb : 0 < a+harmonicSum (n+1) := add_pos_of_pos_of_nonneg ha (harmonicSum_nonneg _)
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr hb)
  have h : a/(exp (a+harmonicSum (n+1))-1) ≤ gap n := by
    have hu : a/(exp (a+harmonicSum (n+1))-1) ≤ Mk_val (n+2)-a := Mk_increment_lower_bound n
    rw [gap_eq]
    exact hu.trans (sub_le_sub_left hx _)
  have hz : Mk_val (n+2) ≤ gap n+a := by rw [gap_eq];unfold a;linarith
  have hm : 0 < Mk_val (n+2) := Marked.cost_pos (units_pos (n+2))
  rw [Real.log_le_iff_le_exp (div_pos hm (gap_pos n)),div_le_iff₀ (gap_pos _)]
  linarith only [hz,(div_le_iff₀ hd).mp h]

theorem reciprocal_bound (ht : Stable n q) :
    log (Mk_val (n+2)/gap n) ≤ Mk_val (n+2)/q + log (↑(n+2:ℕ):ℝ)+9 := by
  have hm : 0 < Mk_val (n+2) := Marked.cost_pos (units_pos (n+2))
  rcases lt_or_ge (Mk_val (n+1)) (second n) with h|h
  · have h₁ := Real.log_le_log (div_pos hm (gap_pos n))
      (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
    linarith only [h₁,isolated_cost ht h,long_harmonic n]
  have hc : Mk_val (n+2) ≤ Mk_val (n+2)/q :=
    (le_div_iff₀ ht.choose).mpr (mul_le_of_le_one_right hm.le (stable_le ht))
  have hd : log (↑(n+1:ℕ):ℝ) ≤ log (↑(n+2:ℕ):ℝ) :=
    Real.log_le_log (by positivity) (by gcongr;omega)
  linarith only [edge_cost h,hc,harmonicSum_le_one_add_log n,hd,
    Mk_val_strict_mono (Nat.lt_succ_self (n+1))]

theorem every_dimension (ht : Stable n q) :
    exp (-(9+1/q)) * Mk_val (n+2) * (↑(n+2:ℕ):ℝ)^(-(1+1/q)) ≤ gap n := by
  have hq : 0 < q := ht.choose
  have hm : 0 < Mk_val (n+2) := Marked.cost_pos (units_pos (n+2))
  have hg := gap_pos n
  have h := reciprocal_bound ht
  rw [log_div hm.ne' hg.ne'] at h
  rw [←Real.log_le_log_iff (by positivity) hg,Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hm.ne',Real.log_exp,Real.log_rpow (by positivity)]
  have hu := div_le_div_of_nonneg_right (upper_core (n+1)) hq.le
  simp only [div_eq_mul_inv] at h hu ⊢
  linarith only [h,hu]

theorem critical_bounds (n : ℕ) :
    let m := Mk_val (n+2)
    log (m/gap n)-log (↑(n+2:ℕ):ℝ)-9 ≤ m / critical n ∧
    m / critical n ≤ 1+log (m/gap n) := by
  intro m
  have h := critical_spec n
  refine ⟨by unfold m;linarith only [reciprocal_bound (at_threshold n)],?_⟩
  have hm : 0 < m := Marked.cost_pos (units_pos (n+2))
  have ha := charge_pos (units_pos (n+2))
  have hb := div_le_div_of_nonneg_left hm.le (inv_pos.mpr ha) h.1
  rw [div_inv_eq_mul] at hb
  exact hb.trans_eq (mul_div_cancel₀ _ hm.ne')

end
end XorOpenProblems.Bridge
