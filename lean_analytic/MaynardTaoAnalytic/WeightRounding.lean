module

public import MaynardTaoAnalytic.AppendedWeights

@[expose] public section

/-! Paper IV. Threshold rounding with deterministic control of the fluctuation
of the number of successes. A quadratic majorant propagates exactly through
each Bernoulli step, including when a nonempty tail is held fixed. -/
namespace MaynardTaoAnalytic
open Set Filter Real Topology Finset
open scoped Classical

/-- Scaled threshold interpolation (Paper IV, Section 3). -/
theorem scaled_threshold_interpolation {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, 0 ≤ u i)
    {z w T : ℝ} (hz : 0 < z) (hw : z ≤ w) (hT : 0 ≤ T) :
    let p := exp (-T * (1/z - 1/w))
    max 0 (M_var_any (Fin.snoc u z) - T) ≤ (1-p) * max 0 (M_var_any u - T) +
      p * max 0 (M_var_any (Fin.snoc u w) - T) := by
  intro p
  have hw0 := hz.trans_le hw
  have h := threshold_interpolation_any (a := w⁻¹ • u)
    (fun i => mul_nonneg (inv_nonneg.mpr hw0.le) (hu i))
    (div_pos hz hw0).le ((div_le_one hw0).mpr hw) (div_nonneg hT hw0.le)
  have hs (x : ℝ) : Fin.snoc (α := fun _ => ℝ) (w⁻¹ • u) (x/w) =
      w⁻¹ • Fin.snoc (α := fun _ => ℝ) u x := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simp [div_eq_mul_inv, mul_comm]
    · intro j; simp
  have hs1 := hs w
  rw [div_self hw0.ne'] at hs1
  have hq : qThresh (T/w) (z/w) = p := by
    rw [qThresh, ite_eq_left (div_pos hz hw0)]
    unfold p; congr 1; field_simp
  have hf (x : ℝ) : max 0 (w⁻¹*x - T/w) = w⁻¹ * max 0 (x-T) := by
    rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hw0.le), mul_zero, mul_sub, div_eq_mul_inv, mul_comm T]
  rw [hs, hs1, hq] at h
  simp only [M_var_any_smul (inv_nonneg.mpr hw0.le), hf] at h
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hw0)
  linarith

noncomputable def twoClassM (b : ℝ) (r h : ℕ) :=
  M_var_any (Fin.append (fun _ : Fin r => (1 : ℝ)) (fun _ : Fin h => b))

lemma twoClassM_no_tail (b : ℝ) (r : ℕ) : twoClassM b r 0 = Mk_val r := by
  have he : (fun _ : Fin 0 => b) = fun _ => 0 := funext fun i => i.elim0
  rw [twoClassM, he, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones]

lemma twoClassM_no_prefix {b : ℝ} (hb : 0 ≤ b) (h : ℕ) :
    twoClassM b 0 h = b * Mk_val h := by
  have he : (fun _ : Fin h => b) = b • (fun _ : Fin h => (1 : ℝ)) := by ext; simp
  rw [twoClassM, M_var_any_append_zero_left (fun _ => hb), he,
    M_var_any_smul hb, M_var_any_ones]

lemma twoClassM_step {b : ℝ} (hb : 0 ≤ b) (r h : ℕ) :
    twoClassM b r h ≤ twoClassM b (r+1) h ∧
    twoClassM b (r+1) h - twoClassM b r h ≤ 1 / ((r:ℝ)+1) := by
  let u := Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin h => b)
  have hu : ∀ i, 0 ≤ u i := by
    intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [u, hb]
  have he := snoc_unit_prefix r (b := fun _ : Fin h => b) (fun _ => hb)
  unfold twoClassM
  rw [← he]
  refine ⟨?_, prefix_unit_step (fun _ => hb)⟩
  change M_var_any u ≤ M_var_any (Fin.snoc u 1)
  rw [← M_var_any_snoc_zero hu]
  refine M_var_any_mono (fun i => Fin.lastCases (by simp) (fun j => by simpa using hu j) i) ?_
  intro i; refine Fin.lastCases ?_ ?_ i <;> simp

lemma twoClassM_threshold {b T : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hT : 0 ≤ T) (r h : ℕ) :
    max 0 (twoClassM b r (h+1) - T) ≤
      (1-qThresh T b)*max 0 (twoClassM b r h - T) +
        qThresh T b * max 0 (twoClassM b (r+1) h - T) := by
  have he : (fun _ : Fin (h+1) => b) = Fin.snoc (α := fun _ => ℝ) (fun _ : Fin h => b) b := by
    ext i; refine Fin.lastCases ?_ ?_ i <;> simp
  unfold twoClassM
  rw [he, Fin.append_snoc, ← snoc_unit_prefix r (fun _ => hb)]
  exact threshold_interpolation_any (by
    intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hb]) hb hb1 hT

private lemma prefix_deviation {b : ℝ} (hb : 0 ≤ b) (r N h : ℕ) :
    twoClassM b r h - twoClassM b N h ≤ max 0 ((r:ℝ)-N) / ((N:ℝ)+1) := by
  rcases le_total r N with hr | hr
  · have hm : Monotone (fun j => twoClassM b j h) :=
      monotone_nat_of_le_succ fun j => (twoClassM_step hb j h).1
    exact (sub_nonpos.mpr (hm hr)).trans (by positivity)
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hr' : (N:ℝ) ≤ r := by exact_mod_cast hr
    have hle := (twoClassM_step hb r h).2.trans
      (one_div_le_one_div_of_le (by positivity) (show (N:ℝ)+1 ≤ r+1 by linarith))
    rw [max_eq_right (sub_nonneg.mpr hr')] at ih
    rw [Nat.cast_succ, max_eq_right (by linarith : (0:ℝ) ≤ r+1-N),
      show (r:ℝ)+1-N = r-N+1 by ring, add_div]
    linarith

private lemma quadratic_rounding {b T : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hT : 0 ≤ T)
    (r N h j : ℕ) :
    let p := qThresh T b
    let d := sqrt ((N:ℝ)+1)
    max 0 (twoClassM b r (h+j) - T) ≤ max 0 (twoClassM b N h - T) +
      (((r:ℝ)+j*p-N)^2 + j*p + d^2) / (2*d*((N:ℝ)+1)) := by
  intro p d
  have hd : 0 < d := by unfold d; positivity
  have hp : 0 ≤ p := qThresh_nonneg _ _
  have hp1 : 0 ≤ 1-p := sub_nonneg.mpr (qThresh_le_one hT hb1)
  induction j generalizing r with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply max_le (by positivity)
    have hdev := prefix_deviation hb r N h
    have hdv : max 0 ((r:ℝ)-N) / ((N:ℝ)+1) ≤
        (((r:ℝ)-N)^2+d^2)/(2*d*((N:ℝ)+1)) := by
      rw [← div_div, div_le_div_iff_of_pos_right (by positivity)]
      apply max_le (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((r:ℝ)-N-d)]
    linarith [le_max_right (0:ℝ) (twoClassM b N h - T)]
  | succ j ih =>
    refine (twoClassM_threshold hb hb1 hT r (h+j)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih r) hp1)
      (mul_le_mul_of_nonneg_left (ih (r+1)) hp)).trans ?_
    push_cast
    let L := 2*d*((N:ℝ)+1)
    have he : 0 ≤ p^2 / L := by unfold L; positivity
    apply le_of_sub_nonneg
    convert he using 1
    unfold L
    ring

/-- Retain h weights when rounding the next j. The comparison is valid for
any integer N within one of the expected number of unit weights. -/
theorem two_class_rounding {b T : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) (hT : 0 ≤ T)
    (r N h j : ℕ) (hN : |(r:ℝ)+j*qThresh T b-N| ≤ 1) :
    max 0 (twoClassM b r (h+j) - T) ≤ max 0 (twoClassM b N h - T) +
      2 / sqrt ((N:ℝ)+1) := by
  refine (quadratic_rounding hb hb1 hT r N h j).trans (add_le_add le_rfl ?_)
  have hpos : 0 < sqrt ((N:ℝ)+1) := by positivity
  rw [div_le_div_iff₀ (by positivity) hpos, Real.sq_sqrt (by positivity)]
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hN 2
  rw [sq_abs] at hsq
  have hu := (abs_le.mp hN).2
  have h : ((r:ℝ)+j*qThresh T b-N)^2 + j*qThresh T b + (N+1) ≤ 4*((N:ℝ)+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) r]
  linarith [mul_le_mul_of_nonneg_right h hpos.le]

end MaynardTaoAnalytic
