module

public import Window
public import MaynardTaoAnalytic.IncrementRate

@[expose] public section
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Gap
open Real Filter Topology
noncomputable section

/-- j corresponds to dimension j+2. -/
def logCost (j : ℕ) : ℝ :=
  let x : ℝ := (↑(j+2:ℕ) : ℝ)
  log (log x) / (log x)^2

lemma log_over_sq {x y : ℝ} (hx : 0 < x) (hl : 1 ≤ log x) (hxy : x ≤ y) :
    log y / y^2 ≤ log x / x^2 := by
  have hy := hx.trans_le hxy
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have hl' : 0 ≤ log x := by linarith
  have h₁ : log y ≤ (y/x) * log x := by
    have h₂ := (one_le_div hx).mpr hxy
    nlinarith only [h,h₂,hl]
  calc
    log y / y^2 ≤ (y/x*log x) / y^2 := div_le_div_of_nonneg_right h₁ (sq_nonneg _)
    _ = log x / (x*y) := by field_simp
    _ ≤ log x / x^2 := div_le_div_of_nonneg_left hl' (by positivity) (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hxy hx.le)

lemma logCost_monotone {i j : ℕ} (hi : 3 ≤ log (↑(i+2:ℕ) : ℝ)) (hij : i ≤ j) :
    logCost j ≤ logCost i := by
  have hl : 1 ≤ log (log (↑(i+2:ℕ) : ℝ)) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  exact log_over_sq (by linarith) hl
    (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right hij 2)))

lemma logCost_small {i : ℕ} (hi : 3 ≤ log (↑(i+2:ℕ) : ℝ)) :
    (1 / (↑(i+2:ℕ):ℝ))^2 ≤ logCost i := by
  let x : ℝ := ↑(i+2:ℕ)
  have hx : 0 < x := by unfold x; positivity
  change 3 ≤ log x at hi
  have hl : 1 ≤ log (log x) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hxy : log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx]
  unfold logCost
  rw [div_pow,one_pow]
  exact (div_le_div_of_nonneg_left zero_le_one
    (pow_pos (by linarith : 0 < log x) 2)
    (pow_le_pow_left₀ (by linarith) hxy 2)).trans
    (div_le_div_of_nonneg_right hl (sq_nonneg _))

theorem charges_eventually :
    ∀ᶠ i : ℕ in atTop, ∀ j : ℕ, i ≤ j → charge j ≤ 352001 * logCost i := by
  obtain ⟨j₀,hj₀⟩ := eventually_atTop.1 Rates.increment_rate
  have htop := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2))
  filter_upwards [htop.eventually (eventually_ge_atTop (3:ℝ)),eventually_ge_atTop j₀]
    with i hi hi₀
  change 3 ≤ log (↑(i+2:ℕ):ℝ) at hi
  intro j hj
  have hjj : 3 ≤ log (↑(j+2:ℕ):ℝ) :=
    hi.trans (Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.add_le_add_right hj 2)))
  have h := (hj₀ (j+2) (by omega)).2
  rw [mul_div_assoc] at h
  have hf : incrementDeficit (j+1) ≤ 88000*logCost (j+1) := h
  unfold charge
  linarith only [hf,logCost_monotone hi (show i ≤ j+1 by omega),logCost_small hjj,
    logCost_monotone hi hj]

/-- A universal bound on the one-sided change over every forward interval.
The left side is the positive part of the drop in dimension times gap. -/
theorem forward_control :
    ∀ᶠ i : ℕ in atTop, ∀ l : ℕ,
      max 0 (gapDeficit (i+l)-gapDeficit i) ≤
        √(352001 * ((l:ℝ)*logCost i)) := by
  filter_upwards [charges_eventually] with i hi
  intro l
  have hv : 0 ≤ ∑ j ∈ Finset.range l, variation (i+j)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hx := window i l
  have hu : (∑ j ∈ Finset.range l, charge (i+j)) ≤ 352001*((l:ℝ)*logCost i) := by
    refine (Finset.sum_le_sum (s := Finset.range l)
      (g := fun _ => 352001 * logCost i) (fun j _ => hi (i+j) (by omega))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring
  have h₀ := (deficit_bounds i).1.le.trans (deficit_bounds i).2.1
  apply max_le (Real.sqrt_nonneg _)
  rcases le_total (gapDeficit (i+l)) (gapDeficit i) with h|h
  · exact (sub_nonpos.mpr h).trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  linarith only [hx,hv,hu,mul_nonneg h₀ (sub_nonneg.mpr h)]

theorem short_window {m l : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hl : Tendsto (fun i => (l i:ℝ)*logCost (m i)) atTop (𝓝 0)) :
    Tendsto (fun i => max 0 (gapDeficit (m i+l i)-gapDeficit (m i))) atTop (𝓝 0) := by
  have h := (hl.const_mul (352001:ℝ)).sqrt
  rw [mul_zero,Real.sqrt_zero] at h
  exact squeeze_zero' (Eventually.of_forall fun _ => le_max_left _ _)
    ((hm.eventually forward_control).mono fun i hi => hi (l i)) h

/-- If a sequence starts close to the full threshold, the same asymptotic
holds after arbitrary forward offsets with l log(log m)/(log m)^2 → 0. -/
theorem saturation_transfers {m l : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hl : Tendsto (fun i => (l i:ℝ)*logCost (m i)) atTop (𝓝 0))
    (hs : Tendsto (fun i => (↑(m i+2:ℕ):ℝ)*gap (m i)) atTop (𝓝 1)) :
    Tendsto (fun i => (↑(m i+l i+2:ℕ):ℝ)*gap (m i+l i)) atTop (𝓝 1) := by
  have hstart : Tendsto (fun i => gapDeficit (m i)) atTop (𝓝 0) := by
    simpa only [gapDeficit,sub_self] using (tendsto_const_nhds (x:=(1:ℝ))).sub hs
  have hlast : Tendsto (fun i => gapDeficit (m i+l i)) atTop (𝓝 0) := by
    have h := hstart.add (short_window hm hl)
    rw [add_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun i => (deficit_bounds _).1.le.trans
      (deficit_bounds _).2.1) (Eventually.of_forall fun i => ?_) h
    exact sub_le_iff_le_add'.mp (le_max_right 0 _)
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub hlast
  simpa only [gapDeficit,sub_zero,sub_sub_cancel] using h

end
end XorOpenProblems.Face

