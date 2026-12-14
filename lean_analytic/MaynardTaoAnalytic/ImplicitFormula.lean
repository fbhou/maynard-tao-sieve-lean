module

public import MaynardTaoAnalytic.ImplicitLower

@[expose] public section

/-! Dimension-free upper estimates for the implicit threshold. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Set Finset
open scoped Classical

private lemma round_list_quadratic {T : ℝ} (hT : 0 ≤ T) (r N : ℕ)
    {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) :
    let L := ∑ i, qThresh T (u i)
    let d := sqrt ((N:ℝ)+1)
    max 0 (M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) - T) ≤
      max 0 (Mk_val N - T) + (((r:ℝ)+L-N)^2 + L + d^2)/(2*d*((N:ℝ)+1)) := by
  have hd : 0 < sqrt ((N:ℝ)+1) := by positivity
  induction k generalizing r with
  | zero =>
    have hz : u = fun _ => 0 := funext fun i => i.elim0
    simp only [hz, M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones,
      Fintype.sum_empty, add_zero]
    apply max_le (by positivity)
    rcases le_total r N with hr|hr
    · have h := sub_le_sub (Mk_val_mono hr) (le_refl T)
      exact (h.trans (le_max_right _ _)).trans (le_add_of_nonneg_right (by positivity))
    have h := Mk_val_add_sub_le 0 N r hr
    simp only [zero_add, Nat.cast_sub hr, Nat.cast_add, Nat.cast_one] at h
    have h' : ((r:ℝ)-N) / ((N:ℝ)+1) ≤
        (((r:ℝ)-N)^2+sqrt ((N:ℝ)+1)^2)/(2*sqrt ((N:ℝ)+1)*((N:ℝ)+1)) := by
      rw [← div_div, div_le_div_iff_of_pos_right (by positivity), le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((r:ℝ)-N-sqrt ((N:ℝ)+1))]
    linarith [le_max_right (0:ℝ) (Mk_val N - T)]
  | succ k ih =>
    let v : Fin k → ℝ := fun i => u i.castSucc
    let b := u (Fin.last k)
    have hv : ∀ i, 0 ≤ v i := fun _ => hu _
    have hv1 : ∀ i, v i ≤ 1 := fun _ => hu1 _
    have hsn : Fin.snoc (α := fun _ => ℝ) v b = u := by
      ext i; refine Fin.lastCases ?_ ?_ i <;> simp [v, b]
    have hstep := threshold_interpolation_any (a := Fin.append (fun _ : Fin r => (1:ℝ)) v)
      (by intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hv])
      (hu (Fin.last k)) (hu1 (Fin.last k)) hT
    rw [snoc_unit_prefix r hv, ← Fin.append_snoc, hsn] at hstep
    intro L d
    have hL : L = (∑ i, qThresh T (v i)) + qThresh T b := Fin.sum_univ_castSucc _
    rw [hL]
    refine hstep.trans ((add_le_add
      (mul_le_mul_of_nonneg_left (ih r hv hv1) (sub_nonneg.mpr (qThresh_le_one hT (hu1 _))))
      (mul_le_mul_of_nonneg_left (ih (r+1) hv hv1) (qThresh_nonneg _ _))).trans ?_)
    dsimp only [b]
    push_cast
    apply le_of_sub_nonneg
    convert (show 0 ≤ (qThresh T (u (Fin.last k)))^2/(2*d*((N:ℝ)+1)) by
      unfold d; positivity) using 1
    unfold d
    ring

private lemma prefix_mono {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (r : ℕ) :
    M_var_any u ≤ M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) := by
  induction r with
  | zero => rw [M_var_any_append_zero_left hu]
  | succ r ih =>
    rw [← snoc_unit_prefix r hu]
    have h : ∀ i, 0 ≤ Fin.append (fun _ : Fin r => (1:ℝ)) u i := by
      intro i; refine Fin.addCases ?_ ?_ i <;> intro l <;> simp [hu]
    refine ih.trans ?_
    rw [← M_var_any_snoc_zero h]
    refine M_var_any_mono (fun i => Fin.lastCases (by simp) (fun j => by simpa using h j) i) ?_
    intro i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- If the mass budget is not exhausted, first pad with units so the mean
lies within one of the desired index. This also handles zero coordinates. -/
theorem implicit_upper_of_le {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {T c : ℝ} (hT : 0 ≤ T) (hm : (∑ i, weightMass T (u i)) ≤ exp (-c)) :
    let N := ⌊exp (T-c)⌋₊
    M_var_any u - T ≤ max 0 (Mk_val N - T) + 2 / sqrt ((N:ℝ)+1) := by
  intro N
  let L := ∑ i, qThresh T (u i)
  have hL : L ≤ exp (T-c) := by
    rw [sub_eq_add_neg, exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (exp_pos _).le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold qThresh weightMass; split_ifs
    · rw [← exp_add]; apply le_of_eq; congr 1; ring
    · rw [mul_zero]
  let r := ⌊exp (T-c) - L⌋₊
  have hlow : (N:ℝ) ≤ exp (T-c) := Nat.floor_le (exp_pos _).le
  have hhigh : exp (T-c) < N+1 := Nat.lt_floor_add_one _
  have hr : (r:ℝ) ≤ exp (T-c) - L := Nat.floor_le (sub_nonneg.mpr hL)
  have hr' : exp (T-c) - L < r+1 := Nat.lt_floor_add_one _
  have h := round_list_quadratic hT r N hu hu1
  refine (sub_le_sub (prefix_mono hu r) le_rfl).trans
    ((le_max_right _ _).trans (h.trans (add_le_add le_rfl ?_)))
  have hpos : 0 < sqrt ((N:ℝ)+1) := by positivity
  have hsq : ((r:ℝ)+L-N)^2 ≤ 1 := by
    have h' : |(r:ℝ)+L-N| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h' 2
  rw [div_le_div_iff₀ (by positivity) hpos, Real.sq_sqrt (by positivity)]
  have h' : ((r:ℝ)+L-N)^2 + L + (N+1) ≤ 4*((N:ℝ)+1) := by
    linarith [Nat.cast_nonneg (α := ℝ) N]
  linarith [mul_le_mul_of_nonneg_right h' hpos.le]

/-- A nonasymptotic implicit upper bound, with all dimension dependence in M_N.
At the threshold the mean number of surviving coordinates is exp(T-c). -/
theorem implicit_upper {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {T c : ℝ} (hT : 0 ≤ T) (hm : (∑ i, exp (-T/u i)) = exp (-c)) :
    let N := ⌊exp (T-c)⌋₊
    M_var_any u - T ≤ max 0 (Mk_val N - T) + 2 / sqrt ((N:ℝ)+1) := by
  intro N
  exact implicit_upper_of_le (fun i => (hu i).le) hu1 hT
    (by simpa only [weightMass, hu, ↓reduceIte] using hm.le)

/-- The sharp relative upper estimate for any number of weights at most one,
with no polynomial count restriction. -/
theorem relative_light_upper {c : ℝ}
    (hc : Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 c))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (m : ℕ) (b : Fin m → ℝ), (∀ i, 0 < b i) → (∀ i, b i ≤ 1) →
      M_var_any (Fin.append (fun _ : Fin n => (1:ℝ)) b) - Mk_val n ≤
        (exp c + ε) * ∑ i, exp (-Mk_val n / b i) := by
  have he := (Real.continuous_exp.tendsto c).comp hc
  filter_upwards [eventually_gt_atTop (0:ℕ), he.eventually
    (gt_mem_nhds (show exp c < exp c + ε by linarith))] with n hn he'
  have hn' : 0 < (n:ℝ) := by positivity
  change exp (Mk_val n - log n) < exp c + ε at he'
  rw [exp_sub, exp_log hn'] at he'
  intro m b hb hb1
  refine (appended_weights_le (r := n) (fun i => (hb i).le) hb1).2.trans ?_
  have heq : (∑ i, qThresh (Mk_val n) (b i)) =
      exp (Mk_val n) * ∑ i, exp (-Mk_val n / b i) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i _ => by
      rw [qThresh, ite_eq_left (hb i), ← exp_add]; congr 1; ring
  rw [heq, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right
    ((div_le_div_of_nonneg_left (exp_pos _).le hn' (by linarith)).trans he'.le)
      (by positivity)


/-- The asymptotic constant, selected from the kernel proof of convergence. -/
noncomputable def sieveConstant := exists_Mk_val_limit.choose

theorem sieveConstant_spec :
    sieveConstant ∈ Icc (-eulerMascheroniConstant) 0 ∧
    Tendsto (fun n : ℕ => Mk_val n - log n) atTop (𝓝 sieveConstant) ∧
    ∀ n : ℕ, 0 < n → log n + sieveConstant ≤ Mk_val n := by
  have ht := exists_Mk_val_limit.choose_spec.2
  refine ⟨exists_Mk_val_limit.choose_spec.1, ht, ?_⟩
  obtain ⟨c, hc, hlow, _⟩ := exists_Mk_sub_log_limit
  have he : sieveConstant = c := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr ht) hc
  rw [he]
  intro n hn
  cases n with
  | zero => omega
  | succ k => exact hlow k

theorem implicit_root_exists_unique {k : ℕ} {u : Fin (k+1) → ℝ} (hu : ∀ i, 0 < u i) (c : ℝ) :
    ∃! τ : ℝ, (∑ i, exp (-τ/u i)) = exp (-c) := by
  have h : exp (-c) ≤ ∑ i, weightMass (c*u 0) (u i) := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun i => weightMass (c*u 0) (u i))
      (fun i _ => weightMass_nonneg _ _) (Finset.mem_univ 0))
    rw [weightMass, ite_eq_left (hu _), neg_div, mul_div_cancel_right₀ _ (hu 0).ne']
  obtain ⟨τ, _, hτ⟩ := exists_weight_threshold u c h
  have he : (∑ i, exp (-τ/u i)) = exp (-c) := by simpa [weightMass, hu] using hτ
  have hant : StrictAnti (fun x : ℝ => ∑ i, exp (-x/u i)) := by
    intro x y hxy
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
      exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hxy) (hu i))
  exact ⟨τ, he, fun y hy => hant.injective (hy.trans he.symm)⟩

/-- An explicit two-sided estimate using one unweighted value at the rounded dimension. -/
theorem implicit_two_sided {k : ℕ} {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {τ : ℝ} (ht : 256 ≤ τ) (hm : (∑ i, exp (-τ/u i)) = exp (-sieveConstant)) :
    let N := ⌊exp (τ-sieveConstant)⌋₊
    τ - exp (-τ/4) ≤ M_var_any u ∧
      M_var_any u - τ ≤ max 0 (Mk_val N - τ) + 2 / sqrt ((N:ℝ)+1) :=
  ⟨implicit_lower (by linarith [sieveConstant_spec.1.1, eulerMascheroniConstant_lt_two_thirds])
      sieveConstant_spec.2.2 hu hu1 ht hm.ge, implicit_upper hu hu1 (by linarith) hm⟩

lemma rounded_excess_tendsto :
    Tendsto (fun τ : ℝ =>
      let N := ⌊exp (τ-sieveConstant)⌋₊
      max 0 (Mk_val N - τ) + 2 / sqrt ((N:ℝ)+1)) atTop (𝓝 0) := by
  let X (τ : ℝ) := exp (τ-sieveConstant)
  let N (τ : ℝ) := ⌊X τ⌋₊
  have hx : Tendsto X atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (-sieveConstant) tendsto_id)
  have hn : Tendsto N atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hr : Tendsto (fun τ => (N τ:ℝ)/X τ) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hx
  have hm : Tendsto (fun τ => Mk_val (N τ) - τ) atTop (𝓝 0) := by
    have h := ((sieveConstant_spec.2.1.comp hn).add (hr.log one_ne_zero)).sub_const sieveConstant
    rw [log_one, add_zero, sub_self] at h
    refine h.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with τ hτ
    simp only [Function.comp_apply, X, log_div (by positivity : (N τ:ℝ) ≠ 0) (exp_pos _).ne', log_exp]
    ring
  have he : Tendsto (fun τ => 2 / sqrt ((N τ:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hn)))
  simpa only [max_self, add_zero] using ((tendsto_const_nhds (x := (0:ℝ))).max hm).add he

/-- Uniform o(1) implicit formula. The threshold is chosen before the dimension
and before the weights, and there is no lower cutoff on positive weights. -/
theorem uniform_implicit_formula {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in atTop, ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, 0 < u i) → (∀ i, u i ≤ 1) →
      (∑ i, exp (-τ/u i)) = exp (-sieveConstant) → |M_var_any u - τ| < ε := by
  have he : Tendsto (fun τ : ℝ => exp (-τ/4)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 4))
  filter_upwards [eventually_ge_atTop (256:ℝ), he.eventually (gt_mem_nhds hε),
    rounded_excess_tendsto.eventually (gt_mem_nhds hε)] with τ ht hlow hupp
  intro k u hu hu1 hm
  obtain ⟨hl, hh⟩ := implicit_two_sided hu hu1 ht hm
  exact abs_lt.mpr ⟨by linarith, hh.trans_lt hupp⟩

end MaynardTaoAnalytic
