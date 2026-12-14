module

public import MaynardTaoAnalytic.AdaptiveRounding
public import MaynardTaoAnalytic.CriticalTransition

@[expose] public section

/-! Paper IV, uniform implicit formula. Halve the large weights by replacing
their mass with a suitable number of half-weights. Scaling by two then lowers
the number of dyadic weight levels. All estimates are independent of the length. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Set Finset
open scoped Classical

variable {k : ℕ}

lemma weightMass_antitone {s t : ℝ} (hst : s ≤ t) (x : ℝ) :
    weightMass t x ≤ weightMass s x := by
  unfold weightMass; split_ifs with h
  · exact exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hst) h.le)
  · exact le_rfl

lemma weightMass_continuous (x : ℝ) : Continuous (fun t => weightMass t x) := by
  unfold weightMass; split_ifs <;> fun_prop

lemma weightMass_tendsto_zero (x : ℝ) : Tendsto (fun t => weightMass t x) atTop (𝓝 0) := by
  unfold weightMass; split_ifs with h
  · simpa only [Function.comp_def, id_eq, neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const h)
  · exact tendsto_const_nhds

lemma exists_weight_threshold (u : Fin k → ℝ) (c : ℝ) {t : ℝ}
    (ht : exp (-c) ≤ ∑ i, weightMass t (u i)) :
    ∃ s ≥ t, (∑ i, weightMass s (u i)) = exp (-c) := by
  let f (s : ℝ) := ∑ i, weightMass s (u i)
  have h : Tendsto f atTop (𝓝 0) := by
    simpa only [f, sum_const_zero] using tendsto_finsetSum (f := fun i s => weightMass s (u i))
      (a := fun _ => 0) univ (fun i _ => weightMass_tendsto_zero (u i))
  obtain ⟨x, hx, hxt⟩ := ((h.eventually (gt_mem_nhds (exp_pos (-c)))).and
    (eventually_ge_atTop t)).exists
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => weightMass_continuous (u i))
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc' hxt hf.continuousOn ⟨hx.le, ht⟩
  exact ⟨s, hs.1, he⟩

private lemma error_scale {t : ℝ} (ht : 256 ≤ t) : 1040 * t * exp (-t/4) ≤ 1 := by
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  have h := Real.sum_le_exp_of_nonneg (x := t/4) (by linarith) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have h3 : (256:ℝ)^3 ≤ t^3 := pow_le_pow_left₀ (by norm_num) ht _
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ t by linarith)
  linarith [sq_nonneg t]

private lemma rounding_error {t L p j : ℝ} (ht : 256 ≤ t) (hL0 : 0 ≤ L) (hL : L ≤ 27)
    (hp : 0 ≤ p) (hpa : p ≤ exp (-(t - exp (-t/4))))
    (hj : |j*p-L| ≤ p) :
    let T := t - exp (-t/4)
    let d := exp (-t/2)
    exp 1 * T / (2*d) * ((j*p-L)^2 + exp (-T)*L + d^2) ≤ exp (-t/4)/8 := by
  intro T d
  let δ := exp (-t/4)
  have hδ : 0 < δ := exp_pos _
  have hδ1 : δ ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hd : 0 < d := exp_pos _
  have hT : 0 ≤ T := by change 0 ≤ t-δ; linarith
  have hA : exp (-T) ≤ 3*d^2 := by
    have he : exp (-T) = exp δ * d^2 := by
      unfold d; rw [sq, ← exp_add, ← exp_add]; congr 1; change -(t-δ) = _; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right ((exp_le_exp.mpr hδ1).trans
      (by linarith [Real.exp_one_lt_d9])) (sq_nonneg _)
  have hple : p ≤ 1 := hpa.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hT))
  have hsq : (j*p-L)^2 ≤ 3*d^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hj 2
    rw [sq_abs] at h
    exact h.trans ((by nlinarith : p^2 ≤ p).trans (hpa.trans hA))
  have hsum : (j*p-L)^2 + exp (-T)*L + d^2 ≤ 85*d^2 := by
    linarith [mul_le_mul hA hL hL0 (by positivity)]
  have hnum : exp 1 * T ≤ 3*t :=
    mul_le_mul (by linarith [Real.exp_one_lt_d9]) (sub_le_self t hδ.le) hT (by norm_num)
  calc
    _ ≤ 3*t/(2*d) * (85*d^2) := mul_le_mul (div_le_div_of_nonneg_right hnum (by positivity))
      hsum (by positivity) (by have : 0 < t := (by linarith); positivity)
    _ = 255*t*d/2 := by field_simp; norm_num
    _ ≤ _ := by
      have he : d = δ^2 := by unfold d δ; rw [sq, ← exp_add]; congr 1; ring
      have h := mul_le_mul_of_nonneg_right (error_scale ht) hδ.le
      change 1040*t*δ*δ ≤ 1*δ at h
      rw [he]; change 255*t*δ^2/2 ≤ δ/8
      linarith

private lemma shift_heavy_mass {x t δ : ℝ} (hx : 1/2 < x) (hx1 : x ≤ 1)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1) :
    weightMass t x ≤ exp (-δ)*weightMass (t-δ) x ∧
    weightMass (t-δ) x ≤ 9 * weightMass t x := by
  have hp : 0 < x := by linarith
  rw [weightMass, weightMass, ite_eq_left hp, ite_eq_left hp, ← exp_add]
  constructor
  · apply exp_le_exp.mpr
    rw [add_div_eq_mul_add_div _ _ hp.ne']
    exact div_le_div_of_nonneg_right (by nlinarith) hp.le
  · have he : exp 2 ≤ 9 := by
      rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
      nlinarith [Real.exp_one_lt_d9, exp_pos 1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    rw [← exp_add, add_div_eq_mul_add_div _ _ hp.ne']
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hp.le)

private lemma fill_mass {t δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1)
    {u : Fin k → ℝ} (hu1 : ∀ i, u i ≤ 1)
    (S : Finset (Fin k)) (hs : ∀ i ∈ S, 1/2 < u i) (j : ℕ)
    (hj : (∑ i ∈ S, weightMass (t-δ) (u i)) ≤ (j:ℝ)*weightMass (t-δ) (1/2)) :
    (∑ i, weightMass t (u i)) ≤
      ∑ i, weightMass (2*t-δ) ((2:ℝ)*halfFill u S j i) := by
  rw [Fin.sum_univ_add]
  simp only [halfFill, Fin.append_left, Fin.append_right, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S), filter_mem_eq_inter, Finset.univ_inter, add_comm]
  apply add_le_add
  · rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, weightMass]
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      have he : weightMass (2*t-δ) (2*u i) = weightMass (t-δ/2) (u i) := by
        unfold weightMass
        simp only [mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 2)]
        split_ifs with h
        · congr 1; field_simp
        · rfl
      rw [he]; exact weightMass_antitone (by linarith) _
  · have h := sum_le_sum (s := S) (fun i hi => (shift_heavy_mass (t := t) (hs i hi) (hu1 i) hd hd1).1)
    rw [← Finset.mul_sum] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hj (exp_pos _).le).trans_eq ?_)
    rw [mul_left_comm, weightMass, weightMass, ite_eq_left (by norm_num : (0:ℝ) < 1/2),
      ite_eq_left (by norm_num : (0:ℝ) < 2*(1/2)), ← exp_add]
    congr 2; ring


private lemma binary_lower {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hbin : ∀ i, u i = 0 ∨ u i = 1) {t c : ℝ}
    (hm : exp (-c) ≤ ∑ i, weightMass t (u i))
    (hc : ∀ n : ℕ, 0 < n → log n + c ≤ Mk_val n) :
    t ≤ M_var_any u := by
  let S := univ.filter (fun i => u i = 1)
  have he : (∑ i, weightMass t (u i)) = (S.card:ℝ) * exp (-t) := by
    calc
      _ = ∑ i ∈ S, exp (-t) := by
        unfold S; rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        rcases hbin i with h|h <;> simp [h, weightMass]
      _ = _ := by simp
  rw [he] at hm
  have hs : 0 < S.card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at hm
    exact (exp_pos _).not_ge hm
  have ht := log_le_log (exp_pos _) hm
  rw [log_exp, log_mul (by positivity) (exp_pos _).ne', log_exp] at ht
  have h0 : restrictWeight u Sᶜ = fun _ => 0 := by
    ext a
    have ha : (Sᶜ.equivFin.symm a).1 ∉ S := Finset.mem_compl.mp (Sᶜ.equivFin.symm a).2
    exact (hbin _).resolve_right fun h => ha (mem_filter.mpr ⟨mem_univ _, h⟩)
  have h1 : restrictWeight u S = fun _ => 1 := by
    ext a
    exact (mem_filter.mp (S.equivFin.symm a).2).2
  rw [M_var_any_split_subset hu S, h0, h1, M_var_any_append_zero (fun _ => zero_le_one),
    M_var_any_ones]
  linarith [hc S.card hs]

private lemma lower_by_level {c : ℝ} (hc0 : -1 ≤ c)
    (hc : ∀ n : ℕ, 0 < n → log n + c ≤ Mk_val n)
    (l : ℕ) {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hmin : ∀ i, u i = 0 ∨ (1/2:ℝ)^l ≤ u i)
    {τ : ℝ} (hτ : 256 ≤ τ) (hm : exp (-c) ≤ ∑ i, weightMass τ (u i)) :
    τ - exp (-τ/4) ≤ M_var_any u := by
  induction l generalizing k τ with
  | zero =>
    have hbin (i) : u i = 0 ∨ u i = 1 := by
      rcases hmin i with h|h
      · exact Or.inl h
      · rw [pow_zero] at h; exact Or.inr (le_antisymm (hu1 i) h)
    exact (sub_le_self _ (exp_pos _).le).trans (binary_lower hu hbin hm hc)
  | succ l ih =>
    obtain ⟨t, htτ, he⟩ := exists_weight_threshold u c hm
    have ht := hτ.trans htτ
    let δ := exp (-t/4)
    let T := t-δ
    let p := weightMass T (1/2)
    let S := univ.filter (fun i => 1/2 < u i)
    let L := ∑ i ∈ S, weightMass T (u i)
    have hδ : 0 < δ := exp_pos _
    have hδ1 : δ ≤ 1 := exp_le_one_iff.mpr (by linarith)
    have hT : 1 ≤ T := by unfold T; linarith
    have hp : 0 < p := by unfold p weightMass; rw [ite_eq_left (by norm_num : (0:ℝ) < 1/2)]; exact exp_pos _
    have hs (i) (hi : i ∈ S) : 1/2 < u i := (mem_filter.mp hi).2
    have hL : 0 ≤ L := sum_nonneg fun _ _ => weightMass_nonneg _ _
    have hL' : L ≤ 27 := by
      have h := sum_le_sum (s := S)
        (fun i hi => (shift_heavy_mass (t := t) (hs i hi) (hu1 i) hδ.le hδ1).2)
      rw [← Finset.mul_sum] at h
      have hsum := sum_le_univ_sum_of_nonneg (s := S) (fun i => weightMass_nonneg t (u i))
      rw [he] at hsum
      exact h.trans (by linarith [exp_le_exp.mpr (show -c ≤ 1 by linarith), Real.exp_one_lt_d9])
    let j := ⌈L / p⌉₊
    have hj : L ≤ j*p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
    have hj' : |(j:ℝ)*p-L| ≤ p := by
      rw [abs_of_nonneg (sub_nonneg.mpr hj)]
      have h : (j:ℝ) < L/p+1 := Nat.ceil_lt_add_one (div_nonneg hL hp.le)
      have hh := mul_lt_mul_of_pos_right h hp
      rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh
      linarith
    let v := (2:ℝ) • halfFill u S j
    have hv0 (i) : 0 ≤ v i := mul_nonneg (by norm_num) (halfFill_nonneg hu S j i)
    have hv (i) : v i ≤ 1 ∧ (v i = 0 ∨ (1/2:ℝ)^l ≤ v i) := by
      unfold v; simp only [Pi.smul_apply, smul_eq_mul, halfFill]
      refine Fin.addCases ?_ ?_ i
      · intro a; rw [Fin.append_left]
        by_cases h : 1/2 < u a
        · rw [ite_eq_left (show a ∈ S from mem_filter.mpr ⟨Finset.mem_univ _, h⟩), mul_zero]
          exact ⟨zero_le_one, Or.inl rfl⟩
        · rw [ite_eq_right (show a ∉ S from fun h' => h (hs a h'))]
          refine ⟨by linarith, ?_⟩
          rcases hmin a with ha|ha
          · exact Or.inl (by rw [ha, mul_zero])
          · rw [pow_succ] at ha; exact Or.inr (by linarith)
      · intro a
        rw [Fin.append_right]
        have h := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := l)
        exact ⟨by norm_num, Or.inr (by linarith)⟩
    have hmass : exp (-c) ≤ ∑ i, weightMass (2*t-δ) (v i) := by
      rw [← he]
      exact fill_mass hδ.le hδ1 hu1 S hs j hj
    have hi := ih hv0 (fun i => (hv i).1) (fun i => (hv i).2) (by linarith : 256 ≤ 2*t-δ) hmass
    unfold v at hi
    rw [M_var_any_smul (by norm_num)] at hi
    have hsmall : exp (-(2*t-δ)/4) ≤ δ/2 := by
      have h : exp (-(2*t-δ)/4) ≤ exp (-t/4-1) := exp_le_exp.mpr (by linarith)
      rw [exp_sub] at h
      exact h.trans (div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith [Real.exp_one_gt_d9]))
    have hr := adaptive_half_rounding hT hu hu1 S (fun i hi' => (hs i hi').le) j (exp_pos (-t/2))
    have herr := rounding_error ht hL hL' hp.le
      (weightMass_le (by linarith : 0 ≤ T) (by norm_num : (1/2:ℝ) ≤ 1)) hj'
    have hmain : T ≤ M_var_any u := by
      by_contra! h
      dsimp only at hr herr
      rw [max_eq_left (sub_nonpos.mpr h.le)] at hr
      have hx := (le_max_right _ _).trans hr
      unfold T at hx
      change _ ≤ δ / 8 at herr
      linarith
    exact (sub_le_sub htτ (exp_le_exp.mpr (by linarith : -t/4 ≤ -τ/4))).trans hmain

/-- Uniform implicit lower bound. The error tends to zero exponentially and is
independent of both the number of weights and the smallest positive weight. -/
theorem implicit_lower {c : ℝ} (hc0 : -1 ≤ c)
    (hc : ∀ n : ℕ, 0 < n → log n + c ≤ Mk_val n)
    {u : Fin k → ℝ} (hu : ∀ i, 0 < u i) (hu1 : ∀ i, u i ≤ 1)
    {τ : ℝ} (hτ : 256 ≤ τ) (hm : exp (-c) ≤ ∑ i, exp (-τ/u i)) :
    τ - exp (-τ/4) ≤ M_var_any u := by
  have he : ∀ᶠ l : ℕ in atTop, ∀ i, (1/2:ℝ)^l ≤ u i := by
    rw [eventually_all]
    intro i
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually
      (ge_mem_nhds (hu i)))
  obtain ⟨l, hl⟩ := he.exists
  apply lower_by_level hc0 hc l (fun i => (hu i).le) hu1 (fun i => Or.inr (hl i)) hτ
  simpa only [weightMass, hu, ↓reduceIte] using hm

end MaynardTaoAnalytic
