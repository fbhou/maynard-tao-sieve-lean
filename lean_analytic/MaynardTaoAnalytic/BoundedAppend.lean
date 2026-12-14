module

public import MaynardTaoAnalytic.SharpImplicitLower

@[expose] public section

/-! Paper IV. Uniform cost for a bounded tail, including entries above one.
The finite comparison also covers an arbitrary number of appended weights
as long as the total exponential mass stays bounded. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Finset
open scoped Classical

lemma mass_mono_weight {T x y : ℝ} (ht : 0 ≤ T) (hxy : x ≤ y) :
    weightMass T x ≤ weightMass T y := by
  by_cases hx : 0 < x
  · rw [weightMass, weightMass, ite_eq_left hx, ite_eq_left (hx.trans_le hxy), exp_le_exp,
      neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left ht hx hxy
  rw [weightMass, ite_eq_right hx]; exact weightMass_nonneg _ _

lemma append_mono_core {k m : ℕ} {u : Fin k → ℝ} {b : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hb : ∀ i, 0 ≤ b i) :
    M_var_any u ≤ M_var_any (Fin.append u b) := by
  rw [← M_var_any_append_zero (m := m) hu]
  apply M_var_any_mono
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hu]
  · intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hb]

private lemma unscaled_append_cost {k m : ℕ} {u : Fin k → ℝ} {b : Fin m → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hb : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) {T : ℝ} (ht : 2 ≤ T)
    (hm : (∑ i, weightMass T (u i)) + (∑ i, weightMass T (b i)) ≤ 100) :
    max 0 (M_var_any (Fin.append u b)-T) ≤ max 0 (M_var_any u-T) + 54*∑ i, weightMass T (b i) := by
  induction m with
  | zero =>
    have h0 : b = fun _ => 0 := funext fun i => i.elim0
    rw [h0, M_var_any_append_zero hu]
    simp
  | succ m ih =>
    let v (i : Fin m) := b i.castSucc
    let x := b (Fin.last m)
    have he : Fin.snoc (α := fun _ => ℝ) v x = b := by
      ext j; refine Fin.lastCases ?_ ?_ j <;> simp [v,x]
    have ha : ∀ i, 0 ≤ Fin.append u v i := by
      intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hu,v,hb]
    have ha1 : ∀ i, Fin.append u v i ≤ 1 := by
      intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [hu1,v,hb1]
    rw [Fin.sum_univ_castSucc] at hm
    have hm1 : (∑ i, weightMass (T+1) (Fin.append u v i)) + weightMass (T+1) x ≤ 100 := by
      refine (add_le_add (sum_le_sum (fun i _ => weightMass_antitone (by linarith : T ≤ T+1) _))
        (weightMass_antitone (by linarith : T ≤ T+1) _)).trans ?_
      rw [Fin.sum_univ_add]
      simpa only [Fin.append_left, Fin.append_right, v,x,add_assoc] using hm
    have hstep := slack_excess_step ht (hb (Fin.last m)) (hb1 (Fin.last m)) ha ha1 hm1
    have hprev := ih (b := v) (fun i => hb _) (fun i => hb1 _) (by
      unfold v; linarith [weightMass_nonneg T (b (Fin.last m))])
    rw [show Fin.append u b = Fin.snoc (Fin.append u v) x by rw [← Fin.append_snoc, he],
      Fin.sum_univ_castSucc]
    unfold v at hprev hstep ⊢; unfold x
    linarith

/-- Uniform over arbitrary finite nonnegative cores and tails, with an
absolute constant after scaling by a common upper bound. -/
theorem bounded_append_cost {k m : ℕ} {u : Fin k → ℝ} {b : Fin m → ℝ}
    {K T : ℝ} (hK : 0 < K) (ht : 2*K ≤ T) (ht' : T ≤ M_var_any u)
    (hu : ∀ i, 0 ≤ u i) (huK : ∀ i, u i ≤ K)
    (hb : ∀ i, 0 ≤ b i) (hbK : ∀ i, b i ≤ K)
    (hm : (∑ i, weightMass T (u i)) + (∑ i, weightMass T (b i)) ≤ 100) :
    0 ≤ M_var_any (Fin.append u b) - M_var_any u ∧
      M_var_any (Fin.append u b) - M_var_any u ≤ 54*K*∑ i, weightMass T (b i) := by
  have hmass (x : ℝ) : weightMass (T/K) (K⁻¹*x) = weightMass T x := by
    unfold weightMass
    simp only [mul_pos_iff_of_pos_left (inv_pos.mpr hK)]
    split_ifs with hx
    · congr 1; field_simp
    · rfl
  have hle := unscaled_append_cost (u := K⁻¹ • u) (b := K⁻¹ • b)
    (fun i => mul_nonneg (inv_nonneg.mpr hK.le) (hu i))
    (fun i => by rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_le_one hK]; exact huK i)
    (fun i => mul_nonneg (inv_nonneg.mpr hK.le) (hb i))
    (fun i => by rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_le_one hK]; exact hbK i)
    ((le_div_iff₀ hK).mpr ht) (by simpa only [Pi.smul_apply, smul_eq_mul, hmass] using hm)
  have he : Fin.append (K⁻¹ • u) (K⁻¹ • b) = K⁻¹ • Fin.append u b := by
    ext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  rw [he, M_var_any_smul (inv_pos.mpr hK).le, M_var_any_smul (inv_pos.mpr hK).le,
    inv_mul_eq_div, inv_mul_eq_div, max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_right ht' hK.le))] at hle
  simp only [Pi.smul_apply, smul_eq_mul, hmass] at hle
  refine ⟨sub_nonneg.mpr (append_mono_core hu hb), ?_⟩
  have h := (le_max_right _ _).trans hle
  field_simp at h
  linarith

private lemma mass_of_units {n : ℕ} (hn : 1 ≤ n) :
    (n:ℝ)*exp (-Mk_val n) ≤ 3 := by
  have h := sieveConstant_spec.2.2 n hn
  have hc : -1 ≤ sieveConstant := by
    linarith [sieveConstant_spec.1.1,Real.eulerMascheroniConstant_lt_two_thirds]
  have h' := Real.exp_le_exp.mpr (by linarith : log n + -Mk_val n ≤ 1)
  rw [exp_add, exp_log (by positivity)] at h'
  linarith [exp_one_lt_d9]

/-- A bounded growing tail has linear cost in its total exponential mass
in the small-mass regime, on either side of one. -/
theorem growing_tail_small_mass {n h : ℕ} {b : Fin h → ℝ} {K : ℝ}
    (hn : 1 ≤ n) (hK : 1 ≤ K) (hM : 2*K ≤ Mk_val n)
    (hb : ∀ i, 0 ≤ b i) (hbK : ∀ i, b i ≤ K)
    (hQ : ∑ i, weightMass (Mk_val n) (b i) ≤ 97) :
    let M := M_var_any (Fin.append (fun _ : Fin n => (1:ℝ)) b)
    0 ≤ M-Mk_val n ∧ M-Mk_val n ≤ 54*K*∑ i, weightMass (Mk_val n) (b i) := by
  have h := bounded_append_cost (u := fun _ : Fin n => (1:ℝ)) (b := b)
    (by linarith : 0 < K) hM (M_var_any_ones n).ge (fun _ => zero_le_one)
    (fun _ => hK) hb hbK (by
      have h1 : weightMass (Mk_val n) 1 = exp (-Mk_val n) := by simp [weightMass]
      simp only [h1,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      linarith [mass_of_units hn])
  rw [M_var_any_ones] at h; exact h


lemma Mk_val_tendsto_atTop : Tendsto Mk_val atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ sieveConstant
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact sieveConstant_spec.2.2 n hn

lemma tail_factor_estimate {n : ℕ} (hn : 1 ≤ n) {A : ℝ} (ha : 0 < A) :
    exp (-Mk_val n/A) ≤ exp (1/A) / (n:ℝ)^A⁻¹ := by
  have hc : -1 ≤ sieveConstant := by
    linarith [sieveConstant_spec.1.1, eulerMascheroniConstant_lt_two_thirds]
  rw [Real.rpow_def_of_pos (by positivity : (0:ℝ) < n), ← exp_sub, exp_le_exp]
  have h := sieveConstant_spec.2.2 n hn
  field_simp
  linarith

private lemma tail_sum_le {m : ℕ} {b : Fin m → ℝ} {A T : ℝ} (ha : 0 < A)
    (ht : 0 ≤ T) (hu : ∀ i, b i ≤ A) :
    ∑ i, weightMass T (b i) ≤ m*exp (-T/A) := by
  have he : weightMass T A = exp (-T/A) := by rw [weightMass, ite_eq_left ha]
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, he] using
    sum_le_sum (s := univ) (fun i _ => mass_mono_weight ht (hu i))

/-- Paper IV, appending finitely many bounded coordinates. The cutoff in
r precedes both arbitrary lists, making uniformity explicit. -/
theorem finite_bounded_append (p m : ℕ) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ r : ℕ in atTop, ∀ (v : Fin p → ℝ) (b : Fin m → ℝ),
      (∀ i, 0 ≤ v i) → (∀ i, v i ≤ 1) → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ A) →
      let u := Fin.append (fun _ : Fin r => (1:ℝ)) v
      0 ≤ M_var_any (Fin.append u b)-M_var_any u ∧
        M_var_any (Fin.append u b)-M_var_any u ≤
          (54 * max 1 A * m * exp (1/A)) / (r:ℝ)^A⁻¹ := by
  let K := max 1 A
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 0 < K := by linarith
  have ht : Tendsto (fun n => exp (-Mk_val n/A)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Mk_val_tendsto_atTop.atTop_div_const ha)
  have h1 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp Mk_val_tendsto_atTop).const_mul (p:ℝ)
  have h2 := ht.const_mul (m:ℝ)
  rw [mul_zero] at h1 h2
  filter_upwards [eventually_ge_atTop 1, Mk_val_tendsto_atTop.eventually (eventually_ge_atTop (2*K)),
    h1.eventually (ge_mem_nhds zero_lt_one), h2.eventually (ge_mem_nhds zero_lt_one)]
    with r hr hrK hsmall hsmall'
  intro v b hv hv1 hb hbA u
  have hu (i) : 0 ≤ u i := by
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [u,hv]
  have huK (i) : u i ≤ K := by
    apply le_trans _ hK
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [u,hv1]
  have hv' := tail_sum_le zero_lt_one (Mk_val_nonneg r) hv1
  rw [div_one] at hv'
  have hb' := tail_sum_le ha (Mk_val_nonneg r) hbA
  have hm : (∑ i, weightMass (Mk_val r) (u i)) + (∑ i, weightMass (Mk_val r) (b i)) ≤ 100 := by
    have he : weightMass (Mk_val r) 1 = exp (-Mk_val r) := by simp [weightMass]
    rw [Fin.sum_univ_add]
    simp only [u,Fin.append_left,Fin.append_right,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    change (p:ℝ)*exp (-Mk_val r) ≤ 1 at hsmall
    linarith [mass_of_units hr]
  have h := bounded_append_cost hK' hrK (prefix_Mk_le hv) hu huK hb
    (fun i => (hbA i).trans (le_max_right _ _)) hm
  refine ⟨h.1,h.2.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left
    (tail_factor_estimate hr ha) (Nat.cast_nonneg _))) (by positivity : 0 ≤ 54*K)).trans_eq ?_
  unfold K; ring

/-- Vanishing excess for subcritical counts, for any positive fixed weight. -/
theorem subcritical_two_class_along {b : ℝ} (hb : 0 < b) {r h : ℕ → ℕ}
    (hr : Tendsto r atTop atTop)
    (hh : Tendsto (fun n : ℕ => (h n:ℝ) / (r n:ℝ)^b⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => twoClassM b (r n) (h n) - Mk_val (r n)) atTop (𝓝 0) := by
  let K := max 1 b
  have hK : 1 ≤ K := le_max_left _ _
  let Q (n : ℕ) := ∑ _ : Fin (h n), weightMass (Mk_val (r n)) b
  have hq : Tendsto Q atTop (𝓝 0) := by
    have ht := hh.mul_const (exp (1/b))
    rw [zero_mul] at ht
    refine squeeze_zero' (Eventually.of_forall fun n => sum_nonneg fun _ _ => weightMass_nonneg _ _) ?_ ht
    filter_upwards [hr.eventually (eventually_ge_atTop 1)] with n hn
    unfold Q
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, weightMass, ite_eq_left hb]
    exact (mul_le_mul_of_nonneg_left (tail_factor_estimate hn hb) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hmain : ∀ᶠ n in atTop, 0 ≤ twoClassM b (r n) (h n)-Mk_val (r n) ∧
      twoClassM b (r n) (h n)-Mk_val (r n) ≤ 54*K*Q n := by
    filter_upwards [hr.eventually (eventually_ge_atTop 1), hq.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<97)),
      (Mk_val_tendsto_atTop.comp hr).eventually (eventually_ge_atTop (2*K))] with n hn he hM
    exact growing_tail_small_mass (b := fun _ : Fin (h n) => b) hn hK hM (fun _ => hb.le)
      (fun _ => le_max_right _ _) he
  exact squeeze_zero' (hmain.mono fun _ h => h.1) (hmain.mono fun _ h => h.2)
    (by simpa using hq.const_mul (54*K))

theorem subcritical_two_class {b : ℝ} (hb : 0 < b) {h : ℕ → ℕ}
    (hh : Tendsto (fun n : ℕ => (h n:ℝ) / (n:ℝ)^b⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => twoClassM b n (h n) - Mk_val n) atTop (𝓝 0) := by
  exact subcritical_two_class_along (r := id) hb tendsto_id hh

lemma twoClassM_swap {b : ℝ} (hb : 0 < b) (n h : ℕ) :
    twoClassM b n h = b * twoClassM b⁻¹ h n := by
  let e : Fin (n+h) ≃ Fin (h+n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin h)).trans finSumFinEquiv)
  let v := Fin.append (fun _ : Fin h => (1:ℝ)) (fun _ : Fin n => b⁻¹)
  have hv : ∀ i, 0 ≤ v i := by
    intro i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [v,hb.le]
  have he : Fin.append (fun _ : Fin n => (1:ℝ)) (fun _ : Fin h => b) = b • (v ∘ e) := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [v,e,hb.ne']
  unfold twoClassM
  rw [he, M_var_any_smul hb.le, M_var_any_congr_equiv e hv]

/-- Supercritical dominance follows by interchanging the two coordinate
classes, including when the sequence of appended counts is not monotone. -/
theorem supercritical_two_class {b : ℝ} (hb : 0 < b) {h : ℕ → ℕ}
    (hh : Tendsto (fun n : ℕ => (h n:ℝ) / (n:ℝ)^b⁻¹) atTop atTop) :
    Tendsto (fun n => twoClassM b n (h n) - b*Mk_val (h n)) atTop (𝓝 0) := by
  have ht : Tendsto h atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    refine tendsto_atTop_mono' atTop ?_ hh
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow
      (by exact_mod_cast hn) (inv_nonneg.mpr hb.le))
  have hsmall : Tendsto (fun n : ℕ => (n:ℝ)/(h n:ℝ)^(b⁻¹)⁻¹) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp ((tendsto_rpow_atTop hb).comp hh)).congr fun n => ?_
    simp only [Function.comp_apply, inv_inv]
    rw [Real.div_rpow (Nat.cast_nonneg (h n)) (by positivity : 0 ≤ (n:ℝ)^b⁻¹),
      Real.rpow_inv_rpow (Nat.cast_nonneg n) hb.ne', inv_div]
  have h' := subcritical_two_class_along (r := h) (h := id) (inv_pos.mpr hb) ht hsmall
  simpa only [id_eq, mul_zero, mul_sub, twoClassM_swap hb] using h'.const_mul b

end MaynardTaoAnalytic
