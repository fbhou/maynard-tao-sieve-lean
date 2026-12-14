module

public import MaynardTaoAnalytic.FifthRounding

@[expose] public section

/-! Paper IV, Theorem 1.2(a), sharp lower error. Replacing weights above
one fifth by a matching mass of fifths raises the rescaled threshold enough
to absorb the error in the rough uniform estimate in a single step. -/
namespace MaynardTaoAnalytic
open Real Set Filter Finset
open scoped Classical

variable {k : ℕ}

lemma implicit_lower_zero_weights {u : Fin k → ℝ} (hu : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    {t : ℝ} (ht : 256 ≤ t) (hm : exp (-sieveConstant) ≤ ∑ i, weightMass t (u i)) :
    t - exp (-t/4) ≤ M_var_any u := by
  let S := univ.filter fun i => 0 < u i
  have h0 : restrictWeight u Sᶜ = fun _ => 0 := by
    ext i
    let j := (Sᶜ.equivFin.symm i).val
    have hj : j ∉ S := Finset.mem_compl.mp (Sᶜ.equivFin.symm i).property
    exact le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨Finset.mem_univ _,h⟩)) (hu j)
  have hp (i) : 0 < restrictWeight u S i := (mem_filter.mp (S.equivFin.symm i).property).2
  rw [M_var_any_split_subset hu S, h0, M_var_any_append_zero (fun i => (hp i).le)]
  refine implicit_lower (by linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])
    sieveConstant_spec.2.2 hp (fun _ => hu1 _) ht (hm.trans_eq ?_)
  calc
    _ = ∑ i ∈ S, weightMass t (u i) := by
       symm
       refine sum_subset (Finset.filter_subset _ _) fun i _ hi => ?_
       have h : ¬ 0 < u i := fun h => hi (mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
       simp [weightMass,h]
    _ = ∑ i : S, weightMass t (u i) := Finset.sum_attach S (fun i => weightMass t (u i)) |>.symm
    _ = _ := by
      symm
      refine Fintype.sum_equiv S.equivFin.symm _ _ fun i => ?_
      change exp (-t/restrictWeight u S i) = weightMass t (restrictWeight u S i)
      rw [weightMass, ite_eq_left (hp i)]

private lemma shift_fifth {x t δ : ℝ} (hx : 1/5 < x) (hx1 : x ≤ 1)
    (hd : 0 ≤ δ) (hd1 : δ ≤ 1/5) :
    weightMass t x ≤ exp (-δ)*weightMass (t-δ) x ∧
    weightMass (t-δ) x ≤ 3 * weightMass t x := by
  have hp : 0 < x := by linarith
  rw [weightMass, weightMass, ite_eq_left hp, ite_eq_left hp, ← exp_add]
  constructor
  · apply exp_le_exp.mpr
    rw [add_div_eq_mul_add_div _ _ hp.ne']
    exact div_le_div_of_nonneg_right (by nlinarith) hp.le
  · have he : exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right he (exp_pos _).le)
    rw [← exp_add, add_div_eq_mul_add_div _ _ hp.ne']
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hp.le)

private lemma fill_fifth {t δ : ℝ} (hd : 0 ≤ δ) (hd1 : δ ≤ 1/5)
    {u : Fin k → ℝ} (hu1 : ∀ i, u i ≤ 1)
    (S : Finset (Fin k)) (hs : ∀ i ∈ S, 1/5 < u i) (j : ℕ)
    (hj : (∑ i ∈ S, weightMass (t-δ) (u i)) ≤ (j:ℝ)*weightMass (t-δ) (1/5)) :
    (∑ i, weightMass t (u i)) ≤
      ∑ i, weightMass (5*t-4*δ) ((5:ℝ)*fifthFill u S j i) := by
  rw [Fin.sum_univ_add]
  simp only [fifthFill, Fin.append_left, Fin.append_right, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_filter_add_sum_filter_not univ (fun i => i ∈ S), filter_mem_eq_inter, Finset.univ_inter, add_comm]
  apply add_le_add
  · rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hi, weightMass]
    · simp only [hi, not_false_eq_true, ↓reduceIte]
      have he : weightMass (5*t-4*δ) (5*u i) = weightMass (t-4*δ/5) (u i) := by
        unfold weightMass
        simp only [mul_pos_iff_of_pos_left (by norm_num : (0:ℝ) < 5)]
        split_ifs with h
        · congr 1; field_simp
        · rfl
      rw [he]; exact weightMass_antitone (by linarith) _
  · have h := sum_le_sum (s := S) (fun i hi => (shift_fifth (t := t) (hs i hi) (hu1 i) hd hd1).1)
    rw [← Finset.mul_sum] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hj (exp_pos _).le).trans_eq ?_)
    rw [mul_left_comm, weightMass, weightMass, ite_eq_left (by norm_num : (0:ℝ) < 1/5),
      ite_eq_left (by norm_num : (0:ℝ) < 5*(1/5)), ← exp_add]
    congr 2; ring



private lemma mass_bound : exp (-sieveConstant) ≤ 3 := by
  refine (exp_le_exp.mpr (show -sieveConstant ≤ 1 by
    linarith [sieveConstant_spec.1.1,eulerMascheroniConstant_lt_two_thirds])).trans ?_
  linarith [exp_one_lt_d9]

private lemma root_size {t : ℝ} (ht : 256 ≤ t) {u : Fin k → ℝ}
    (hu1 : ∀ i, u i ≤ 1) (hmax : ∃ i, u i = 1)
    (hm : (∑ i, weightMass t (u i)) = exp (-sieveConstant)) :
    let r := sqrt (∑ i, weightMass t (u i)^2)
    exp (-t) ≤ r ∧ 2000*r ≤ 1/5 := by
  intro r
  have hr : r^2 = ∑ i, weightMass t (u i)^2 := Real.sq_sqrt (by positivity)
  obtain ⟨i,hi⟩ := hmax
  constructor
  · have h := single_le_sum (s := univ) (f := fun j => weightMass t (u j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    rw [hi, show weightMass t 1 = exp (-t) by simp [weightMass], ← hr] at h
    exact le_of_sq_le_sq h (sqrt_nonneg _)
  · have hupper : r^2 ≤ exp (-t) * exp (-sieveConstant) := by
      rw [hr, ← hm, Finset.mul_sum]
      exact sum_le_sum fun j _ => by
        rw [sq]; exact mul_le_mul_of_nonneg_right (weightMass_le (by linarith) (hu1 j))
          (weightMass_nonneg _ _)
    have h10 : 1000000000 ≤ exp t := by
      refine le_trans ?_ (exp_le_exp.mpr (by linarith : (22:ℝ) ≤ t))
      rw [show (22:ℝ) = (22:ℕ)*1 by norm_num, exp_nat_mul]
      exact le_trans (by norm_num : (1000000000:ℝ) ≤ (2.7:ℝ)^22)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)
    have hneg : exp (-t) ≤ 1/1000000000 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h10
    have hs := hupper.trans (mul_le_mul hneg mass_bound (exp_pos _).le (by norm_num))
    nlinarith

/-- Explicit lower half of the implicit formula. The bound is uniform in
the dimension and all positive weights, including arbitrarily small ones. -/
theorem implicit_lower_sharp {u : Fin k → ℝ} (hu : ∀ i, 0 < u i)
    (hu1 : ∀ i, u i ≤ 1) (hmax : ∃ i, u i = 1)
    {t : ℝ} (ht : 256 ≤ t) (he : (∑ i, exp (-t/u i)) = exp (-sieveConstant)) :
    t - 2000 * sqrt (∑ i, exp (-(2*t)/u i)) ≤ M_var_any u := by
  have hm : (∑ i, weightMass t (u i)) = exp (-sieveConstant) := by
    simpa only [weightMass, hu, ↓reduceIte] using he
  have hh (i) : exp (-(2*t)/u i) = weightMass t (u i)^2 := by
    rw [weightMass, ite_eq_left (hu i), sq, ← exp_add]; congr 1; ring
  simp_rw [hh]
  let r := sqrt (∑ i, weightMass t (u i)^2)
  let δ := 2000*r
  let T := t-δ
  let p := weightMass T (1/5)
  let S := univ.filter fun i => 1/5 < u i
  let L := ∑ i ∈ S, weightMass T (u i)
  let V := ∑ i ∈ S, weightMass T (u i)^2
  obtain ⟨hr,hδ⟩ := root_size ht hu1 hmax hm
  change exp (-t) ≤ r at hr
  change δ ≤ 1/5 at hδ
  have hr0 := (exp_pos _).trans_le hr
  have hδ0 : 0 ≤ δ := by unfold δ; positivity
  have ht0 : 2 ≤ T := by unfold T; linarith
  have hp : 0 < p := by unfold p weightMass; rw [ite_eq_left (by norm_num : (0:ℝ) < 1/5)]; exact exp_pos _
  have hpr : p ≤ r := by
    refine le_trans ?_ hr
    unfold p T weightMass
    rw [ite_eq_left (by norm_num : (0:ℝ)<1/5), exp_le_exp]; linarith
  have hs (i) (hi : i ∈ S) : 1/5 < u i := (mem_filter.mp hi).2
  have hshift (i) (hi : i ∈ S) : weightMass T (u i) ≤ 3 * weightMass t (u i) :=
    (shift_fifth (t := t) (hs i hi) (hu1 i) hδ0 hδ).2
  have hL : 0 ≤ L := sum_nonneg fun _ _ => weightMass_nonneg _ _
  have hL9 : L ≤ 9 := by
    have h := sum_le_sum hshift
    rw [← Finset.mul_sum] at h
    have h' := sum_le_univ_sum_of_nonneg (s := S) (fun i => weightMass_nonneg t (u i))
    rw [hm] at h'
    exact h.trans (by linarith [mass_bound])
  have hV : V ≤ 9*r^2 := by
    have hr2 : r^2 = ∑ i, weightMass t (u i)^2 := sq_sqrt (by positivity)
    rw [hr2, Finset.mul_sum]
    refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := S) (fun i =>
      show 0 ≤ 9*weightMass t (u i)^2 by positivity))
    exact sum_le_sum fun i hi => by
      linarith [pow_le_pow_left₀ (weightMass_nonneg _ _) (hshift i hi) 2]
  let j := ⌈L/p⌉₊
  have hj : L ≤ j*p := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hj' : (j:ℝ)*p-L ≤ r := by
    have h : (j:ℝ) < L/p+1 := Nat.ceil_lt_add_one (div_nonneg hL hp.le)
    have hh' := mul_lt_mul_of_pos_right h hp
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hh'
    linarith
  have htotal : (∑ i, weightMass (T+1) (u i)) + j*p ≤ 100 := by
    have h := sum_le_sum (s := univ) fun i _ =>
      weightMass_antitone (by unfold T; linarith : t ≤ T+1) (u i)
    rw [hm] at h
    have hsmall : 2000*r ≤ 1/5 := hδ
    linarith [mass_bound]
  let v := (5:ℝ) • fifthFill u S j
  have hv0 (i) : 0 ≤ v i := mul_nonneg (by norm_num) (fifthFill_nonneg (fun j => (hu j).le) S j i)
  have hv1 (i) : v i ≤ 1 := by
    unfold v; simp only [Pi.smul_apply, smul_eq_mul, fifthFill]
    refine Fin.addCases ?_ ?_ i
    · intro a; rw [Fin.append_left]; split_ifs with h
      · norm_num
      · have h' : ¬ 1/5 < u a := fun ha => h (mem_filter.mpr ⟨Finset.mem_univ _,ha⟩)
        linarith
    · intro a; rw [Fin.append_right]; norm_num
  have hmass : exp (-sieveConstant) ≤ ∑ i, weightMass (5*t-4*δ) (v i) := by
    rw [← hm]
    exact fill_fifth hδ0 hδ hu1 S hs j hj
  have hi := implicit_lower_zero_weights hv0 hv1 (by linarith : 256 ≤ 5*t-4*δ) hmass
  unfold v at hi
  rw [M_var_any_smul (by norm_num)] at hi
  have hsmall : exp (-(5*t-4*δ)/4) ≤ r := (exp_le_exp.mpr (by linarith : -(5*t-4*δ)/4 ≤ -t)).trans hr
  have hcost : 54/(2*r)*(((j:ℝ)*p-L)^2 + V + r^2) ≤ 297*r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith [pow_le_pow_left₀ (sub_nonneg.mpr hj) hj' 2]
  have hrnd := adaptive_variance_bound ht0 (fun i => (hu i).le) hu1 S
    (fun i hi' => (hs i hi').le) j htotal hr0
  change T ≤ M_var_any u
  by_contra! h
  dsimp only at hrnd
  rw [max_eq_left (sub_nonpos.mpr h.le)] at hrnd
  have hlow := (le_max_right _ _).trans hrnd
  have hh' : M_var_any (fifthFill u S j) - T ≤ 297*r := hlow.trans (by rw [zero_add]; exact hcost)
  unfold T at hh'
  unfold δ at hh' hi
  linarith

end MaynardTaoAnalytic
