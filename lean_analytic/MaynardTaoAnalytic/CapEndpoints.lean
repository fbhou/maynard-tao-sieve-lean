module

public import MaynardTaoAnalytic.ThresholdRoundingAndCliqueCollapse

@[expose] public section

/-! Paper III, Certificate B. Kernel computation for the 33 complementary
block endpoints. These are witnesses, not trusted numerical hypotheses. -/
namespace MaynardTaoAnalytic
open Real Finset

/-- Numerator of the degree-14 exponential truncation over 14! b^14. -/
def expNumerator (a b : ℕ) :=
  87178291200 * a^0 * b^14 +
  87178291200 * a^1 * b^13 +
  43589145600 * a^2 * b^12 +
  14529715200 * a^3 * b^11 +
  3632428800 * a^4 * b^10 +
  726485760 * a^5 * b^9 +
  121080960 * a^6 * b^8 +
  17297280 * a^7 * b^7 +
  2162160 * a^8 * b^6 +
  240240 * a^9 * b^5 +
  24024 * a^10 * b^4 +
  2184 * a^11 * b^3 +
  182 * a^12 * b^2 +
  14 * a^13 * b^1 +
  1 * a^14 * b^0

private def expTest (a b c d : ℕ) : Prop :=
  d * (87178291200 * b^14) < c * expNumerator a b

lemma expNumerator_le (a b : ℕ) (hb : 0 < b) :
    (expNumerator a b : ℝ) / (87178291200 * (b:ℝ)^14) ≤ exp ((a:ℝ)/b) := by
  have he : (expNumerator a b : ℝ) / (87178291200 * (b:ℝ)^14) =
      ∑ i ∈ range 15, ((a:ℝ)/b)^i / (Nat.factorial i : ℝ) := by
    norm_num [expNumerator, sum_range_succ, Nat.factorial]
    field_simp
    ring
  rw [he]
  exact Real.sum_le_exp_of_nonneg (by positivity) _

private lemma expTest_sound {a b c d : ℕ} (hb : 0 < b) (hc : 0 < c)
    (h : expTest a b c d) : (d:ℝ)/c < exp ((a:ℝ)/b) := by
  refine lt_of_lt_of_le ?_ (expNumerator_le a b hb)
  rw [div_lt_div_iff₀ (by positivity) (by positivity), mul_comm _ (c:ℝ)]
  unfold expTest at h
  exact_mod_cast h

/-- (cap numerator in thousandths, upper bound in thousandths, fiber size in
ten-thousandths), for the exact caps used by the rational verifier. -/
def capData : ℕ → ℕ × ℕ × ℕ
  | 4 => (525, 1849, 2313)
  | 5 => (583, 2012, 3021)
  | 6 => (625, 2151, 3581)
  | 7 => (656, 2271, 4018)
  | 8 => (680, 2377, 4369)
  | 9 => (700, 2472, 4670)
  | 10 => (717, 2559, 4933)
  | 11 => (730, 2638, 5137)
  | 12 => (742, 2711, 5328)
  | 13 => (752, 2779, 5489)
  | 14 => (761, 2843, 5636)
  | 15 => (769, 2902, 5767)
  | 16 => (776, 2958, 5883)
  | 17 => (783, 3011, 6000)
  | 18 => (788, 3061, 6084)
  | 19 => (794, 3109, 6185)
  | 20 => (799, 3154, 6270)
  | 21 => (803, 3197, 6338)
  | 22 => (807, 3239, 6406)
  | 23 => (811, 3279, 6475)
  | 24 => (814, 3317, 6527)
  | 25 => (818, 3353, 6596)
  | 26 => (821, 3389, 6648)
  | 27 => (824, 3423, 6700)
  | 28 => (826, 3456, 6735)
  | 29 => (829, 3488, 6788)
  | 30 => (831, 3519, 6823)
  | 31 => (834, 3549, 6875)
  | 32 => (836, 3578, 6910)
  | 33 => (838, 3606, 6946)
  | 34 => (840, 3634, 6981)
  | 35 => (842, 3660, 7016)
  | 36 => (843, 3686, 7034)
  | _ => (0,0,0)

private def endpointChecks (s n u z : ℕ) : Prop :=
  0 < n ∧ n < 1000 ∧ 0 < u ∧ 0 < z ∧ z < 10000 ∧
  expTest (u*(s-1)) (1000*s) 1 s ∧
  expTest ((999999000+n)*(10000-z)) (10000000000*n) z 10000 ∧
  expTest ((999999000+n)*z) (10000000*(1000-n)*u) (10000-z) 10000

set_option maxHeartbeats 1500000 in
private lemma endpointChecks_all {s : ℕ} (h : 4 ≤ s) (h' : s ≤ 36) :
    endpointChecks s (capData s).1 (capData s).2.1 (capData s).2.2 := by
  interval_cases s <;> unfold endpointChecks expTest <;> decide +kernel

private lemma endpoint_log {x z L : ℝ} (hx : 0 < x) (hz : 0 < z) (hz1 : z < 1)
    (he : 1/z < exp (L*(1-z)/x)) : x * (log (1/z)/(1-z)) ≤ L := by
  have h := (log_lt_iff_lt_exp (by positivity : 0 < 1/z)).mpr he
  rw [lt_div_iff₀ hx] at h
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr hz1)]
  linarith

lemma endpoint_Mk {s : ℕ} (hs : 4 ≤ s) :
    Mk_val s ≤ (s:ℝ) * log s / (s-1) := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k+2 := ⟨s-2, by omega⟩
  change M_var (fun _ : Fin (k+2) => 1) ≤ _
  convert Mk_le_k_log_k_div k using 1
  push_cast; ring

/-- All 33 complementary block estimates, including the stability margin.
The sub-cap packing inequalities are separate obligations. -/
theorem cap_endpoints_four_to_thirtysix {s : ℕ} (hs : 4 ≤ s) (hs' : s ≤ 36) :
    let a := ((capData s).1:ℝ)/1000
    0 ≤ a ∧ a < 1 ∧
      M_var ![a, (1-a)*Mk_val s] ≤ 1 - (1/10^6)*(1-a) := by
  have hh := endpointChecks_all hs hs'
  generalize capData s = row at hh ⊢
  obtain ⟨n,u,z⟩ := row
  change endpointChecks s n u z at hh
  obtain ⟨hn, hn', hu, hz, hz', h0, h1, h2⟩ := hh
  intro a
  let U := (u:ℝ)/1000
  let Z := (z:ℝ)/10000
  let L := 1 - (1/10^6)*(1-a)
  have ha0 : 0 < a := by change 0 < (n:ℝ)/1000; positivity
  have ha1 : a < 1 := by
    change (n:ℝ)/1000 < 1
    rw [div_lt_one (by norm_num)]; exact_mod_cast hn'
  have hZ : 0 < Z := by unfold Z; positivity
  have hZ' : Z < 1 := by
    unfold Z; rw [div_lt_one (by norm_num)]; exact_mod_cast hz'
  have hU : 0 < U := by unfold U; positivity
  have hs0 : 0 < s := by omega
  have hs1 : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have hU' : Mk_val s ≤ U := by
    have hb := expTest_sound (by positivity) (by norm_num) h0
    rw [Nat.cast_one, div_one] at hb
    have hlog := (log_lt_iff_lt_exp (by positivity : 0 < (s:ℝ))).mpr hb
    push_cast [Nat.cast_sub (show 1 ≤ s by omega)] at hlog
    rw [lt_div_iff₀ (by positivity)] at hlog
    refine (endpoint_Mk hs).trans ?_
    rw [div_le_iff₀ (by linarith)]
    unfold U
    linarith
  have he1 : 1/Z < exp (L*(1-Z)/a) := by
    have hv := expTest_sound (by positivity) hz h1
    rw [show 1/Z = ((10000:ℕ):ℝ)/z by unfold Z; push_cast; field_simp]
    convert hv using 2
    unfold L Z
    change (1 - (1/10^6)*(1-(n:ℝ)/1000))*(1-(z:ℝ)/10000)/((n:ℝ)/1000) = _
    push_cast [Nat.cast_sub hz'.le]
    field_simp; ring
  have he2 : 1/(1-Z) < exp (L*Z/((1-a)*U)) := by
    have hv := expTest_sound (by have : 0 < 1000-n := (by omega); positivity)
      (by omega) h2
    have hzR : (z:ℝ) < 10000 := by exact_mod_cast hz'
    have hnR : (n:ℝ) < 1000 := by exact_mod_cast hn'
    rw [show 1/(1-Z) = ((10000:ℕ):ℝ)/((10000-z:ℕ):ℝ) by
      unfold Z; push_cast [Nat.cast_sub hz'.le]; field_simp]
    convert hv using 2
    unfold L Z U
    change (1 - (1/10^6)*(1-(n:ℝ)/1000))*((z:ℝ)/10000)/((1-(n:ℝ)/1000)*((u:ℝ)/1000)) = _
    push_cast [Nat.cast_sub hn'.le]
    have hn0 : 0 < 1000-(n:ℝ) := by linarith
    have hn1 : 0 < 1-(n:ℝ)/1000 := by linarith
    field_simp; ring
  refine ⟨ha0.le, ha1, M_var_two_le_of_fiber (s := Z) ha0.le
    (mul_nonneg (by linarith) (Mk_val_nonneg _)) (by linarith) hZ hZ'
    (endpoint_log ha0 hZ hZ' he1) ?_⟩
  have h := endpoint_log (mul_pos (sub_pos.mpr ha1) hU) (sub_pos.mpr hZ')
    (show 1-Z < 1 by linarith) (by rw [sub_sub_cancel]; exact he2)
  rw [sub_sub_cancel] at h
  refine le_trans ?_ h
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU' (by linarith))
    (div_nonneg (log_nonneg ((one_le_div (by linarith : 0 < 1-Z)).mpr (by linarith))) hZ.le)

end MaynardTaoAnalytic
