module

public import MaynardTaoAnalytic.RadiusEnclosures
public import MaynardTaoAnalytic.KrylovBounds

@[expose] public section

/-! Paper III, Certificate C. A finite witness for the base threshold
controls every prefix through the derivative bound in log dimension. -/
namespace MaynardTaoAnalytic.Tail
open Real Set Finset Packing
open scoped Classical

noncomputable def logLower (x : ℝ) := 2 * (x + x^3/3 + x^5/5 + x^7/7)

lemma logLower_le {x y : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy : 1+x ≤ y*(1-x)) :
    logLower x ≤ log y := by
  have h1 := Real.sum_range_le_log_div hx hx1 4
  have h2 := log_le_log (div_pos (show 0 < 1+x by linarith) (sub_pos.mpr hx1))
    ((div_le_iff₀ (sub_pos.mpr hx1)).mpr hy)
  norm_num [Finset.sum_range_succ] at h1
  unfold logLower
  linarith

lemma log_index_lower {n j : ℕ} {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (hy : (1+x)*((2:ℝ)^j) ≤ n*(1-x)) :
    j*0.693147 + logLower x ≤ log n := by
  have h0 : 0 < (n:ℝ) := by
    have hp := lt_of_lt_of_le (by positivity : 0 < (1+x)*((2:ℝ)^j)) hy
    exact pos_of_mul_pos_left hp (by linarith)
  have h1 := logLower_le (y := (n:ℝ)/(2^j)) hx hx1 (by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact hy)
  rw [log_div h0.ne' (by positivity), log_pow] at h1
  linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) j),
    Nat.cast_nonneg (α := ℝ) j]

/-- The witness E is below the analytic lower enclosure of the exponential
integral. Both tests are polynomial after multiplication by the denominators. -/
structure BaseTest (n : ℕ) (T : ℝ) where
  j : ℕ
  x : ℝ
  E : ℝ
  hx : 0 ≤ x
  hx1 : x < 1
  hy : (1+x)*((2:ℝ)^j) ≤ n*(1-x)
  he : 3 ≤ E
  small : E * (4*(n:ℝ)^3) ≤ (n+1:ℝ) *
    (4*(n:ℝ)^2 * (j*0.693147 + logLower x - 0.578) + 4*n-1)
  test : T*(n:ℝ)*E + 2*E ≤ (n-1:ℝ)*E^2 + 1.526*n

lemma BaseTest.lower {n : ℕ} {T : ℝ} (h : BaseTest n T) (hn : 36 ≤ n) :
    T ≤ roundingB (1 / (n:ℝ)) := by
  let a := 1 / (n:ℝ)
  have hn' : (36:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have ha : 0 < a := by unfold a; positivity
  have hu : a ≤ 1/36 := one_div_le_one_div_of_le (by norm_num) hn'
  have he0 : 0 < h.E := lt_of_lt_of_le (by norm_num) h.he
  have hE : h.E ≤ radiusE a := by
    refine le_trans ?_ (radiusE_rounding_enclosures ha hu).2.1
    have hlog := log_index_lower h.hx h.hx1 h.hy
    unfold a
    rw [one_div, one_div, inv_inv]
    field_simp
    linarith [h.small, mul_le_mul_of_nonneg_left hlog
      (by positivity : 0 ≤ ((n:ℝ)+1)*(n:ℝ)^2)]
  have hr := he0.trans_le hE
  have hl : T ≤ (1-a)*h.E - 2*a + 1.526/h.E := by
    unfold a
    field_simp
    linarith [h.test]
  have hmono : (1-a)*h.E - 2*a + 1.526/h.E ≤
      (1-a)*radiusE a - 2*a + 1.526/radiusE a := by
    have h0 : 0 ≤ (1-a)*h.E*radiusE a - 1.526 := by
      have h1 : 2 ≤ (1-a)*h.E := by nlinarith [h.he]
      nlinarith [h.he]
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr hE) h0]
  refine hl.trans (hmono.trans ?_)
  change _ ≤ roundingB a
  unfold roundingB
  have hdiff := (radiusE_double_bounds ha).1
  field_simp
  rw [mul_comm a 2]
  linarith [Real.log_two_gt_d9]

lemma rounding_growth {n k : ℕ} (hn : 36 ≤ n) (hnk : n ≤ k) :
    roundingB (1/(n:ℝ)) + 3/4 * log ((k+1:ℝ)/(n+1:ℝ)) ≤ Mk_val k := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hk0 : 0 < (k:ℝ) := hn0.trans_le (by exact_mod_cast hnk)
  have hnk' : (n:ℝ) ≤ k := by exact_mod_cast hnk
  let f (a : ℝ) := roundingB a + 3/4 * log a
  have hd (a : ℝ) (ha : a ∈ Set.Ioc (0:ℝ) (1/36)) :
      ∃ d, HasDerivAt f d a ∧ d ≤ 0 := by
    obtain ⟨d,hd,h⟩ := roundingB_log_derivative ha.1 ha.2
    have h0 := ha.1
    refine ⟨_, hd.add ((Real.hasDerivAt_log h0.ne').const_mul (3/4)), ?_⟩
    apply le_of_mul_le_mul_right _ h0
    rw [add_mul, mul_assoc, inv_mul_cancel₀ h0.ne']
    linarith
  have hanti : AntitoneOn f (Set.Ioc 0 (1/36)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun a ha => (hd a ha).choose_spec.1.continuousAt.continuousWithinAt)
      (fun a ha => (hd a (interior_subset ha)).choose_spec.1.differentiableAt.differentiableWithinAt) ?_
    intro a ha
    obtain ⟨d, hd, h⟩ := hd a (interior_subset ha)
    rw [hd.deriv]; exact h
  have hle := one_div_le_one_div_of_le hn0 hnk'
  have hnu : 1/(n:ℝ) ≤ 1/36 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have h := hanti ⟨by positivity, hle.trans hnu⟩ ⟨by positivity, hnu⟩ hle
  have hl := log_le_log (by positivity : 0 < ((k:ℝ)+1)/(n+1:ℝ))
    (show ((k:ℝ)+1)/(n+1:ℝ) ≤ k/(n:ℝ) by
      rw [div_le_div_iff₀ (by positivity) hn0]; linarith)
  rw [log_div hk0.ne' hn0.ne'] at hl
  have hb : roundingB (1/(k:ℝ)) ≤ Mk_val k := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    exact Mk_ge_roundingB (by omega)
  unfold f at h
  rw [one_div, one_div, log_inv, log_inv] at h
  rw [one_div] at hb ⊢
  linarith

lemma core_floor {w L : ℕ} (hw : 37 ≤ w) (hl : L ≤ w) {T : ℝ}
    (ht : T ≤ 3.5931 ∨ T*1000000000 + lowH 46 + 46 ≤ 3764000000 + (lowH (min (L-1) 46):ℝ)) :
    T ≤ Mk_val (w-1) := by
  rcases ht with h|h
  · refine h.trans (le_trans ?_ (Mk_val_mono (show 36 ≤ w-1 by omega)))
    linarith [krylov_strict_lower.2.2]
  · let k := min (L-1) 46
    have hanti : Antitone (fun j => Mk_val j - harmonicSum j) := by
      apply antitone_nat_of_succ_le
      intro j; rw [harmonicSum_succ]; linarith [Mk_val_increment_le_inv j]
    have hle : Mk_val 46 - harmonicSum 46 ≤ Mk_val k - harmonicSum k := hanti (min_le_right _ _)
    have hk := (harmonic_enclosure k).1
    have h46 := (harmonic_enclosure 46).2
    norm_num only [Nat.cast_ofNat] at h46
    refine le_trans ?_ (Mk_val_mono (show k ≤ w-1 by unfold k; omega))
    change T*1000000000 + lowH 46 + 46 ≤ 3764000000 + (lowH k:ℝ) at h
    linarith [M46_lower]

/-- The same bound works at every prefix. Only indices at most 51 use
the Krylov floor. Beyond that, logarithmic growth pays the prefix factor. -/
theorem threshold_lower {L U w : ℕ} (hLU : L ≤ U) (hw : 37 ≤ w) (hL : L ≤ w)
    {T : ℝ} (base : BaseTest (max L 52 - 1) T)
    (hsmall : 52 ≤ L ∨ T ≤ 3.5931 ∨
      T*1000000000 + lowH 46 + 46 ≤ 3764000000 + (lowH (min (L-1) 46):ℝ)) :
    T + 3/4 * max 0 (log ((w:ℝ)/((max U 52:ℕ):ℝ))) ≤ Mk_val (w-1) := by
  let n := max L 52 - 1
  have hw0 : (0:ℝ) < w := by positivity
  by_cases hw52 : 52 ≤ w
  · have hn : 36 ≤ n := by unfold n; omega
    have h := rounding_growth hn (show n ≤ w-1 by unfold n; omega)
    refine le_trans (add_le_add (base.lower hn) (mul_le_mul_of_nonneg_left ?_ (by norm_num))) h
    have he : ((w-1:ℕ):ℝ)+1 = w := by exact_mod_cast (show w-1+1=w by omega)
    have hnu : (n:ℝ)+1 ≤ ((max U 52:ℕ):ℝ) := by exact_mod_cast (by unfold n; omega : n+1 ≤ max U 52)
    rw [he]
    exact max_le (log_nonneg ((one_le_div (by positivity)).mpr (by
      exact_mod_cast (by unfold n; omega : n+1 ≤ w))))
      (log_le_log (by positivity) (div_le_div_of_nonneg_left hw0.le (by positivity) hnu))
  · have hle : (w:ℝ) ≤ ((max U 52:ℕ):ℝ) := by exact_mod_cast (by omega : w ≤ max U 52)
    rw [max_eq_left (log_nonpos (by positivity) ((div_le_one (by positivity)).mpr hle)), mul_zero, add_zero]
    exact core_floor hw hL (hsmall.resolve_left (by omega))

end MaynardTaoAnalytic.Tail
