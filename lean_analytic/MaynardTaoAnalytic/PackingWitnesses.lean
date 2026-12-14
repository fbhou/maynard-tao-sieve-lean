module

public import MaynardTaoAnalytic.PackingTable
public import MaynardTaoAnalytic.PackingTiers

@[expose] public section

/-! The integer table supplies real fiber sizes uniformly for all graphs. -/
namespace MaynardTaoAnalytic.Packing
open Finset Real
open scoped Classical

private lemma size_bounds {z : ℕ} (h : positiveSize z = true) :
    0 < (z:ℝ)/10000 ∧ (z:ℝ)/10000 < 1 := by
  rw [positiveSize, decide_eq_true_eq] at h
  exact ⟨div_pos (by exact_mod_cast h.1) (by norm_num),
    (div_lt_one (by norm_num : (0:ℝ)<10000)).mpr (by exact_mod_cast h.2)⟩

private lemma exp_size {z l c d : ℕ} (hz : z < 10000) (hc : 0 < c) (hd : 0 < d)
    (h : expOK z (l*(10000-z)*d) (1000000000*10000*c) = true) :
    1 ≤ ((z:ℝ)/10000)*exp (((l:ℝ)/1000000000)*(1-(z:ℝ)/10000)/((c:ℝ)/d)) := by
  have he := expOK_le (by positivity) h
  push_cast [Nat.cast_sub hz.le] at he
  convert he using 3
  field_simp
  ring

private lemma budget {r s A X P : ℕ} (hx : X < 10000)
    (h : (r*A+s*P)*(10000-X)^s + 10000^(s+1) ≤ (20000+s*X)*(10000-X)^s) :
    (r:ℝ)*(A/10000:ℝ) + ((1-(X:ℝ)/10000)⁻¹)^s - 1 - s*(X/10000:ℝ) + s*(P/10000:ℝ) ≤ 1 := by
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub hx.le] at h'
  have hp : (0:ℝ) < 10000-X := sub_pos.mpr (by exact_mod_cast hx)
  rw [show (1-(X:ℝ)/10000)⁻¹ = 10000/(10000-X) by rw [show 1-(X:ℝ)/10000 =
    (10000-X)/10000 by ring, inv_div], div_pow]
  rw [pow_succ] at h'
  field_simp
  linarith

structure Sizes (r s : ℕ) (L a : ℝ) where
  A : ℝ
  x : ℝ
  P : ℝ
  Q : ℝ
  l0 : 0 ≤ L
  ha : 0 < A ∧ A < 1
  hx : 0 < x ∧ x < 1
  hp : 0 < P ∧ P < 1
  hq : 0 < Q ∧ Q < 1
  unit_test : 1 ≤ A * exp (L*(1-A))
  light_test : 1 ≤ x * exp (L*(1-x^2))
  middle_test : 1 ≤ P * exp (L*(1-P)/min a (2/3))
  upper_test : 1 ≤ Q * exp (L*(1-Q)/a)
  lower : x^2 ≤ P
  extra : Q ≤ P + ((s:ℝ)+1)/2 * (1-x)*x^2
  total : r*A + ((1-x)⁻¹)^s - 1 - s*x + s*P ≤ 1

private lemma sizes_of_valid {r s a A X P Q l : ℕ} {L : ℝ} (hl : (l:ℝ)/1000000000 ≤ L)
    (hA : positiveSize A = true) (hX : positiveSize X = true)
    (hP : positiveSize P = true) (hQ : positiveSize Q = true)
    (hnum : 0 < a ∧ 0 < l ∧ X^2 ≤ 10000*P ∧
      2*10000^2*Q ≤ 2*10000^2*P + (s+1)*(10000-X)*X^2 ∧
      (r*A+s*P)*(10000-X)^s + 10000^(s+1) ≤ (20000+s*X)*(10000-X)^s)
    (h1 : expOK A (l*(10000-A)) (1000000000*10000) = true)
    (h2 : expOK X (l*(10000^2-X^2)) (1000000000*10000^2) = true)
    (h3 : expOK P (l*(10000-P)*3000) (1000000000*10000*min (3*a) 2000) = true)
    (h4 : expOK Q (l*(10000-Q)*1000) (1000000000*10000*a) = true) :
    Nonempty (Sizes r s L (a/1000:ℝ)) := by
  obtain ⟨ha, _, hxP, hPQ, hb⟩ := hnum
  have hz (i : ℕ) (hi : positiveSize i = true) : i < 10000 :=
    ((decide_eq_true_eq.mp hi) : 0 < i ∧ i < 10000).2
  have hx := hz X hX
  refine ⟨⟨A/10000, X/10000, P/10000, Q/10000, (by positivity : 0 ≤ (l:ℝ)/1000000000).trans hl,
    size_bounds hA, size_bounds hX, size_bounds hP, size_bounds hQ,
    ?_, ?_, ?_, ?_, ?_, ?_, budget hx hb⟩⟩
  · have he := exp_size (l := l) (c := 1) (d := 1) (hz A hA) (by decide) (by decide)
      (by simpa using h1)
    rw [Nat.cast_one, div_one, div_one] at he
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr (size_bounds hA).2.le))) (by positivity))
  · have he := expOK_le (by positivity) h2
    have hxx := Nat.pow_le_pow_left hx.le 2
    push_cast [Nat.cast_sub hxx] at he
    have hle : (X/10000:ℝ)^2 ≤ 1 := pow_le_one₀ (size_bounds hX).1.le (size_bounds hX).2.le
    refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hle))
    exact le_of_eq (by ring)
  · have he := exp_size (hz P hP) (by positivity) (by norm_num) h3
    have heq : (↑(min (3*a) 2000) : ℝ) / ↑(3000:ℕ) = min (a/1000:ℝ) (2/3) := by
      push_cast
      rw [← min_div_div_right (by norm_num : (0:ℝ) ≤ 3000)]
      congr 1 <;> ring
    rw [heq] at he
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl
        (sub_nonneg.mpr (size_bounds hP).2.le)) (by positivity))) (by positivity))
  · have he := exp_size (hz Q hQ) ha (by norm_num) h4
    push_cast at he
    exact he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hl
        (sub_nonneg.mpr (size_bounds hQ).2.le)) (by positivity))) (by positivity))
  · have h := (Nat.cast_le (α := ℝ)).mpr hxP
    push_cast at h; linarith
  · have h := (Nat.cast_le (α := ℝ)).mpr hPQ
    push_cast [Nat.cast_sub hx.le] at h; linarith

theorem sizes {r s : ℕ} (hs : 4 ≤ s) (hw : 5 ≤ r+s) (hw' : r+s ≤ 36) :
    Nonempty (Sizes r s
      (krylovAnchor (anchor (r+s)) - harmonicSum (anchor (r+s)) + harmonicSum (r+s))
      ((capData s).1/1000:ℝ)) := by
  have h := valid_all hs (Nat.le_add_left s r) hw hw'
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hA,hX⟩,hP⟩,hQ⟩,hnum⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  exact sizes_of_valid (level_le _ hnum.2.1) hA hX hP hQ hnum h1 h2 h3 h4


private lemma light_fiber {x L t : ℝ} (hx : 0 < x) (hx1 : x < 1) (hL : 0 ≤ L)
    (test : 1 ≤ x * exp (L*(1-x^2))) (ht : 0 < t) (ht' : t ≤ 1/2) (k : ℕ) :
    1 ≤ x ^ tier k t * exp (L*(1-x ^ tier k t)/t) := by
  let j := tier k t
  have hj : 2 ≤ j := tier_ge _ _
  have hp : x^j ≤ x^2 := pow_le_pow_of_le_one hx.le hx1.le hj
  have h2 : x^2 ≤ 1 := pow_le_one₀ hx.le hx1.le
  have hm := mul_le_mul_of_nonneg_right (tier_upper (k := k) ht ht')
    (mul_nonneg hL (sub_nonneg.mpr h2))
  have he : (j:ℝ) * (L*(1-x^2)) ≤ L*(1-x^j)/t := by
    rw [le_div_iff₀ ht]
    change t * (j:ℝ) * _ ≤ _ at hm
    linarith [mul_le_mul_of_nonneg_left hp hL]
  have h := one_le_pow₀ (n := j) test
  rw [mul_pow, ← Real.exp_nat_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by positivity))

private lemma fiber_test_of_le {L t b x : ℝ} (hL : 0 ≤ L) (ht : 0 < t)
    (hb : t ≤ b) (hx : 0 < x ∧ x < 1) (h : 1 ≤ x * exp (L*(1-x)/b)) :
    1 ≤ x * exp (L*(1-x)/t) :=
  h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (div_le_div_of_nonneg_left
    (mul_nonneg hL (sub_nonneg.mpr hx.2.le)) ht hb)) hx.1.le)

lemma Sizes.fiber {r s : ℕ} {L a : ℝ} (d : Sizes r s L a) (k : ℕ)
    {t : ℝ} (ht : 0 < t) (ha : t ≤ a) :
    let z := cost k d.x d.P d.Q t
    (0 < z ∧ z < 1) ∧ 1 ≤ z * exp (L*(1-z)/t) := by
  dsimp only [cost]
  split_ifs with h1 h2
  · exact ⟨d.hq, fiber_test_of_le d.l0 ht ha d.hq d.upper_test⟩
  · exact ⟨d.hp, fiber_test_of_le d.l0 ht (le_min ha (le_of_not_gt h1)) d.hp d.middle_test⟩
  · have hpos : 0 < tier k t := lt_of_lt_of_le (by omega : 0 < 2) (tier_ge _ _)
    exact ⟨⟨pow_pos d.hx.1 _, pow_lt_one₀ d.hx.1.le d.hx.2 hpos.ne'⟩,
      light_fiber d.hx.1 d.hx.2 d.l0 d.light_test ht (le_of_not_gt h2) _⟩

end MaynardTaoAnalytic.Packing

namespace MaynardTaoAnalytic
open Real Finset Packing
open scoped Classical

/-- Certificate B for all finite graphs, all prefixes with total size 5 through
36, and every feasible real detector, including zero coordinates. -/
theorem subcap_packing : SubcapPacking := by
  intro r s hs hw hw' k Γ hΓ hcl u hu hcap v
  have hn : anchor (r+s) ∈ ({20,32,36} : Finset ℕ) := by
    unfold anchor; split_ifs <;> simp
  have hn' : r+s ≤ anchor (r+s) := by unfold anchor; split_ifs <;> omega
  obtain ⟨d⟩ := sizes hs hw hw'
  refine ⟨anchor (r+s), hn, hn', d.l0, ?_⟩
  let z := Fin.append (fun _ : Fin r => d.A) (fun i => cost k d.x d.P d.Q (u i))
  have hz (i) : 0 ≤ z i := by
    refine Fin.addCases ?_ ?_ i
    · intro j; rw [show z = Fin.append (fun _ : Fin r => d.A)
        (fun i => cost k d.x d.P d.Q (u i)) from rfl, Fin.append_left]; exact d.ha.1.le
    · intro j; unfold z; rw [Fin.append_right]
      unfold cost; split_ifs
      · exact d.hq.1.le
      · exact d.hp.1.le
      · exact pow_nonneg d.hx.1.le _
  refine ⟨z, ?_, ?_⟩
  · refine (sum_le_univ_sum_of_nonneg hz).trans ?_
    unfold z
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := total_cost (by omega : 1 ≤ s) hΓ hcl hu d.hx.1 d.hx.2 d.lower d.extra
    linarith [d.total]
  · intro i
    refine Fin.addCases ?_ ?_ i
    · intro j _
      simp only [z, v, Fin.append_left, div_one]
      exact ⟨d.ha.1, d.ha.2, d.unit_test⟩
    · intro j hj
      simp only [z, v, Fin.append_right] at hj ⊢
      have h := d.fiber k hj (hcap j)
      exact ⟨h.1.1, h.1.2, h.2⟩

end MaynardTaoAnalytic
