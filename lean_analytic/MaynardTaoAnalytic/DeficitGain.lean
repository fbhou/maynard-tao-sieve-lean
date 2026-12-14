module

public import MaynardTaoAnalytic.DeficitScores

@[expose] public section
/-! The two centered empirical moments and the rare-coordinate correction
give a uniform pointwise gain proportional to the slack. -/
namespace MaynardTaoAnalytic.Deficit
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {a s : ℝ} {v : Fin n → ℝ}

lemma variation_nn (A B : ℝ) : 0 ≤ variation A B := by unfold variation; positivity

private lemma gate_source (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s)
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    let D := variation (meanY a s v) (meanV a s v)
    s * (1/50-50*D) - 2*(v i + a*(v i+s)) ≤
      (v i+s)*gate (Y a s v i) (V a s v i) := by
  intro D
  let A := meanY a s v
  let B := meanV a s v
  let U := Y a s v i
  let W := V a s v i
  have hg : U + W/2 - 13/24 ≤ gate U W := le_max_right _ _
  have h0 : 0 ≤ gate U W := le_max_left _ _
  have hnum : 1/50 - 50*D ≤ A + B/2 - 13/24 := by
    change 1/50 - 50*variation A B ≤ _
    unfold variation
    linarith [sq_nonneg (A-1/2+1/100), sq_nonneg (B-1/6+1/200)]
  have ha' : s*(A-U) ≤ v i + a*(v i+s) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hs).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hv i)) (abs_nonneg _)).trans
      (means_change ha han hs hv i).1
  have hb' : s*(B-W) ≤ v i + a*(v i+s) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hs).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hv i)) (abs_nonneg _)).trans
      (means_change ha han hs hv i).2
  change _ ≤ (v i+s)*gate U W
  linarith [mul_le_mul_of_nonneg_left hnum hs, mul_le_mul_of_nonneg_left hg hs,
    mul_nonneg (hv i) h0, add_nonneg (hv i) (mul_nonneg ha.le (add_nonneg (hv i) hs))]

private lemma gate_loss (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s)
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    let D := variation (meanY a s v) (meanV a s v)
    let t := frac s (v i)
    (v i+s) * gate (Y a s v i) (V a s v i) * bump t / (4+P s v i) ≤
      64000 * s * D * t^2 / (4+loadSq s v) := by
  intro D t
  have ht : 0 ≤ t ∧ t ≤ 1 := frac_bounds hs (hv i)
  have hd : 0 ≤ D := variation_nn _ _
  have hP : 0 ≤ loadSq s v := by unfold loadSq; positivity
  have hQ := p_nn s v i
  have hr := bump_bounds ht
  let G := gate (Y a s v i) (V a s v i)
  have hG : 0 ≤ G ∧ G ≤ 1 := gate_bounds (y_bounds ha han hs hv i).2 (v_bounds ha han hs hv i).2
  by_cases h : 0 < bump t
  · have ht1 : 1/2 ≤ t := by
      by_contra! h1
      unfold bump at h
      rw [max_eq_left (by linarith : t-1/2 ≤ 0), zero_mul] at h
      linarith
    have ht2 : t ≤ 7/8 := by
      by_contra! h1
      unfold bump at h
      rw [max_eq_left (by linarith : 7/8-t ≤ 0), mul_zero] at h
      linarith
    have hGG : G ≤ 1000 * D := by
      rcases hG.1.eq_or_lt with he|he
      · linarith
      have hA : 13/24 < meanY a s v := by
        have ht' := means_increase ha hs hv i ht1
        have he' : 0 < Y a s v i + V a s v i/2 - 13/24 :=
          (lt_max_iff.mp he).resolve_left (lt_irrefl _)
        unfold Y V at he'; linarith
      unfold D variation
      nlinarith [sq_nonneg (meanV a s v - 1/6), hG.2]
    have hc : 4 + loadSq s v ≤ 64*(4+P s v i) := by
      have hh := (loads_change hs hv i).2 ht2
      unfold P; linarith
    have htr : (v i+s)*bump t ≤ s*t^2 := by
      refine (mul_le_mul_of_nonneg_left hr.2 (add_nonneg (hv i) hs)).trans_eq ?_
      have hmul : (v i+s)*t = v i := frac_mul hs (hv i)
      rw [← mul_assoc, mul_sub, mul_one, hmul]; ring
    change (v i+s)*G*bump t/(4+P s v i) ≤ _
    have h₁ := mul_le_mul htr hGG hG.1 (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h₂ := mul_le_mul h₁ hc (by positivity) (by positivity)
    linarith only [h₂]
  · rw [le_antisymm (le_of_not_gt h) hr.1, mul_zero, zero_div]
    positivity

private lemma local_aux (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s)
    (hv : ∀ i, 0 ≤ v i) (i : Fin n) :
    let D := variation (meanY a s v) (meanV a s v)
    let t := frac s (v i)
    let L := v i+s
    let Q := loadSq s v
    (a*(s*(1/50-50*D)-2*(v i+a*L))/1000 + s*t^2/1000000 - 64000*s*D*t^2)/(4+Q)
      - a*L/4000000 ≤ L * auxTerm a (Y a s v i) (V a s v i) (P s v i) t := by
  intro D t L Q
  let G := gate (Y a s v i) (V a s v i)
  have hL : 0 ≤ L := add_nonneg (hv i) hs
  have hG : 0 ≤ G := le_max_left _ _
  have hP := p_nn s v i
  have hQ : 0 ≤ Q := by unfold Q loadSq; positivity
  have hpq : P s v i ≤ Q := (loads_change hs hv i).1
  have h₁ : (a*(s*(1/50-50*D)-2*(v i+a*L))/1000 + s*t^2/1000000)/(4+Q) ≤
      (a*(L*G)/1000 + s*t^2/1000000)/(4+P s v i) := by
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (add_le_add le_rfl hpq))
    exact div_le_div_of_nonneg_right (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (gate_source ha han hs hv i) ha.le) (by norm_num)) le_rfl)
      (by positivity)
  have h₂ : (a*L/1000000)/(4+P s v i) ≤ a*L/4000000 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<4)
      (le_add_of_nonneg_right hP)).trans_eq ?_
    ring
  have h₃ : L*G*bump t/(4+P s v i) ≤ 64000*s*D*t^2/(4+Q) := gate_loss ha han hs hv i
  have h₄ : L*(1-t) = s := by
    have ht : L*t = v i := frac_mul hs (hv i)
    unfold L at *; linarith
  rw [sub_div]
  have h₅ := sub_le_sub (sub_le_sub h₁ h₃) h₂
  refine h₅.trans_eq ?_
  unfold auxTerm
  rw [← mul_div_assoc, ← sub_div, ← sub_div]
  congr 1
  unfold G
  linear_combination -t^2/1000000*h₄


private lemma aggregate {S X a D Q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 ≤ S) (_hx : 0 ≤ X) (he : X+S=1) (hd : 0 ≤ D) (hq : 0 ≤ Q) :
    S/2000000 - 64000*S*D - 2*a ≤
    ((S*(1/50-50*D)-2*a*(X+(S+a*X)))/1000 + S*Q/1000000 - 64000*S*D*Q)/(4+Q)
      - (S+a*X)/4000000 := by
  have hax : a*X ≤ a := mul_le_of_le_one_right ha.le (by linarith)
  have hax' : a*(X+(S+a*X)) ≤ a*2 :=
    mul_le_mul_of_nonneg_left (by linarith) ha.le
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
  linarith [mul_nonneg hs hd, mul_nonneg hs hq, mul_nonneg ha.le hq,
    mul_le_mul_of_nonneg_right hax hq]

lemma aux_gain (ha : 0 < a) (ha1 : a ≤ 1) (han : a*n = 1)
    (hs : 0 ≤ s) (hsum : ∑ i, v i = 1-s) (hv : ∀ i, 0 ≤ v i) :
    s/2000000 - 64000*s*variation (meanY a s v) (meanV a s v) - 2*a ≤
      ∑ i, (v i+s)*auxTerm a (Y a s v i) (V a s v i) (P s v i) (frac s (v i)) := by
  refine le_trans ?_ (sum_le_sum (s := univ) (fun i _ => local_aux ha han hs hv i))
  rw [sum_sub_distrib, ← sum_div, ← sum_div, sum_sub_distrib, sum_add_distrib,
    ← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, sum_add_distrib, ← mul_sum,
    ← sum_div, ← mul_sum, ← mul_sum]
  have hl : a * (∑ i, (v i+s)) = s+a*(∑ i, v i) := by
    rw [sum_lengths han hsum, hsum]
  rw [hl, mul_sub a, ← mul_assoc a, han, one_mul]
  have h := aggregate ha ha1 hs (sum_nonneg (s := univ) fun i _ => hv i)
    (by linarith : (∑ i, v i)+s=1) (variation_nn (meanY a s v) (meanV a s v))
    (show 0 ≤ loadSq s v by unfold loadSq; positivity)
  unfold loadSq at h ⊢
  exact h.trans_eq (by ring)

def margin : ℝ := 1/10^15
def step : ℝ := 1/10^20

theorem score_gain (ha : 0 < a) (ha1 : a ≤ 1) (han : a*n = 1)
    (hs : 0 ≤ s) (hsum : ∑ i, v i = 1-s) (hv : ∀ i, 0 ≤ v i) :
    margin*s - 10*a ≤ ∑ i, (v i+s) *
      (score a (Y a s v i) (V a s v i) (P s v i) (frac s (v i)) (quant a s (v i)) - margin*a) := by
  have he := sum_lengths han hsum
  have h₁ := main_gain ha ha1 han hs hsum hv
  have h₂ := aux_gain ha ha1 han hs hsum hv
  unfold score
  simp only [mul_sub, mul_add, ← mul_div_assoc, sum_sub_distrib, sum_add_distrib, ← sum_div,
    ← sum_mul]
  rw [sum_add_distrib] at he
  unfold margin
  linarith only [h₁,h₂,he,ha,hs, mul_nonneg ha.le hs,
    mul_nonneg hs (variation_nn (meanY a s v) (meanV a s v))]

end
end MaynardTaoAnalytic.Deficit
