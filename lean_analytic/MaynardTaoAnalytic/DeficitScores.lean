module

public import MaynardTaoAnalytic.DeficitCoordinates

@[expose] public section
/-! A correction to the classical reciprocal fiber weights. The main term
controls the first two empirical moments. The extra terms detect coordinates
comparable with the slack, with normalization by a quadratic count. -/
namespace MaynardTaoAnalytic.Deficit
open Finset
open scoped Classical
noncomputable section

def auxTerm (a A B P t : ℝ) :=
  (gate A B * (a/1000 - bump t) + ((1-t)*t^2-a)/1000000)/(4+P)
def score (a A B P t y : ℝ) := a*mainTerm A B y + auxTerm a A B P t / 100000000
def variation (A B : ℝ) := (A-1/2)^2 + (B-1/6)^2

variable {a s : ℝ} {n : ℕ} {v : Fin n → ℝ}

def Y (a s : ℝ) (v : Fin n → ℝ) (i : Fin n) := meanY a (s+v i) (dropCoord v i)
def V (a s : ℝ) (v : Fin n → ℝ) (i : Fin n) := meanV a (s+v i) (dropCoord v i)
def P (s : ℝ) (v : Fin n → ℝ) (i : Fin n) := loadSq (s+v i) (dropCoord v i)

lemma y_bounds (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) : 0 ≤ Y a s v i ∧ Y a s v i ≤ 1 :=
  avg_bounds ha han fun j => quant_bounds ha (add_nonneg hs (hv i)) (drop_nn hv i j)

lemma v_bounds (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) : 0 ≤ V a s v i ∧ V a s v i ≤ 1 :=
  avg_bounds ha han fun j => curve_bounds
    (quant_bounds ha (add_nonneg hs (hv i)) (drop_nn hv i j))

lemma p_nn (s : ℝ) (v : Fin n → ℝ) (i : Fin n) : 0 ≤ P s v i :=
  by unfold P loadSq; positivity

lemma gate_bounds {A B : ℝ} (ha : A ≤ 1) (hb : B ≤ 1) :
    0 ≤ gate A B ∧ gate A B ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (by linarith)⟩

lemma bump_bounds {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) :
    0 ≤ bump t ∧ bump t ≤ (1-t)*t^2 := by
  unfold bump
  refine ⟨by positivity, ?_⟩
  rw [mul_comm]
  exact mul_le_mul (max_le (by linarith [ht.2]) (by linarith))
    (max_le (sq_nonneg _) (by nlinarith [sq_nonneg (t-1/2)]))
    (le_max_left _ _) (by linarith [ht.2])

lemma main_abs {A B y : ℝ} (ha : 0 ≤ A ∧ A ≤ 1) (hb : 0 ≤ B ∧ B ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : |mainTerm A B y| ≤ 2 := by
  have h (x z : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1)
      (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : |(x-t)*(z-t)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).trans
        (abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩)
  exact (abs_add_le _ _).trans ((add_le_add (h _ _ ha hy _ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (h _ _ hb (curve_bounds hy) _ (by norm_num : (0:ℝ) ≤ 1/6) (by norm_num))).trans_eq (by norm_num))

lemma score_abs {A B Q t y : ℝ} (ha : 0 < a) (hA : 0 ≤ A ∧ A ≤ 1)
    (hB : 0 ≤ B ∧ B ≤ 1) (hQ : 0 ≤ Q) (ht : 0 ≤ t ∧ t ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    |score a A B Q t y| ≤ 4*(a+t^2) := by
  have hh := gate_bounds hA.2 hB.2
  have hr := bump_bounds ht
  have hx : (1-t)*t^2 ≤ t^2 := by nlinarith [mul_nonneg ht.1 (sq_nonneg t)]
  have hz : 0 ≤ (1-t)*t^2 := mul_nonneg (by linarith [ht.2]) (sq_nonneg _)
  have haux : |auxTerm a A B Q t| ≤ a+t^2 := by
    unfold auxTerm
    rw [abs_div, abs_of_pos (by linarith : 0 < 4+Q), div_le_iff₀ (by linarith)]
    have hp : gate A B * bump t ≤ (1-t)*t^2 :=
      (mul_le_of_le_one_left hr.1 hh.2).trans hr.2
    have hq := mul_nonneg hh.1 hr.1
    have hg := mul_nonneg hh.1 ha.le
    have hl := mul_le_of_le_one_left ha.le hh.2
    have hc := mul_nonneg hQ (show 0 ≤ a+t^2 by positivity)
    rw [abs_le]; constructor <;> linarith [sq_nonneg t]
  unfold score
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos ha, abs_div, abs_of_pos (by norm_num : (0:ℝ)<100000000)]
  linarith [mul_le_mul_of_nonneg_left (main_abs hA hB hy) ha.le, sq_nonneg t]

private lemma product_loss {L x z u w : ℝ} (hl : 0 ≤ L) (hw : 0 ≤ w)
    (hz : |z| ≤ 1) (hy : L*|u-x| ≤ w) :
    L*(x*z) - w ≤ L*(u*z) := by
  have h1 := mul_le_mul_of_nonneg_right hy (abs_nonneg z)
  have h2 := h1.trans (mul_le_of_le_one_right hw hz)
  rw [mul_assoc, ← abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (neg_le_abs ((u-x)*z)) hl
  linarith

lemma local_main (ha : 0 < a) (han : a*n = 1) (hs : 0 ≤ s) (hv : ∀ i, 0 ≤ v i)
    (i : Fin n) :
    (v i+s) * mainTerm (Y a s v i) (V a s v i) (quant a s (v i)) ≥
      s * mainTerm (meanY a s v) (meanV a s v) (quant a s (v i)) -
        2*(v i+a*(v i+s)) - 2*v i := by
  have hm := means_change ha han hs hv i
  have hq := quant_bounds ha hs (hv i)
  have hc := curve_bounds hq
  have hA : 0 ≤ meanY a s v ∧ meanY a s v ≤ 1 :=
    avg_bounds ha han (fun j => quant_bounds ha hs (hv j))
  have hB : 0 ≤ meanV a s v ∧ meanV a s v ≤ 1 :=
    avg_bounds ha han (fun j => curve_bounds (quant_bounds ha hs (hv j)))
  have h0 := add_nonneg (hv i) hs
  have hw := add_nonneg (hv i) (mul_nonneg ha.le h0)
  have h1 := product_loss (x := meanY a s v-1/2) (u := Y a s v i-1/2)
    (z := quant a s (v i)-1/2) h0 hw
    (abs_le.mpr ⟨by linarith [hq.1],by linarith [hq.2]⟩) (by
      rw [sub_sub_sub_cancel_right, abs_sub_comm]; exact hm.1)
  have h2 := product_loss (x := meanV a s v-1/6) (u := V a s v i-1/6)
    (z := curve (quant a s (v i))-1/6) h0 hw
    (abs_le.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩) (by
      rw [sub_sub_sub_cancel_right, abs_sub_comm]; exact hm.2)
  have h3 := mul_le_mul_of_nonneg_left (abs_le.mp (main_abs hA hB hq)).1 (hv i)
  unfold mainTerm at h3 ⊢
  linarith

lemma sum_lengths (han : a*n = 1) (hsum : ∑ i, v i = 1-s) :
    a*(∑ i, (v i+s)) = s+a*(1-s) := by
  rw [sum_add_distrib, hsum, sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin]
  linarith [congrArg (fun z => z*s) han]

theorem main_gain (ha : 0 < a) (ha1 : a ≤ 1) (han : a*n = 1)
    (hs : 0 ≤ s) (hsum : ∑ i, v i = 1-s) (hv : ∀ i, 0 ≤ v i) :
    s * variation (meanY a s v) (meanV a s v) - 8*a ≤
      ∑ i, (v i+s)* (a*mainTerm (Y a s v i) (V a s v i) (quant a s (v i))) := by
  let A := meanY a s v
  let B := meanV a s v
  have he : a*(∑ i, mainTerm A B (quant a s (v i))) = variation A B := by
    have ha' : a*(∑ i, quant a s (v i)) = A := rfl
    have hb' : a*(∑ i, curve (quant a s (v i))) = B := rfl
    unfold mainTerm variation
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
      sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination (A-1/2)*ha' + (B-1/6)*hb' - ((A-1/2)/2 + (B-1/6)/6)*han
  have h := sum_le_sum (s := univ) fun i _ => local_main ha han hs hv i
  simp only [sum_sub_distrib, ← mul_sum, sum_add_distrib, hsum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hs1 : s ≤ 1 := by linarith [show 0 ≤ ∑ i, v i from sum_nonneg (fun i _ => hv i)]
  have hs2 : a*(1-s) ≤ 1 := (mul_le_of_le_one_left (by linarith : 0 ≤ 1-s) ha1).trans (by linarith)
  have hstep : a*((1-s)+n*s) ≤ 2 := by linarith [congrArg (fun z => z*s) han]
  rw [show (∑ i, (v i+s)* (a*mainTerm (Y a s v i) (V a s v i) (quant a s (v i)))) = a*(∑ i, (v i+s)*mainTerm (Y a s v i) (V a s v i) (quant a s (v i))) by
    rw [mul_sum]; exact sum_congr rfl (fun i _ => mul_left_comm _ _ _)]
  have h' := mul_le_mul_of_nonneg_left h ha.le
  linarith only [h', congrArg (fun z => z*s) he, mul_le_mul_of_nonneg_left hstep ha.le,
    mul_nonneg ha.le hs]

end
end MaynardTaoAnalytic.Deficit
