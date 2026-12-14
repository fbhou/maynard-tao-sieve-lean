module

public import MaynardTaoAnalytic.DeficitGain

@[expose] public section

/-! Stability of the reciprocal under the pointwise correction. -/
namespace MaynardTaoAnalytic.Deficit
noncomputable section

lemma step_pos : 0 < step := by norm_num [step]
lemma margin_pos : 0 < margin := by norm_num [margin]

private lemma inverse_control {w r b : ℝ} (hw : 0 < w) (hb : 0 ≤ b)
    (hbw : b ≤ 2*w) (hr : |r| ≤ 5*b) :
    (w-step*r)⁻¹ ≤ w⁻¹ + step*(r + margin/2*b)/w^2 := by
  obtain ⟨hr1,hr2⟩ := abs_le.mp hr
  have hhalf : w/2 ≤ w-step*r := by unfold step; linarith
  have hq : r + margin/2*b ≤ 6*b := by unfold margin; linarith
  have hp : r * (r + margin/2*b) ≤ 60*b*w := by
    have h : |r+margin/2*b| ≤ 6*b := by
      rw [abs_le]; unfold margin; constructor <;> linarith
    have hmul := mul_le_mul hr h (abs_nonneg _) (by positivity)
    rw [← abs_mul] at hmul
    linarith [le_abs_self (r*(r+margin/2*b)), mul_le_mul_of_nonneg_left hbw hb]
  have he : step * (r * (r + margin/2*b)) ≤ margin/2*b*w := by
    unfold margin at hp
    unfold step margin
    linarith [mul_nonneg hb hw.le]
  have hd : 0 < w-step*r := by linarith
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he step_pos.le]

lemma perturbed_bounds {a s x A B Q : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : 0 ≤ s) (hx : 0 ≤ x) (hA : 0 ≤ A ∧ A ≤ 1)
    (hB : 0 ≤ B ∧ B ≤ 1) (hQ : 0 ≤ Q) :
    let L := x+s
    let w := x+a*s
    let t := frac s x
    let r := L*(score a A B Q t (quant a s x) - margin*a)
    let b := L*(a+t^2)
    0 ≤ b ∧ b ≤ 2*w ∧ |r| ≤ 5*b ∧ w/2 ≤ w-step*r ∧ w-step*r ≤ 2*w := by
  intro L w t r b
  have hl : 0 ≤ L := add_nonneg hx hs
  have hw : 0 ≤ w := add_nonneg hx (mul_nonneg ha.le hs)
  have ht : 0 ≤ t ∧ t ≤ 1 := frac_bounds hs hx
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ 2*w := by
    have he : L*t = x := frac_mul hs hx
    have h2 := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.1 ht.2 (by decide : (2:ℕ) ≠ 0)) hl
    unfold b w
    rw [mul_add]
    have h1 : L*a ≤ x+a*s := by unfold L; nlinarith
    linarith [mul_nonneg ha.le hs]
  have hr : |r| ≤ 5*b := by
    rw [show r = L*(score a A B Q t (quant a s x) - margin*a) from rfl,
      abs_mul, abs_of_nonneg hl]
    have h := score_abs ha hA hB hQ ht (quant_bounds ha hs hx)
    have hm : |margin*a| ≤ a := by
      rw [abs_of_nonneg (mul_nonneg margin_pos.le ha.le)]
      unfold margin; linarith
    rw [show 5*b = L*(5*(a+t^2)) by unfold b; ring]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [sq_nonneg t])) hl
  refine ⟨hb,hb',hr,?_,?_⟩ <;> unfold step <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2]

def profile (a L A B Q x : ℝ) :=
  let s := L-x
  x+a*s-step*(L*(score a A B Q (x/L) (x/(x+a*s)) - margin*a))

lemma profile_control {a L A B Q x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hL : 0 < L) (hx : x ∈ Set.Icc 0 L) (hA : 0 ≤ A ∧ A ≤ 1)
    (hB : 0 ≤ B ∧ B ≤ 1) (hQ : 0 ≤ Q) :
    let w := x+a*(L-x)
    0 < profile a L A B Q x ∧ (profile a L A B Q x)⁻¹ ≤
      w⁻¹ + step * (L*(score a A B Q (x/L) (x/w) + margin/2*((x/L)^2-a)))/w^2 := by
  intro w
  have hs := sub_nonneg.mpr hx.2
  have hw : 0 < w := by
    unfold w; rcases hx.1.eq_or_lt with h|h
    · rw [← h, sub_zero, zero_add]; positivity
    exact add_pos_of_pos_of_nonneg h (mul_nonneg ha.le hs)
  have h := perturbed_bounds ha ha1 hs hx.1 hA hB hQ
  simp only [frac, quant, add_sub_cancel] at h
  refine ⟨(half_pos hw).trans_le h.2.2.2.1, ?_⟩
  refine (inverse_control hw h.1 h.2.1 h.2.2.1).trans_eq ?_
  change w⁻¹ + step * (L * (score a A B Q (x/L) (x/w) - margin*a) +
    margin/2*(L*(a+(x/L)^2))) / w^2 = _
  ring

end
end MaynardTaoAnalytic.Deficit
