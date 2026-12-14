module

public import MaynardTaoAnalytic.RoughGain

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Convert a second-append comparison into a differential inequality.
Only for weights at least two is any estimate beyond monotonicity needed. -/
open Set Topology
variable {n : ℕ} {a : Fin (n+1) → ℝ} {B d m T D ε η K : ℝ}

lemma slope_eq (ha : ∀ i,0 < a i) (hb : 0 < B) :
    B * slope ha hb = (inc a B + M_var (Fin.snoc a B) *
      excess (M_var (Fin.snoc a B)) (inc a B) (lastJ ha hb))/B := by
  unfold slope;field_simp

lemma small_ratio (ha : ∀ i,0 < a i) (hm : m = M_var a) (hd : 0 < d)
    (hb : 2 ≤ B) (hm0 : 0 < m) (hη : 0 < η) (hc : log (η⁻¹) ≤ m/2)
    (hg : 0 < logGain a d B) : d/inc a B ≤ η := by
  have hb0 : 0 < B := by linarith
  have h₁ : 1/B ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hb
  have h₂ : log (η⁻¹) ≤ log (inc a B/d) := by
    rw [logGain,← hm] at hg
    linarith [mul_le_mul_of_nonneg_left h₁ hm0.le]
  have h := (Real.log_le_log_iff (inv_pos.mpr hη) (div_pos (inc_pos ha hb0) hd)).mp h₂
  rw [← one_div,div_le_div_iff₀ hη hd,one_mul,mul_comm] at h
  rw [div_le_iff₀ (inc_pos ha hb0)];exact h

lemma large_excess (ha : ∀ i,0 < a i) (hm : m = M_var a) (hb : 0 < B) (hb' : B ≤ K)
    (hm0 : 0 < m) (hη : 0 < η)
    (hr : η ≤ excess (M_var (Fin.snoc a B)) (inc a B) (lastJ ha hb)) :
    m*η/K ≤ B*slope ha hb := by
  rw [slope_eq]
  have hi := inc_pos ha hb
  have ht := hm.trans_le (sub_pos.mp hi).le
  exact (div_le_div_of_nonneg_left (mul_pos hm0 hη).le hb hb').trans
    (div_le_div_of_nonneg_right ((mul_le_mul ht hr hη.le (M_var_nonneg _)).trans
      (le_add_of_nonneg_left hi.le)) hb.le)

theorem upper_differential {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ {k : ℕ} {v : Fin (k+1) → ℝ} {m d B K : ℝ}
      (ha : ∀ i,0 < v i) (hb : 0 < B),
      1 ≤ m → m = M_var v → 2 ≤ B → B ≤ K → 0 < d →
      M_var (Fin.snoc (Fin.snoc v B) 1) ≤ M_var (Fin.snoc v B) + d →
      inc v B ≤ min ε η → log (η⁻¹) ≤ m/2 → logGain v d B ≤ m*η/K →
      logGain v d B - 2*ε ≤ B*slope ha hb := by
  obtain ⟨η,hη,h⟩ := reappend hε
  refine ⟨η,hη,?_⟩
  intro k v m d B K ha hb hm1 hm hb2 hbK hd hcap hi hη' hg
  have hm0 : 0 < m := by linarith
  by_cases hpos : 0 < logGain v d B
  · have hx := small_ratio ha hm hd hb2 hm0 hη hη' hpos
    rcases le_total (excess (M_var (Fin.snoc v B)) (inc v B) (lastJ ha hb)) η with hr|hr
    · have h₁ := inc_pos ha hb
      have h₂ := (div_le_self h₁.le hm1).trans (hi.trans (min_le_right _ _))
      have hh := h ha hb zero_lt_one hm hm0 rfl (by rw [hm];rfl) h₁ hd hcap h₂ hx hr
      rw [slope_eq,logGain]
      rw [one_div_one] at hh
      have h₃ := mul_nonneg h₁.le (inv_pos.mpr hb).le
      simp only [div_eq_mul_inv,one_mul] at hh h₃ ⊢
      unfold inc at *
      linarith only [hh,h₃,show M_var (Fin.snoc v B)-M_var v ≤ ε from hi.trans (min_le_left _ _)]
    linarith [large_excess ha hm hb hbK hm0 hη hr]
  have hl := mul_nonneg hb.le (slope_nonneg ha hb)
  linarith

end
end MaynardTaoAnalytic.Relative

