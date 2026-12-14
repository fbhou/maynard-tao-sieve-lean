module

public import MaynardTaoAnalytic.PointOverlap

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate the common-region estimate. An accurate pair of symmetric
decreasing approximations cannot have exponentially small overlap. -/
variable {n : ℕ} {N T α lam : ℝ} {S : Finset ℝ}
    {F H : Vec (n+2) → ℝ} {f g : L2Simplex (n+2)}

lemma Narrow.noise_small (hn : Narrow n N T α) (hs : Grid α S)
    {d : Vec (n+2)} (hc : Cut d) :
    (∫ y,law (N*T) d y * noise (N*T) d S y) ≤ α^2/2 := by
  have hp := hn.npos
  have ha := hn.small
  have hh : 6 ≤ N*α^3 := by
    have h := pow_le_pow_of_le_one ha.le (by linarith [hn.tiny] : α ≤ 1)
      (by norm_num : (3:ℕ) ≤ 5)
    linarith [mul_le_mul_of_nonneg_left h hp.le,hn.large,hn.pos]
  refine (hc.noise_bound hn.bpos hs).trans ?_
  rw [← hn.dim]
  field_simp
  linarith

lemma Narrow.integrate (hn : Narrow n N T α) (hF : Down F) (hH : Down H)
    (hs : Grid α S) {d : Vec (n+2)} (hc : Cut d)
    (h : ∀ y,law (N*T) d y ≠ 0 → noise (N*T) d S y < α^2 →
      overlap N (10*α)*law (N*T) d y ≤ F y*H y) :
    exp (-563*price N (10*α))/8 ≤ ⟪hF.toTrial.lift,hH.toTrial.lift⟫ := by
  let A := overlap N (10*α)
  have hA : 0 < A := by unfold A overlap;positivity
  have h₁ := hn.noise_small hs hc
  have h₂ := hF.prod_int hH
  have ha := hn.small
  have hi := hc.noise_int hn.bpos hs
  have h₃ : A*(α^2*(∫ y,law (N*T) d y) -
      ∫ y,law (N*T) d y * noise (N*T) d S y) ≤ α^2*(∫ y,F y*H y) := by
    rw [← integral_const_mul,← integral_sub ((hc.int hn.bpos).const_mul _) hi,
      ← integral_const_mul,← integral_const_mul]
    refine integral_mono ((Relative.minusInt ((hc.int hn.bpos).const_mul _) hi).const_mul _)
      (h₂.1.const_mul _) (fun y => ?_)
    have hw := hc.nonneg (N*T) y
    have hv := noise_nonneg d y (N*T) S
    have hr := mul_nonneg (hF.pos y) (hH.pos y)
    by_cases hx : law (N*T) d y = 0
    · rw [hx];nlinarith only [mul_nonneg (sq_nonneg α) hr]
    rcases lt_or_ge (noise (N*T) d S y) (α^2) with hs'|hs'
    · linarith only [mul_le_mul_of_nonneg_left (h y hx hs') (sq_nonneg α),
        mul_nonneg hA.le (mul_nonneg hw hv)]
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos hA.le (sub_nonpos.mpr ?_)) (mul_nonneg (sq_nonneg α) hr)
    rw [mul_comm];exact mul_le_mul_of_nonneg_left hs' hw
  rw [hc.prob hn.bpos,h₂.2] at h₃
  have h₄ := mul_le_mul_of_nonneg_left h₁ hA.le
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  unfold A overlap at *
  linarith only [h₃,h₄]

theorem Narrow.overlap_lower (hn : Narrow n N T α) (hf : Branch lam f) (hg : Branch lam g)
    (hl : lam ≤ T) (hd : T-lam ≤ 1/N^4)
    (hF : Down F) (hH : Down H) (hx : ‖f-hF.toTrial.lift‖ ≤ 1/4)
    (hz : ‖g-hH.toTrial.lift‖ ≤ 1/4) :
    exp (-563*price N (10*α))/8 ≤ ⟪hF.toTrial.lift,hH.toTrial.lift⟫ := by
  obtain ⟨x,hx₁,hx₂,hx₃⟩ := hn.find_point hf hl hd hF hx
  obtain ⟨z,hz₁,hz₂,hz₃⟩ := hn.find_point hg hl hd hH hz
  have hN : 1 ≤ (↑(n+2:ℕ):ℝ)*(10*α) := by rw [← hn.dim];linarith [hn.large_one]
  obtain ⟨J,r,hr,h₁,h₂⟩ := reserve_pair hx₂ hz₂ (by linarith [hn.small]) (by linarith [hn.tiny]) hN
  obtain ⟨G,hG⟩ := fine_grid hn.small (by linarith [hn.tiny])
  exact hn.integrate hF hH hG (hr.cut _ _)
    (hr.common_point hn.bpos hF hH hx₁ hz₁ hx₂ hz₂ hx₃ hz₃ h₁ h₂ hG rfl hn.dim)

end
end MaynardTaoAnalytic.Gap

