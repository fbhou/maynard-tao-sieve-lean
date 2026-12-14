module

public import MaynardTaoAnalytic.ZoneChoice

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Combine the short interval below (log n)⁻⁴ and the rescaled
rectangle above it. The final hypothesis only concerns the mass
one unit below the unperturbed norm. -/
variable {H C ε : ℝ}

lemma square_small : ∀ᶠ n : ℕ in atTop,1/(n:ℝ)^2 ≤ smallTail n := by
  filter_upwards [fine_eventually (le_refl (1:ℝ)) zero_lt_one
    (by norm_num : (0:ℝ) < 1/8)] with n hn
  have h := hn.start
  have hp : 2 ≤ (n:ℝ) := by exact_mod_cast h
  exact (one_div_le_one_div_of_le (by linarith : (0:ℝ) < n)
    (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2)).trans (hn.small le_rfl)

lemma relative_factor {e d : ℝ} (he : 0 < ε) (he' : ε ≤ 1/8)
    (hd : 9*ε ≤ e) (hd' : d ≤ 5) :
    (1-e)*exp sieveConstant ≤ (1-d*ε)*exp sieveConstant*(1-ε)-ε := by
  have h₀ : 0 ≤ 1-ε := by linarith
  have hp := (exp_pos sieveConstant).le
  have h₁ := mul_le_mul_of_nonneg_right hd'
    (mul_nonneg (mul_nonneg he.le hp) h₀)
  have h₂ := mul_le_mul_of_nonneg_right hd hp
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right constant_third he.le,
    mul_nonneg (sq_nonneg ε) hp]

theorem controlled_lower (H C e : ℝ) (hc : 0 ≤ C) (he : 0 < e) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → Q n b ≤ η →
      sumAt (Mk_val n-1) b ≤ C*Q n b + 1/(n:ℝ)^2 →
      (1-e)*exp sieveConstant*Q n b ≤ extra n b := by
  let ε := min (e/9) (1/8)
  have hε : 0 < ε := by unfold ε;positivity
  have hε' : ε ≤ 1/8 := min_le_right _ _
  have hd : 9*ε ≤ e := by linarith only [show ε ≤ e/9 from min_le_left _ _]
  have hH : 2 ≤ max H 2 := le_max_right _ _
  have hm : C ≤ multiplier C := by
    unfold multiplier;linarith [add_one_le_exp (2*(C+2))]
  obtain ⟨δ,K,hs⟩ := choose_window (max H 2) C hH hε hε'
  obtain ⟨η,hη,hr⟩ := medium_mass hH (by linarith : 1 ≤ C+1) hε hε'
  refine ⟨η,hη,?_⟩
  filter_upwards [hs,hr,square_small] with n hn hn' hsq h b hb hb' hq hu
  have hh : ∀ i,b i ≤ max H 2 := fun i => (hb' i).trans (le_max_left _ _)
  have hq₀ := Q_nonneg n b
  rcases le_total (Q n b) (smallTail n) with ht|ht
  · have hw := hn _ hq₀ ht
    have hu' := hu.trans (add_le_add (mul_le_mul_of_nonneg_right hm hq₀) le_rfl)
    exact (mul_le_mul_of_nonneg_right (relative_factor hε hε' hd (by norm_num : (4:ℝ) ≤ 5))
      hq₀).trans (hw.lower hb hh rfl hu')
  have hu' : sumAt (Mk_val n-1) b ≤ (C+1)*Q n b := by linarith only [hu,ht,hsq]
  exact (mul_le_mul_of_nonneg_right (relative_factor hε hε' hd le_rfl) hq₀).trans
    (hn' b hb hh ht hq hu')

end
end MaynardTaoAnalytic.Relative.Adapt

