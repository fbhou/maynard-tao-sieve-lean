module

public import MaynardTaoAnalytic.FineZone

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform choice of constants. For a fixed coefficient C in the
backward mass inequality the smallness threshold is independent of n. -/
variable {H C ε : ℝ}

theorem zone_exists (hH : 2 ≤ H) (hc : 1 ≤ C) (he : 0 < ε) (he' : ε ≤ 1/8) :
    ∃ η δ V : ℝ,0 < η ∧ ∀ᶠ n : ℕ in atTop,
      ∀ q : ℝ,smallTail n ≤ q → q ≤ η →
        ∃ k,Zone n k (levels n) (Mk_val n) H (C*q) ε δ V q (rho n) := by
  obtain ⟨δ,hd,hd',hs⟩ := choose_step he he'
  let V := ε/C
  let K := max 1 (8*(432*H*C+1)/(δ*ε))
  have hv : 0 < V := by unfold V;positivity
  have hv' : V ≤ ε := div_le_self he.le hc
  have hV : V*C ≤ ε := (div_mul_cancel₀ _ (by linarith : C ≠ 0)).le
  have hK : 1 ≤ K := le_max_left _ _
  have hk : 8*(432*H*C+1) ≤ δ*ε*K := by
    rw [mul_comm (δ*ε),← div_le_iff₀ (by positivity)]
    exact le_max_right _ _
  refine ⟨min (ε/(2*K)) (V/(1728*H*C)),δ,V,by positivity,?_⟩
  filter_upwards [fine_eventually hK hv he,
    Mk_val_tendsto_atTop.eventually (eventually_ge_atTop (8*H)),
    Mk_val_tendsto_atTop.eventually (eventually_ge_atTop (1/δ))]
    with n fn hn hn' q hq hq'
  have hp : 1/Mk_val n ≤ δ := by
    rw [div_le_iff₀ (by linarith [fn.norm_lower]),mul_comm]
    exact (div_le_iff₀ hd).mp hn'
  have hb := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (hq'.trans (min_le_left _ _))
  have hm := (le_div_iff₀ (by positivity : 0 < 1728*H*C)).mp
    (hq'.trans (min_le_right _ _))
  exact fn.assemble he he' hd hd' hs hK hk hH hc hv hv' hV hn hp hq
    (by linarith only [hb]) (by unfold cap;linarith only [hm])

theorem medium_mass (hH : 2 ≤ H) (hc : 1 ≤ C) (he : 0 < ε) (he' : ε ≤ 1/8) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → smallTail n ≤ Q n b → Q n b ≤ η →
      sumAt (Mk_val n-1) b ≤ C*Q n b →
      ((1-5*ε)*exp sieveConstant*(1-ε)-ε)*Q n b ≤ extra n b := by
  obtain ⟨η,δ,V,hη,hz⟩ := zone_exists hH hc he he'
  refine ⟨η,hη,?_⟩
  filter_upwards [hz] with n hn h b hb hh hq hq' hu
  obtain ⟨k,Z⟩ := hn _ hq hq'
  exact Z.lower (v:=b) ⟨hb,hh,hu⟩ rfl

end
end MaynardTaoAnalytic.Relative.Adapt

