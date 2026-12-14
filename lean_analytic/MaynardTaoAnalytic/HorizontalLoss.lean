module

public import MaynardTaoAnalytic.DimensionSupport

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Horizontal transfer from the previous dimension. The vertical
neighbor is allowed to pay for the change of the supporting slope. -/
variable {n h N : ℕ} {v : Fin h → ℝ} {a γ L r : ℝ}

lemma tariff_pos (hn : 1 ≤ N) : 0 < tariff N := by
  have hh := norm_pos hn
  unfold tariff;positivity

lemma tariff_anti (hn : 1 ≤ n) (hh : n ≤ N) : tariff N ≤ tariff n := by
  have hp := norm_pos hn
  unfold tariff
  refine one_div_le_one_div_of_le (by positivity) ?_
  exact mul_le_mul (by exact_mod_cast hh) (Mk_val_mono hh) hp.le (by positivity)

lemma change_slope (hn : 3 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i)
    (ha : 0 < a) (hg : 0 < γ) (hc : a-γ ≥ a*tariff (N-1)) :
    gain (N-1) L v (previous N a) ≤
      gain (N-1) L v a+a*tariff (N-1)*tax (N-1) L v γ := by
  have hn' : 2 ≤ N-1 := by omega
  obtain ⟨hp,_,hδ⟩ := prev_difference (show 2 ≤ N by omega) ha
  have hd := hδ.trans (mul_le_mul_of_nonneg_left
    (tariff_anti (by omega : 1 ≤ N-1) (Nat.sub_le N 1)) ha.le)
  have ht := tax_anti hn' hl hv hg (by linarith : γ ≤ previous N a)
  have he := mul_le_mul hd ht (tax_range hn' hl hv hp).1
    (mul_nonneg ha.le (tariff_pos (N:=N-1) (by omega)).le)
  linarith only [support hn' hl hv hp ha,he]

lemma horizontal (hn : 3 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i)
    (ha : 0 < a) (hg : 0 < γ) (hc : a-γ ≥ a*tariff (N-1))
    (hs : 1/2 ≤ scale N L a) (hs' : scale N L a ≤ 2)
    (hr : 0 ≤ r) (hD : baseLoss N ≤ r) :
    gain N L v a + (1/(N:ℝ))*(defect N L v a/2)+tariff N*(a*tax N L v a) ≤
      gain (N-1) L v a + tariff (N-1)*(a*tax (N-1) L v γ) + (1/(N:ℝ))*(2*r) := by
  have hn' : 2 ≤ N := by omega
  have hs0 : 0 < scale N L a := by linarith
  have hN : 0 < (N:ℝ) := by positivity
  have h₀ := change_slope hn hl hv ha hg hc
  have ht : scale N L a*((baseLoss N):ℝ) ≤ 2*r :=
    (mul_le_mul_of_nonneg_left hD hs0.le).trans (mul_le_mul_of_nonneg_right hs' hr)
  have hu := mul_le_mul_of_nonneg_right hs (defect_nn hn' hv hs0)
  have hi := shifted_step hn' hv hs0
  have hh := mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hN.le)
  have he := mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hN.le)
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [h₀,hi,hh,he]

end
end MaynardTaoAnalytic.Relative.Adapt

