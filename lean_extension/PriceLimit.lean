module

public import PriceSimplex
public import MaynardTaoAnalytic.ImplicitFormula

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The Bellman test implies the asserted upper bound for the
same sieve constant as in the main project. -/

variable {h : Table} {d C : ℝ}

theorem finite_upper (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d)
    {N : ℕ} (hN : 2 ≤ N) (hL : 500 ≤ log N) :
    Mk_val N ≤ log N + d + error C (N:ℝ)⁻¹ (log N+d) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hN
  refine criterion (offer (n+1) hh hd ht (b:=((n+2:ℕ):ℝ)⁻¹) (by positivity)
    (by rw [log_inv];linarith) (by rw [log_inv,neg_neg]) ?_)
  exact mul_inv_cancel₀ (by positivity)

theorem error_zero (C d : ℝ) :
    Tendsto (fun N : ℕ => error C (N:ℝ)⁻¹ (log N+d)) atTop (𝓝 0) := by
  have hv : Tendsto (fun N : ℕ => log N+d) atTop atTop :=
    tendsto_atTop_add_const_right _ d (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hf : Tendsto (fun N : ℕ => √((N:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.sqrt
  unfold error
  simpa only [mul_zero,add_zero] using
    (hf.const_mul 6642).add ((tendsto_const_nhds (x:=648*C+16*C^2)).div_atTop hv)

theorem direct_upper (hh : Regular h C) (hd : -1 ≤ d) (ht : Bellman h d) :
    sieveConstant ≤ d := by
  have hv := (error_zero C d).const_add d
  rw [add_zero] at hv
  refine le_of_tendsto_of_tendsto sieveConstant_spec.2.1 hv ?_
  filter_upwards [eventually_ge_atTop 2, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop 500)] with N hn hl
  change Mk_val N - log N ≤ d+error C (N:ℝ)⁻¹ (log N+d)
  linarith only [finite_upper hh hd ht hn hl]

/-- A Lipschitz price correction gives the required motion estimate.
For insertions larger than one we use the range instead. -/
theorem motion_of_lipschitz {K : ℝ} (hk : 0 ≤ K)
    (lo : ∀ s p,0 ≤ s → 0 ≤ p → -(56/100) ≤ p*h s p)
    (hi : ∀ s p,0 ≤ s → 0 ≤ p → p*h s p ≤ 80)
    (lip : ∀ s p t q : ℝ, 0 ≤ s → 0 ≤ p → 0 ≤ t → 0 ≤ q →
      q*h t q-p*h s p ≤ K*(|s-t|+|q-p|))
    (s p x : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ x) (hs : x ≤ s) :
    state h (s-x) (p+mark x)-state h s p ≤ (82+2*K)*x := by
  have ht := add_nonneg hp (mark_pos hx)
  unfold state
  rcases le_total x 1 with h₁|h₁
  · have hm : mark x ≤ x := mul_le_of_le_one_right hx (by simpa using sqrt_le_sqrt h₁)
    have hf := lip s p (s-x) (p+mark x) (hx.trans hs) hp (sub_nonneg.mpr hs) ht
    rw [sub_sub_cancel,add_sub_cancel_left,abs_of_nonneg hx,abs_of_nonneg (mark_pos hx)] at hf
    linarith only [hx,hf,mul_le_mul_of_nonneg_left hm hk]
  linarith only [mul_nonneg hk hx,h₁,lo s p (hx.trans hs) hp,hi _ _ (sub_nonneg.mpr hs) ht]

end
end XorOpenProblems.DirectUpper
