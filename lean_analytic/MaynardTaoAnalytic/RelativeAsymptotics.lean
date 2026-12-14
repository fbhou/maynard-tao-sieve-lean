module

public import MaynardTaoAnalytic.WindowChoice

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Paper IV, relative asymptotics on both sides of one. The two
dimension thresholds below are independent of the number and values
of the appended weights. The upper bound allows arbitrary length. -/
open Topology

lemma constant_third : 1/3 ≤ exp sieveConstant := by
  have hc : -1 ≤ sieveConstant := by
    linarith [sieveConstant_spec.1.1,Real.eulerMascheroniConstant_lt_two_thirds]
  refine le_trans ?_ (exp_le_exp.mpr hc)
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])

theorem unrestricted_upper (H ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → Q n b ≤ δ →
      extra n b ≤ (1+ε)*exp sieveConstant*Q n b := by
  let K := max H 2
  let ξ := log (1+ε)/5
  have hK : 2 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  have hξ : 0 < ξ := div_pos (log_pos (by linarith)) (by norm_num)
  refine ⟨min 1 (ξ/(54*K)),lt_min zero_lt_one (by positivity),?_⟩
  filter_upwards [relative_upper K ξ hK hξ] with n hn h b hb hh hq
  have hu : 54*K*Q n b ≤ ξ := by
    rw [mul_comm,← le_div_iff₀ (by positivity)]
    exact hq.trans (min_le_right _ _)
  have h₁ := hn b hb (fun i => (hh i).trans (le_max_left _ _))
    (hq.trans (min_le_left _ _)) hu
  rwa [show 5*ξ = log (1+ε) by unfold ξ;ring,exp_add,exp_log (by positivity),
    mul_comm (exp sieveConstant)] at h₁

theorem relative_lower (H A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → (h:ℝ) ≤ (n:ℝ)^A → Q n b ≤ smallTail n →
      (1-ε)*exp sieveConstant*Q n b ≤ extra n b := by
  let ξ := min (ε/8) (1/8)
  have hξ : 0 < ξ := by unfold ξ;positivity
  have hξ' : ξ ≤ 1/8 := min_le_right _ _
  obtain ⟨δ,C,h⟩ := choose_window (max H 2) A (le_max_right _ _) hξ hξ'
  have hs : (1-ε)*exp sieveConstant ≤ (1-4*ξ)*exp sieveConstant*(1-ξ)-ξ := by
    have h₁ : 8*ξ ≤ ε := by linarith [show ξ ≤ ε/8 from min_le_left _ _]
    linarith only [mul_le_mul_of_nonneg_right h₁ (exp_pos sieveConstant).le,
      mul_le_mul_of_nonneg_right constant_third hξ.le,
      mul_nonneg (sq_nonneg ξ) (exp_pos sieveConstant).le]
  filter_upwards [h,log_grows.eventually (eventually_ge_atTop 4)]
    with n hn hL k b hb hb' hk hq
  have hw := hn _ (Q_nonneg n b) hq
  exact (mul_le_mul_of_nonneg_right hs (Q_nonneg n b)).trans
    (hw.lower hb (fun i => (hb' i).trans (le_max_left _ _)) rfl (shifted_sum hw.base.1 hL hk hb))

/-- A fixed absolute exponent four suffices. The upper comparison has no
polynomial restriction on h, as stated separately in unrestricted_upper. -/
theorem relative_asymptotics (H A ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → (h:ℝ) ≤ (n:ℝ)^A →
      (∑ i,exp (-Mk_val n/b i)) ≤ 1/(log n)^4 →
      |M_var_any (Fin.append (fun _ : Fin n => (1:ℝ)) b) - Mk_val n -
        exp sieveConstant*(∑ i,exp (-Mk_val n/b i))| ≤
      ε*(exp sieveConstant*(∑ i,exp (-Mk_val n/b i))) := by
  obtain ⟨δ,hδ,hh⟩ := unrestricted_upper H ε hε
  filter_upwards [hh,relative_lower H A ε hε,smallTail_limit.eventually (Iio_mem_nhds hδ)]
    with n hu hl hsmall k b hb hb' hk hq
  have hx := hu b hb hb' (le_trans hq (le_of_lt hsmall))
  have hy := hl b hb hb' hk hq
  change |extra n b - exp sieveConstant*Q n b| ≤ ε*(exp sieveConstant*Q n b)
  rw [abs_le]
  constructor <;> linarith only [hx,hy]

end
end MaynardTaoAnalytic.Relative

