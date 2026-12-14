module

public import MaynardTaoAnalytic.RelativeMassLower

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A relative equivalent with no prescribed decay rate. The length
condition can be replaced by a one-unit backward mass bound. -/
open Topology

theorem controlled_relative (H C ε : ℝ) (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → Q n b ≤ η →
      sumAt (Mk_val n-1) b ≤ C*Q n b+1/(n:ℝ)^2 →
      |extra n b-exp sieveConstant*Q n b| ≤ ε*(exp sieveConstant*Q n b) := by
  obtain ⟨δ,hd,hu⟩ := unrestricted_upper H ε he
  obtain ⟨ζ,hz,hl⟩ := Adapt.controlled_lower H C ε hc he
  refine ⟨min δ ζ,lt_min hd hz,?_⟩
  filter_upwards [hu,hl] with n hn hn' h b hb hh hq hs
  have h₁ := hn b hb hh (hq.trans (min_le_left _ _))
  have h₂ := hn' b hb hh (hq.trans (min_le_right _ _)) hs
  rw [abs_le];constructor <;> linarith only [h₁,h₂]

/-- For h ≤ n^A the only rate assumption is Q → 0. Both quantifiers
are uniform in the length, the weights and their positive minimum. -/
theorem uniform_relative (H A ε : ℝ) (he : 0 < ε) :
    ∃ η : ℝ,0 < η ∧ ∀ᶠ n : ℕ in atTop,∀ {h : ℕ} (b : Fin h → ℝ),
      (∀ i,0 < b i) → (∀ i,b i ≤ H) → (h:ℝ) ≤ (n:ℝ)^A →
      (∑ i,exp (-Mk_val n/b i)) ≤ η →
      |M_var_any (Fin.append (fun _ : Fin n => (1:ℝ)) b) - Mk_val n -
        exp sieveConstant*(∑ i,exp (-Mk_val n/b i))| ≤
      ε*(exp sieveConstant*(∑ i,exp (-Mk_val n/b i))) := by
  obtain ⟨η,hη,hu⟩ := controlled_relative H (multiplier A) ε (exp_pos _).le he
  refine ⟨η,hη,?_⟩
  filter_upwards [hu,log_grows.eventually (eventually_ge_atTop 4),eventually_gt_atTop 0]
    with n hn hL hn0 h b hb hh hh' hq
  exact hn b hb hh hq (shifted_sum hn0 hL hh' hb)

variable {ι : Type*} {l : Filter ι} {n h : ι → ℕ} {b : ∀ i,Fin (h i) → ℝ}
  {H C A : ℝ}

theorem controlled_ratio (hc : 0 ≤ C) (hn : Tendsto n l atTop)
    (hb : ∀ᶠ i in l, (0 < h i) ∧ (∀ j,0 < b i j) ∧ (∀ j,b i j ≤ H))
    (hq : Tendsto (fun i => Q (n i) (b i)) l (𝓝 0))
    (hs : ∀ᶠ i in l,sumAt (Mk_val (n i)-1) (b i) ≤ C*Q (n i) (b i)+1/(n i:ℝ)^2) :
    Tendsto (fun i => extra (n i) (b i)/Q (n i) (b i)) l (𝓝 (exp sieveConstant)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let ξ := ε/(2*exp sieveConstant)
  have hξ : 0 < ξ := by unfold ξ;positivity
  obtain ⟨η,hη,hu⟩ := controlled_relative H C ξ hc hξ
  filter_upwards [hn.eventually hu,hb,hs,hq.eventually (Iio_mem_nhds hη)]
    with i hi hv hs' hq'
  have hp := Q_pos (n i) (b i) hv.1
  have hh := hi (b i) hv.2.1 hv.2.2 (le_of_lt hq') hs'
  rw [Real.dist_eq,div_sub' hp.ne',mul_comm (Q (n i) (b i)) (exp sieveConstant),
    abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  have hx : ξ * exp sieveConstant = ε/2 := by unfold ξ;field_simp
  linarith only [hh,congrArg (· * Q (n i) (b i)) hx,mul_pos he hp]

theorem polynomial_ratio (hn : Tendsto n l atTop)
    (hb : ∀ᶠ i in l, (0 < h i) ∧ (∀ j,0 < b i j) ∧ (∀ j,b i j ≤ H))
    (hh : ∀ᶠ i in l,(h i:ℝ) ≤ (n i:ℝ)^A)
    (hq : Tendsto (fun i => Q (n i) (b i)) l (𝓝 0)) :
    Tendsto (fun i => extra (n i) (b i)/Q (n i) (b i)) l (𝓝 (exp sieveConstant)) := by
  apply controlled_ratio (C:=multiplier A) (exp_pos _).le hn hb hq
  filter_upwards [hn.eventually (eventually_gt_atTop 0),hb,hh,
    (log_grows.comp hn).eventually (eventually_ge_atTop 4)] with i hi hv hj hL
  exact shifted_sum hi hL hj hv.2.1

end
end MaynardTaoAnalytic.Relative

