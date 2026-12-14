module

public import MaynardTaoAnalytic.UpperDifferential

@[expose] public section

namespace MaynardTaoAnalytic.Relative
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The excess log gain on [H,K] is bounded by its value at K
times H/K. The rough endpoint estimate grows only as log K. -/
open Set Topology
variable {n : ℕ} {a : Fin (n+1) → ℝ} {K H B ε m d : ℝ}

lemma gain_slope_comparison (ha : ∀ i,0 < a i) (hd : 0 < d) (hH : 0 < H)
    (hk : H ≤ K) (hb : 0 < B) (hb' : B ≤ H)
    (h : ∀ x ∈ Icc H K,∀ hx : 0 < x,logGain a d x-2*ε ≤ x*slope ha hx) :
    logGain a d B ≤ 2*ε + H*((logGain a d K-2*ε)/K) := by
  let f := fun x => (logGain a d x-2*ε)/x
  have hg (x) (hx : 0 < x) :
      HasDerivAt f ((slope ha hx * x - (logGain a d x-2*ε)) / x^2) x := by
    simpa only [f,id_eq,mul_one] using!
      ((logGain_deriv ha hx hd).sub_const (2*ε)).div (hasDerivAt_id x) hx.ne'
  have hp (x) (hx : x ∈ Icc H K) : 0 < x := hH.trans_le hx.1
  have hmono : MonotoneOn f (Icc H K) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (hg x (hp x hx)).continuousAt.continuousWithinAt
    · exact fun x hx => (hg x (hp x (interior_subset hx))).differentiableAt.differentiableWithinAt
    intro x hx
    have hx0 := hp x (interior_subset hx)
    rw [(hg x hx0).deriv]
    exact div_nonneg (sub_nonneg.mpr ((h x (interior_subset hx) hx0).trans_eq (mul_comm _ _)))
      (sq_nonneg _)
  have hh := hmono ⟨le_rfl,hk⟩ ⟨hk,le_rfl⟩ hk
  have h' := (div_le_iff₀ hH).mp hh
  linarith [(logGain_mono ha hd) (show B ∈ Ioi (0:ℝ) from hb) hH hb']

theorem uniform_increment_upper (H ε : ℝ) (hH : 2 ≤ H) (hε : 0 < ε) :
    ∀ᶠ m : ℝ in atTop,∀ {k : ℕ} {v : Fin (k+1) → ℝ} {d B : ℝ},
      (∀ i,0 < v i) → (∀ i,v i ≤ H) → (∑ i,weightMass m (v i)) ≤ 99 →
      m = M_var v → 0 < d → -log d ≤ m+1 →
      (∀ t : ℝ,0 < t → M_var (Fin.snoc (Fin.snoc v t) 1) ≤ M_var (Fin.snoc v t) + d) →
      0 < B → B ≤ H → inc v B ≤ exp (3*ε)*d*exp (m*(1-1/B)) := by
  have hH' : 0 < H := by linarith
  obtain ⟨K,hK,hx⟩ := cutoff_large hH' hε
  obtain ⟨η,hη,hu⟩ := upper_differential hε
  have hk := hH'.trans_le hK
  filter_upwards [upper_scale hk hη hε] with m hm' k v d B hv hvH hQ hm hd hn hcap hb hb'
  obtain ⟨hm2,hm1,hs,hη',hg⟩ := hm'
  have hm0 : 0 < m := by linarith
  have hr (t) (ht : 0 < t) (ht' : t ≤ K) :=
    rough_increment hv hm hk hm2 (fun i => (hvH i).trans hK) hQ ht ht'
  have hbound (t) (ht : t ∈ Icc H K) (ht0 : 0 < t) :
      logGain v d t-2*ε ≤ t*slope hv ht0 := by
    have hl := hr t ht0 ht.2
    have hc : inc v t ≤ min ε η := by
      have hmon : -m/t ≤ -m/K := by
        rw [neg_div,neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left hm0.le ht0 ht.2)
      exact hl.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.mpr hmon) (by positivity)).trans hs)
    exact hu hv ht0 hm1 hm (hH.trans ht.1) ht.2 hd (hcap t ht0) hc hη'
      ((rough_gain hv hm hd hn ht0 hk hl).trans hg)
  have hc := gain_slope_comparison hv hd hH' hK hb hb' hbound
  have hl : H*((logGain v d K-2*ε)/K) ≤ ε :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith [rough_gain hv hm hd hn hk hk (hr K hk le_rfl)]) hk.le) hH'.le).trans hx
  have h : logGain v d B ≤ 3*ε := by linarith
  rw [logGain,← hm,sub_le_iff_le_add] at h
  rw [Real.log_le_iff_le_exp (div_pos (inc_pos hv hb) hd),exp_add,div_le_iff₀ hd] at h
  exact h.trans_eq (by ring)

end
end MaynardTaoAnalytic.Relative

