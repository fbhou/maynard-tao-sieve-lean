module

public import MaynardTaoAnalytic.SharpLocalization

@[expose] public section

namespace MaynardTaoAnalytic.Moments
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Uniform first-moment discrepancy, including arbitrary
localizations of a trial whose norm may be zero. -/
open Finset Rates Topology
variable {n : ℕ} {u : Fin (n+1) → ℝ} {a t : ℝ}

def share (u : Fin (n+1) → ℝ) (t : ℝ) (S : Finset (Fin (n+1))) := ∑ i ∈ S,target u t i

lemma share_range (hu : ∀ i,0 < u i) (t : ℝ) (S : Finset (Fin (n+1))) :
    0 ≤ share u t S ∧ share u t S ≤ 1 := by
  let b i := exp (sieveConstant - t/u i) / u i
  have hb i : 0 < b i := div_pos (exp_pos _) (hu i)
  have hR : 0 < ∑ i,b i := sum_pos (fun i _ => hb i) univ_nonempty
  change 0 ≤ ∑ i ∈ S,b i/(∑ j,b j) ∧ ∑ i ∈ S,b i/(∑ j,b j) ≤ 1
  rw [← sum_div]
  exact ⟨div_nonneg (sum_nonneg fun i _ => (hb i).le) hR.le,
    (div_le_one hR).mpr (sum_le_univ_sum_of_nonneg fun i => (hb i).le)⟩

def meanConstant (a : ℝ) := 2*((44000/a)^2 + energyConstant a 1)+2

lemma mean_constant (ha : 0 < a) : 2 ≤ meanConstant a := by
  unfold meanConstant energyConstant;exact le_add_of_nonneg_left (by positivity)

lemma mean_algebra {X p z D r : ℝ} (_ha : 0 < a) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (h₁ : (X-z)^2 ≤ (44000/a)^2*r)
    (h₂ : (z-p)^2 ≤ energyConstant a 1*(r+D)) :
    (X-p)^2 ≤ meanConstant a * (r+D) := by
  unfold meanConstant
  linarith [mul_nonneg (sq_nonneg (44000/a)) hD,sq_nonneg (X-z-(z-p))]

lemma mean_unit (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ 1) →
    ∀ {t},root u t → ∀ f : L2Simplex (n+1), ‖f‖ = 1 →
    ∀ S : Finset (Fin (n+1)),
      (⟪groupAxis S f,f⟫ - share u t S)^2 ≤
        meanConstant a * (remainder (sizeLog n) + (M_var u-⟪f,A_u u f⟫)) := by
  have hlim := sizeLog_top.const_mul_atTop (show 0 < a/4 by positivity)
  filter_upwards [norm_box ha,sizeLog_top.eventually (eventually_ge_atTop (10^6:ℝ)),
    hlim.eventually (eventually_ge_atTop 256),energy_marginal_rate ha zero_lt_one]
    with n hb hl hl' hm
  intro u hlo hu t ht f hf S
  let L := sizeLog n
  let Q := ⟪f,A_u u f⟫
  let D := M_var u-Q
  have hD : 0 ≤ D := by
    have hh := inner_A_u_le_M_var u f
    rw [hf,one_pow,mul_one] at hh;exact sub_nonneg.mpr hh
  have hL : 0 < L := by unfold L;linarith
  have hr : 0 ≤ remainder L := div_nonneg (log_nonneg (by unfold L;linarith)) hL.le
  have hp (i) := ha.trans_le (hlo i)
  by_cases h : D ≤ 1/2
  · have hQ : a/4*L ≤ Q := by
      have h₁ : a/2*L ≤ M_var u := (hb hlo hu).1
      change 256 ≤ a/4*L at hl'
      unfold D at h;linarith
    have hq : 256 ≤ Q := hl'.trans hQ
    let z₀ := (∑ i ∈ S,u i * J_func i f)/Q
    refine mean_algebra (z:=z₀) ha hD hr ?_ ?_
    · have h₁ : |⟪groupAxis S f,f⟫ - z₀| ≤ 11000/Q := group_mass_energy hp hu hf rfl hq h S
      have h₂ : 11000/Q ≤ 44000/a*(1/L) :=
        (div_le_div_of_nonneg_left (by norm_num) (by positivity) hQ).trans_eq (by ring)
      have h₃ : (1/L)^2 ≤ remainder L := by
        have hlog := (log_small hl).1
        unfold remainder L
        field_simp
        nlinarith
      have h₄ := pow_le_pow_left₀ (abs_nonneg _) (h₁.trans h₂) 2
      rw [sq_abs,mul_pow] at h₄
      exact h₄.trans (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
    · have h₁ := (hm hlo hu ht f hf (show M_var u - ⟪f,A_u u f⟫ ≤ 1 from
        le_trans h (by norm_num))).2
      have h₂ : |z₀-share u t S| ≤ ∑ i,|u i*J_func i f/Q-target u t i| := by
        unfold z₀ share
        rw [sum_div,← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _)
      have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
      rw [sq_abs] at h₃
      exact h₃.trans h₁
  · have hx : 0 ≤ ⟪groupAxis S f,f⟫ ∧ ⟪groupAxis S f,f⟫ ≤ 1 := by
      rw [groupAxis_form]
      have hs := coord_add_slack f
      rw [hf,one_pow] at hs
      exact ⟨sum_nonneg (fun i _ => coordMass_nonneg f i),
        (sum_le_univ_sum_of_nonneg (coordMass_nonneg f)).trans (by linarith [slackMass_nonneg f])⟩
    obtain ⟨h₁,h₂⟩ := share_range hp t S
    have hh : |⟪groupAxis S f,f⟫-share u t S| ≤ 1 := abs_le.mpr
      ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have hb' := pow_le_one₀ (abs_nonneg _) hh (n:=2)
    rw [sq_abs] at hb'
    exact hb'.trans (show 1 ≤ meanConstant a * (remainder L+D) by
      nlinarith [mean_constant ha])

def bias (S : Finset (Fin n)) (p : ℝ) (g : L2Simplex n) :=
  ⟪groupAxis S g,g⟫ - p * ‖g‖^2

theorem mean_bound (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ {u : Fin (n+1) → ℝ}, (∀ i,a ≤ u i) → (∀ i,u i ≤ 1) →
    ∀ {t},root u t → ∀ g : L2Simplex (n+1), ∀ S : Finset (Fin (n+1)),
      (bias S (share u t S) g)^2 ≤
        meanConstant a * (remainder (sizeLog n)*‖g‖^2 + localized u (M_var u) g) * ‖g‖^2 := by
  filter_upwards [mean_unit ha] with n hn
  intro u hlo hup t h g S
  by_cases hg : g = 0
  · simp [hg,bias]
  let a₀ := ‖g‖⁻¹
  have hg0 := norm_pos_iff.mpr hg
  have ha₀ : 0 < a₀ := inv_pos.mpr hg0
  have hunit : ‖a₀ • g‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg ha₀.le,show a₀ * ‖g‖ = 1 from inv_mul_cancel₀ hg0.ne']
  have hm := hn hlo hup h (a₀ • g) hunit S
  rw [map_smul,real_inner_smul_left,inner_smul_right,map_smul,real_inner_smul_left,
    inner_smul_right] at hm
  have hl : a₀ * (a₀ * ⟪groupAxis S g,g⟫) - share u t S =
      bias S (share u t S) g / ‖g‖^2 := by unfold bias a₀;field_simp
  have hr : remainder (sizeLog n) + (M_var u - a₀ * (a₀ * ⟪g,A_u u g⟫)) =
      (remainder (sizeLog n)*‖g‖^2 + localized u (M_var u) g)/‖g‖^2 := by
    unfold localized a₀;field_simp
  rw [hl,hr] at hm
  field_simp at hm
  linarith

end
end MaynardTaoAnalytic.Moments

