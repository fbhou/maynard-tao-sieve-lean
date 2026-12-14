module

public import MaynardTaoAnalytic.LargeResidualCliqueBounds

@[expose] public section

/-! Paper III: close the small residual ranges in the stability induction.
The finite-range hypothesis is a family of mathematical propositions. -/
namespace MaynardTaoAnalytic
open Real Finset
open scoped Classical

theorem residual_stability_two_three {s : ℕ} (hs : 2 ≤ s) (hs' : s ≤ 3) :
    ResidualStabilityCert (1 / 10^6) s := by
  refine ⟨1/2, by norm_num, by norm_num, ?_, ?_⟩
  · have hu : Mk_val s ≤ 3 * Real.log 3 / 2 := by
      refine (Mk_val_mono hs').trans ?_
      have h := Mk_le_k_log_k_div 1
      norm_num at h
      exact h
    refine M_var_two_le_of_fiber (s := 1/4) (by norm_num)
      (by linarith [Mk_val_nonneg s]) (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · rw [show (1:ℝ)/(1/4) = 4 by norm_num, show (1:ℝ)-1/4 = 3/4 by norm_num]
      linarith [log_four_lt]
    · rw [show (1:ℝ)/(1-1/4) = 4/3 by norm_num]
      have h1 : (1-1/2:ℝ)*Mk_val s ≤ (3/4)*(11/10) := by linarith [log_three_lt]
      have h2 := mul_le_mul h1
        (div_le_div_of_nonneg_right log_four_div_three_lt.le (by norm_num : (0:ℝ) ≤ 1/4))
        (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)) (by norm_num)
      linarith
  · intro r k Γ hΓ hcl u hu hcap
    let C : ℝ := 9999/10000
    obtain ⟨bin, hbin⟩ := partition_with_light_margin s (by omega) hs' hΓ hcl hu C
      (Or.inr ⟨hs, rfl, hcap⟩)
    have hcomp := M_var_any_compress_partition_gen
      (v := fun _ : Fin r => (1:ℝ)) (fun _ => zero_le_one) hu.1 bin
      (c := fun _ => C) (fun _ => by unfold C; norm_num) hbin
    refine hcomp.trans ?_
    let v := Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin s => (0:ℝ))
    let w := fun _ : Fin (r+s) => (1:ℝ)
    have he : Fin.append (fun _ : Fin r => (1:ℝ)) (fun _ : Fin s => C) =
        (1-C) • v + C • w := by
      ext i
      refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [v, w]
    rw [he]
    refine (M_var_any_convex (by norm_num [C]) (by norm_num [C])).trans ?_
    unfold v w C
    rw [M_var_any_append_zero (fun _ => zero_le_one), M_var_any_ones, M_var_any_ones]
    linarith [Mk_val_mono (by omega : r ≤ r+s-1), Mk_val_mono (by omega : r+s-1 ≤ r+s)]

/-- The only remaining stability hypotheses concern 4 ≤ s ≤ 9999. -/
theorem stability_certificates_of_middle_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualStabilityCert (1 / 10^6) s)
    (s : ℕ) (hs : 1 ≤ s) : ResidualStabilityCert (1 / 10^6) s :=
  residual_stability_of_finite_range (fun a ha hb =>
    if h : a ≤ 3 then residual_stability_two_three ha h else hfin a (by omega) hb) s hs

theorem uniform_stability_of_middle_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualStabilityCert (1 / 10^6) s)
    (s k r : ℕ) (hs : 1 ≤ s) {Γ : FinGraph k} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj s) {u : Fin k → ℝ} (hu : u ∈ DetectorPolytope Γ)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcnt : (univ.filter (fun i : Fin k => t < u i)).card < s) :
    (1/10^6) * (Mk_val (r+s) - Mk_val (r+s-1)) * (1-t) ≤
      Mk_val (r+s) - M_var_any (Fin.append (fun _ : Fin r => (1:ℝ)) u) :=
  uniform_stability_of_certs (by norm_num) (by norm_num)
    (stability_certificates_of_middle_range hfin) s k r hs hΓ hcl hu ht0 ht1 hcnt

theorem maximizing_detectors_of_middle_range
    (hfin : ∀ s : ℕ, 4 ≤ s → s ≤ 9999 → ResidualStabilityCert (1 / 10^6) s)
    {n w : ℕ} (hw : 1 ≤ w) {Γ : FinGraph (n+1)} (hΓ : IsSimpleFinGraph Γ)
    (hcl : CliqueBound Γ.adj w)
    (hex : ∃ K : Finset (Fin (n+1)), IsClique Γ K ∧ K.card = w)
    {u : Fin (n+1) → ℝ} (hu : u ∈ DetectorPolytope Γ) :
    M_var u = Mk_val w ↔ ∃ C : Finset (Fin (n+1)), IsClique Γ C ∧ C.card = w ∧ u = indVec C :=
  all_maximizing_detectors_eq_max_cliques (by norm_num) (by norm_num)
    (stability_certificates_of_middle_range hfin) hw hΓ hcl hex hu

end MaynardTaoAnalytic
