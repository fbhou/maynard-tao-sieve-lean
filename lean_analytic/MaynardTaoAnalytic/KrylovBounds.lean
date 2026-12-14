module

public import MaynardTaoAnalytic.KrylovMoments
public import MaynardTaoAnalytic.PackingWitnesses

@[expose] public section

/-! The three explicit integer polynomial trials for Paper III, Certificate A.
They are obtained by rounding scaled solutions of the Hankel systems.
Only positivity of the exact Rayleigh gains is used in the proof. -/
namespace MaynardTaoAnalytic
namespace Krylov

def c20 (i : ℕ) : ℤ :=
  [23211, -530477, 2924206, -3605080, -12844997, 49329234,
   -73654728, 61072712, -30311930, 8958263, -1454880, 100000][i]?.getD 0

def c32 (i : ℕ) : ℤ :=
  [-89286, 2796268, -25441753, 105309687, -239196502, 328390046,
   -286835855, 162870611, -59849511, 13716882, -1781108, 100000][i]?.getD 0

def c36 (i : ℕ) : ℤ :=
  [-1149971, 35084227, -311309551, 1257937947, -2791549551, 3746622108,
   -3200461226, 1777666840, -639069887, 143299738, -18204866, 1000000][i]?.getD 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem gains_positive :
    0 < gain 20 31201 c20 ∧ 0 < gain 32 35041 c32 ∧ 0 < gain 36 35931 c36 := by
  decide +kernel

/-- A fourth trial useful in the transition to Certificate C. -/
def c46 (i : ℕ) : ℤ :=
  [-177799, 5207641, -44405558, 172538390, -368270693, 475390894,
   -390510562, 208530916, -72054268, 15525825, -1895049, 100000][i]?.getD 0

set_option maxRecDepth 10000 in
theorem extra_gain : 0 < gain 46 37640 c46 := by decide +kernel

end Krylov

theorem M46_lower : 3.764 < Mk_val 46 := by
  have h := Krylov.lower_of_gain (n := 45) (by decide) Krylov.extra_gain
  push_cast at h
  change (37640:ℝ)/10000 < Mk_val 46 at h
  linarith

theorem krylov_strict_lower :
    31201/10000 < Mk_val 20 ∧ 35041/10000 < Mk_val 32 ∧ 35931/10000 < Mk_val 36 := by
  obtain ⟨ha,hb,hc⟩ := Krylov.gains_positive
  have h1 := Krylov.lower_of_gain (n := 19) (by decide) ha
  have h2 := Krylov.lower_of_gain (n := 31) (by decide) hb
  have h3 := Krylov.lower_of_gain (n := 35) (by decide) hc
  push_cast at h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem krylov_bounds : KrylovBounds := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  obtain ⟨h1,h2,h3⟩ := krylov_strict_lower
  rcases hn with rfl|rfl|rfl <;> norm_num [krylovAnchor] <;> linarith

theorem residual_stability_through_36 {s r : ℕ} (hs : 1 ≤ s) (hw : r+s ≤ 36) :
    ResidualStabilityAt (1/10^6) s r := by
  by_cases h1 : s = 1
  · subst s; exact residual_stability_one.atPrefix _
  by_cases h3 : s ≤ 3
  · exact (residual_stability_two_three (by omega) h3).atPrefix _
  have hs4 : 4 ≤ s := by omega
  obtain ⟨h0,hlt,he⟩ := cap_endpoints_four_to_thirtysix hs4 (by omega)
  exact ⟨_,h0,hlt,he,fun _ _ hΓ hcl _ hu hcap =>
    small_packing_bound krylov_bounds subcap_packing r s hs4 hw hΓ hcl hu hcap⟩

end MaynardTaoAnalytic
