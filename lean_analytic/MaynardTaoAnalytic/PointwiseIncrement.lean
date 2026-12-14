module

public import MaynardTaoAnalytic.FockStep
public import MaynardTaoAnalytic.JoinRelative

@[expose] public section

/-! Unconditional consequences of the adjacent-sector comparison. -/
namespace MaynardTaoAnalytic
open Real Filter Topology

theorem pointwise_increment :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)*adjacentIncrement n) atTop (𝓝 1) :=
  pointwise_increment_of_one_step Fock.step_constant Fock.one_step_eventually

theorem five_halves_deficit :
    Tendsto (fun r : ℕ => (r:ℝ) * (Mk_val (r+2) - M_var_any (halfJoin r 5)))
      atTop (𝓝 2) :=
  five_halves_deficit_of_one_step Fock.step_constant Fock.one_step_eventually

theorem clique_join_relative {r s h : ℕ → ℕ}
    (G : ∀ n, FinGraph (h n))
    (hG : ∀ n, IsSimpleFinGraph (G n)) (hi : ∀ n, IndepBound (G n).adj 2)
    (hc : ∀ n, CliqueBound (G n).adj (s n))
    (hh : ∀ n, 0 < h n) (hs : ∀ n, s n ≤ h n)
    (hd : Tendsto (fun n => r n+s n) atTop atTop)
    (hs' : ∀ n, 0 < s n) :
    Tendsto (fun n => joinDeficit (r n) (s n) (h n) / joinMain (r n) (s n) (h n))
      atTop (𝓝 1) :=
  join_relative_of_pointwise pointwise_increment G hG hi hc hh hs hd hs'

end MaynardTaoAnalytic
