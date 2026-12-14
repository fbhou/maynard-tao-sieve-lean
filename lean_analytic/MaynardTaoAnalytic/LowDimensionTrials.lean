module

public import MaynardTaoAnalytic.KrylovBounds

@[expose] public section

/-! Paper IV. Integer Rayleigh trials for the norm side of the low-dimensional
gap estimates. The bounds on the second variational values are separate. -/
namespace MaynardTaoAnalytic
namespace Krylov

def lowTrial (n i : ℕ) : ℤ :=
  let c : List ℤ := match n with
    | 3 => [0, 6, -79, 250, -278, 100]
    | 4 => [-13, 108, -197, 78, 10]
    | 5 => [192, -3708, 19745, -42542, 40675, -14968, -425, 1000]
    | 6 => [1, -42, 312, -827, 973, -515, 100]
    | 7 => [305, -8320, 64433, -219107, 384472, -368780, 189105, -43496, 443, 1000]
    | 8 => [-1035, 21842, -128758, 324974, -406986, 260192, -77111, 5756, 1000]
    | 9 => [264, -4135, 6102, 82503, -377087, 686310, -650932, 338322, -91290, 10000]
    | 10 => [-2433, 71859, -599715, 2186767, -4125414, 4276262, -2351033, 499766, 105700, -72017, 10000]
    | _ => []
  c[i]?.getD 0

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
theorem low_gains :
    0 < gain 3 16464 (lowTrial 3) ∧
    0 < gain 4 18435 (lowTrial 4) ∧
    0 < gain 5 20070 (lowTrial 5) ∧
    0 < gain 6 21430 (lowTrial 6) ∧
    0 < gain 7 22620 (lowTrial 7) ∧
    0 < gain 8 23660 (lowTrial 8) ∧
    0 < gain 9 24600 (lowTrial 9) ∧
    0 < gain 10 25450 (lowTrial 10) := by
  decide +kernel

end Krylov

theorem low_dimension_strict_lower :
    16464/10000 < Mk_val 3 ∧
    18435/10000 < Mk_val 4 ∧
    20070/10000 < Mk_val 5 ∧
    21430/10000 < Mk_val 6 ∧
    22620/10000 < Mk_val 7 ∧
    23660/10000 < Mk_val 8 ∧
    24600/10000 < Mk_val 9 ∧
    25450/10000 < Mk_val 10 := by
  obtain ⟨h3,h4,h5,h6,h7,h8,h9,h10⟩ := Krylov.low_gains
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := Krylov.lower_of_gain (n := 2) (by decide) h3
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 3) (by decide) h4
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 4) (by decide) h5
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 5) (by decide) h6
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 6) (by decide) h7
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 7) (by decide) h8
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 8) (by decide) h9
    push_cast at h; exact h
  · have h := Krylov.lower_of_gain (n := 9) (by decide) h10
    push_cast at h; exact h

end MaynardTaoAnalytic
