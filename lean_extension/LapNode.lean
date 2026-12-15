module

public import LapInteger

@[expose] public section

namespace XorOpenProblems.Laplace
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open XorOpenProblems.Ladder (Profile Sectors Test pressure size remove prod)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! One rate at a time. The floor is taken after accounting for both
endpoint errors. The term may have either sign. -/
variable {n Z L : ℕ} {c : ℤ}

def targetC := 577216/1000000-eulerMascheroniConstant-2648/10000

lemma true_factor (n L : ℕ) :
    (687584:ℝ)*10^104-L-((base10:ℝ)*log (node n)-L) =
    base10*(1-eulerMascheroniConstant-targetC-log (node n)) := by
  unfold base10 targetC
  push_cast
  ring

lemma integral_low (n Z L : ℕ) (c : ℤ) (hn : 0 < n) :
    (low n Z L c:ℝ)*(n:ℝ)^12 ≤
    (c:ℝ)*Z*value n L - |(c:ℝ)| * (|(value n L:ℝ)| + ((Z:ℝ)+1)* |(denPoly n:ℝ)| * pad) := by
  let A := c*(Z:ℤ)*value n L - |c| * (|value n L| + ((Z:ℤ)+1)*|denPoly n| * pad)
  have h : low n Z L c*(n:ℤ)^12 ≤ A := Int.ediv_mul_le A (by positivity : (n:ℤ)^12 ≠ 0)
  unfold A at h
  exact_mod_cast h

lemma scaled_value (hn : 0 < n) (L : ℕ) :
    (value n L:ℝ)-(denPoly n:ℝ)*(base10*log (node n)-L) =
      n^12*(base10*table.form (entry (node n)
        (1-eulerMascheroniConstant-targetC-log (node n)) (moment (node n)))) := by
  rw [formula,value]
  push_cast
  rw [den_eval hn,num_eval hn]
  have h := congrArg ((n:ℝ)^12*gramPoly (node n) * ·) (true_factor n L)
  linarith only [h]

theorem node_low (c : ℤ) (hn : 0 < n)
    (hz : rootCheck n Z = true) (hl : logCheck n L = true) :
    (low n Z L c:ℝ) ≤ base10^2 * ((c:ℝ)*table.limit targetC (node n)) := by
  have h₁ := root_bounds hn hz
  have h₂ := log_bounds hn hl
  have h := directed (C:=(c:ℝ)) (Y:=(value n L:ℝ)) (G:=(denPoly n:ℝ))
    (by have := base_pos;positivity) h₁.1 h₁.2 h₂.1 h₂.2
  have hh := (integral_low n Z L c hn).trans h
  rw [scaled_value hn L] at hh
  apply (mul_le_mul_iff_left₀ (pow_pos (show 0 < (n:ℝ) by positivity) 12)).mp
  unfold Pencil.limit
  exact hh.trans_eq (by ring)

end
end XorOpenProblems.Laplace
