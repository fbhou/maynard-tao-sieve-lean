module

public import LapRound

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

/-! At z=n/4 the exponential of z log z is a fourth root. -/
variable {n Z : ℕ}

def rootCheck (n Z : ℕ) : Bool :=
  decide (Z^4*4^n ≤ base10^4*n^n) && decide (base10^4*n^n ≤ (Z+1)^4*4^n)

lemma fourth_eq (hn : 0 < n) :
    (base10*exp (node n*log (node n)))^4*(4:ℝ)^n =
    (base10:ℝ)^4*(n:ℝ)^n := by
  have h : exp (node n*log (node n))^4 = (node n)^n := by
    rw [←fourth_exp,←mul_assoc,show 4*node n = (n:ℝ) by unfold node;ring,
      exp_nat_mul,exp_log (node_pos hn)]
  rw [mul_pow,h,mul_assoc,←mul_pow,show node n*4 = (n:ℝ) by unfold node;ring]

lemma root_bounds (hn : 0 < n) (h : rootCheck n Z = true) :
    (Z:ℝ) ≤ base10*exp (node n*log (node n)) ∧
      base10*exp (node n*log (node n)) ≤ (Z:ℝ)+1 := by
  simp only [rootCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have ha : (Z:ℝ)^4*4^n ≤ (base10:ℝ)^4*(n:ℝ)^n := by exact_mod_cast h.1
  have hb : (base10:ℝ)^4*(n:ℝ)^n ≤ ((Z:ℝ)+1)^4*4^n := by exact_mod_cast h.2
  rw [←fourth_eq hn] at ha hb
  have hv := base_pos
  exact ⟨le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    ((mul_le_mul_iff_left₀ (by positivity)).mp ha),
    le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    ((mul_le_mul_iff_left₀ (by positivity)).mp hb)⟩

end
end XorOpenProblems.Laplace
