module

public import LapLimit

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

/-! The exponential check uses nonnegative integers at a fixed
base10. Its proof controls both truncation and every individual division. -/

def base10 : ℕ := 10^110
def pad : ℕ := 10^7
def unitLog (m : ℕ) := (m:ℝ)/(4*base10)

def advance (m : ℕ) : ℕ → ℕ × ℕ
  | 0 => (base10,0)
  | k+1 =>
    let p := advance m k
    (p.1*m/(4*base10*(k+1)),p.2+p.1)

def taylor (m : ℕ) := (advance m 90).2

lemma base_pos : (0:ℝ) < base10 := by norm_num [base10]
lemma base_nat : 0 < base10 := by norm_num [base10]

lemma floor_bounds (a b : ℕ) (hb : 0 < b) :
    (((a/b:ℕ):ℝ) ≤ (a:ℝ)/b) ∧ (a:ℝ)/b ≤ ((a/b:ℕ):ℝ)+1 := by
  have hp : 0 < (b:ℝ) := by positivity
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · exact_mod_cast ((Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))).le

lemma unit_range {m : ℕ} (hm : m ≤ 4*base10) : 0 ≤ unitLog m ∧ unitLog m ≤ 1 := by
  have := base_pos
  refine ⟨by unfold unitLog;positivity,(div_le_one (by positivity)).mpr ?_⟩
  exact_mod_cast hm

def summand (m k : ℕ) := base10 * (unitLog m^k / k.factorial)

lemma summand_step (m k : ℕ) :
    summand m (k+1) = summand m k*(unitLog m/(k+1:ℝ)) := by
  rw [summand,summand,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,div_mul_eq_div_div]
  ring

lemma advance_bound {m : ℕ} (hm : m ≤ 4*base10) (k : ℕ) :
    ((advance m k).1:ℝ) ≤ summand m k ∧
      summand m k ≤ ((advance m k).1:ℝ)+k := by
  induction k with
  | zero => simp [summand,advance]
  | succ k ih =>
    let r := unitLog m/(k+1:ℝ)
    have h₁ : 0 ≤ r := div_nonneg (unit_range hm).1 (by positivity)
    have h₂ : r ≤ 1 := (div_le_one (by positivity)).mpr
      ((unit_range hm).2.trans (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
    have h := floor_bounds ((advance m k).1*m) (4*base10*(k+1))
      (by have := base_nat;positivity)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,
      show ((advance m k).1:ℝ)*m/(4*base10*(k+1:ℝ)) = (advance m k).1*r by
        unfold r unitLog;rw [div_mul_eq_div_div];ring] at h
    rw [summand_step,advance]
    simp only [Nat.cast_add,Nat.cast_one]
    change _ ≤ summand m k*r ∧ summand m k*r ≤ _
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right ih.1 h₁),
      by linarith only [h.2,mul_le_mul_of_nonneg_right ih.2 h₁,
        mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) k)]⟩

lemma advance_sum {m : ℕ} (hm : m ≤ 4*base10) (k : ℕ) :
    ((advance m k).2:ℝ) ≤ ∑ j ∈ Finset.range k,summand m j ∧
    (∑ j ∈ Finset.range k,summand m j) ≤ (advance m k).2+(k:ℝ)^2 := by
  induction k with
  | zero => simp [advance]
  | succ k ih =>
    rw [Finset.sum_range_succ,advance]
    simp only [Nat.cast_add,Nat.cast_one]
    have h := advance_bound hm k
    constructor <;> linarith only [ih.1,ih.2,h.1,h.2,Nat.cast_nonneg (α:=ℝ) k]

end
end XorOpenProblems.Laplace
