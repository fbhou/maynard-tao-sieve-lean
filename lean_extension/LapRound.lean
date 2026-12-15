module

public import LapTaylor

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

/-! Certified logarithms via a directed exponential series. -/
variable {m n : ℕ}

lemma tail_factorial : (base10:ℝ)*((90+1)/((Nat.factorial 90:ℝ)*90)) ≤ 1 := by
  norm_num [base10,Nat.factorial]

lemma exponential (hm : m ≤ 4*base10) :
    (taylor m : ℝ) ≤ base10*exp (unitLog m) ∧
      (base10:ℝ)*exp (unitLog m) ≤ taylor m + 8101 := by
  have h := advance_sum hm 90
  simp only [summand,←Finset.mul_sum,Nat.cast_ofNat] at h
  have hh := unit_range hm
  have h₁ := Real.sum_le_exp_of_nonneg hh.1 90
  have h₂ := Real.exp_bound' hh.1 hh.2 (by decide : 0 < 90)
  have he := mul_le_mul_of_nonneg_left h₂ base_pos.le
  have hs := mul_le_mul_of_nonneg_right (pow_le_one₀ hh.1 hh.2 (n:=90))
    (show 0 ≤ (base10:ℝ)*((90+1)/((Nat.factorial 90:ℝ)*90)) by positivity)
  simp only [Nat.cast_ofNat] at he
  unfold taylor
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left h₁ base_pos.le),
    by linarith only [he,h.2,hs,tail_factorial]⟩

def logCheck (n m : ℕ) : Bool :=
  decide (m ≤ 4*base10) &&
    ((decide (n=4 ∧ m=0)) || decide (4*(taylor m + 8101)^4 ≤ n*base10^4)) &&
    decide (n*base10^4 ≤ 4*(taylor m + 2500000)^4)

def node (n : ℕ) := (n:ℝ)/4

lemma node_pos (hn : 0 < n) : 0 < node n := by unfold node;positivity

lemma fourth_exp (x : ℝ) : exp (4*x) = exp x^4 := by
  simpa using (Real.exp_nat_mul x 4)

lemma exp_increase (m : ℕ) :
    (taylor m:ℝ)+2500000 ≤ base10*exp (unitLog m) + base10*(pad/(4*(base10:ℝ))) ↔
      (taylor m:ℝ) ≤ base10*exp (unitLog m) := by
  have h : (base10:ℝ)*(pad/(4*(base10:ℝ))) = 2500000 := by norm_num [pad,base10]
  rw [h,add_le_add_iff_right]

lemma log_bounds (hn : 0 < n) (h : logCheck n m = true) :
    (m:ℝ) ≤ base10*log (node n) ∧ (base10:ℝ)*log (node n) ≤ (m:ℝ)+pad := by
  simp only [logCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hlo⟩,hhi⟩ := h
  have he := exponential hm
  have hS := base_pos
  have hv : 4*unitLog m = (m:ℝ)/base10 := by unfold unitLog;ring
  constructor
  · rcases hlo with ⟨rfl,rfl⟩|hlo
    · norm_num [node]
    have h₀ : 4*((taylor m:ℝ)+8101)^4 ≤ (n:ℝ)*base10^4 := by exact_mod_cast hlo
    have h₁ := pow_le_pow_left₀ (by positivity) he.2 4
    rw [mul_pow] at h₁
    rw [mul_comm (base10:ℝ),←div_le_iff₀ hS,Real.le_log_iff_exp_le (node_pos hn),←hv,fourth_exp]
    apply (mul_le_mul_iff_right₀ (pow_pos hS 4)).mp
    unfold node
    linarith only [h₀,h₁]
  have h₀ : (n:ℝ)*base10^4 ≤ 4*((taylor m:ℝ)+2500000)^4 := by exact_mod_cast hhi
  have h₂ : (taylor m:ℝ)+2500000 ≤ base10*exp (unitLog m+pad/(4*(base10:ℝ))) := by
    have h₁ := (exp_increase m).mpr he.1
    have hx := Real.add_one_le_exp ((pad:ℝ)/(4*base10))
    rw [exp_add]
    refine h₁.trans ?_
    rw [←mul_add]
    have hz := Real.one_le_exp_iff.mpr (unit_range hm).1
    have hp : (0:ℝ) ≤ pad/(4*base10) := by positivity
    apply mul_le_mul_of_nonneg_left _ hS.le
    linarith only [mul_le_mul_of_nonneg_left hx (exp_pos (unitLog m)).le,
      mul_le_mul_of_nonneg_right hz hp]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 4
  rw [mul_pow] at h₃
  rw [mul_comm (base10:ℝ),←le_div_iff₀ hS,Real.log_le_iff_le_exp (node_pos hn),
    show ((m:ℝ)+pad)/base10 = 4*(unitLog m+pad/(4*(base10:ℝ))) by rw [add_div,mul_add,hv];ring,
    fourth_exp]
  apply (mul_le_mul_iff_right₀ (pow_pos hS 4)).mp
  unfold node
  linarith only [h₀,h₃]

end
end XorOpenProblems.Laplace
