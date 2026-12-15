module

public import RootNumeric
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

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

/-! Real Laplace transforms of a positive-coordinate cutoff. All
positions use Lebesgue measure. Values at the endpoints are immaterial. -/

def fall (z x : ℝ) := exp (-(z*x))
def cell (a x : ℝ) := (Ioi a).indicator (fun t => t⁻¹) x
def atom (a z x : ℝ) := fall z x*cell a x^2
def mu (a z : ℝ) (k : ℕ) := ∫ x,atom a z x*x^k
def moment (z : ℝ) (k : ℕ) := (k.factorial:ℝ)*(1/z)^(k+1)
def logTerm (a z : ℝ) := mu a z 1+log a
def offset (a : ℝ) := -log a+1-eulerMascheroniConstant

variable {a x z : ℝ} {g : ℝ → ℝ}

@[fun_prop] lemma cell_meas (a : ℝ) : Measurable (cell a) :=
  measurable_id.inv.indicator measurableSet_Ioi

@[fun_prop] lemma fall_cont (z : ℝ) : Continuous (fall z) := by unfold fall;fun_prop
@[fun_prop] lemma atom_meas (a z : ℝ) : Measurable (atom a z) :=
  (fall_cont z).measurable.mul ((cell_meas a).pow_const _)

lemma cell_at (hx : a < x) : cell a x = x⁻¹ := indicator_of_mem (show x ∈ Ioi a from hx) _
lemma cell_off (hx : x ≤ a) : cell a x = 0 :=
  indicator_of_notMem (show x ∉ Ioi a from not_lt.mpr hx) _

lemma cell_id (ha : 0 < a) (x : ℝ) : cell a x^2*x = cell a x := by
  rcases lt_or_ge a x with h|h
  · have hh := ha.trans h
    rw [cell_at h,sq,mul_assoc,inv_mul_cancel₀ hh.ne',mul_one]
  rw [cell_off h];ring

lemma atom_pos (a z x : ℝ) : 0 ≤ atom a z x := mul_nonneg (exp_pos _).le (sq_nonneg _)
lemma atom_off (z : ℝ) (hx : x ≤ a) : atom a z x = 0 := by rw [atom,cell_off hx];ring

lemma moment_int (hz : 0 < z) (k : ℕ) :
    IntegrableOn (fun x => fall z x*x^k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (show (-1:ℝ) < k by
    linarith [Nat.cast_nonneg (α:=ℝ) k]) one_pos hz
  simpa only [fall,Real.rpow_natCast,Real.rpow_one,neg_mul,mul_neg,mul_comm] using h

lemma moment_eq (hz : 0 < z) (k : ℕ) :
    (∫ x in Ioi 0,fall z x*x^k) = moment z k := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(k:ℝ)+1) (by positivity) hz
  rw [add_sub_cancel_right,Real.Gamma_nat_eq_factorial,
    Real.rpow_add (by positivity),Real.rpow_one,Real.rpow_natCast] at h
  simpa only [fall,moment,pow_succ,Real.rpow_natCast,mul_comm] using h

lemma atom_int (ha : 0 < a) (hz : 0 < z) (k : ℕ) :
    Integrable (fun x => atom a z x*x^k) := by
  have hf := ((moment_int hz k).mono_set
    (Ioi_subset_Ioi ha.le)).integrable_indicator measurableSet_Ioi
  refine (hf.const_mul (a⁻¹^2)).mono' (by fun_prop) ?_
  filter_upwards with x
  by_cases hx : a < x
  · have hp := ha.trans hx
    rw [indicator_of_mem (show x ∈ Ioi a from hx),Real.norm_of_nonneg
      (mul_nonneg (atom_pos _ _ _) (pow_nonneg hp.le _)),atom,cell_at hx]
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ x⁻¹) (inv_anti₀ ha hx.le) 2
    linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ fall z x*x^k from
      mul_nonneg (exp_pos _).le (pow_nonneg hp.le _))]
  rw [indicator_of_notMem (show x ∉ Ioi a from hx),atom_off z (le_of_not_gt hx)]
  simp

lemma tail_mu (ha : 0 < a) (z : ℝ) (k : ℕ) :
    mu a z (k+2) = ∫ x in Ioi a,fall z x*x^k := by
  rw [mu,←integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : a < x
  · rw [indicator_of_mem (show x ∈ Ioi a from hx),atom,cell_at hx]
    have := ha.trans hx
    field_simp
    ring
  rw [indicator_of_notMem (show x ∉ Ioi a from hx),atom_off z (le_of_not_gt hx),zero_mul]

end
end XorOpenProblems.Laplace
