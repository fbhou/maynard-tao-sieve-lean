module

public import RootLimit

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Two rational supports. The first uses only proved inputs. The
second isolates the numerical hypothesis on the sieve constant. -/

lemma log864 : log (864/1000) ≤ -(1461825/10000000) := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_bound (x:=-(1461825/10000000)) (by norm_num) (n:=9) (by norm_num)
  have hl := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl
  linarith only [hl]

lemma log8954 : log (8954/10000) ≤ -(1104847/10000000) := by
  rw [log_le_iff_le_exp (by norm_num)]
  have h := Real.exp_bound (x:=-(1104847/10000000)) (by norm_num) (n:=9) (by norm_num)
  have hl := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at hl
  linarith only [hl]

theorem beta_lower : 15481/100000 < beta := by
  have p : Support (59/100) (864/1000) (9208378/10000000) (8636934/10000000) :=
    by constructor <;> norm_num
  have h := beta_dual p (by norm_num) (by norm_num)
  unfold face at h
  linarith only [h,log864,Tilt.constant_numeric]

theorem beta_lower_of_trial (htrial : -(260869/1000000) ≤ sieveConstant) :
    2602/10000 < beta := by
  have p : Support (419/1000) (8954/10000) (9600753/10000000) (8954266/10000000) :=
    by constructor <;> norm_num
  have h := beta_dual p (by norm_num) (by norm_num)
  unfold face at h
  linarith only [h,log8954,htrial]

theorem inverse_logarithm :
    ∃ β : ℝ,15481/100000 < β ∧
      Tendsto (fun n : ℕ => log n*(Mk_val n-log n-sieveConstant)) atTop (𝓝 β) ∧
      ((fun n : ℕ => Mk_val n-log n-sieveConstant-β/log n)
        =o[atTop] (fun n : ℕ => (log n)⁻¹)) :=
  ⟨beta,beta_lower,coefficient_limit,expansion⟩

theorem beta_unique {c b : ℝ}
    (hc : Tendsto (fun n : ℕ => Mk_val n-log n) atTop (𝓝 c))
    (hb : Tendsto (fun n : ℕ => log n*(Mk_val n-log n-c)) atTop (𝓝 b)) :
    c = sieveConstant ∧ b = beta := by
  have he := tendsto_nhds_unique hc sieveConstant_spec.2.1
  rw [he] at hb
  exact ⟨he,tendsto_nhds_unique hb coefficient_limit⟩

end
end XorOpenProblems.Ladder
