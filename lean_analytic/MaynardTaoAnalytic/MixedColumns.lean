module

public import MaynardTaoAnalytic.JointKernel

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate the triangular mixed term one column at a time. -/
open Relative Certificate Grid
namespace Interaction

def stripRow (R : ℝ) (p : Table) (j k : ℕ) (y z : ℝ) :=
  z^j*(R-y-z)^k*val y z p

lemma reg_strip (R : ℝ) (p : Table) (j k : ℕ) : R2 (stripRow R p j k) :=
  fun hy hz => ((bPow hz j).mul (bPow (((BFn.const _).sub hy).sub hz) k)).mul (reg_val p hy hz)

lemma strip_eval {R : ℝ} (hr : 0 ≤ R) {p : Table} (hp : p.length+width p ≤ 44)
    {k j : ℕ} (hk : k ≤ 1) (hj : j ≤ 22) :
    Z.val R (stripMoment j k p) = sizeD * wedge R (stripRow R p j k) := by
  have hn : p.length+width p ≤ 80-(j+k+2)+1 := by omega
  rw [stripMoment,mass_result hr _ _ _ _ hn]
  have hd : massDen (80-(j+k+2)) 0 j k = sizeD := by
    rw [massDen,sizeD,show 80-(j+k+2)+(0+j+k+2)=80 by omega]
  simp only [hd,weight2,pow_zero,one_mul]
  rfl

def slab (R : ℝ) (p : Table) (j k : ℕ) (y z : ℝ) :=
  (R-z)*z^j*(R-y-z)^k*val y z p

lemma reg_slab (R : ℝ) (p : Table) (j k : ℕ) : R2 (slab R p j k) :=
  fun hy hz => ((((BFn.const _).sub hz).mul (bPow hz j)).mul
    (bPow (((BFn.const _).sub hy).sub hz) k)).mul (reg_val p hy hz)

lemma column_eval {R : ℝ} (hr : 0 ≤ R) {p : Table} (hp : p.length+width p ≤ 44)
    {k j : ℕ} (hk : k ≤ 1) (hj : j ≤ 21) :
    Z.val R (column j k p) = sizeD * wedge R (slab R p j k) := by
  have h₁ : R2 (fun y z => R*stripRow R p j k y z) :=
    fun hy hz => (BFn.const _).mul (reg_strip _ _ _ _ hy hz)
  rw [column,Z.val_add,Z.val,Z.val_scale,strip_eval hr hp hk (by omega),
    strip_eval hr hp hk (by omega)]
  have he : wedge R (slab R p j k) =
      R*wedge R (stripRow R p j k)-wedge R (stripRow R p (j+1) k) := by
    rw [← wedge_scale,← wedge_sub h₁ (reg_strip _ _ _ _)]
    exact wedge_congr fun _ _ _ _ _ => by unfold slab stripRow;ring
  rw [he]
  push_cast;ring

def slabSum (R s : ℝ) (p : Table) (j k : ℕ) (u : Table) (y z : ℝ) :=
  slab R p j k y z*val s z u

lemma reg_slabSum (R s : ℝ) (p : Table) (j k : ℕ) (u : Table) :
    R2 (slabSum R s p j k u) :=
  fun hy hz => (reg_slab R p j k hy hz).mul (reg_val u (BFn.const _) hz)

lemma mixed_columns {R : ℝ} (hr : 0 ≤ R) {p : Table} (hp : p.length+width p ≤ 44)
    {k : ℕ} (hk : k ≤ 1) (s : ℝ) (u : Table) (j : ℕ) (hu : j+u.length ≤ 22) :
    val s R (wedgeRows k p j u) = sizeD*wedge R (slabSum R s p j k u) := by
  induction u generalizing j with
  | nil => unfold slabSum;simp [wedgeRows,val]
  | cons a v ih =>
    rw [List.length_cons] at hu
    rw [wedgeRows,val_add,sep_val,column_eval hr hp hk (by omega),ih (j+1) (by omega)]
    have h₁ : R2 (fun y z => Z.val s a*slab R p j k y z) :=
      fun hy hz => (BFn.const _).mul (reg_slab _ _ _ _ hy hz)
    have he : wedge R (slabSum R s p j k (a::v)) =
        Z.val s a * wedge R (slab R p j k) + wedge R (slabSum R s p (j+1) k v) := by
      rw [← wedge_scale,← wedge_add h₁ (reg_slabSum _ _ _ _ _ _)]
      exact wedge_congr fun _ _ _ _ _ => by
        simp only [slabSum,slab,val,pow_succ];ring
    rw [he];ring

end Interaction

end
end MaynardTaoAnalytic.Quartic

