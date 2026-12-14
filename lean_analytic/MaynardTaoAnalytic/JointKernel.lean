module

public import MaynardTaoAnalytic.InteractionArrays

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The common part of the interaction is a combination of three
ordinary radial moments. -/
open Set Certificate Grid Relative
namespace Interaction
variable {R s t : ℝ}

lemma sq_len : Test.sqArray.length+width Test.sqArray ≤ 91 := Test.size_sq

lemma Dsq : (squareD:ℝ) = (digits:ℝ)^2 := by norm_num [squareD,digits]

def sqMoment (R : ℝ) (k : ℕ) (y z : ℝ) := (R-y-z)^k*small y z^2

lemma sq_reg (R : ℝ) (k : ℕ) : R2 (sqMoment R k) :=
  fun hy hz => (bPow (((BFn.const _).sub hy).sub hz) _).mul (small_reg hy hz).sq

lemma radial_sq {k : ℕ} (h : 0 ≤ R) (hk : k ≤ 2) :
    (radialSq k).ev R = wedge R (sqMoment R k) := by
  have hs : 0 < squareD := by decide
  have hd := digits_pos
  have hn : Test.sqArray.length+width Test.sqArray ≤ 94-(k+2)+1 := by have := sq_len;omega
  rw [radialSq,RP.ev_divide _ hs,radial_eval h _ _ _ _ hn,Dsq,div_eq_mul_inv,← wedge_right]
  apply wedge_congr
  intro y z _ _ _
  simp only [sqMoment,weight2,pow_zero,one_mul,Test.sqArray,times_val,small,trial]
  ring

lemma base_eval (h : 0 ≤ 1-s-t) {k : ℕ} (hk : k ≤ 2) :
    (base k).ev s t = wedge (1-s-t) (sqMoment (1-s-t) k) := by
  rw [base,Bi.eval_turn,Bi.eval_swap,Bi.eval_row,radial_sq h hk]

theorem joined_val (h : 0 ≤ 1-s-t) :
    joined.ev s t = together small s t := by
  let R := 1-s-t
  have h₀ : R2 (fun y z => s*t*sqMoment R 0 y z) :=
    fun hy hz => (BFn.const _).mul (sq_reg _ _ hy hz)
  have h₁ : R2 (fun y z => (s+t)*sqMoment R 1 y z) :=
    fun hy hz => (BFn.const _).mul (sq_reg _ _ hy hz)
  have h₂ : R2 (fun y z => sqMoment R 2 y z+(s+t)*sqMoment R 1 y z) :=
    fun hy hz => (sq_reg _ _ hy hz).add (h₁ hy hz)
  simp only [joined,Bi.eval_add,Bi.eval_mul,Bi.eval_X,Bi.eval_Y,Bi.eval_sep,RP.ev_X]
  rw [base_eval h (by decide),base_eval h (by decide),base_eval h (by decide),
    ← wedge_scale _ _ (s+t),← wedge_scale _ _ (s*t),
    ← wedge_add (sq_reg R 2) h₁,← wedge_add h₂ h₀]
  apply wedge_congr
  intro y z _ _ _
  unfold channel sqMoment R;ring

end Interaction

end
end MaynardTaoAnalytic.Quartic

