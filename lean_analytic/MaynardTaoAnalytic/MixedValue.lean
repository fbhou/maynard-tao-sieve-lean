module

public import MaynardTaoAnalytic.MixedColumns
public import MaynardTaoAnalytic.InteractionMixed
public import MaynardTaoAnalytic.InteractionMixedSecond

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The two mixed moments sum to the one oriented corner term. -/
open Certificate Grid Relative
namespace Interaction
variable {R s t : ℝ}

def weightedMix (s R : ℝ) (k : ℕ) (y z : ℝ) :=
  (R-z)*(R-y-z)^k*small y z*small s z

lemma reg_mix (s R : ℝ) (k : ℕ) : R2 (weightedMix s R k) := by
  intro α _ y z hy hz
  have hu := (BFn.const R).sub hz
  exact ((hu.mul (bPow (((BFn.const R).sub hy).sub hz) _)).mul
    (small_reg hy hz)).mul (small_reg (BFn.const _) hz)

lemma coarse_size : coarse.length+width coarse ≤ 44 := by decide +kernel
lemma coarse_len : coarse.length = 21 := by decide +kernel
lemma sizeD_pos : 0 < sizeD := Nat.factorial_pos _

lemma piece_eval (s : ℝ) (hr : 0 ≤ R) {k : ℕ} (hk : k ≤ 1) :
    (piece k).ev s R = wedge R (weightedMix s R k) := by
  have hd := sizeD_pos
  have h₀ := digits_pos
  have he := mixed_columns hr coarse_size hk s coarse 0 (by rw [coarse_len];decide)
  rw [piece,Bi.eval_mk _ _ _ (Nat.mul_pos hd (by decide)),he,Nat.cast_mul,Dsq]
  have ha : (sizeD:ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ ha,div_eq_mul_inv,← wedge_right]
  apply wedge_congr
  intro y z _ _ _
  simp only [weightedMix,slabSum,slab,pow_zero,small,trial]
  ring

theorem oriented (h : 0 ≤ 1-s-t) : mixed.ev s t = corner small s t := by
  have h₀ := (Bi.equal s (1-s-t) piece0_test).symm
  have h₁ := (Bi.equal s (1-s-t) piece1_test).symm
  have hr : R2 (fun y z => t*weightedMix s (1-s-t) 0 y z) :=
    fun hy hz => (BFn.const _).mul (reg_mix _ _ _ hy hz)
  rw [mixed,Bi.eval_add,Bi.eval_mul,Bi.eval_Y,Bi.eval_turn,Bi.eval_turn,h₀,h₁,
    piece_eval _ h (by decide),piece_eval _ h (by decide),← wedge_scale,
    ← wedge_add (reg_mix _ _ _) hr]
  apply wedge_congr
  intro y z _ _ _
  unfold channel weightedMix;ring

end Interaction

end
end MaynardTaoAnalytic.Quartic

