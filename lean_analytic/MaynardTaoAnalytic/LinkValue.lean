module

public import MaynardTaoAnalytic.LinkHorner
public import MaynardTaoAnalytic.MixedValue

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reintroduce the common denominators of the two trials. -/
open Certificate Grid
namespace Interaction

lemma link_value {s t : ℝ} (hr : 0 ≤ 1-s-t) :
    (1-s-t)^3 * bilinear.ev s t = shared small s t-single target small s t := by
  have hs := joint_identity hr coarse coarse 0 (by rw [coarse_len];decide)
  rw [show columnFn coarse s 0 = (fun z => val s z coarse) by funext;simp [columnFn],
    Nat.zero_add] at hs
  have hd := digits_pos
  have he (u : ℝ) : small u = (fun z => (digits:ℝ)⁻¹ * val u z coarse) := by
    funext z;rw [small,trial,inv_mul_eq_div]
  have hn : 0 < sizeD*squareD*1000000000000000 := by
    exact Nat.mul_pos (Nat.mul_pos sizeD_pos (by decide)) (by decide)
  rw [shared_link small_reg,bilinear,Bi.eval_mk _ _ _ hn,← mul_div_assoc,hs,
    he s,he t,link_scale,Nat.cast_mul,Nat.cast_mul,Dsq,
    show ((1000000000000000:ℕ):ℝ) = (digits:ℝ) by norm_num [digits]]
  have hm := sizeD_pos
  field_simp

end Interaction

end
end MaynardTaoAnalytic.Quartic

