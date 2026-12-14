module

public import MaynardTaoAnalytic.LinkValue
public import MaynardTaoAnalytic.BilinearIdentity
public import MaynardTaoAnalytic.InteractionCombine
public import MaynardTaoAnalytic.PairCenter

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The exact identity for the polynomial kernel and the uniform
bound on the interaction of the true marginal channels. -/
open Set Certificate Relative
namespace Interaction

theorem polynomial_kernel (s t : ℝ) : Witness.rawKernel s t = kernel target small s t := by
  rw [Witness.rawKernel]
  split
  · rename_i hh
    have hr : 0 ≤ 1-s-t := by linarith
    have ht := combined_test s t
    rw [← ht,kernel_formula small_reg small_flip,combined,Bi.eval_add,Bi.eval_mul,
      Bi.eval_nat,Bi.eval_add,Bi.eval_add,Bi.eval_swap,joined_val hr,oriented hr,
      oriented (show 0 ≤ 1-t-s by linarith),Bi.eval_strip,Bi.eval_strip,Bi.eval_strip,
      ← link_identity s t]
    push_cast
    linarith only [link_value hr]
  rename_i hh
  rw [kernel_off _ _ (lt_of_not_ge hh)]

end Interaction

theorem Profile.pair_bound {q : Binary} (hq : Profile q) {f : Unary}
    (hf : R1 f) (hc : cancel f = 0) :
    |pairing (kernel (Mk_val 3) q) f| ≤ 24/100*work f := by
  have ht : Witness.rawKernel = kernel target small := by
    funext s t;exact Interaction.polynomial_kernel s t
  have hs : ∀ x y,Witness.rawKernel x y=Witness.rawKernel y x := by
    rw [ht];exact kernel_symmetric small_reg small_flip target
  have hh := Witness.interaction_test.pair (by norm_num)
    (centered_reg Witness.raw_reg) (centered_swap hs) hf
  rw [pairing_center Witness.raw_reg hf hc,ht] at hh
  linarith only [hq.pair_comparison hf hc,hh,
    abs_sub_abs_le_abs_sub (pairing (kernel (Mk_val 3) q) f) (pairing (kernel target small) f)]

end
end MaynardTaoAnalytic.Quartic

