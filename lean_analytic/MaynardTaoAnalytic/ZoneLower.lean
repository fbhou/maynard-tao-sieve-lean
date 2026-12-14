module

public import MaynardTaoAnalytic.ZoneAppend

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Add the increments before returning to the unscaled list.
There is a single transfer cost for the final list. -/
variable {n k m h : ℕ} {v : Fin h → ℝ} {ε δ L H U V q r t : ℝ}

lemma sum_snoc (v : Fin h → ℝ) (L t : ℝ) :
    sumAt L (Fin.snoc v t) = sumAt L v+exp (-L/t) := by
  rw [sumAt,Fin.sum_univ_castSucc];simp [sumAt]

lemma Bounded.drop (hv : Bounded L H U (Fin.snoc v t)) : Bounded L H U v := by
  have hm := hv.mass
  rw [sum_snoc] at hm
  refine ⟨fun i => ?_,fun i => ?_,(le_add_of_nonneg_right (exp_pos _).le).trans hm⟩
  · simpa using hv.pos i.castSucc
  simpa using hv.bound i.castSucc

namespace Zone
variable (Z : Zone n k m L H U ε δ V q r)
include Z

theorem accumulate (hv : Bounded L H U v) :
    span n k*((1-5*ε)*(exp sieveConstant*sumAt (L+V) v)) ≤ profit n k m L v := by
  induction h with
  | zero =>
    simp only [sumAt,Finset.univ_eq_empty,Finset.sum_empty,mul_zero]
    rw [show (0:ℝ)=integral n k (fun _ => 0) by rw [integral_const,mul_zero]]
    exact integral_mono fun _ hi _ => Z.frame.nonnegative hi.le hv.pos
  | succ h ih =>
    let w := fun i : Fin h => v i.castSucc
    let t := v (Fin.last h)
    have ht : 0 < t := hv.pos _
    have he : v = Fin.snoc w t := by ext i;refine Fin.lastCases ?_ ?_ i <;> simp [w,t]
    rw [he] at hv ⊢
    have hz := (add_le_add (ih hv.drop) le_rfl).trans (Z.addition hv.drop ht)
    rw [sum_snoc]
    unfold price at hz
    linarith only [hz]

theorem lower (hv : Bounded L H U v) (hq : sumAt L v = q) :
    ((1-5*ε)*exp sieveConstant*(1-ε)-ε)*q ≤ extra n v := by
  have hm := (sum_move v Z.down L).trans
    ((mul_le_mul_of_nonneg_left hv.mass Z.down).trans Z.move)
  have hz : (1-ε)*q ≤ sumAt (L+V) v := by linarith only [hm,hq]
  have hu := (Z.accumulate hv).trans (Z.frame.payoff hv.pos Z.drift).1
  have h₁ := le_of_mul_le_mul_left hu Z.length
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (exp_pos sieveConstant).le)
    (by linarith [Z.eps'] : 0 ≤ 1-5*ε)
  linarith only [h₁,h₂]

end Zone

end
end MaynardTaoAnalytic.Relative.Adapt

