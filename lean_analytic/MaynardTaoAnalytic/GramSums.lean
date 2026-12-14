module

public import MaynardTaoAnalytic.GramParts

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The bilinear form on the five elementary functions agrees
with integration on the smaller of the two tetrahedra. -/
open Set Finset Certificate Relative

lemma cone_sum {β : Type} (s : Finset β) (f : β → Ternary) (hf : ∀ i,R3 (f i)) (R : ℝ) :
    cone R (fun x y z => ∑ i ∈ s,f i x y z) = ∑ i ∈ s,cone R (f i) := by
  have hi (i) (_ : i ∈ s) := R3.outInt (f:=f i) (hf i) R
  unfold cone
  rw [← integral_finsetSum _ hi]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    wedge_sum s (fun i => f i x) (fun i => R3.slice (f:=f i) (hf i) x) (R-x)

namespace Gram

lemma accumulate_val (f : ℕ → Bi) (s t : ℝ) (n : ℕ) :
    (accumulate f n).ev s t = ∑ j ∈ range n,(f j).ev s t := by
  induction n with
  | zero => rw [accumulate,Bi.eval_nat];simp
  | succ n ih => rw [accumulate,Bi.eval_add,ih,sum_range_succ]

lemma form_val (u : Bool) (p q : Family) (s t : ℝ) (h : 0 ≤ radius u s) :
    (form u p q).ev s t =
      cone (radius u s) (fun x y z => vector p s x y z*vector q t x y z) := by
  let H := fun i x y z => term p s i x y z*vector q t x y z
  let A := fun i j x y z => term p s i x y z*term q t j x y z
  have hH (i) : R3 (H i) := fun hx hy hz =>
    (reg_term p s i hx hy hz).mul (reg_vector q t hx hy hz)
  have hA (i j) : R3 (A i j) := fun hx hy hz =>
    (reg_term p s i hx hy hz).mul (reg_term q t j hx hy hz)
  have he (x y z : ℝ) : vector p s x y z*vector q t x y z = ∑ i ∈ range 3,H i x y z := by
    unfold vector H;rw [sum_mul];rfl
  have hd (i : ℕ) (x y z : ℝ) : H i x y z = ∑ j ∈ range 3,A i j x y z := by
    unfold H A vector;rw [mul_sum]
  simp_rw [he]
  rw [cone_sum _ H hH,form,accumulate_val]
  refine sum_congr rfl fun i hi => ?_
  have ht : H i = fun x y z => ∑ j ∈ range 3,A i j x y z := by funext x y z;exact hd i x y z
  rw [ht,cone_sum _ _ (hA i),accumulate_val]
  exact sum_congr rfl fun j hj => part_eval u p q (mem_range.mp hi) (mem_range.mp hj) s t h

end Gram

end
end MaynardTaoAnalytic.Quartic

