module

public import MaynardTaoAnalytic.KernelCaps
public import MaynardTaoAnalytic.ConeCut
public import MaynardTaoAnalytic.GramCalculationTest
public import MaynardTaoAnalytic.GramSynthesis

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Recover the Gram form of the piecewise polynomial residual.
The smaller tetrahedron is the intersection of the two supports. -/
open Set Relative

lemma cone_difference {a b c d : Ternary} (ha : R3 a) (hb : R3 b) (hc : R3 c) (hd : R3 d)
    (R : ℝ) :
    cone R (fun x y z => (a x y z-b x y z)*(c x y z-d x y z)) =
      cone R (fun x y z => a x y z*c x y z)-cone R (fun x y z => a x y z*d x y z)-
      cone R (fun x y z => c x y z*b x y z)+cone R (fun x y z => b x y z*d x y z) := by
  have h₁ : R3 (fun x y z => a x y z*c x y z) := fun hx hy hz => (ha hx hy hz).mul (hc hx hy hz)
  have h₂ : R3 (fun x y z => a x y z*d x y z) := fun hx hy hz => (ha hx hy hz).mul (hd hx hy hz)
  have h₃ : R3 (fun x y z => c x y z*b x y z) := fun hx hy hz => (hc hx hy hz).mul (hb hx hy hz)
  have h₄ : R3 (fun x y z => b x y z*d x y z) := fun hx hy hz => (hb hx hy hz).mul (hd hx hy hz)
  have h₅ : R3 (fun x y z => a x y z*c x y z-a x y z*d x y z) :=
    fun hx hy hz => (h₁ hx hy hz).sub (h₂ hx hy hz)
  have h₆ : R3 (fun x y z => a x y z*c x y z-a x y z*d x y z-c x y z*b x y z) :=
    fun hx hy hz => (h₅ hx hy hz).sub (h₃ hx hy hz)
  rw [← cone_sub h₁ h₂,← cone_sub h₅ h₃,← cone_add h₆ h₄]
  exact cone_congr fun _ _ _ _ _ _ _ => by ring

namespace Gram
variable {s t : ℝ}

lemma cone_reg_cut {R : ℝ} {f : Ternary} (hf : R3 f) : R3 (cut R f) :=
  fun hx hy hz => bIf (hf hx hy hz) (BFn.const 0)
    (measurableSet_le ((hx.meas.add hy.meas).add hz.meas) measurable_const)

lemma lead_cut (t : ℝ) :
    rest small t = (fun x y z => cut (1-t) (vector lead t) x y z - vector remove t x y z) := by
  funext x y z;rw [rest,cut,lead_eq,remove_eq,truncated]

theorem gram_identity (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) s) :
    measurePair small s t = Witness.gram.ev s t := by
  have h₁ : 1-s ≤ 1 := sub_le_self 1 hs.1.le
  have h₂ : 1-t ≤ 1 := sub_le_self 1 ht.1.le
  have h₃ : 1-s ≤ 1-t := sub_le_sub_left ht.2.le 1
  have h₄ : 0 ≤ radius true s := sub_nonneg.mpr hs.2.le
  have h₅ : 0 ≤ radius true t := sub_nonneg.mpr (ht.2.trans hs.2).le
  have h₆ : 0 ≤ radius false s := zero_le_one
  rw [measurePair,lead_cut,lead_cut,cone_difference (cone_reg_cut (reg_vector lead s))
    (reg_vector remove s) (cone_reg_cut (reg_vector lead t)) (reg_vector remove t),
    cone_cut_pair _ _ h₁ h₃,cone_cut_mul _ _ h₁,cone_cut_mul _ _ h₂,
    ← Bi.equal s t check,gram,Bi.eval_add,Bi.eval_sub,Bi.eval_sub,Bi.eval_swap,
    form_val _ _ _ _ _ h₄,form_val _ _ _ _ _ h₄,form_val _ _ _ _ _ h₅,form_val _ _ _ _ _ h₆]
  rfl

theorem polynomial_gram {f : Unary} (hf : R1 f) :
    |pairing (measurePair small) f| ≤ 32/100*work f :=
  (Witness.gram_test (K:=measurePair small) (fun _ hs _ ht => gram_identity hs ht)).pair
    (by norm_num) (measurePair_reg small_reg) (measurePair_sym small) hf

end Gram

end
end MaynardTaoAnalytic.Quartic

