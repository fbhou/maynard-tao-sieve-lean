module

public import MaynardTaoAnalytic.ReciprocalWeights

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scalar centering and the polynomial factorizations. -/
open Set Certificate

def centerWeight := Witness.W.ev
lemma center_cont : Continuous centerWeight := Witness.W.cont
lemma center_reg : R1 centerWeight := R1.cont center_cont
lemma center_start : centerWeight 0=1 := by
  rw [centerWeight,Witness.W,RP.ev_mul,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X,
    Witness.coeffW,RP.make_val _ (by decide)]
  norm_num [Z.val]

lemma center_bound {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |centerWeight x| ≤ (1-x)^2 := by
  have hu := RP.le Witness.w_hi h
  have hl := RP.le Witness.w_lo h
  rw [RP.ev_one] at hu;rw [RP.ev_neg,RP.ev_one] at hl
  rw [centerWeight,Witness.W,RP.ev_mul,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X,abs_mul,
    abs_of_nonneg (sq_nonneg (1-x))]
  exact mul_le_of_le_one_right (sq_nonneg _) (abs_le.mpr ⟨hl,hu⟩)

lemma center_lip {x : ℝ} (h : x ∈ Icc (0:ℝ) 1) :
    |1-centerWeight x| ≤ 8*x := by
  have hh := RP.le Witness.w_lip h
  rw [RP.ev_sub,RP.ev_one,RP.ev_mul,RP.ev_nat,RP.ev_X] at hh
  change 1-8*x ≤ centerWeight x at hh
  have hg : (1-x)^2 ≤ 1 := by nlinarith [h.1,h.2]
  have hc := (abs_le.mp (center_bound h)).2
  rw [abs_le];constructor <;> linarith [h.1]

def centered (K : Binary) (s t : ℝ) :=
  K s t-centerWeight t*K s 0-centerWeight s*(K t 0-centerWeight t*K 0 0)

lemma centered_swap {K : Binary} (hs : ∀ x y,K x y=K y x) (x y : ℝ) :
    centered K x y = centered K y x := by
  unfold centered
  rw [hs x y];ring

namespace Witness

lemma origin_val (x : ℝ) : origin.ev x = inside.ev 0 0 := by
  rw [← Bi.eval_atZero _ inside]
  have hg (p : RP) : (⟨[Grid.encode 0 p.num],p.pred⟩ : RP).ev x = p.ev 0 := by
    simp only [RP.ev,RP.den,Z.val,← Grid.code_val,Int.cast_zero,mul_zero,add_zero]
  exact hg K0

lemma correction_val (s t : ℝ) :
    correction.ev s t = centerWeight s*centerWeight t*inside.ev 0 0 -
      centerWeight s*inside.ev t 0 - centerWeight t*inside.ev s 0 := by
  simp only [correction,Bi.eval_sub,Bi.eval_sep,RP.ev_mul,origin_val,K0,Bi.eval_atZero,centerWeight]
  ring

def rawKernel (s t : ℝ) := if s+t ≤ 1 then inside.ev s t else 0

lemma raw_reg : R2 rawKernel :=
  fun hs ht => bIf (inside.reg hs ht) (Relative.BFn.const 0)
    (measurableSet_le (hs.meas.add ht.meas) measurable_const)

lemma core_fact {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : s+t ≤ 1) :
    centered rawKernel s t = s*t*core.ev s t := by
  have hh := Bi.equal s t centered_core
  rw [Bi.eval_add,correction_val,Bi.eval_mul,Bi.eval_sep,RP.ev_X,RP.ev_X] at hh
  simp only [centered,rawKernel,h,add_zero,hs.2,ht.2,ite_true,zero_le_one]
  linarith only [hh]

lemma rim_fact {s t : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (h : 1 < s+t) :
    centered rawKernel s t = (1-s)^2*(1-t)^2*rim.ev s t := by
  have hh := Bi.equal s t centered_rim
  simp only [correction_val,Bi.eval_mul,Bi.eval_sep,RP.ev_pow,RP.ev_sub,RP.ev_one,RP.ev_X] at hh
  simp only [centered,rawKernel,not_le.mpr h,add_zero,hs.2,ht.2,ite_true,ite_false,zero_le_one]
  linarith only [hh]

lemma gram_fact (s t : ℝ) : gram.ev s t = (1-s)^2*t*shortened.ev s t := by
  have h := Bi.equal s t gram_edge
  simpa only [Bi.eval_mul,Bi.eval_sep,RP.ev_X,RP.ev_pow,RP.ev_sub,RP.ev_one] using h

end Witness

end
end MaynardTaoAnalytic.Quartic

