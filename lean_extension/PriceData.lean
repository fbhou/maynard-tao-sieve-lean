module

public import PriceFiber
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pointwise assumptions on the two-variable price. The extra
regularity assumption for the direct proof is a bound on motion of the
correction p h along an insertion, independent of the dimension. -/
abbrev Table := ℝ → ℝ → ℝ

def mark (x : ℝ) := x*√x
def state (h : Table) (s p : ℝ) := 1-s+p*h s p
def coeff (h : Table) (s p x : ℝ) := h (s-x) (p+mark x)
def fee (h : Table) (b s p x : ℝ) := b+x*(1+√x*coeff h s p x)
def ratio (h : Table) (m b s p x : ℝ) :=
  (m+state h (s-x) (p+mark x))/fee h b s p x
def F (t z : ℝ) := z/(1+t*z)
def term (h : Table) (s p t : ℝ) := F t (h (s-t^2) (p+t^3))

structure Regular (h : Table) (C : ℝ) : Prop where
  continuous : Continuous (Function.uncurry h)
  nonneg : 0 ≤ C
  height : ∀ s p,0 ≤ s → 0 ≤ p → |h s p| ≤ 10
  low : ∀ s p,0 ≤ s → 0 ≤ p → -(56/100) ≤ p*h s p
  high : ∀ s p,0 ≤ s → 0 ≤ p → p*h s p ≤ 80
  guard : ∀ s p x,0 ≤ s → 0 ≤ p → 0 ≤ x → mark x ≤ p → 1/8 ≤ 1+√x*h s p
  motion : ∀ s p x,0 ≤ p → 0 ≤ x → x ≤ s →
    state h (s-x) (p+mark x) - state h s p ≤ C*x

def Bellman (h : Table) (d : ℝ) :=
  ∀ s p : ℝ,0 < s → 0 ≤ p →
    state h s p + log s - 2*(∫ t in Icc (0:ℝ) (√s),term h s p t) ≤ d

variable {h : Table} {a b s p C m : ℝ}

@[fun_prop] lemma mark_cont : Continuous mark := by unfold mark;fun_prop
lemma mark_pos (hx : 0 ≤ a) : 0 ≤ mark a := mul_nonneg hx (sqrt_nonneg _)
lemma mark_square (hx : 0 ≤ a) : mark (a^2) = a^3 := by
  rw [mark,Real.sqrt_sq hx];ring

lemma Regular.hcont (hh : Regular h C) (u v : ℝ → ℝ)
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t => h (u t) (v t)) :=
  hh.continuous.comp (hu.prodMk hv)

lemma Regular.state_pos (hh : Regular h C) (hs : 0 ≤ s) (hp : 0 ≤ p) (hsm : s ≤ m) :
    0 < m+state h s p := by
  unfold state
  linarith only [hh.low s p hs hp,hsm]

lemma Regular.state_le (hh : Regular h C) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    state h s p ≤ 81-s := by
  unfold state
  linarith only [hh.high s p hs hp]

lemma Regular.safe (hh : Regular h C) (hp : 0 ≤ p) (ht : a ∈ Icc 0 s) :
    1/8 ≤ 1+√a*coeff h s p a :=
  hh.guard _ _ _ (sub_nonneg.mpr ht.2) (add_nonneg hp (mark_pos ht.1)) ht.1
    (le_add_of_nonneg_left hp)

lemma Regular.fee_low (hh : Regular h C) (hp : 0 ≤ p) (ht : a ∈ Icc 0 s) :
    b+a/8 ≤ fee h b s p a := by
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left (hh.safe hp ht) ht.1]

lemma Regular.fee_pos (hh : Regular h C) (hb : 0 < b) (hp : 0 ≤ p)
    (ht : a ∈ Icc 0 s) : 0 < fee h b s p a :=
  lt_of_lt_of_le (add_pos_of_pos_of_nonneg hb (div_nonneg ht.1 (by norm_num))) (hh.fee_low hp ht)

lemma Regular.denominator (hh : Regular h C) (hs : 0 ≤ s) (hp : 0 ≤ p)
    {t : ℝ} (ht : t ∈ Icc 0 (√s)) :
    1/8 ≤ 1+t*h (s-t^2) (p+t^3) := by
  have hv := hh.safe hp (show t^2 ∈ Icc 0 s from
    ⟨sq_nonneg _,(Real.le_sqrt ht.1 hs).mp ht.2⟩)
  rwa [Real.sqrt_sq ht.1,coeff,mark_square ht.1] at hv

lemma Regular.fee_cont (hh : Regular h C) (b s p : ℝ) : Continuous (fee h b s p) := by
  have hc : Continuous (coeff h s p) := hh.hcont _ _ (by fun_prop) (by fun_prop)
  unfold fee
  fun_prop

lemma Regular.term_cont (hh : Regular h C) (hs : 0 ≤ s) (hp : 0 ≤ p) :
    ContinuousOn (term h s p) (Icc 0 (√s)) := by
  have hc := hh.hcont (fun t => s-t^2) (fun t => p+t^3) (by fun_prop) (by fun_prop)
  unfold term F
  refine hc.continuousOn.div (continuousOn_const.add (continuousOn_id.mul hc.continuousOn)) ?_
  exact fun t ht => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (hh.denominator hs hp ht))

lemma Regular.ratio_cont (hh : Regular h C) (hb : 0 < b) (hp : 0 ≤ p) :
    ContinuousOn (ratio h m b s p) (Icc 0 s) := by
  have hc := hh.hcont (fun x => s-x) (fun x => p+mark x) (by fun_prop) (by fun_prop)
  have hn : Continuous (fun x => m+state h (s-x) (p+mark x)) := by
    exact continuous_const.add ((continuous_const.sub (continuous_const.sub continuous_id')).add
      ((continuous_const.add mark_cont).mul hc))
  exact hn.continuousOn.div (hh.fee_cont _ _ _).continuousOn
    (fun _ ht => (hh.fee_pos hb hp ht).ne')

end
end XorOpenProblems.DirectUpper
