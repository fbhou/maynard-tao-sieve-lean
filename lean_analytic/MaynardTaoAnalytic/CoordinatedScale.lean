module

public import MaynardTaoAnalytic.MarkedSupport

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Rescale the tail so that the unperturbed contribution of the
unit prefix is the same at every horizontal index. Varying a common
scale gives a monotone supporting slope. -/
open Set
open MaynardTaoAnalytic.Append (total)

variable {N h : ℕ} {v : Fin h → ℝ} {a b L : ℝ}

def base (N : ℕ) (L : ℝ) := L/Mk_val N
def scale (N : ℕ) (L a : ℝ) := a*base N L
def tail (N : ℕ) (L : ℝ) (v : Fin h → ℝ) (a : ℝ) := fun i => v i/scale N L a
def value (N : ℕ) (L : ℝ) (v : Fin h → ℝ) (a : ℝ) := total N (tail N L v a)
def gain (N : ℕ) (L : ℝ) (v : Fin h → ℝ) (a : ℝ) := scale N L a * extra N (tail N L v a)
def tax (N : ℕ) (L : ℝ) (v : Fin h → ℝ) (a : ℝ) :=
  L-base N L*N*marked N (tail N L v a)
def defect (N : ℕ) (L : ℝ) (v : Fin h → ℝ) (a : ℝ) :=
  surplus N (marked N (tail N L v a)) (total (N-1) (tail N L v a)) (value N L v a)

lemma norm_pos (hn : 1 ≤ N) : 0 < Mk_val N :=
  zero_lt_one.trans_le (by rw [← Mk_val_one];exact Mk_val_mono hn)

lemma base_pos (hn : 1 ≤ N) (hl : 0 < L) : 0 < base N L := div_pos hl (norm_pos hn)

lemma scale_pos (hn : 1 ≤ N) (hl : 0 < L) (ha : 0 < a) : 0 < scale N L a :=
  mul_pos ha (base_pos hn hl)

lemma base_eq (hn : 1 ≤ N) (L : ℝ) : base N L*Mk_val N=L :=
  div_mul_cancel₀ _ (norm_pos hn).ne'

lemma scale_eq (hn : 1 ≤ N) (L a : ℝ) : scale N L a*Mk_val N=a*L := by
  rw [scale,mul_assoc,base_eq hn]

lemma gain_eq (hn : 1 ≤ N) (L a : ℝ) (v : Fin h → ℝ) :
    gain N L v a=scale N L a*value N L v a-a*L := by
  rw [gain,extra,mul_sub,scale_eq hn,value]

lemma same (hn : 1 ≤ N) (v : Fin h → ℝ) : gain N (Mk_val N) v 1=extra N v := by
  have hs : scale N (Mk_val N) 1=1 := by rw [scale,base,div_self (norm_pos hn).ne',one_mul]
  have ht : tail N (Mk_val N) v 1=v := by funext i;rw [tail,hs,div_one]
  rw [gain,ht,hs,one_mul]

lemma tail_pos (hv : ∀ i,0<v i) (hs : 0 < scale N L a) :
    ∀ i,0<tail N L v a i := fun i => div_pos (hv i) hs

lemma gain_nonneg (hv : ∀ i,0<v i) (hs : 0 < scale N L a) : 0 ≤ gain N L v a :=
  mul_nonneg hs.le (extra_nonneg _ (tail_pos hv hs))

lemma defect_nn (hn : 2 ≤ N) (hv : ∀ i,0<v i) (hs : 0 < scale N L a) :
    0 ≤ defect N L v a :=
  (marked_spec hn (tail_pos hv hs)).charge

lemma tax_range (hn : 2 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i) (ha : 0 < a) :
    0 ≤ tax N L v a ∧ tax N L v a ≤ L := by
  have hn' : 1 ≤ N := by omega
  have h := marked_spec hn (tail_pos hv (scale_pos hn' hl ha))
  have hb := base_pos hn' hl
  have hh := h.support 0 le_rfl
  rw [zero_mul,zero_add,sub_zero,one_mul,total_zero] at hh
  rw [tax]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hh hb.le,base_eq hn' L]
  exact sub_le_self _ (mul_nonneg (mul_nonneg hb.le (Nat.cast_nonneg _)) h.pos)

lemma support (hn : 2 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i) (ha : 0 < a) (hb : 0 < b) :
    gain N L v a-(b-a)*tax N L v a ≤ gain N L v b := by
  have hn' : 1 ≤ N := by omega
  have hh := (marked_spec hn (tail_pos hv (scale_pos hn' hl ha))).support
    (a/b) (div_nonneg ha.le hb.le)
  have he : vary (a/b) (tail N L v a)=tail N L v b := by
    have := base_pos hn' hl
    funext i;rw [vary,tail,tail,scale,scale];field_simp
  rw [he] at hh
  have h := mul_le_mul_of_nonneg_left hh (scale_pos hn' hl hb).le
  rw [gain_eq hn',gain_eq hn',tax,value,value,scale,scale]
  unfold scale at h
  field_simp at h
  linarith only [h]

lemma gain_anti (hn : 2 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i) (ha : 0 < a) (hab : a ≤ b) :
    gain N L v b ≤ gain N L v a := by
  have hb := ha.trans_le hab
  linarith only [support hn hl hv hb ha,mul_nonneg (sub_nonneg.mpr hab) (tax_range hn hl hv hb).1]

lemma tax_anti (hn : 2 ≤ N) (hl : 0 < L) (hv : ∀ i,0<v i) (ha : 0 < a) (hab : a ≤ b) :
    tax N L v b ≤ tax N L v a := by
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  have hb := ha.trans h
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith only [support hn hl hv ha hb,support hn hl hv hb ha]

end
end MaynardTaoAnalytic.Relative.Adapt

