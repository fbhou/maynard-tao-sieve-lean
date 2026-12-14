module

public import MaynardTaoAnalytic.ScaledAddition
public import MaynardTaoAnalytic.MeshBudget

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A common rectangle of dimensions and scales for all tail prefixes.
The conditions are checked independently of the number of terms. -/
variable {n k m N j h : ℕ} {v : Fin h → ℝ} {ε δ L H U V q r a t : ℝ}

structure Zone (n k m : ℕ) (L H U ε δ V q r : ℝ) : Prop where
  frame : Frame n k m L r
  eps : 0 < ε
  eps' : ε ≤ 1/8
  delta : 0 < δ
  delta' : δ ≤ ε
  step : Uniform ε δ
  Hlo : 2 ≤ H
  norm : 8*H ≤ L
  prec : 1/L ≤ δ
  small : U ≤ 1
  low : cap H U ≤ ε/4
  maxNorm : Mk_val (n+k) ≤ (1+ε)*L
  mesh : ∀ j,j<m → level n j*L+cap H U ≤ L+V
  up : V ≤ 1
  down : 0 ≤ V
  move : V*U ≤ ε*q
  length : 0 < span n k
  drift : 2/(n:ℝ)+span n k*penalty m r ≤ ε*q
  rare : 4*L*(2*(cap H U+ε*q)) ≤ δ*ε*span n k

namespace Zone
variable (Z : Zone n k m L H U ε δ V q r)
include Z

lemma norm_hi (hi' : N ≤ n+k) : Mk_val N ≤ 2*L := (Mk_val_mono hi').trans Z.frame.upper

lemma upper (hv : Bounded L H U v) (hi : n ≤ N) (hi' : N ≤ n+k)
    (ha : 1 ≤ a) (ha' : a ≤ 2) :
    gain N L v a ≤ cap H U := by
  have hn := Z.frame.start
  apply hv.coarse Z.Hlo Z.small Z.norm (by omega) (Z.frame.norm hi) (Z.norm_hi hi')
    _ ha'
  linarith only [mul_le_mul_of_nonneg_right ha Z.frame.pos.le]

lemma start_upper (hv : Bounded L H U v) : extra n v ≤ cap H U := by
  have hn := Z.frame.start
  have he := Z.upper hv le_rfl (Nat.le_add_right _ _) le_rfl (by norm_num)
  rwa [← Z.frame.initial,same (by omega)] at he

lemma scale_lower (hi : n ≤ N) (hi' : N ≤ n+k) (ha : 1 ≤ a) :
    1-ε ≤ scale N L a := by
  have hn := Z.frame.start
  have hn' : 1 ≤ N := by omega
  have hL := Z.frame.pos
  have he := Z.eps'
  apply le_of_mul_le_mul_right _ (norm_pos hn')
  rw [scale_eq hn']
  have hm := mul_le_mul_of_nonneg_left ((Mk_val_mono hi').trans Z.maxNorm)
    (by linarith : 0 ≤ 1-ε)
  linarith only [hm,mul_le_mul_of_nonneg_right ha hL.le,mul_nonneg (sq_nonneg ε) hL.le]

lemma point (hv : Bounded L H U v) (hi : n < N) (hi' : N ≤ n+k)
    (hj : j<m) (ht : 0 < t) :
    δ*gain N L v (level n j)+δ*((1-4*ε)*price (L+V) t) ≤
      δ*gain N L (Fin.snoc v t) (level n j)+(4*L*price (L+V) t)*defect N L v (level n j) := by
  have hn := Z.frame.start
  have ha : 1 ≤ level n j := node_lo n (j+1)
  have ha' := Z.frame.top j hj
  have hg := Z.upper hv hi.le hi' ha ha'
  have hx := hv.slope Z.Hlo Z.small Z.norm (by omega : 2 ≤ N) (Z.frame.norm hi.le)
    (Z.norm_hi hi') ha ha'
  have he := gain_eq (by omega : 1 ≤ N) L (level n j) v
  exact charge_addition (by omega) Z.frame.large hv.pos Z.eps Z.eps' Z.delta' Z.delta
    Z.step (Z.frame.norm (by omega)) Z.prec ha (hg.trans Z.low)
    (hx.trans (mul_le_mul_of_nonneg_left Z.low Z.frame.pos.le))
    (Z.scale_lower hi.le hi' ha) (by linarith only [he,hg,Z.mesh j hj])
    (by linarith only [Z.up,Z.frame.large]) ht

end Zone

end
end MaynardTaoAnalytic.Relative.Adapt

