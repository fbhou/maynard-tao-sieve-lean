module

public import ShortRow
public import SignedTest

@[expose] public section

namespace XorOpenProblems.Transition
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill shrink weight
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap hiding overlap
open XorOpenProblems.Signed XorOpenProblems.Face XorOpenProblems.Ky
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The short row can be bounded up to a uniform *additive*
error, including when the gap is much smaller than any power of d. -/
structure Perp {n : ℕ} (h : Vec (n+3) → ℝ) : Prop where
  fit : Fit 1 h
  unit : mass h = 1
  orth : ⟪vector h,topVec n⟫ = 0

variable {n : ℕ} {B t a : ℝ} {h f : Vec (n+3) → ℝ}

lemma Perp.norm (hh : Perp h) : ‖vector h‖=1 := by
  have he := vector_mass hh.fit
  rw [hh.unit] at he
  nlinarith only [he,norm_nonneg (vector h)]

lemma short_upper (s : Large B n) (ht : t ∈ Ioo 0 (Ky.width B n)) (ha : 0 ≤ a)
    (hh : Perp h) (hf : Fit (1-t) f) :
    valueAt (mid n+a) h f ≤ 1/(a+gap (n+1)+mid n*t)+(1032*dim n+2)/mid n := by
  have ht' : t ∈ Ioo (0:ℝ) (1/2) := ⟨ht.1,by linarith only [ht.2,s.short]⟩
  have hr : 0 < 1-t := by linarith only [ht'.2]
  have hr' : 1-t < 1 := sub_lt_self _ ht.1
  have ht₀ := mid_pos n
  have hg := gap_pos (n+1)
  have hp := (power_range s (Ioo_subset_Icc_self ht) le_rfl).1
  have hp' := pow_pos hr (n+3)
  obtain ⟨u,_,hu⟩ := top_wave n
  let v := vector (Bridge.inward (1-t) u.raw)
  have hv : ‖v‖^2=(1-t)^(n+3) := by
    rw [show v=vector _ from rfl,vector_mass ((Bridge.inward_fit u.good hr).widen hr'.le),
      Bridge.inward_mass _ hr,u.norm,mul_one]
  have hx := top_leak hr hr' u hu _ hh.norm hh.orth
  have hy := row_cost hr hr' hf hh.fit u hu a
  dsimp only at hy
  rw [sub_sub_cancel] at hx hy
  have he := projected_price (vector f) (vector h) v hp' hv
    (add_pos_of_nonneg_of_pos ha (mul_pos ht₀ ht.1)) (mul_pos hr hg).le hy
  rw [hh.norm,one_pow] at he
  exact he.trans (leakage_price (dim_pos n) ht₀ hg ht' ha hp hx)

def shortTest (v : Wave n) :=
  stack (Bridge.tiltedRow 0 (gap (n+1)) (mid n) v.f)

lemma short_fit (v : Wave n) : Fit 1 (shortTest v) :=
  Bridge.tilted_fit _ (gap_pos _) (mid_pos _) _

lemma short_lower (v : Wave n) (hv : v.lost=gap (n+1)) (ht : t ∈ Ioo (0:ℝ) 1) :
    1/(0+gap (n+1)+mid n*t)-516*dim n/mid n ≤
      valueAt (mid n) v.raw (row (shortTest v) t) := by
  have hp := mid_pos n
  have hg := gap_pos (n+1)
  have hr := sub_pos.mpr ht.2
  have hr' := sub_lt_self (1:ℝ) ht.1
  have hf : Above (mid n-gap (n+1)) v.f := by
    rw [←hv,Wave.lost,sub_sub_cancel]
    exact v.above
  have hd := Signed.overlap hf hr hr'
  rw [sub_sub_cancel,show (↑(n+1+2:ℕ):ℝ) = dim n from rfl] at hd
  let k := 1/(gap (n+1)+mid n*t)
  have hk : 0 < k := one_div_pos.mpr (add_pos hg (mul_pos hp ht.1))
  have hk₁ : k*(gap (n+1)+(mid n-gap (n+1))*t) ≤ 1 := by
    unfold k
    rw [one_div,inv_mul_le_iff₀ (by have := ht.1;positivity),mul_one]
    linarith only [mul_pos hg ht.1]
  have hk₂ : k*t ≤ 1/mid n := by
    unfold k
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by have := ht.1;positivity) hp]
    linarith only [hg]
  have hn := dim_pos n
  rw [shortTest,row_stack,valueAt,Wave.raw,Bridge.tilted_dot _ _ _ _ ht,
    Bridge.tilted_score _ _ hf.unit hf.eigen ht,Bridge.kernel,pow_zero,zero_add]
  rw [show 1/(gap (n+1)+mid n*t) = k from rfl,div_eq_mul_one_div _ (mid n)]
  linarith only [mul_le_mul_of_nonneg_left hd hk.le,
    mul_le_mul_of_nonneg_left hk₁ (mul_nonneg hk.le (pow_nonneg hr.le (n+1+2))),
    mul_le_mul_of_nonneg_left hk₂ hn.le]

end
end XorOpenProblems.Transition
