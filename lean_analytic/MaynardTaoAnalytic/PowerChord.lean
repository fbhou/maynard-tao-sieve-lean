module

public import MaynardTaoAnalytic.PlaneSlope

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Finite comparison of profile differences at two radii.
Writing L as the eighteenth power of a number in [0,1] avoids
differentiating real powers at the origin. -/
open Set Relative
variable {ψ : ℝ → ℝ} {x v L : ℝ}

lemma pow_product_mem (hx : x ∈ I) (hv : v ∈ I) (n : ℕ) : v^n*x ∈ I :=
  ⟨mul_nonneg (pow_nonneg hv.1 _) hx.1,
    (mul_le_of_le_one_left hx.1 (pow_le_one₀ hv.1 hv.2)).trans hx.2⟩

def quotient18 (ψ : ℝ → ℝ) (x v : ℝ) := rise ψ (v^18*x)/v^10
def d18 (ψ : ℝ → ℝ) (x v : ℝ) :=
  (slopePlane (v^18*x)*(18*v^17*x)*v^10-rise ψ (v^18*x)*(10*v^9))/(v^10)^2

lemma Profile.has_d18 (hp : Profile plane ψ) (hx : x ∈ I) (hv : v ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (quotient18 ψ x) (d18 ψ x v) v := by
  have hv' : 0 < v := hv.1
  have hu := pow_product_mem hx (show v ∈ I from ⟨hv.1.le,hv.2⟩) 18
  have he := (hp.rise_deriv hu).comp v (((hasDerivAt_id' v).pow 18).mul_const x)
  have h := he.fun_div ((hasDerivAt_id' v).pow 10) (show v^10 ≠ 0 by positivity)
  unfold quotient18 d18
  simpa only [Function.comp_def,Pi.pow_apply,Nat.cast_ofNat,mul_one,
    show 18-1=(17:ℕ) by decide,show 10-1=(9:ℕ) by decide] using h

lemma Profile.monotone18 (hp : Profile plane ψ) (hx : x ∈ I) :
    MonotoneOn (quotient18 ψ x) (Ioc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc _ _)
    (f':=d18 ψ x) (fun t ht => (hp.has_d18 hx ht).continuousAt.continuousWithinAt)
    (fun t ht => (hp.has_d18 hx (interior_subset ht)).hasDerivWithinAt) ?_
  intro t ht
  have ht' := interior_subset ht
  have hh := pow_product_mem hx (show t ∈ I from ⟨ht'.1.le,ht'.2⟩) 18
  rw [d18,hp.rise_val hh]
  apply div_nonneg _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (hp.nine_slope hh) (pow_nonneg ht'.1.le 9)]

theorem Profile.power_chord (hp : Profile plane ψ) (hx : x ∈ I) (hv : v ∈ I) :
    v^18*(1-ψ x) ≤ 1-ψ (v^18*x) ∧ 1-ψ (v^18*x) ≤ v^10*(1-ψ x) := by
  refine ⟨(hp.contraction plane_range.1 plane_range.2 hx
    ⟨pow_nonneg hv.1 _,pow_le_one₀ hv.1 hv.2⟩).1,?_⟩
  rcases hv.1.eq_or_lt with ht|ht
  · subst v;simp [hp.norm]
  have h := hp.monotone18 hx (show v ∈ Ioc (0:ℝ) 1 from ⟨ht,hv.2⟩)
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hv.2
  rw [quotient18,quotient18,one_pow,one_mul,one_pow,div_one,hp.rise_val hx,
    hp.rise_val (pow_product_mem hx hv 18),div_le_iff₀ (by positivity)] at h
  rwa [mul_comm (v^10)]

lemma root18 (h : L ∈ I) : ∃ v ∈ I,v^18=L := by
  have hv : ContinuousOn (fun t : ℝ => t^18) (Icc 0 1) := by fun_prop
  exact intermediate_value_Icc zero_le_one hv (show L ∈ Icc ((0:ℝ)^18) (1^18) by simpa using h)

end
end MaynardTaoAnalytic.Low

