module

public import MeshGuard

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Order and concavity of the reciprocal-price integral on the
entire box in which the finite grid is read. -/

variable {t u v x y w : ℝ}

lemma denom (ht : t ∈ Icc (0:ℝ) 2) (hu : u ∈ Icc (-(3/10)) 10) :
    2/5 ≤ 1+t*u := by
  linarith only [mul_le_mul_of_nonneg_left hu.1 ht.1,ht.2]

lemma denom_pos (ht : t ∈ Icc (0:ℝ) 2) (hu : u ∈ Icc (-(3/10)) 10) :
    0 < 1+t*u := lt_of_lt_of_le (by norm_num) (denom ht hu)

lemma F_nn (ht : t ∈ Icc (0:ℝ) 2) (hu : u ∈ Icc (-(3/10)) 10) :
    0 ≤ 1+F t u := by
  have hp := denom_pos ht hu
  rw [add_comm,← neg_le_iff_add_nonneg, F,le_div_iff₀ hp]
  linarith only [denom ht hu,hu.1]

lemma F_mono (ht : t ∈ Icc (0:ℝ) 2) (hu : u ∈ Icc (-(3/10)) 10)
    (hv : v ∈ Icc (-(3/10)) 10) (h : u ≤ v) : F t u ≤ F t v := by
  rw [F,F,div_le_div_iff₀ (denom_pos ht hu) (denom_pos ht hv)]
  linarith only [h]

lemma F_concave (ht : t ∈ Icc (0:ℝ) 2) (hw : w ∈ Icc 0 1)
    (hu : u ∈ Icc (-(3/10)) 10) (hv : v ∈ Icc (-(3/10)) 10) :
    mix w (F t u) (F t v) ≤ F t (mix w u v) := by
  have h₁ := denom_pos ht hu
  have h₂ := denom_pos ht hv
  have h₃ := denom_pos ht (mix_range hw hu hv)
  have he : F t (mix w u v)-mix w (F t u) (F t v) =
      t*w*(1-w)*(u-v)^2/((1+t*u)*(1+t*v)*(1+t*mix w u v)) := by
    change mix w u v/(1+t*mix w u v)-((1-w)*(u/(1+t*u))+w*(v/(1+t*v))) = _
    rw [eq_div_iff (mul_pos (mul_pos h₁ h₂) h₃).ne']
    have hu₁ := div_mul_cancel₀ u h₁.ne'
    have hv₁ := div_mul_cancel₀ v h₂.ne'
    have hw₁ := div_mul_cancel₀ (mix w u v) h₃.ne'
    linear_combination (norm := (unfold mix;ring))
      ((1+t*u)*(1+t*v)) * hw₁ -
      ((1-w)*(1+t*v)*(1+t*mix w u v)) * hu₁ -
      (w*(1+t*u)*(1+t*mix w u v)) * hv₁
  apply sub_nonneg.mp
  rw [he]
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht.1 hw.1)
    (weights hw).2) (sq_nonneg _)) (by positivity)

lemma mix_integral {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) (t : ℝ) :
    mix t (∫ x in Icc a b,f x) (∫ x in Icc a b,g x) =
      ∫ x in Icc a b,mix t (f x) (g x) := by
  rw [mix,←integral_const_mul,←integral_const_mul,
    ←integral_add (hf.integrable.const_mul _) (hg.integrable.const_mul _)]
  rfl

lemma mix_on {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntegrableOn f (Icc a b)) (hg : IntegrableOn g (Icc a b)) (t : ℝ) :
    IntegrableOn (fun x => mix t (f x) (g x)) (Icc a b) :=
  (hf.integrable.const_mul _).add (hg.integrable.const_mul _)

end
end XorOpenProblems.PriceTable
