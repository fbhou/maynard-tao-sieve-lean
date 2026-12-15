module

public import DualScore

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

/-! Two completions of squares, with no inverse operator. The first
one prices the top line on a row. The second absorbs the leakage
from the orthogonal complement of the unscaled top line. -/

section RealDual
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma square_bound (f h v : E) (b : ℝ) :
    (b*⟪f,v⟫-⟪h,v⟫)^2 ≤ ‖v‖^2*(b^2*‖f‖^2-2*b*⟪f,h⟫+‖h‖^2) := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (b • f-h) v) 2
  rw [sq_abs,mul_pow,inner_sub_left,real_inner_smul_left,norm_sub_sq_real,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at he
  linarith only [he]

lemma projected_price {p a c w : ℝ} (f h v : E)
    (hp : 0 < p) (hv : ‖v‖^2=p) (ha : 0 < a) (hc : 0 ≤ c)
    (hw : p*w ≤ p*(2*⟪f,h⟫-(a+c)*‖f‖^2)+c*⟪f,v⟫^2) :
    w ≤ ‖h‖^2/(a+c)+c/(a+c)*(⟪h,v⟫^2/(p*a)) := by
  have hb := add_pos_of_pos_of_nonneg ha hc
  have hs := square_bound f h v (a+c)
  rw [hv] at hs
  apply (mul_le_mul_iff_right₀ (mul_pos (mul_pos hp ha) hb)).mp
  have he : p*a*(a+c)*(‖h‖^2/(a+c)+c/(a+c)*(⟪h,v⟫^2/(p*a))) =
      p*a*‖h‖^2+c*⟪h,v⟫^2 := by field_simp
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hw (mul_pos ha hb).le,
    mul_le_mul_of_nonneg_left hs ha.le,mul_nonneg hb.le (sq_nonneg (a*⟪f,v⟫-⟪h,v⟫))]

end RealDual

variable {d m g t a P x : ℝ}

lemma reciprocal_delta (hm : 0 < m) (hg : 0 < g) (ht : t ∈ Ioo (0:ℝ) (1/2))
    (ha : 0 ≤ a) :
    1/(a+m*t+(1-t)*g) ≤ 1/(a+g+m*t)+2/m := by
  have h₁ := ht.1
  have hz : 0 < 1-t := by linarith only [ht.2]
  have hb : g/2 ≤ a+m*t+(1-t)*g := by
    linarith only [ha,mul_pos hm h₁,mul_le_mul_of_nonneg_right ht.2.le hg.le]
  have hc : m*t ≤ a+g+m*t := le_add_of_nonneg_left (by positivity)
  have he := mul_le_mul hb hc (mul_pos hm h₁).le (by positivity)
  rw [←sub_le_iff_le_add',div_sub_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hm]
  linarith only [he]

lemma leakage_price (hd : 0 < d) (hm : 0 < m) (hg : 0 < g)
    (ht : t ∈ Ioo (0:ℝ) (1/2)) (ha : 0 ≤ a) (hp : 1/2 ≤ P)
    (hx : x^2 ≤ 516*d*t) :
    1/(a+m*t+(1-t)*g)+(1-t)*g/(a+m*t+(1-t)*g)*(x^2/(P*(a+m*t))) ≤
      1/(a+g+m*t)+(1032*d+2)/m := by
  have h₁ := ht.1
  have hz : 0 < 1-t := by linarith only [ht.2]
  have hp' : 0 < P := by linarith only [hp]
  have hh := div_le_one_of_le₀ (le_add_of_nonneg_left
    (show 0 ≤ a+m*t by positivity) : (1-t)*g ≤ a+m*t+(1-t)*g) (by positivity)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ x^2/(P*(a+m*t)) by positivity) hh
  have h₃ : x^2/(P*(a+m*t)) ≤ 1032*d/m := by
    rw [div_le_div_iff₀ (by positivity) hm]
    have he := mul_le_mul hp (le_add_of_nonneg_left ha : m*t ≤ a+m*t)
      (by positivity) hp'.le
    linarith only [mul_le_mul_of_nonneg_right hx hm.le,mul_le_mul_of_nonneg_left he hd.le]
  rw [div_eq_mul_inv (1032*d+2)]
  have hr := reciprocal_delta hm hg ht ha
  rw [div_eq_mul_inv 2] at hr
  rw [div_eq_mul_inv (1032*d)] at h₃
  linarith only [hr,h₂,h₃]

end
end XorOpenProblems.Transition
