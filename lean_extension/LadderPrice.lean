module

public import LadderNorm

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A price independent of the number of retained coordinates.
N is the target dimension and a = η² the common cutoff. -/

variable {N R a b η : ℝ}
structure Room (N R a η : ℝ) : Prop where
  dim : 0 < N
  rad : 0 < R
  width : 0 < η
  short : η ≤ 1
  link : a = η^2
  height : 2*η ≤ log N + log a
  space : (R+2)*(log N+2) ≤ N*a*η

lemma Room.cut (h : Room N R a η) : 0 < a :=
  h.link ▸ pow_pos h.width 2

lemma Room.small (h : Room N R a η) : a ≤ η := by
  rw [h.link]
  exact pow_le_of_le_one h.width.le h.short (by decide)

lemma Room.height_pos (h : Room N R a η) : 0 < log N := by
  linarith only [Real.log_nonpos h.cut.le (h.small.trans h.short),h.height,h.width]

lemma Room.fit (h : Room N R a η) : R < N*a := by
  have h₁ := mul_le_of_le_one_right (mul_pos h.dim h.cut).le h.short
  nlinarith only [h.height_pos,h.rad,h.space,h₁]

lemma Room.cost1 (h : Room N R a η) : N⁻¹/a*(log N+2) ≤ η := by
  have hz : log N+2 ≤ N*a*η := by nlinarith only [h.space,h.height_pos,h.rad]
  have hN := h.dim
  have ha := h.cut
  field_simp
  linarith only [hz]

lemma Room.cost2 (h : Room N R a η) {j : ℝ} (hj : j*a ≤ R) :
    j/N*log N ≤ η := by
  have hN := h.dim
  have ha := h.cut
  rw [div_mul_eq_mul_div,div_le_iff₀ hN]
  apply (mul_le_mul_iff_left₀ ha).mp
  linarith only [mul_le_mul_of_nonneg_right hj h.height_pos.le,h.space,h.rad,h.height_pos]

lemma price_range (hn : 0 < N) (ha : 0 < a) :
    log N + log a ≤ price a N⁻¹ ∧ price a N⁻¹ ≤ log N + log a + N⁻¹/a := by
  have hi := Real.log_le_log ha (le_add_of_nonneg_left (inv_pos.mpr hn).le)
  have hu := Real.log_le_sub_one_of_pos (show 0 < (N⁻¹+a)/a by positivity)
  rw [Real.log_div (by positivity) ha.ne',add_div,div_self ha.ne'] at hu
  rw [price,log_inv]
  constructor <;> linarith only [hi,hu]

lemma Room.small_price (h : Room N R a η) : N⁻¹/a ≤ η := by
  have hh := mul_le_mul_of_nonneg_left (show 1 ≤ log N+2 by linarith [h.height_pos])
    (div_nonneg (inv_pos.mpr h.dim).le h.cut.le)
  linarith only [hh,h.cost1]

lemma Room.bill (h : Room N R a η) :
    N*mean a (leaf a N⁻¹) ≤ log N + log a - 1 + 2*η := by
  rw [leaf_mean h.cut (inv_pos.mpr h.dim),←mul_assoc,mul_inv_cancel₀ h.dim.ne',one_mul]
  have hl := (price_range h.dim h.cut).2
  have hh : price a N⁻¹ ≤ log N+2 := by
    linarith only [hl,h.small_price,h.short,Real.log_nonpos h.cut.le (h.small.trans h.short)]
  have hu := mul_le_mul_of_nonneg_left hh (div_nonneg (inv_pos.mpr h.dim).le h.cut.le)
  linarith only [hl,h.small_price,hu,h.cost1]

lemma sqrt_room (hn : 0 < N) (ha : 0 < a) {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ N) :
    1-j/N ≤ √(N-j)*coef a N⁻¹ := by
  have h₁ := div_nonneg hj hn.le
  have h₂ := (div_le_one hn).mpr hj'
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  rw [mul_pow,sq_sqrt (sub_nonneg.mpr hj'),sq_sqrt (by positivity)]
  have he : (N-j)*N⁻¹ = 1-j/N := by field_simp
  rw [←mul_assoc,he]
  have hi : 0 ≤ 1-j/N := by linarith
  linarith only [mul_nonneg hi (show 0 ≤ N⁻¹/a by positivity),mul_nonneg hi h₁]

lemma Room.afford (h : Room N R a η) {j : ℝ} (hj : 0 ≤ j) (hj' : j ≤ N) (hjR : j*a ≤ R) :
    log N+log a-2*η ≤ √(N-j)*gain a η (leaf a N⁻¹) := by
  have hN := h.dim
  have ha := h.cut
  have ht := h.width
  have hz : a/η = η := by rw [h.link,sq,mul_div_cancel_right₀ _ ht.ne']
  have hg := leaf_gain ha (inv_pos.mpr hN) ht
  rw [hz] at hg
  have hp := (price_range h.dim h.cut).1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (sqrt_nonneg _))
  rw [←mul_assoc]
  refine le_trans ?_ (mul_le_mul (sqrt_room hN ha hj hj') (sub_le_sub hp (le_refl η))
    (by linarith only [h.height,ht]) (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)))
  have hl := log_nonpos ha.le (h.small.trans h.short)
  have hu := mul_le_mul_of_nonneg_left (show log N+log a-η ≤ log N by linarith)
    (div_nonneg hj hN.le)
  linarith only [h.cost2 hjR,hu]

end
end XorOpenProblems.Ladder
