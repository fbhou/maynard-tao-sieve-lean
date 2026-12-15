module

public import Charge
public import BandLift
public import MaynardTaoAnalytic.MarginalDual

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Reciprocal cost on a section of the marked coordinate. -/

def reciprocal (m g t : ℝ) := (max g (m*t))⁻¹

lemma reciprocal_cont (m : ℝ) {g : ℝ} (hg : 0 < g) :
    Continuous (reciprocal m g) :=
  (continuous_const.max (continuous_const.mul continuous_id')).inv₀
    fun x => (hg.trans_le (le_max_left g (m*x))).ne'

lemma reciprocal_integral {m g : ℝ} (hg : 0 < g) (hgm : g ≤ m) :
    (∫ t in Icc (0:ℝ) 1, reciprocal m g t) = (1+Real.log (m/g))/m := by
  have hm := hg.trans_le hgm
  let a := g/m
  have ha : 0 < a := div_pos hg hm
  have ha1 : a ≤ 1 := (div_le_one hm).mpr hgm
  have hc := reciprocal_cont m hg
  have he : m*a=g := mul_div_cancel₀ _ hm.ne'
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a 1)]
  have h₀ : (∫ t in (0:ℝ)..a,reciprocal m g t) = a*g⁻¹ := by
    calc
      _ = ∫ _t in (0:ℝ)..a, g⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le ha.le] at ht
        unfold reciprocal
        rw [max_eq_left ((mul_le_mul_of_nonneg_left ht.2 hm.le).trans_eq he)]
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have h₁ : (∫ t in a..1,reciprocal m g t) = m⁻¹*Real.log (m/g) := by
    calc
      _ = ∫ t in a..1, m⁻¹*t⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le ha1] at ht
        unfold reciprocal
        have hh : g ≤ m*t := he.symm.le.trans (mul_le_mul_of_nonneg_left ht.1 hm.le)
        rw [max_eq_right hh,mul_inv]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,integral_inv_of_pos ha zero_lt_one,
          one_div,show a⁻¹=m/g by rw [show a=g/m from rfl,inv_div]]
  rw [h₀,h₁]
  unfold a
  field_simp

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma dual_square (y h : E) {s : ℝ} (hs : 0 < s) (q : ℝ) :
    2*q*⟪y,h⟫ ≤ s*‖y‖^2+q^2*‖h‖^2*s⁻¹ := by
  have h₀ := sq_nonneg ‖s • y - q • h‖
  rw [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs] at h₀
  apply le_of_mul_le_mul_left _ hs
  rw [← mul_assoc,mul_add]
  have he : s*(q^2*‖h‖^2*s⁻¹)=q^2*‖h‖^2 := by field_simp
  linarith only [he,h₀]

lemma projected_square (y v h : E) (hv : ‖v‖=1) (ho : ⟪h,v⟫=0)
    {g : ℝ} (hg : 0 < g) (q : ℝ) :
    2*q*⟪y,h⟫ ≤ g*(‖y‖^2-⟪y,v⟫^2)+q^2*‖h‖^2*g⁻¹ := by
  have hz := dual_square (y-⟪y,v⟫ • v) h hg q
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm h v,ho,mul_zero,sub_zero,
    norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hv,real_inner_smul_right] at hz
  linarith only [hz]

end

end
end XorOpenProblems.Marked

