module

public import MaynardTaoAnalytic.BoxContact

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A normalized true ground state and its averaged sections.
Every bound holds at the boundary as well. -/
open Set Relative Grid Low

theorem close_ground : ∃ F,S3 F ∧
    (∀ x y z,solid x y z → opThree F x y z = Mk_val 3*F x y z) ∧
    ∀ x y z,solid x y z → |F x y z-model x y z| ≤ 21/10000000 := by
  obtain ⟨F,h⟩ := ground_exists
  obtain ⟨a,b,c⟩ := contact h
  have hb := c.positive.trans_le c.order
  have hm := c.tight h
  refine ⟨_,h.toS3.scale b⁻¹,fun x y z hs => ?_,fun x y z hs => ?_⟩
  · rw [opThree_scale,h.eqn _ _ _ hs];ring
  rw [abs_le,inv_mul_eq_div]
  obtain ⟨h₁,h₂⟩ := c.bounds _ _ _ hs
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hb]
    linarith only [h₁,mul_le_mul_of_nonneg_right hm (model_pos hs).le,
      mul_le_mul_of_nonneg_right (model_range hs).2 hb.le]
  rw [sub_le_iff_le_add,div_le_iff₀ hb]
  linarith only [h₂,hb]

def mean (F : Ternary) (x y : ℝ) :=
  ∫ t in Icc (0:ℝ) 1,F x y (t*(1-x-y))
def profile (F : Ternary) (x y : ℝ) := mean F x y / target

variable {F : Ternary}

lemma mean_reg (hf : R3 F) : R2 (mean F) := by
  have hh : R3 (fun x y t => F x y (t*(1-x-y))) :=
    fun hx hy ht => hf hx hy (ht.mul (((BFn.const _).sub hx).sub hy))
  intro α _ x y hx hy
  exact R3.int (f:=fun x y t => F x y (t*(1-x-y))) hh 0 1 hx hy

lemma profile_reg (hf : R3 F) : R2 (profile F) :=
  fun hx hy => by
    simp only [profile,div_eq_mul_inv]
    exact (mean_reg hf hx hy).mul (BFn.const _)

lemma mean_flip (hf : S3 F) (x y : ℝ) : profile F x y = profile F y x := by
  unfold profile mean
  rw [sub_right_comm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => hf.flip _ _ _

lemma row_mean (F : Ternary) {x y : ℝ} (h : tri x y) :
    lastRow F x y = (1-x-y)*mean F x y := by
  rw [lastRow,scale_unit _ h.base,mean]
  unfold I
  congr 1
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by rw [mul_comm (1-x-y)]

lemma profile_close (hf : S3 F) (hc : ∀ x y z,solid x y z → |F x y z-model x y z| ≤ 21/10000000)
    {x y : ℝ} (h : tri x y) :
    |profile F x y-small x y| ≤ 1/200000 := by
  have ha : |mean F x y-mean model x y| ≤ 21/10000000 := by
    have hi (f : Ternary) (hg : S3 f) :
        IntegrableOn (fun t => f x y (t*(1-x-y))) (Icc 0 1) := by
      apply R1.int
      exact fun ht => hg.reg (BFn.const x) (BFn.const y) (ht.mul (BFn.const _))
    rw [mean,mean,← integral_sub (hi F hf) (hi model model_sym),← Real.norm_eq_abs]
    have hb := norm_integral_le_of_norm_le_const (μ:=volume.restrict (Icc (0:ℝ) 1))
      (f:=fun t => F x y (t*(1-x-y))-model x y (t*(1-x-y))) (C:=21/10000000)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht;exact hc _ _ _ (h.extent ht))
    simpa [Measure.real,Real.volume_Icc] using hb
  have he : mean model x y = step large x y := average_step large_reg _ _
  rw [he] at ha
  have hs : |profile F x y-large x y| ≤ 2/1000000 := by
    have ht : 0 < target := by linarith [target_range.1]
    rw [profile,abs_le]
    obtain ⟨h1,h2⟩ := abs_le.mp ha
    obtain ⟨h3,h4⟩ := abs_le.mp (large_residual h)
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ ht]
      linarith only [h1,h3,target_range.1]
    rw [sub_le_iff_le_add,div_le_iff₀ ht]
    linarith only [h2,h4,target_range.1]
  linarith only [abs_sub_le (profile F x y) (large x y) (small x y),hs,
    (abs_sub_comm (small x y) (large x y)) ▸ table_close h]

end
end MaynardTaoAnalytic.Quartic

