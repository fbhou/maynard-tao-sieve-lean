module

public import MaynardTaoAnalytic.GroundAccuracy

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A uniformly certified two-variable ground state. The exact
identity, including on the closed hypotenuse, is retained. -/
open Set Grid

structure Profile (q : Binary) : Prop where
  reg : R2 q
  sym : ∀ x y,q x y=q y x
  eq : ∀ {x y : ℝ},tri x y → step q x y=Mk_val 3*q x y
  close : ∀ {x y : ℝ},tri x y → |q x y-small x y| ≤ 1/200000

lemma mean_equation {F : Ternary} (hf : S3 F)
    (he : ∀ x y z,solid x y z → opThree F x y z = Mk_val 3*F x y z)
    {x y : ℝ} (h : tri x y) : step (profile F) x y = Mk_val 3*profile F x y := by
  have hr {a b : ℝ} (ha : tri a b) :
      Grid.segment (profile F) a b = lastRow F a b / target := by
    rw [row_mean _ ha,Grid.segment,profile,mul_div_assoc]
  rw [← average_step (profile_reg hf.reg)]
  conv_rhs =>
    rw [profile,mean,← mul_div_assoc,← integral_const_mul,← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  have ht' := h.extent ht
  rw [synthesized,hr ht'.xy,hr ht'.xz,hr ht'.yz,← add_div,← add_div,← he _ _ _ ht']
  rfl

theorem certified_profile : ∃ q,Profile q := by
  obtain ⟨f,hf,he,hc⟩ := close_ground
  exact ⟨profile f,profile_reg hf.reg,mean_flip hf,fun h => mean_equation hf he h,
    fun h => profile_close hf hc h⟩

lemma Profile.bound {q : Binary} (hq : Profile q) {x y : ℝ} (h : tri x y) :
    |q x y| ≤ 7 := by
  linarith only [abs_sub_abs_le_abs_sub (q x y) (small x y),small_max h,hq.close h]

end
end MaynardTaoAnalytic.Quartic

