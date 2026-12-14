module

public import MaynardTaoAnalytic.SymmetricTriple

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! In decreasing coordinate order each of the three line integrals
covers [0,1/3]. This gives a uniform comparison from a single zero
of a nonnegative function with small operator deficit. -/
open Set Relative

def third := Icc (0:ℝ) (1/3)
def box (F : Ternary) := ∫ x in third,∫ y in third,∫ z in third,F x y z

variable {F G : Ternary} {e : ℝ} {x y z : ℝ}

lemma first_short (h : S3 F) (hp : ∀ x y z,solid x y z → 0 ≤ F x y z)
    (ha : ∀ x y z,solid x y z → opThree F x y z ≤ 2*F x y z+e)
    (ht : solid x y z) (hs : y+z ≤ 2/3) :
    (∫ u in third,F y z u) ≤ 2*F x y z+e := by
  have h₀ : (∫ u in third,F y z u) ≤ lastRow F y z := by
    refine setIntegral_mono_set (R1.int (R3.section₃ h.reg y z) 0 (1-y-z)) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      exact hp _ _ _ (ht.yz.third hu)
    exact Eventually.of_forall fun u hu => ⟨hu.1,by linarith [hu.2]⟩
  refine (h₀.trans ?_).trans (ha _ _ _ ht)
  unfold opThree
  linarith only [last_nonneg hp ht.xy,last_nonneg hp ht.xz]

lemma third_step {f g : Unary} (hf : R1 f) (hg : R1 g)
    {C a b : ℝ} (ha : 0 ≤ a) (hh : ∀ x ∈ third,g x ≤ a*f x+b)
    (hl : (∫ x in third,f x) ≤ C) :
    (∫ x in third,g x) ≤ a*C+b/3 := by
  have hi : IntegrableOn (fun _ : ℝ => b) third := integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (setIntegral_mono_on (hg.int _ _) (((hf.int _ _).const_mul a).add hi)
    measurableSet_Icc hh).trans ?_
  change (∫ x in third,a*f x+b) ≤ _
  rw [show (∫ x in third,a*f x+b) = (∫ x in third,a*f x) + ∫ _x in third,b from integral_add ((hf.int _ _).const_mul a) hi,integral_const_mul]
  have hb : (∫ _x in third,b) = b/3 := by
    rw [third,setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc]
    norm_num;ring
  rw [hb]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hl ha) _

lemma box_from_zero (h : S3 F) (hp : ∀ x y z,solid x y z → 0 ≤ F x y z)
    (he : 0 ≤ e) (ha : ∀ x y z,solid x y z → opThree F x y z ≤ 2*F x y z+e)
    (ht : solid x y z) (hz : F x y z = 0) (h₁ : y+z ≤ 2/3) (h₂ : z ≤ 1/3) :
    box F ≤ 5*e := by
  have h₃ := first_short h hp ha ht h₁
  have h₄ (t : ℝ) (hu : t ∈ third) :
      (∫ u in third,∫ v in third,F t u v) ≤ 4*F y z t+7*e/3 := by
    have ht' : solid y z t := ht.yz.third ⟨hu.1,by linarith [hu.2]⟩
    have h₅ := first_short h hp ha ht' (by linarith [hu.2])
    have hg : R1 (fun u => ∫ v in third,F t u v) := R2.section₂ (f:=fun x y => ∫ v in third,F x y v) (R3.int (f:=F) h.reg 0 (1/3)) t
    refine (third_step (R3.section₃ h.reg z t) hg (by norm_num : (0:ℝ) ≤ 2)
      (b:=e) ?_ h₅).trans (by linarith)
    intro u hv
    exact first_short h hp ha
      (ht'.yz.third ⟨hv.1,by linarith [hu.2,hv.2]⟩) (by linarith [hu.2,hv.2])
  have hi : R1 (fun t => ∫ u in third,∫ v in third,F t u v) := R2.int (f:=fun x y => ∫ v in third,F x y v) (R3.int (f:=F) h.reg 0 (1/3)) 0 (1/3)
  exact (third_step (R3.section₃ h.reg y z) hi (by norm_num : (0:ℝ) ≤ 4)
    h₄ h₃).trans (by linarith)

lemma box_control (h : S3 F) (hp : ∀ x y z,solid x y z → 0 ≤ F x y z)
    (he : 0 ≤ e) (ha : ∀ x y z,solid x y z → opThree F x y z ≤ 2*F x y z+e)
    (ht : solid x y z) (hz : F x y z = 0) :
    box F ≤ 5*e := by
  have aux : ∀ x y z,solid x y z → F x y z = 0 → y+z ≤ 2/3 → box F ≤ 5*e := by
    intro a b c h' hz' hs
    by_cases hc : c ≤ 1/3
    · exact box_from_zero h hp he ha h' hz' hs hc
    exact box_from_zero h hp he ha h'.rev.turn ((h.tail a b c).symm.trans hz')
      (by linarith) (by linarith)
  by_cases h₁ : y+z ≤ 2/3
  · exact aux _ _ _ ht hz h₁
  by_cases h₂ : z+x ≤ 2/3
  · exact aux _ _ _ ht.turn ((h.cycle x y z).symm.trans hz) h₂
  exact aux _ _ _ ht.turn.turn ((h.cycle z x y).trans hz) (by linarith [ht.2.2.2])

end
end MaynardTaoAnalytic.Quartic

