module

public import MaynardTaoAnalytic.RadiusLine

@[expose] public section

namespace MaynardTaoAnalytic.Radial
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The integrated radius cost and line gains at fixed ordinary
coordinates. No product of normalization constants is required. -/
open Set
variable {n : ℕ} {a : Vec n} {L : ℝ} {x : Vec n}

lemma section_lower (ha : ∀ i,0 < a i) (hx : x ∈ box n L) (i : Fin n) :
    weight a x * (a i+x i) * ((1-exp (-L))*truncE (a i) L) ≤
      sectionPair (trial a L) (K i (trial a L)) x := by
  have hf := trial_good ha L
  have h₀ := trial_pos ha L
  have hi := strip_int (ha i) L
  have hg := good_section (hf.mul (hf.K i)) x
  rw [sectionPair,← strip_integral (ha i),← integral_const_mul]
  have hp : 0 ≤ᵐ[volume] fun s : ℝ => trial a L (s,x)*K i (trial a L) (s,x) :=
    Eventually.of_forall fun s => mul_nonneg (h₀ _) (K_nonneg i h₀ _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=Icc (0:ℝ) (2*L))) hp hg)
  refine integral_mono_ae (hi.integral_prod_left.const_mul _) hg.integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc,hi.prod_right_ae] with s hs ht
  have hn : 0 ≤ s ∧ 0 ≤ x i := ⟨hs.1,hx.1 i⟩
  rw [K,ite_eq_left hn,← integral_const_mul,← integral_const_mul]
  have hc := (move_int hf i (s,x)).const_mul (trial a L (s,x))
  have hp' : 0 ≤ᵐ[volume] fun t => trial a L (s,x)*trial a L (move i (s,x) t) :=
    Eventually.of_forall fun t => mul_nonneg (h₀ _) (h₀ _)
  refine le_trans ?_ (integral_mono_measure (Measure.restrict_le_self (s:=Icc (0:ℝ) L)) hp' hc)
  exact setIntegral_mono_on (ht.const_mul _) hc.integrableOn measurableSet_Icc
    (fun _ h => line_test ha hx i hs h)

lemma slack_bound {X : ℝ} (hx : 0 ≤ X) (L : ℝ) :
    (∫ s in Icc (0:ℝ) (2*L),(s+X)*exp (-s)) ≤ 1+X := by
  have hi := Relative.plusInt x_exp_neg_integrable
    (integrableOn_exp_neg_Ioi.integrable.const_mul X)
  have he : (∫ s in Ioi (0:ℝ),s*exp (-s)+X*exp (-s)) = 1+X := by
    rw [integral_add x_exp_neg_integrable (integrableOn_exp_neg_Ioi.integrable.const_mul _),
      integral_const_mul,integral_mul_exp_neg_Ioi_shift,integral_exp_neg_Ioi_shift]
    norm_num
  simp_rw [add_mul]
  rw [integral_Icc_eq_integral_Ioc,← he]
  refine setIntegral_mono_set hi ?_ (Eventually.of_forall (fun _ h => h.1))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change 0 < s at hs
  exact add_nonneg (mul_nonneg hs.le (exp_pos _).le) (mul_nonneg hx (exp_pos _).le)

lemma radius_cost (a : Vec n) (hx : x ∈ box n L) :
    sectionPair (trial a L) (R (trial a L)) x ≤ weight a x * (1+∑ i,x i) := by
  have he : sectionPair (trial a L) (R (trial a L)) x =
      weight a x * (∫ s in Icc (0:ℝ) (2*L),(s+∑ i,x i)*exp (-s)) := by
    rw [sectionPair,← integral_const_mul,← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    dsimp only
    by_cases hs : s ∈ Icc (0:ℝ) (2*L)
    · unfold R
      rw [indicator_of_mem hs,trial_eq hs hx,weight]
      have h : exp (-rad (s,x)/2)^2 = exp (-(∑ i,x i)) * exp (-s) := by
        rw [sq,← exp_add,← exp_add];congr 1;unfold rad;ring
      unfold rad at h ⊢
      linear_combination ((s+∑ i,x i)*prodInv a x^2) * h
    rw [indicator_of_notMem hs,trial,indicator_of_notMem
      (show (s,x) ∉ full n L from fun h => hs h.1),zero_mul]
  rw [he]
  exact mul_le_mul_of_nonneg_left (slack_bound (Finset.sum_nonneg fun i _ => hx.1 i) L)
    (weight_nonneg _ _)

lemma section_off (a : Vec n) (hx : x ∉ box n L) (g : State n) :
    sectionPair (trial a L) g x = 0 := by
  have h (s : ℝ) : trial a L (s,x) = 0 := indicator_of_notMem (show (s,x) ∉ full n L from fun h => hx h.2) _
  simp [sectionPair,h]

end
end MaynardTaoAnalytic.Radial

