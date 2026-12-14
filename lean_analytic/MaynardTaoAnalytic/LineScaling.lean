module

public import MaynardTaoAnalytic.RankOneLine

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The corner form is the exact defect in the triangle integral.
Return to a general fiber length by a linear change of variable. -/
open Relative Set
variable {f ψ : ℝ → ℝ} {L a m d : ℝ}

def gain (L : ℝ) (f : ℝ → ℝ) :=
  ∫ x in Icc (0:ℝ) L,f x*(∫ y in Icc (0:ℝ) (L-x),f y) - x*f x^2

def lineMoment (L : ℝ) (f : ℝ → ℝ) := ∫ x in Icc (0:ℝ) L,x*f x^2
def lineTest (L : ℝ) (ψ f : ℝ → ℝ) := ∫ x in Icc (0:ℝ) L,ψ x*f x

lemma dil_bdd (hf : BFn f) (L : ℝ) : BFn (dil f L) :=
  hf.comp (u:=fun x => L*x) (by fun_prop)

lemma front_int (hf : BFn f) :
    IntegrableOn (fun x => f x*(∫ t in Icc (0:ℝ) (1-x),f t)) I := by
  have h : BFn (fun p : ℝ × ℝ => if p.2 ≤ 1-p.1 then f p.2 else 0) := by
    obtain ⟨C,hC,h⟩ := hf.bounded
    refine ⟨Measurable.ite (measurableSet_le measurable_snd (measurable_const.sub measurable_fst))
      (hf.meas.comp measurable_snd) measurable_const,C,hC,fun p => ?_⟩
    split
    · exact h _
    rw [abs_zero];exact hC
  refine ((hf.mul (h.integrate uni)).intervalInt 0 1).congr_fun (fun x hx => ?_) measurableSet_Icc
  have he : I ∩ Iic (1-x) = Icc 0 (1-x) := by ext t;simp [I];grind
  have hh : (fun t => if t ≤ 1-x then f t else (0:ℝ)) = (Iic (1-x)).indicator f := by
    ext t;by_cases h : t ≤ 1-x <;> simp [h]
  dsimp only [uni]
  rw [hh,setIntegral_indicator measurableSet_Iic,he]

lemma unit_gain (hf : BFn f) : gain 1 f = total1 f ^ 2 - form1 1 f := by
  have he : P f f = (∫ x in I,total1 f * f x - f x*(∫ y in Icc (0:ℝ) (1-x),f y)) := by
    rw [P_formula]
    refine setIntegral_congr_fun measurableSet_Icc (fun x hx => ?_)
    have h₀ : total1 f = (∫ y in Icc (0:ℝ) (1-x),f y) + ∫ y in Icc (1-x) 1,f y :=
      hf.join (complement_mem hx).1 (complement_mem hx).2
    rw [h₀];ring
  rw [integral_sub ((hf.intervalInt _ _).integrable.const_mul _) (front_int hf),
    integral_const_mul] at he
  rw [gain,integral_sub (front_int hf) (int_x hf.sq),form1,he]
  unfold total1 W I;ring

lemma scale_interval (f : ℝ → ℝ) (ha : 0 ≤ a) (hL : 0 ≤ L) :
    (∫ t in Icc (0:ℝ) (L*a),f t) = L*∫ x in Icc (0:ℝ) a,f (L*x) := by
  have h := intervalIntegral.smul_integral_comp_mul_left f L (a:=0) (b:=a)
  rw [mul_zero,smul_eq_mul,intervalIntegral.integral_of_le ha,
    intervalIntegral.integral_of_le (mul_nonneg hL ha)] at h
  rwa [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,eq_comm]

lemma scale_unit (f : ℝ → ℝ) (hL : 0 ≤ L) :
    (∫ t in Icc (0:ℝ) L,f t) = L*∫ x in I,f (L*x) := by
  simpa only [mul_one,I] using scale_interval f zero_le_one hL

lemma scale_gain (hL : 0 ≤ L) (f : ℝ → ℝ) :
    gain L f = L^2*gain 1 (dil f L) := by
  rw [gain,scale_unit _ hL,sq,mul_assoc,gain]
  apply congrArg (fun t => L*t)
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [show L-L*x = L*(1-x) by ring,scale_interval _ (complement_mem hx).1 hL]
  unfold dil;ring

lemma scale_moment (hL : 0 ≤ L) (f : ℝ → ℝ) :
    lineMoment L f = L^2*W (dil f L) := by
  rw [lineMoment,scale_unit _ hL,sq,mul_assoc,W]
  apply congrArg (fun t => L*t)
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by unfold dil;ring)

lemma scale_test (hL : 0 ≤ L) (ψ f : ℝ → ℝ) :
    lineTest L ψ f = L*ip (dil ψ L) (dil f L) :=
  scale_unit _ hL

theorem line_comparison (hf : BFn f) (hL : 0 ≤ L) (hc : Covers d m (dil ψ L)) :
    gain L f ≤ (lineTest L ψ f)^2/m + (d-1)*lineMoment L f := by
  rw [scale_gain hL,scale_moment hL,scale_test hL,unit_gain (dil_bdd hf L)]
  have h := hc _ (dil_bdd hf L)
  rw [form1] at h
  rw [form1,mul_pow,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg L)]

end
end MaynardTaoAnalytic.Low

