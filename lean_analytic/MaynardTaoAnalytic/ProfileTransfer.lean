module

public import MaynardTaoAnalytic.ProfileOrder

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A uniform bound on the change of the normalized marginal under
contraction of the interval. The constants give c + 2d = 1. -/
open Set Relative
variable {a L x : ℝ} {ψ f : ℝ → ℝ}

lemma Profile.contraction (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hx : x ∈ I) (hL : L ∈ I) :
    L*(1-ψ x) ≤ 1-ψ (L*x) ∧ 1-ψ (L*x) ≤ (1-(1-L)/3)*(1-ψ x) := by
  have h₀ : 0 < a := by linarith
  rcases hx.1.eq_or_lt with h|h
  · subst x;rw [mul_zero,hp.norm];constructor <;> linarith
  let t := L*x
  have ht : t ≤ x := mul_le_of_le_one_left h.le hL.2
  have ht' : t ∈ I := ⟨mul_nonneg hL.1 h.le,ht.trans hx.2⟩
  have hc := hp.chords h₀ hx ht' ht
  have h₁ : (a+t)*(ψ t-ψ x) ≤ x-t := by
    linarith [mul_le_mul_of_nonneg_left (hp.mirror ha ha' hx).2 (sub_nonneg.mpr ht)]
  have h₂ : (x-t)*(1+a) ≤ 3*((a+x)*(ψ t-ψ x)) := by
    linarith [mul_le_mul_of_nonneg_left (hp.mirror ha ha' ht').1 (sub_nonneg.mpr ht)]
  have h₃ := (hp.size_bounds h₀ ht').1
  have h₄ := (hp.size_bounds h₀ hx).2
  change L*(1-ψ x) ≤ 1-ψ t ∧ 1-ψ t ≤ (1-(1-L)/3)*(1-ψ x)
  have hz : L*x = t := rfl
  constructor
  · apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg h₀ ht'.1)
    linarith only [mul_le_mul_of_nonneg_left h₁ hL.1,
      mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hL.2),hz]
  · apply le_of_mul_le_mul_left _ (add_pos h₀ h)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hL.2),
      congrArg ((1+a)*·) hz]

lemma Profile.deviation (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hx : x ∈ I) (hL : L ∈ I) :
    |(1-ψ (L*x))-(1-2*((1-L)/3))*(1-ψ x)| ≤ (1-L)/3*(1-ψ x) := by
  obtain ⟨h₁,h₂⟩ := hp.contraction ha ha' hx hL
  rw [abs_le];constructor <;>linarith

lemma Profile.tail (hp : Profile a ψ) (hx : x ∈ I) :
    (∫ y in Icc (1-x) 1,ψ y) = a-(a+x)*ψ x := by
  have h := hp.toBFn.join (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  have h₀ : (∫ y in Icc (0:ℝ) 1,ψ y) = a := hp.area
  linarith only [hp.equation x hx,h,h₀]

lemma int_x (hf : BFn f) : IntegrableOn (fun x => x*f x) I := by
  have h : BFn (I.indicator (fun t => t)) :=
    BFn.nice ⟨measurable_id,continuousOn_id⟩
  exact ((h.mul hf).intervalInt 0 1).congr_fun
    (fun x hx => by simp only [I,indicator_of_mem hx]) measurableSet_Icc

def err (ψ f : ℝ → ℝ) := total1 (fun x => (1-ψ x)*f x)

lemma err_eq (hψ : BFn ψ) (hf : BFn f) : err ψ f = total1 f-ip ψ f := by
  simp only [err,total1,ip,sub_mul,one_mul]
  rw [integral_sub (hf.intervalInt _ _) ((hψ.mul hf).intervalInt _ _)]

lemma Profile.joint_id (hp : Profile a ψ) (hf : BFn f) :
    joint 1 f ψ = a * err ψ f := by
  have h₁ := hf.mul hp.toBFn
  have hu : IntegrableOn (fun x => f x*(a-(a+x)*ψ x)) I := by
    have he : (fun x => f x*(a-(a+x)*ψ x)) =
        fun x => a*f x-a*(f x*ψ x)-x*(f x*ψ x) := by ext;ring
    rw [he]
    exact minusInt (minusInt ((hf.intervalInt _ _).integrable.const_mul _)
      ((h₁.intervalInt _ _).integrable.const_mul _)) (int_x h₁)
  have he : P f ψ = ∫ x in I,f x*(a-(a+x)*ψ x) := by
    rw [P_formula];exact setIntegral_congr_fun measurableSet_Icc fun x hx => by rw [hp.tail hx]
  rw [joint,one_mul,he,wPair,← integral_add (int_x h₁) hu,err,total1,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

lemma Profile.D_id (hp : Profile a ψ) : form1 1 ψ = a * (a-size ψ) := by
  have h := hp.joint_id hp.toBFn
  rw [err_eq hp.toBFn hp.toBFn,ip_self,show total1 ψ = a from hp.area] at h
  simpa only [joint,wPair,form1,W,sq] using h

lemma Profile.size_pos (hp : Profile a ψ) (ha : 0 < a) : 0 < size ψ := by
  have h := integral_nonneg (μ:=uni) (f:=fun x => (ψ x-a)^2) fun x => sq_nonneg _
  have he : (fun x => (ψ x-a)^2) = fun x => ψ x^2-2*a*ψ x+a^2 := by ext;ring
  have hi := hp.toBFn.sq.intervalInt 0 1
  have hj := (hp.toBFn.intervalInt 0 1).integrable.const_mul (2*a)
  rw [he,uni,integral_add (minusInt hi hj) (integrableOn_const isCompact_Icc.measure_lt_top.ne),
    integral_sub hi hj,integral_const_mul,hp.area,setIntegral_const,Measure.real,Real.volume_Icc,
    sub_zero,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul] at h
  unfold size total1
  nlinarith

end
end MaynardTaoAnalytic.Low

