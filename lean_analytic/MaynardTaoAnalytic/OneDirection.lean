module

public import MaynardTaoAnalytic.PlaneTensor

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A weighted line comparison with an explicit one-dimensional
direction. The proof also handles a vanishing direction. -/
open Set Relative
variable {w v z f g : ℝ → ℝ} {A p : ℝ}

def bracket (w f g : ℝ → ℝ) := total1 (fun x => w x*(f x*g x))
def weighted (w f : ℝ → ℝ) := bracket w f f

lemma bracket_m (hw : BFn w) (hf : BFn f) (hg : BFn g) :
    IntegrableOn (fun x => w x*(f x*g x)) I :=
  (hw.mul (hf.mul hg)).intervalInt 0 1

lemma bracket_nonneg (hw : ∀ x ∈ I,0 ≤ w x) (f : ℝ → ℝ) : 0 ≤ weighted w f :=
  setIntegral_nonneg measurableSet_Icc fun x h => mul_nonneg (hw x h) (mul_self_nonneg _)

lemma bracket_cs (hw : BFn w) (h : ∀ x ∈ I,0 ≤ w x) (hf : BFn f) (hg : BFn g) :
    bracket w f g ^ 2 ≤ weighted w f * weighted w g := by
  apply quadratic_nonneg (bracket_nonneg h f) (bracket_nonneg h g)
  intro c
  have hi := bracket_m hw hf hf
  have hj := (bracket_m hw hf hg).integrable.const_mul (2*c)
  have hk := (bracket_m hw hg hg).integrable.const_mul (c^2)
  unfold weighted bracket total1
  rw [← integral_const_mul,← integral_const_mul,← integral_add hi hj,← integral_add (plusInt hi hj) hk]
  refine setIntegral_nonneg measurableSet_Icc fun x hx => ?_
  linarith only [mul_nonneg (h _ hx) (sq_nonneg (f x+c*g x))]

lemma ip_cs (hf : BFn f) (hg : BFn g) : ip f g ^ 2 ≤ size f * size g := by
  have h := bracket_cs (BFn.const 1) (fun _ _ => zero_le_one) hf hg
  simpa only [ip,size,weighted,bracket,one_mul,sq] using h

lemma unit_component (hz : BFn z) :
    ∃ e,BFn e ∧ size e = 1 ∧ ∀ f,BFn f → ip z f ^ 2 ≤ size z * ip e f ^ 2 := by
  rcases lt_or_ge 0 (size z) with h|h
  · refine ⟨_,normalized_bdd hz,normalized_unit h,fun f _ => ?_⟩
    rw [ip_normalized h,mul_div_cancel₀ _ h.ne']
  have h₀ : size z = 0 := le_antisymm h (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨fun _ => 1,BFn.const _,?_,fun f hf => ?_⟩
  · norm_num [size,total1,I,setIntegral_const,Measure.real,Real.volume_Icc]
  rw [h₀,zero_mul]
  exact (ip_cs hz hf).trans_eq (by rw [h₀,zero_mul])

lemma parallel_cs {X Y a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (h₁ : X^2 ≤ a*b) (h₂ : Y^2 ≤ c*d) :
    (X+Y)^2 ≤ (a+c)*(b+d) := by
  have hz : (2*X*Y)^2 ≤ (a*d+c*b)^2 := by
    linarith only [sq_nonneg (a*d-c*b),
      mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg ha hb)]
  have h := le_of_sq_le_sq hz (by positivity)
  linarith

lemma direction (hw : BFn w) (hw0 : ∀ x ∈ I,0 ≤ w x) (hz : BFn z)
    (hA : 0 < A) (hP : 0 < p) (h : ∀ x ∈ I,v x = (A+p*w x)*z x)
    :
    ∃ e,BFn e ∧ size e = 1 ∧ ∀ f,BFn f →
      (ip v f)^2 ≤ ip v z * (A*(ip e f)^2+p*weighted w f) := by
  obtain ⟨e,he,hs,hz'⟩ := unit_component hz
  have heq (g) (hg : BFn g) : ip v g = A*ip z g+p*bracket w z g := by
    unfold ip bracket total1
    rw [← integral_const_mul,← integral_const_mul,← integral_add
      (((hz.mul hg).intervalInt _ _).integrable.const_mul _) ((bracket_m hw hz hg).integrable.const_mul _)]
    refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
    rw [h x hx];ring
  have h₀ : 0 ≤ size z := integral_nonneg fun _ => sq_nonneg _
  refine ⟨e,he,hs,fun f hf => ?_⟩
  rw [heq f hf,heq z hz,ip_self,show bracket w z z = weighted w z from rfl]
  exact parallel_cs (mul_nonneg hA.le h₀) (mul_nonneg hA.le (sq_nonneg _))
    (mul_nonneg hP.le (bracket_nonneg hw0 z)) (mul_nonneg hP.le (bracket_nonneg hw0 f))
    (by rw [mul_pow];linarith only [mul_le_mul_of_nonneg_left (hz' f hf) (sq_nonneg A)])
    (by rw [mul_pow];linarith only [mul_le_mul_of_nonneg_left (bracket_cs hw hw0 hz hf) (sq_nonneg p)])

end
end MaynardTaoAnalytic.Low

