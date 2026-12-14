module

public import MaynardTaoAnalytic.PlaneTensor

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A two-sign comparison in the corner form. Disjointly
supported inputs have correlation at most 3/5. This is the
Wielandt bound for the two quadratic bounds on D. -/
open Set Relative
variable {v r s : ℝ} {f g : ℝ → ℝ}

lemma disjoint_joint (hf : BFn f) (hg : BFn g) (h : ∀ x,f x*g x=0) :
    25*joint 1 f g^2 ≤ 9*form1 1 f*form1 1 g := by
  have hd : wPair f g = 0 := by simp [wPair,h]
  have ha (x : ℝ) :
      0 ≤ 3*form1 1 f+2*x*(5*joint 1 f g)+x^2*(3*form1 1 g) := by
    have h₁ := (D_bounds (hf.add ((BFn.const x).mul hg))).1
    have h₂ := (D_bounds (hf.add ((BFn.const (-x)).mul hg))).2
    have he (u) : D u = form1 1 u := by simp [D,form1]
    rw [he,W_expand hf hg,hd,form_expand hf hg] at h₁
    rw [he,W_expand hf hg,hd,form_expand hf hg] at h₂
    linarith only [h₁,h₂]
  have hh := quadratic_nonneg
    (mul_nonneg (by norm_num) (form_nonneg hf (by norm_num : (1:ℝ)/2 ≤ 1)))
    (mul_nonneg (by norm_num) (form_nonneg hg (by norm_num : (1:ℝ)/2 ≤ 1))) ha
  linarith only [hh]

lemma endpoint_ninth (hv : v ∈ I) :
    5*(v-v^9) ≤ 4*(1-v*v^9) := by
  have hv0 := hv.1
  have hv1 := sub_nonneg.mpr hv.2
  have h : 0 ≤ (1-v)^3*(4*v^7+7*v^6+9*v^5+10*v^4+10*v^3+9*v^2+7*v+4) := by positivity
  linarith only [h]

lemma ninth_separation (hv : v ∈ I) (hr : r ∈ Icc (v^9) v) (hs : s ∈ Icc (v^9) v) :
    5*(r-s) ≤ 4*(1-r*s) := by
  have hu : 0 ≤ s := (pow_nonneg hv.1 _).trans hs.1
  have h₁ := mul_nonneg (sub_nonneg.mpr hr.2) (show 0 ≤ 5+4*s by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hs.1) (show 0 ≤ 5-4*v by linarith [hv.2])
  linarith only [h₁,h₂,endpoint_ninth hv]

lemma scale_pair {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 25*c^2 ≤ 9*a*b)
    (hv : v ∈ I) (hr : r ∈ Icc (v^9) v) (hs : s ∈ Icc (v^9) v) :
    r^2*a-2*r*s*c+s^2*b ≤ a-2*c+b := by
  have hr₂ : 0 ≤ 1-r^2 := sub_nonneg.mpr
    (pow_le_one₀ ((pow_nonneg hv.1 _).trans hr.1) (hr.2.trans hv.2))
  have hs₂ : 0 ≤ 1-s^2 := sub_nonneg.mpr
    (pow_le_one₀ ((pow_nonneg hv.1 _).trans hs.1) (hs.2.trans hv.2))
  have hm := mul_nonneg (sub_nonneg.mpr (ninth_separation hv hr hs))
    (sub_nonneg.mpr (ninth_separation hv hs hr))
  have he : (2*(1-r*s)*c)^2 ≤ ((1-r^2)*a+(1-s^2)*b)^2 := by
    linarith only [mul_nonneg hm (mul_nonneg ha hb),
      mul_le_mul_of_nonneg_left hc (sq_nonneg (1-r*s)),
      sq_nonneg ((1-r^2)*a-(1-s^2)*b)]
  have hx := le_of_sq_le_sq he (add_nonneg (mul_nonneg hr₂ ha) (mul_nonneg hs₂ hb))
  linarith only [hx]

lemma joint_scale (c : ℝ) (f g : ℝ → ℝ) :
    joint 1 (fun x => c*f x) g = c*joint 1 f g := by
  simp only [joint,one_mul,wPair,P,mul_assoc c]
  simp_rw [show ∀ x, x*(c*(f x*g x))=c*(x*(f x*g x)) by intro x;ring]
  rw [integral_const_mul,corner_scale,mul_add]

lemma form_scale (c : ℝ) (f : ℝ → ℝ) :
    form1 1 (fun x => c*f x) = c^2*form1 1 f := by
  simp only [form1,W,P,one_mul,mul_pow]
  simp_rw [show ∀ x,x*(c^2*f x^2)=c^2*(x*f x^2) by intro x;ring,
    show ∀ u w : ℝ,(c*u)*(c*w)=c^2*(u*w) by intro u w;ring]
  rw [integral_const_mul,corner_scale,mul_add]

theorem sign_contraction (hf : BFn f) (hg : BFn g) (h : ∀ x,f x*g x=0)
    (hv : v ∈ I) (hr : r ∈ Icc (v^9) v) (hs : s ∈ Icc (v^9) v) :
    form1 1 (fun x => r*f x-s*g x) ≤ form1 1 (fun x => f x-g x) := by
  have he := scale_pair (form_nonneg hf (by norm_num)) (form_nonneg hg (by norm_num))
    (disjoint_joint hf hg h) hv hr hs
  have h₁ := form_expand ((BFn.const r).mul hf) hg (-s) 1
  have h₂ := form_expand hf hg (-1) 1
  rw [form_scale,joint_scale] at h₁
  simp only [one_mul,neg_mul,← sub_eq_add_neg] at h₁ h₂
  rw [h₁,h₂]
  linarith only [he]

end
end MaynardTaoAnalytic.Low

