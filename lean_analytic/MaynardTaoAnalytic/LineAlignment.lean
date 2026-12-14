module

public import MaynardTaoAnalytic.RateWeights

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A two-interval alignment inequality. All reciprocal-mass
allowances are deterministic, independent of the other coordinates. -/
open Set
variable {N L : ℝ}

lemma split_cs {f w : ℝ → ℝ} {s : Set ℝ} {B : ℝ} (hs : MeasurableSet s)
    (hp : ∀ x ∈ s, 0 < w x) (hf : IntegrableOn f s volume)
    (hi : IntegrableOn (fun x => (w x)⁻¹) s volume)
    (hw : IntegrableOn (fun x => w x * (f x)^2) s volume)
    (hB : 0 < B) (hbound : (∫ x in s, (w x)⁻¹) ≤ B) :
    (∫ x in s, f x)^2 ≤ B * (∫ x in s, w x * (f x)^2) := by
  let v := ∫ x in s,f x
  have hmix : IntegrableOn (fun x => B^2*(w x*(f x)^2) - 2*B*v*f x) s volume :=
    (hw.const_mul _).sub (hf.const_mul _)
  have he : 0 ≤ B^2*(∫ x in s, w x*(f x)^2)-2*B*v*v + v^2*(∫ x in s,(w x)⁻¹) := by
    have h : 0 ≤ ∫ x in s, B^2*(w x*f x^2)-2*B*v*f x+v^2*(w x)⁻¹ := by
      refine setIntegral_nonneg hs fun x hx => ?_
      have hx' := hp x hx
      have hl := div_nonneg (sq_nonneg (B*w x*f x-v)) hx'.le
      field_simp
      nlinarith [sq_nonneg (B*w x*f x-v)]
    rw [integral_add hmix (hi.const_mul _),integral_sub (hw.const_mul _) (hf.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul] at h
    exact h
  change v^2 ≤ _
  apply le_of_mul_le_mul_left _ hB
  linarith [mul_le_mul_of_nonneg_left hbound (sq_nonneg v)]

lemma alignment_algebra {A B v g x y : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hx : v^2 ≤ B*x) (hy : g^2 ≤ A*y) :
    (v - B/(A+B)*(v+g))^2 ≤ A/(A+B) * ((A+B)*(x+y)-(v+g)^2) := by
  have h : (A*v-B*g)^2 ≤ A*B*((A+B)*(x+y)-(v+g)^2) := by
    linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ A*(A+B) by positivity),
      mul_le_mul_of_nonneg_left hy (show 0 ≤ B*(A+B) by positivity)]
  have hz : 0 ≤ (A+B)*(x+y)-(v+g)^2 :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) (by positivity)
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (show A*B ≤ A*(A+B) by nlinarith) hz)
  rw [show v-B/(A+B)*(v+g) = (A*v-B*g)/(A+B) by field_simp;ring,div_pow]
  field_simp
  linarith


def cutoffFrac (L : ℝ) := shortLog L/(longLog L+shortLog L)

lemma logs_add (L : ℝ) : longLog L + shortLog L = L+1 := by unfold shortLog;ring

theorem alignment_line (hN : 0 < N) (hL : 1 < L) (hne : N ≤ exp L)
    (hbig : L^7 ≤ exp L) (hb : 0 < shortLog L) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hs : ∀ x, x ∉ Icc (0:ℝ) 1 → f x = 0)
    (hw : Integrable (fun x => cost N L x * f x ^ 2) volume) :
    ( (∫ x in Icc 0 (width L), f x) - cutoffFrac L * ∫ x, f x )^2 ≤
      longLog L/(L+1)*((L+1)*(∫ x,cost N L x * f x ^ 2)-(∫ x,f x)^2) := by
  let d := width L
  have hd : 0 < d := width_pos (by linarith)
  have hd1 : d < 1 := width_lt hL
  have ha : 0 < longLog L := mul_pos (by norm_num) (log_pos hL)
  have hl : 0 < L := by linarith
  have hi := inv_cost_int hN hl
  have hu : Icc (0:ℝ) d ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hd1.le
  have hv : Ioc d 1 ⊆ Icc (0:ℝ) 1 := fun _ hx => ⟨(hd.trans hx.1).le,hx.2⟩
  have h₁ := split_cs measurableSet_Icc (fun x hx => cost_pos hN hl (hu hx).1) hf.integrableOn
    (hi.mono_set hu) hw.integrableOn hb (short_integral hN hL hne hbig)
  have h₂ := split_cs measurableSet_Ioc (fun x hx => cost_pos hN hl (hv hx).1) hf.integrableOn
    (hi.mono_set hv) hw.integrableOn ha (long_integral hN hL)
  have he : Disjoint (Icc (0:ℝ) d) (Ioc d 1) :=
    disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy.1
  have heq : Icc (0:ℝ) d ∪ Ioc d 1 = Icc (0:ℝ) 1 := by
    ext x;simp only [mem_union,mem_Icc,mem_Ioc]
    constructor
    · exact fun h => h.elim (fun h => hu h) fun h => hv h
    · intro h;rcases le_or_gt x d with h'|h'
      · exact Or.inl ⟨h.1,h'⟩
      · exact Or.inr ⟨h',h.2⟩
  have heF : (∫ x in Icc (0:ℝ) d,f x) + (∫ x in Ioc d 1,f x) = ∫ x,f x := by
    rw [← setIntegral_union he measurableSet_Ioc hf.integrableOn hf.integrableOn,heq,
      ← integral_indicator measurableSet_Icc]
    congr 1;ext x;by_cases h : x ∈ Icc (0:ℝ) 1 <;> simp [h,hs]
  have heW : (∫ x in Icc (0:ℝ) d,cost N L x * f x^2) +
      (∫ x in Ioc d 1, cost N L x * f x^2) = ∫ x,cost N L x * f x^2 := by
    rw [← setIntegral_union he measurableSet_Ioc hw.integrableOn hw.integrableOn,heq,
      ← integral_indicator measurableSet_Icc]
    congr 1;ext x;by_cases h : x ∈ Icc (0:ℝ) 1 <;> simp [h,hs]
  have h := alignment_algebra ha hb h₁ h₂
  rw [heF,heW,logs_add] at h
  rw [cutoffFrac,logs_add]
  exact h

end
end MaynardTaoAnalytic.Rates
