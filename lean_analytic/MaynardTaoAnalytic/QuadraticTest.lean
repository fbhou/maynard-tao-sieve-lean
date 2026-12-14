module

public import MaynardTaoAnalytic.ChannelDiagonal

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Weighted kernel tests on the unit square. A quadratic
inequality on the open square suffices, even when the weight vanishes
on the boundary. All test functions are locally bounded. -/
open Set Relative

def tariff (t : ℝ) := t*(1-t)^4 / max (1/10) (density t)
def work (f : Unary) := ∫ t in Icc (0:ℝ) 1,tariff t*f t^2
def sheet (h : Binary) := ∫ s in Icc (0:ℝ) 1,∫ t in Icc (0:ℝ) 1,h s t
def pairing (K : Binary) (f : Unary) := sheet (fun s t => K s t*f s*f t)

lemma tariff_cont : Continuous tariff := by
  have hd : Continuous density := by unfold density;fun_prop
  exact Continuous.div (by fun_prop : Continuous (fun t : ℝ => t*(1-t)^4))
    (by fun_prop : Continuous (fun t => max (1/10) (density t)))
    (fun x => ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/10) (le_max_left _ _)))

lemma tariff_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : tariff t = cost t := by
  rw [tariff,max_eq_right (show 1/10 ≤ density t by linarith [density_range ht]),cost]

lemma work_nn (f : Unary) : 0 ≤ work f := by
  refine setIntegral_nonneg measurableSet_Icc fun x hx => mul_nonneg ?_ (sq_nonneg _)
  exact (tariff_eq hx).symm ▸ cost_nn hx

lemma inner_int {h : Binary} (hr : R2 h) (a b c d : ℝ) :
    IntegrableOn (fun x => ∫ y in Icc c d,h x y) (Icc a b) :=
  R1.int (f:=fun x => ∫ y in Icc c d,h x y) (hr.int c d) a b

lemma open_bound {f g : Unary} {a b : ℝ} (hf : IntegrableOn f (Icc a b))
    (hg : IntegrableOn g (Icc a b)) (he : ∀ t ∈ Ioo a b,f t ≤ g t) :
    (∫ t in Icc a b,f t) ≤ ∫ t in Icc a b,g t := by
  rw [integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioo]
  exact setIntegral_mono_on (hf.mono_set Ioo_subset_Icc_self)
    (hg.mono_set Ioo_subset_Icc_self) measurableSet_Ioo he

lemma sheet_sub {f g : Binary} (hf : R2 f) (hg : R2 g) :
    sheet (fun s t => f s t-g s t) = sheet f-sheet g := by
  unfold sheet
  rw [← integral_sub (inner_int hf _ _ _ _) (inner_int hg _ _ _ _)]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    integral_sub (R1.int (hf.section₂ x) _ _) (R1.int (hg.section₂ x) _ _)

lemma sheet_scale (f : Binary) (c : ℝ) :
    sheet (fun x y => c*f x y) = c*sheet f := by simp only [sheet,integral_const_mul]

lemma product_sheet (f g : Unary) :
    sheet (fun s t => f s*g t) = (∫ s in Icc (0:ℝ) 1,f s)*(∫ t in Icc (0:ℝ) 1,g t) := by
  simp only [sheet,integral_const_mul,integral_mul_const]

lemma quad_arg {a b c : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ z : ℝ,2*z*a-z^2*b^2 ≤ c^2) : |a| ≤ c*b := by
  by_cases he : b=0
  · have hh : a = 0 := by
      by_contra ha
      have hg := h ((c^2+1)/2/a)
      rw [he,sq (0:ℝ),show (0:ℝ)*0=0 by ring,mul_zero,sub_zero,mul_assoc,div_mul_cancel₀ _ ha] at hg
      linarith only [hg]
    rw [hh,abs_zero]
    positivity
  have h₁ := h (a/b^2)
  have bp : 0 < b := lt_of_le_of_ne hb (Ne.symm he)
  field_simp at h₁
  have hh : |a|^2 ≤ (c*b)^2 := by rw [sq_abs];linarith only [h₁]
  exact le_of_sq_le_sq hh (mul_nonneg hc hb)

def UpperTest (K : Binary) (M : ℝ) := ∀ h : Binary,R2 h →
  (∀ x y,h x y=h y x) →
  (∀ s ∈ Ioo (0:ℝ) 1,∀ t ∈ Ioo (0:ℝ) 1,
    h s t * cost s * cost t ≤ K s t^2) → sheet h ≤ M

lemma UpperTest.pair {K : Binary} {c : ℝ} (h : UpperTest K (c^2)) (hc : 0 ≤ c)
    (hr : R2 K) (hs : ∀ s t,K s t=K t s) {f : Unary} (hf : R1 f) :
    |pairing K f| ≤ c*work f := by
  let g := fun t => tariff t*f t^2
  have hg : R1 g := fun ht => (R1.cont tariff_cont ht).mul (hf ht).sq
  apply quad_arg hc (work_nn f)
  intro z
  let H := fun s t => 2*z*(K s t*f s*f t)
  let J := fun s t => z^2*(g s*g t)
  have hH : R2 H := fun hu hv => (BFn.const _).mul (((hr hu hv).mul (hf hu)).mul (hf hv))
  have hJ : R2 J := fun hu hv => (BFn.const _).mul ((hg hu).mul (hg hv))
  have hh : R2 (fun s t => H s t-J s t) := fun hu hv => (hH hu hv).sub (hJ hu hv)
  have hm : sheet (fun s t => H s t-J s t) ≤ c^2 := by
    refine h _ hh (fun s t => ?_) (fun s h₁ t h₂ => ?_)
    · unfold H J;rw [hs s t];ring
    unfold H J g
    rw [tariff_eq (Ioo_subset_Icc_self h₁),tariff_eq (Ioo_subset_Icc_self h₂)]
    linarith only [sq_nonneg (K s t-z*cost s*cost t*f s*f t)]
  rw [sheet_sub hH hJ] at hm
  unfold H J at hm
  rw [sheet_scale,sheet_scale,product_sheet] at hm
  rw [sq (work f)]
  exact hm

end
end MaynardTaoAnalytic.Quartic

