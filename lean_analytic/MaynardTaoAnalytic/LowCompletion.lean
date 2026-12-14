module

public import MaynardTaoAnalytic.CellPartition

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Completing squares below a cutoff, retaining the error term.
All trials are extended by zero off the simplex. -/
open Set
variable {N T k : ℝ}

def weight (N T x : ℝ) := 1/N + T*x

lemma weight_pos (hn : 0 < N) (ht : 0 < T) {x : ℝ} (hx : 0 ≤ x) :
    0 < weight N T x := by unfold weight; positivity

lemma w_inv (hn : 0 < N) (ht : 0 < T) (hk : 0 < k) :
    (∫ x in Icc (0:ℝ) (k/(N*T)), (weight N T x)⁻¹) = log (1+k)/T := by
  have hd : 0 ≤ k/(N*T) := by positivity
  have hder (x : ℝ) (hx : x ∈ uIcc (0:ℝ) (k/(N*T))) :
      HasDerivAt (fun z => log (1+N*T*z)/T) ((weight N T x)⁻¹) x := by
    rw [uIcc_of_le hd] at hx
    have hx0 := hx.1
    convert ((((hasDerivAt_id' x).const_mul (N*T)).const_add 1).log
      (show 1+N*T*x ≠ 0 by positivity)).div_const T using 1
    unfold weight;field_simp

  have hm : ContinuousOn (fun x => (weight N T x)⁻¹) (uIcc 0 (k/(N*T))) := by
    rw [uIcc_of_le hd]
    exact (show ContinuousOn (weight N T) (Icc 0 (k/(N*T))) by unfold weight;fun_prop).inv₀
      (fun _ hx => (weight_pos hn ht hx.1).ne')
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hder hm.intervalIntegrable,
    mul_div_cancel₀ _ (by positivity)]
  simp

lemma weight_int (hn : 0 < N) (ht : 0 < T) {d : ℝ} {f : ℝ → ℝ}
    (h : IntegrableOn (fun x => f x^2) (Icc 0 d) volume) :
    IntegrableOn (fun x => weight N T x * f x^2) (Icc 0 d) volume := by
  have hm : Measurable (weight N T) := by unfold weight;fun_prop
  refine (h.const_mul (weight N T d)).mono' (hm.aestronglyMeasurable.mul
    h.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (weight_pos hn ht hx.1).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (add_le_add_right
    (mul_le_mul_of_nonneg_left hx.2 ht.le) _) (sq_nonneg _)

lemma low_completion (hn : 0 < N) (ht : 0 < T) (hk : 0 < k)
    (hl : log (1+k)/T < 1) {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf₂ : Integrable (fun x => f x ^ 2) volume) (hz : ∀ x, x < 0 → f x = 0) :
    let d := k/(N*T)
    let H := ∫ x, f x
    H^2 + 1/N * (∫ x in Icc 0 d, (f x-H/weight N T x)^2) ≤
      (∫ x in Icc 0 d,weight N T x*f x^2) +
        (∫ x in Ioi d,f x)^2 / (1-log (1+k)/T) := by
  intro d H
  let a := log (1+k)/T
  have ha : 0 < 1-a := sub_pos.mpr hl
  let z := ∫ x in Ioi d,f x
  have hs : (∫ x in Icc 0 d,f x) = H-z := by
    have hd : 0 ≤ d := by unfold d; positivity
    have he : Icc (0:ℝ) d ∪ Ioi d = Ici 0 := by
      ext x;simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
      constructor
      · rintro (h|h)
        · exact h.1
        · exact hd.trans h.le
      · intro hx;rcases le_or_gt x d with h|h
        · exact Or.inl ⟨hx,h⟩
        · exact Or.inr h
    have hZ : (∫ x in Ici 0,f x) = H := by
      rw [← integral_indicator measurableSet_Ici]
      unfold H;congr 1;ext x
      by_cases h : 0 ≤ x
      · rw [indicator_of_mem (show x ∈ Ici (0:ℝ) from h)]
      · rw [indicator_of_notMem (show x ∉ Ici (0:ℝ) from h),hz _ (lt_of_not_ge h)]
    rw [← he,setIntegral_union (show Disjoint (Icc (0:ℝ) d) (Ioi d) from Set.disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy)
      measurableSet_Ioi hf.integrableOn hf.integrableOn] at hZ
    exact eq_sub_of_add_eq hZ
  have hi : IntegrableOn (fun x => (weight N T x)⁻¹) (Icc 0 d) volume :=
    ((show ContinuousOn (weight N T) (Icc 0 d) by unfold weight;fun_prop).inv₀
      (fun _ hx => (weight_pos hn ht hx.1).ne')).integrableOn_Icc
  have hw := weight_int (d:=d) hn ht (f:=f) hf₂.integrableOn
  have hx : IntegrableOn (fun x => weight N T x*f x^2 - 2*H*f x) (Icc 0 d) volume :=
    hw.sub (hf.integrableOn.const_mul _)
  have he : 1/N * (∫ x in Icc 0 d, (f x-H/weight N T x)^2) ≤
      (∫ x in Icc 0 d, weight N T x*f x^2) - 2*H*(H-z) + H^2*a := by
    have hA : (∫ x in Icc 0 d,(weight N T x)⁻¹) = a := w_inv hn ht hk
    rw [← integral_const_mul,← hs,← hA,← integral_const_mul (2*H),← integral_const_mul (H^2),
      ← integral_sub hw (hf.integrableOn.const_mul _),← integral_add hx (hi.const_mul _)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by
      exact mul_nonneg (by positivity) (sq_nonneg _)) (hx.add (hi.const_mul _)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x h
    have hp := weight_pos hn ht h.1
    refine le_trans (b:=weight N T x * (f x-H/weight N T x)^2)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg ht.le h.1)) (sq_nonneg _)) ?_
    field_simp
    linarith
  have hZ : 0 ≤ ((1-a)*H-z)^2/(1-a) := div_nonneg (sq_nonneg _) ha.le
  have hid : ((1-a)*H-z)^2/(1-a) = (1-a)*H^2-2*H*z+z^2/(1-a) := by
    field_simp;ring
  change _ ≤ _ + z^2/(1-a)
  linarith

end
end MaynardTaoAnalytic.Empirical
