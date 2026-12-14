module

public import MaynardTaoAnalytic.FockKernel

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Disintegration in the radius variable and fixed-radius L² sections. -/
open Set
variable {n : ℕ} {b t : ℝ} {f g : State n}

def point (t : ℝ) (x : Vec n) : Space n := (t-∑ j, (t • x) j,t • x)

@[simp] lemma rad_point (t : ℝ) (x : Vec n) : rad (point t x) = t := by
  simp only [point,rad,sub_add_cancel]

lemma point_mem (ht : 0 < t) (x : Vec n) :
    0 ≤ (point t x).1 ∧ (∀ i, 0 ≤ (point t x).2 i) ↔ x ∈ simplex n := by
  simp only [point,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,
    mul_nonneg_iff_of_pos_left ht,sub_nonneg,simplex,Set.mem_ofPred_eq]
  rw [mul_le_iff_le_one_right ht,and_comm]

lemma Good.off (hf : Good b f) (ht : 0 < t) {x : Vec n} (hx : x ∉ simplex n) :
    f (point t x) = 0 := by
  by_contra he
  have h := hf.supp _ he
  exact hx ((point_mem ht x).mp ⟨h.1,h.2.1⟩)

lemma Good.shift (hf : Good b f) :
    Good (2*b) (fun p : Space n => f (p.1-∑ j,p.2 j,p.2)) := by
  obtain ⟨B,hB,h⟩ := hf.bdd
  refine ⟨hf.meas.comp (by fun_prop),⟨B,hB,fun p => h _⟩,fun p hp => ?_⟩
  have hr := hf.supp _ hp
  have hs := hr.sum
  unfold region rad at *
  simp only at hr hs
  exact ⟨by linarith [hr.1],hr.2.1,by linarith [hr.1,hr.2.2]⟩

lemma scale_integral (ht : 0 < t) (a : Vec n → ℝ) :
    (∫ x : Vec n, a x) = t^n * ∫ x : Vec n, a (t • x) := by
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure (Vec n)))
    (fun x : Vec n => a (t • x)) ht.le
  simpa only [smul_inv_smul₀ ht.ne',smul_eq_mul,show Module.finrank ℝ (Vec n) = n by simp [Vec]] using h

lemma Good.by_radius (hf : Good b f) :
    (∫ p, f p) = ∫ t in Ioi (0:ℝ), t^n * ∫ x in simplex n, f (point t x) := by
  let F : Space n → ℝ := fun p => f (p.1-∑ j,p.2 j,p.2)
  have h₁ : (∫ p, f p) = ∫ p, F p := by
    have hi : Integrable f (volume.prod volume) := by rw [← Measure.volume_eq_prod];exact hf.int
    have hj : Integrable F (volume.prod volume) := by rw [← Measure.volume_eq_prod];exact hf.shift.int
    rw [Measure.volume_eq_prod,integral_prod_symm _ hi,integral_prod_symm _ hj]
    congr 1;ext x
    exact (integral_sub_right_eq_self (fun y => f (y,x)) (∑ j,x j)).symm
  have hj : Integrable F (volume.prod volume) := by rw [← Measure.volume_eq_prod];exact hf.shift.int
  rw [h₁,Measure.volume_eq_prod,integral_prod _ hj]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have hz : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by simp [ae_iff]
  filter_upwards [hz] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · rw [indicator_of_notMem (show t ∉ Ioi (0:ℝ) from not_lt.mpr h.le)]
    have he (x : Vec n) : F (t,x) = 0 := by
      by_contra hne;exact (not_le.mpr h) (hf.shift.supp _ hne).1
    simp [he]
  · rw [indicator_of_mem (show t ∈ Ioi (0:ℝ) from h),scale_integral h,
      ← integral_indicator (simplex_measurableSet _)]
    congr 2;ext x
    by_cases hx : x ∈ simplex n
    · rw [indicator_of_mem hx];rfl
    · rw [indicator_of_notMem hx];exact hf.off h hx

lemma Good.sec_mem (hf : Good b f) (t : ℝ) :
    MemLp (fun x => f (point t x)) 2 (μSimplex n) := by
  obtain ⟨B,_,h⟩ := hf.bdd
  refine MemLp.of_bound (hf.meas.comp (show Measurable (@point n t) by
    unfold point;fun_prop)).aestronglyMeasurable B (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs];exact h _

def Good.sec (hf : Good b f) (t : ℝ) : L2Simplex n := (hf.sec_mem t).toLp _

lemma Good.sec_ae (hf : Good b f) (t : ℝ) :
    (hf.sec t : Vec n → ℝ) =ᵐ[μSimplex n] fun x => f (point t x) :=
  MemLp.coeFn_toLp (hf.sec_mem t)

lemma Good.sec_inner (hf : Good b f) (hg : Good b g) (t : ℝ) :
    ⟪hf.sec t,hg.sec t⟫ = ∫ x in simplex n, f (point t x)*g (point t x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.sec_ae t,hg.sec_ae t] with x hx hy
  simp only [Real.inner_apply,hx,hy]

theorem pair_radius (hf : Good b f) (hg : Good b g) :
    pair f g = ∫ t in Ioi (0:ℝ), t^n * ⟪hf.sec t,hg.sec t⟫ := by
  simp_rw [hf.sec_inner hg]
  exact (hf.mul hg).by_radius

lemma pair_radius_int (hf : Good b f) (hg : Good b g) :
    IntegrableOn (fun t => t^n * ⟪hf.sec t,hg.sec t⟫) (Ioi (0:ℝ)) volume := by
  let F : Space n → ℝ := fun p => (f (p.1-∑ j,p.2 j,p.2)) * g (p.1-∑ j,p.2 j,p.2)
  have hj : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod];exact (hf.mul hg).shift.int
  refine hj.integral_prod_left.integrableOn.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [hf.sec_inner hg,scale_integral ht,← integral_indicator (simplex_measurableSet _)]
  congr 2;ext x
  by_cases hx : x ∈ simplex n
  · rw [indicator_of_mem hx];rfl
  · rw [indicator_of_notMem hx];exact (hf.mul hg).off ht hx

lemma Good.R_sec (hf : Good b f) (t : ℝ) : hf.R.sec t = t • hf.sec t := by
  apply Lp.ext
  filter_upwards [hf.R.sec_ae t,Lp.coeFn_smul t (hf.sec t),hf.sec_ae t] with x h₁ h₂ h₃
  rw [h₁,h₂,Pi.smul_apply,h₃,Fock.R,rad_point,smul_eq_mul]

end
end MaynardTaoAnalytic.Fock
