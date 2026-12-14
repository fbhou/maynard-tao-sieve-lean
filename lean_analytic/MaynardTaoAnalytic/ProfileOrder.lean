module

public import MaynardTaoAnalytic.PlaneProfile

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Finite-difference estimates for the planar marginal, obtained
directly from the section equation. No differentiation is needed. -/
open Set Relative
variable {a x t : ℝ} {ψ : ℝ → ℝ}

lemma complement_mem (hx : x ∈ I) : 1-x ∈ I :=
  ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩

lemma Profile.area (hp : Profile a ψ) : (∫ t in I,ψ t) = a := by
  have h := hp.equation 0 ⟨le_rfl,zero_le_one⟩
  rw [hp.norm,add_zero,mul_one,sub_zero] at h
  exact h.symm

lemma Profile.diff (hp : Profile a ψ) (hx : x ∈ I) (ht : t ∈ I) (h : t ≤ x) :
    (a+t)*ψ t - (a+x)*ψ x = ∫ y in Icc (1-x) (1-t),ψ y := by
  rw [hp.equation t ht,hp.equation x hx,hp.toBFn.join (sub_nonneg.mpr hx.2)
    (sub_le_sub_left h 1),add_sub_cancel_left]

lemma Profile.decr (hp : Profile a ψ) (ha : 0 < a) : AntitoneOn ψ I := by
  intro t ht x hx h
  have he := hp.diff hx ht h
  apply le_of_mul_le_mul_left _ (show 0 < a+t from add_pos_of_pos_of_nonneg ha ht.1)
  linarith [mul_le_mul_of_nonneg_right h (hp.nonneg x),
    integral_nonneg (f:=ψ) (μ:=volume.restrict (Icc (1-x) (1-t))) hp.nonneg]

lemma Profile.at_most (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) : ψ x ≤ 1 :=
  (hp.decr ha ⟨le_rfl,zero_le_one⟩ hx hx.1).trans_eq hp.norm

lemma Profile.segment (hp : Profile a ψ) (ha : 0 < a)
    (hx : x ∈ I) (ht : t ∈ I) (h : t ≤ x) :
    (x-t)*ψ x ≤ (∫ y in Icc t x,ψ y) ∧ (∫ y in Icc t x,ψ y) ≤ (x-t)*ψ t := by
  have hb (y : ℝ) (hy : y ∈ Icc t x) : y ∈ I := ⟨ht.1.trans hy.1,hy.2.trans hx.2⟩
  have h₁ := setIntegral_mono_on (integrableOn_const (C:=ψ x) isCompact_Icc.measure_lt_top.ne)
    (hp.toBFn.intervalInt t x) measurableSet_Icc (fun y hy => hp.decr ha (hb y hy) hx hy.2)
  have h₂ := setIntegral_mono_on (hp.toBFn.intervalInt t x)
    (integrableOn_const (C:=ψ t) isCompact_Icc.measure_lt_top.ne)
    measurableSet_Icc (fun y hy => hp.decr ha ht (hb y hy) hy.1)
  rw [setIntegral_const,Measure.real,Real.volume_Icc,smul_eq_mul,ENNReal.toReal_ofReal
    (sub_nonneg.mpr h)] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma Profile.chords (hp : Profile a ψ) (ha : 0 < a)
    (hx : x ∈ I) (ht : t ∈ I) (h : t ≤ x) :
    (x-t)*ψ (1-t) ≤ (a+t)*ψ t-(a+x)*ψ x ∧
      (a+t)*ψ t-(a+x)*ψ x ≤ (x-t)*ψ (1-x) := by
  have hs := hp.segment ha (complement_mem ht) (complement_mem hx) (sub_le_sub_left h _)
  rw [hp.diff hx ht h]
  rwa [show 1-t-(1-x) = x-t by ring] at hs

lemma Profile.size_bounds (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    x ≤ (a+x)*(1-ψ x) ∧ (a+x)*(1-ψ x) ≤ (1+a)*x := by
  have h₁ := hp.chords ha hx (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩) hx.1
  rw [hp.norm] at h₁
  have h₂ := (hp.segment ha (complement_mem hx) ⟨le_rfl,zero_le_one⟩ (sub_nonneg.mpr hx.2)).1
  rw [← hp.equation x hx] at h₂
  constructor
  · nlinarith [hp.nonneg (1-(0:ℝ)),hx.1]
  linarith [mul_le_mul_of_nonneg_left h₂ hx.1,
    mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr hx.2)]

lemma Profile.reflected (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    x*ψ x ≤ (a+1-x)*ψ (1-x) ∧ (a+1-x)*ψ (1-x) ≤ x := by
  have hs := hp.segment ha hx ⟨le_rfl,zero_le_one⟩ hx.1
  have he := hp.equation (1-x) (complement_mem hx)
  rw [sub_sub_cancel] at he
  rw [hp.norm] at hs
  constructor <;> linarith

lemma Profile.half (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2)
    (hx : x ∈ I) (ht : x ≤ 1/2) :
    1+a ≤ 3*(ψ x+ψ (1-x)) ∧ ψ x+ψ (1-x) ≤ 1 := by
  have h₀ : 0 < a := by linarith
  have hc := (hp.chords h₀ hx (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩) hx.1).2
  rw [hp.norm] at hc
  obtain ⟨hl,hu⟩ := hp.reflected h₀ hx
  constructor
  · have h₁ : a*(1+a) ≤ (a*(1+a)+x)*(ψ x+ψ (1-x)) := by
      linarith [mul_le_mul_of_nonneg_left hc (by linarith : 0 ≤ 1+a),
        mul_le_mul_of_nonneg_left hl h₀.le]
    have h₂ : a*(1+a)+x ≤ 3*a := by nlinarith
    apply le_of_mul_le_mul_left _ h₀
    linarith [mul_le_mul_of_nonneg_right h₂ (add_nonneg (hp.nonneg x) (hp.nonneg (1-x)))]
  · apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg h₀ hx.1)
    linarith [(hp.size_bounds h₀ hx).1,
      mul_le_mul_of_nonneg_right ht (hp.nonneg (1-x))]

theorem Profile.mirror (hp : Profile a ψ) (ha : 1/3 ≤ a) (ha' : a ≤ 1/2) (hx : x ∈ I) :
    1+a ≤ 3*(ψ x+ψ (1-x)) ∧ ψ x+ψ (1-x) ≤ 1 := by
  rcases le_total x (1/2) with h|h
  · exact hp.half ha ha' hx h
  have h' := hp.half ha ha' (complement_mem hx) (by linarith)
  rwa [sub_sub_cancel,add_comm (ψ _)] at h'

end
end MaynardTaoAnalytic.Low

