module

public import MaynardTaoAnalytic.PlaneTensor

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The explicit derivative of the normalized planar marginal.
Use an antiderivative of a continuous extension at both endpoints. -/
open Set Relative Topology

variable {ψ : ℝ → ℝ} {a x : ℝ}

lemma Profile.continuous_I (hp : Profile a ψ) (ha : 0 < a) :
    ContinuousOn ψ I := by
  have h : ContinuousOn (fun x => ∫ t in Icc (0:ℝ) x,ψ t) I :=
    intervalIntegral.continuousOn_primitive_Icc (hp.toBFn.intervalInt _ _)
  have hg : ContinuousOn (fun x => (∫ t in Icc (0:ℝ) (1-x),ψ t)/(a+x)) I :=
    (h.comp (continuous_const.sub continuous_id).continuousOn (fun _ hx => complement_mem hx)).div
      (continuous_const.add continuous_id).continuousOn
      (fun _ hx => (add_pos_of_pos_of_nonneg ha hx.1).ne')
  exact hg.congr fun x hx => by
    dsimp only
    rw [← hp.equation x hx,mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg ha hx.1).ne']

def primitive01 (ψ : ℝ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x,ψ (clamp01 t)
def smoothPlane (a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) := primitive01 ψ (1-x)/(a+x)

lemma prim_eq (ψ : ℝ → ℝ) (hx : x ∈ I) :
    primitive01 ψ x = ∫ t in Icc (0:ℝ) x,ψ t := by
  rw [primitive01,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hx.1] at ht
  exact congrArg ψ (clamp01_eq_self ⟨ht.1,ht.2.trans hx.2⟩)

lemma Profile.primitive (hp : Profile a ψ) (hx : x ∈ I) :
    primitive01 ψ x = (a+1-x)*ψ (1-x) := by
  rw [prim_eq _ hx]
  have he := hp.equation (1-x) (complement_mem hx)
  rw [sub_sub_cancel] at he
  linarith

lemma Profile.value (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    smoothPlane a ψ x=ψ x := by
  rw [smoothPlane,prim_eq _ (complement_mem hx),← hp.equation x hx,
    mul_div_cancel_left₀ _ (add_pos_of_pos_of_nonneg ha hx.1).ne']

lemma Profile.prim_deriv (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    HasDerivAt (primitive01 ψ) (ψ x) x := by
  have hh : Continuous (fun t => ψ (clamp01 t)) :=
    (hp.continuous_I ha).comp_continuous clamp01_continuous clamp01_mem_Icc
  have hv := intervalIntegral.integral_hasDerivAt_right
    (hh.intervalIntegrable 0 x) (hh.stronglyMeasurableAtFilter volume (𝓝 x)) hh.continuousAt
  rw [clamp01_eq_self hx] at hv
  exact hv

lemma Profile.reflected_deriv (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    HasDerivAt (fun t => primitive01 ψ (1-t)) (-ψ (1-x)) x := by
  have hh := (hp.prim_deriv ha (complement_mem hx)).comp x (hasDerivAt_const_sub_id 1 x)
  rw [mul_neg_one] at hh
  exact hh

lemma Profile.conservation (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    (a+x)*(a+1-x)*(ψ x+ψ (1-x))=a*(a+1) := by
  have h₁ (t : ℝ) (ht : t ∈ I) : HasDerivAt (primitive01 ψ)
      (primitive01 ψ (1-t)/(a+t)) t := by
    rw [← smoothPlane,hp.value ha ht]
    exact hp.prim_deriv ha ht
  have h₂ (t : ℝ) (ht : t ∈ I) : HasDerivAt (fun x => primitive01 ψ (1-x))
      (-primitive01 ψ t/(a+1-t)) t := by
    rw [hp.primitive ht,neg_div,mul_div_cancel_left₀ _ (by linarith [ht.2] : a+1-t≠0)]
    exact hp.reflected_deriv ha ht
  obtain ⟨c,hc⟩ := two_dim_ode_first_integral ha (by linarith : 1 < a+1)
    (q:=fun x => primitive01 ψ (1-x)) h₁ h₂
  have he := hc 0 ⟨le_rfl,zero_le_one⟩
  have hz : primitive01 ψ 0 = 0 := by simp [primitive01]
  rw [sub_zero,sub_zero,prim_eq _ ⟨zero_le_one,le_rfl⟩,hz,mul_zero,add_zero] at he
  have h₀ : (∫ t in Icc (0:ℝ) 1,ψ t) = a := hp.area
  rw [h₀] at he
  have hg := hc x hx
  rw [prim_eq _ (complement_mem hx),← hp.equation x hx,hp.primitive hx] at hg
  linarith only [hg,he]

lemma Profile.derivative (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    HasDerivAt (smoothPlane a ψ) (-(ψ x+ψ (1-x))/(a+x)) x := by
  have hd := (add_pos_of_pos_of_nonneg ha hx.1).ne'
  have h := (hp.reflected_deriv ha hx).fun_div (hasDerivAt_const_add_id a x) hd
  rw [prim_eq _ (complement_mem hx),← hp.equation x hx] at h
  unfold smoothPlane
  convert h using 1
  field_simp;ring

end
end MaynardTaoAnalytic.Low

