module

public import MaynardTaoAnalytic.PlaneDerivative

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact squared mass of the planar profile, obtained from the
derivative of a weighted square and reflection in the midpoint. -/
open Set Relative
variable {a x : ℝ} {ψ : ℝ → ℝ}

def balance (a : ℝ) (ψ : ℝ → ℝ) (x : ℝ) :=
  (2*x-1)*(a+x)*smoothPlane a ψ x^2

lemma Profile.end_right (hp : Profile a ψ) (ha : 0 < a) : ψ 1=0 := by
  have h := hp.equation 1 ⟨zero_le_one,le_rfl⟩
  simp only [sub_self,Icc_self] at h
  have he : (∫ t in ({0} : Set ℝ),ψ t) = 0 := by simp
  rw [he] at h
  exact (mul_eq_zero.mp h).resolve_left (by linarith)

lemma Profile.balance_deriv (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    HasDerivAt (balance a ψ) ((2*a+1)*ψ x^2-2*(2*x-1)*ψ x*ψ (1-x)) x := by
  have he := ((((hasDerivAt_id' x).const_mul 2).sub_const 1).fun_mul
    (hasDerivAt_const_add_id a x)).fun_mul ((hp.derivative ha hx).pow 2)
  unfold balance
  convert he using 1
  simp only [Pi.pow_apply,hp.value ha hx]
  have hh := (add_pos_of_pos_of_nonneg ha hx.1).ne'
  field_simp;ring

lemma Profile.balanced (hp : Profile a ψ) (ha : 0 < a) (hx : x ∈ I) :
    HasDerivAt (fun t => balance a ψ t-balance a ψ (1-t))
      ((2*a+1)*(ψ x^2+ψ (1-x)^2)) x := by
  have hh := (hp.balance_deriv ha (complement_mem hx)).comp x (hasDerivAt_const_sub_id 1 x)
  have hv := (hp.balance_deriv ha hx).fun_sub hh
  rw [sub_sub_cancel] at hv
  convert hv using 1
  · rfl
  ring

theorem Profile.mass_exact (hp : Profile a ψ) (ha : 0 < a) :
    (1+2*a)*size ψ = a := by
  have h₁ := hp.toBFn.sq.intervalInt 0 1
  have h₂ := (hp.toBFn.comp (u:=fun x => 1-x) (by fun_prop)).sq.intervalInt 0 1
  have h₃ : IntervalIntegrable (fun x => (2*a+1)*(ψ x^2+ψ (1-x)^2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((h₁.add h₂).const_mul _)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => balance a ψ t-balance a ψ (1-t))
    (f':=fun t => (2*a+1)*(ψ t^2+ψ (1-t)^2))
    (fun x hx => hp.balanced ha (by rwa [uIcc_of_le zero_le_one] at hx)) h₃
  have he : (∫ x in Icc (0:ℝ) 1,ψ (1-x)^2) = size ψ := by
    unfold size total1 I
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun y => ψ y^2) 1,sub_self,sub_zero,
      intervalIntegral.integral_of_le zero_le_one,integral_Icc_eq_integral_Ioc]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc,integral_add h₁ h₂,he,sub_self,sub_zero] at hh
  have h₄ : (∫ x in Icc (0:ℝ) 1,ψ x^2) = size ψ := rfl
  rw [h₄,balance,balance,hp.value ha ⟨zero_le_one,le_rfl⟩,hp.value ha ⟨le_rfl,zero_le_one⟩,
    hp.end_right ha,hp.norm] at hh
  linarith only [hh]

end
end MaynardTaoAnalytic.Low

