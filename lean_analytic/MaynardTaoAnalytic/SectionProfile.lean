module

public import MaynardTaoAnalytic.SectionTest

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Full-space comparison with the rank-one section profile. -/
open Set
variable {n : ℕ} {T m : ℝ} {f : L2Simplex (n+1)}

def coeff (T m : ℝ) := (Icc (0:ℝ) 1).indicator (fun x => (denom T m x)⁻¹)

lemma coeff_sq (hm : 0 ≤ m) (ht : m < T) :
    Integrable (fun x => coeff T m x ^ 2) volume ∧
    (∫ x : ℝ, coeff T m x ^ 2) = (T*(T-m))⁻¹ := by
  have he : (fun x => coeff T m x ^ 2) =
      (Icc (0:ℝ) 1).indicator (fun x => (denom T m x)⁻¹ ^ 2) := by
    ext x;by_cases hx : x ∈ Icc (0:ℝ) 1 <;> simp [coeff,hx]
  rw [he]
  constructor
  · rw [integrable_indicator_iff measurableSet_Icc]
    have h : ContinuousOn (fun x => denom T m x) (Icc 0 1) := by unfold denom;fun_prop
    exact ((h.inv₀ fun x hx => (lt_of_lt_of_le (sub_pos.mpr ht) (denom_lower hm hx.1)).ne').pow 2).integrableOn_Icc
  rw [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_sub_left (fun x => (T-x*m)⁻¹ ^ 2) 1 (a:=0) (b:=1)
  rw [sub_zero,sub_self] at h
  refine h.trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one,← setIntegral_congr_set Ioo_ae_eq_Ioc]
  exact integral_inv_linear_sq hm ht

def profile (T m : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) (x : Vec (n+1)) :=
  coeff T m (x i) * A_raw i f x

lemma profile_sq (i : Fin (n+1)) (f : L2Simplex (n+1)) (hm : 0 ≤ m) (ht : m < T) :
    Integrable (fun x => profile T m i f x ^ 2) volume ∧
    (∫ x, profile T m i f x ^ 2) = (T*(T-m))⁻¹ * J_func i f := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have he : (fun p : ℝ × Vec n => profile T m i f (e.symm p)^2) =
      fun p => coeff T m p.1 ^ 2 * T_op i f p.2 ^ 2 := by
    ext p
    change (profile T m i f (i.insertNth p.1 p.2))^2 = _
    simp only [profile,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,mul_pow]
  constructor
  · refine (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp ?_
    change Integrable (fun p : ℝ × Vec n => profile T m i f (e.symm p)^2) volume
    rw [he,Measure.volume_eq_prod]
    exact (coeff_sq hm ht).1.mul_prod (T_op_sq_integrable i f)
  · rw [← hmp.integral_comp' (g := fun x => profile T m i f x ^ 2),Measure.volume_eq_prod]
    change (∫ p : ℝ × Vec n, profile T m i f (e.symm p)^2 ∂volume.prod volume) = _
    rw [he,integral_prod_mul (fun t => coeff T m t ^ 2) (fun y => T_op i f y ^ 2),(coeff_sq hm ht).2]
    rfl

lemma profile_on (T m : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    profile T m i f =ᵐ[μSimplex (n+1)] fun x => A_op i f x / denom T m (x i) := by
  filter_upwards [A_op_ae_eq i f,ae_restrict_mem (simplex_measurableSet _)] with x h hx
  rw [profile,coeff,indicator_of_mem (simplex_subset_unitCube _ hx i trivial),h,div_eq_mul_inv,mul_comm]

lemma profile_error (i : Fin (n+1)) (f : L2Simplex (n+1)) (hm : 0 ≤ m) (ht : m < T) :
    (∫ x, (onSimplex (n+1) f x - profile T m i f x)^2) =
      ‖f‖^2 + (T*(T-m))⁻¹ * J_func i f -
        2*(∫ x in simplex (n+1), f x * (A_op i f x / denom T m (x i))) := by
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have h₂ := (profile_sq i f hm ht).1
  have hp : Integrable (fun x => onSimplex (n+1) f x * profile T m i f x) volume := by
    have he : (fun x => onSimplex (n+1) f x * profile T m i f x) =
        (simplex (n+1)).indicator (fun x => f x * profile T m i f x) := by
      ext x; by_cases hx : x ∈ simplex (n+1) <;> simp [onSimplex,hx]
    rw [he,integrable_indicator_iff (simplex_measurableSet _)]
    have hm' := (profile_on T m i f).symm
    have hmeas : AEStronglyMeasurable (profile T m i f) (μSimplex (n+1)) := by
      refine AEStronglyMeasurable.congr ?_ hm'
      exact ((Lp.stronglyMeasurable _).measurable.div (by unfold denom;fun_prop)).aestronglyMeasurable
    exact (Lp.memLp f).integrable_mul ((memLp_two_iff_integrable_sq hmeas).mpr h₂.integrableOn)
  have he : (∫ x, onSimplex (n+1) f x * profile T m i f x) =
      ∫ x in simplex (n+1), f x * (A_op i f x / denom T m (x i)) := by
    rw [← integral_indicator (simplex_measurableSet _)]
    apply integral_congr_ae
    filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp (profile_on T m i f)] with x hx
    by_cases h : x ∈ simplex (n+1) <;> simp [onSimplex,h,hx]
  conv_lhs => enter [2,x];rw [show ∀ a b : ℝ, (a-b)^2 = a^2+b^2-2*(a*b) by intros;ring]
  have hi : Integrable (fun x => (onSimplex (n+1) f x)^2 + (profile T m i f x)^2) volume := h₁.add h₂
  rw [integral_sub hi (hp.const_mul 2),integral_add h₁ h₂,integral_const_mul,
    he,(profile_sq i f hm ht).2,← L2Simplex.I_func_eq_norm_sq]
  rfl

end
end MaynardTaoAnalytic.Fock
