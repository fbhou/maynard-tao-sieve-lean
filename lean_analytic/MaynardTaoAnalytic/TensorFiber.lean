module

public import MaynardTaoAnalytic.TensorCharge

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! One-dimensional estimates on a fiber of a symmetric marginal.
The original and exponentially tilted marginal have the same support. -/
open Set Relative

namespace Data
variable (s : Data) {n : ℕ} {F : Vec (n+1) → ℝ}
    {y : Vec n} {e : ℝ → ℝ}

lemma test_shift (hF : Fit 1 F) (i : Fin (n+1)) (hy : y ∈ unitCube n) :
    lineTest (remLen y) s.ψ (along i F y) =
      exp (s.σ*totalX y/2)*ip s.V0 (along i (s.tilt F) y) := by
  rw [lineTest,← along_int hF i hy (g:=fun t => s.ψ t*along i F y t)
    (fun t h => by rw [h,mul_zero]),ip,total1,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc (fun t ht => ?_)
  simp only [along,V0,indicator_of_mem (show t ∈ I from ht),tilt,sum_insert]
  have he : exp (s.σ*totalX y/2)*exp (s.σ*t/2)*exp (-(s.σ*(t+totalX y))/2) = 1 := by
    rw [← exp_add,← exp_add,show s.σ*totalX y/2+s.σ*t/2+ -(s.σ*(t+totalX y))/2 = 0 by ring,exp_zero]
  linear_combination -s.ψ t * F (i.insertNth t y) * he

lemma shift_identity (hF : Fit 1 F) (i : Fin (n+1)) (hy : y ∈ unitCube n) :
    (lineTest (remLen y) s.ψ (along i F y))^2/(s.m*exp (-(s.σ*remLen y))) =
      exp s.σ/s.m * (ip s.V0 (along i (s.tilt F) y))^2 := by
  rw [s.test_shift hF i hy,mul_pow,sq (exp _),← exp_add,exp_neg]
  have he : exp (s.σ*totalX y/2+s.σ*totalX y/2)*exp (s.σ*remLen y) = exp s.σ := by
    rw [← exp_add];congr 1;unfold totalX remLen;ring
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  conv_rhs => lhs; lhs;rw [← he]
  ring_nf

lemma cost_fiber (hF : Fit 1 F) (i : Fin (n+1)) (hy : y ∈ unitCube n) :
    (∫ t in I,s.costAt i F (i.insertNth t y)) =
      s.T*(weighted s.W0 (along i (s.tilt F) y) +
        s.rate (remLen y)*lineMoment (remLen y) (along i F y)) := by
  have hg := slice_bdd (s.tilt_fit hF).toBFn i y
  have hf := slice_bdd hF.toBFn i y
  have h₁ := bracket_m s.W0_bdd hg hg
  have h₂ := (int_x hf.sq).integrable.const_mul (s.rate (remLen y))
  rw [lineMoment,← along_int hF i hy (g:=fun t => t*along i F y t ^ 2)
    (fun t h => by simp [h]),weighted,bracket,total1,← integral_const_mul]
  unfold along
  rw [← integral_add h₁ h₂,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  simp only [costAt,W0,indicator_of_mem (show t ∈ I from ht),
    Fin.insertNth_apply_same,rem_insert,sub_add_cancel]
  ring

variable {s}
def Directed (s : Data) (e : ℝ → ℝ) :=
  ∀ f,BFn f → exp s.σ/s.m * (ip s.V0 f)^2 ≤
    (s.T*s.A/s.p)*(ip e f)^2 + s.T*weighted s.W0 f

lemma Valid.fiber (h : Valid s) (hF : Fit 1 F) (i : Fin (n+1))
    (he : Directed s e) (hy : y ∈ unitCube n) :
    gain (remLen y) (along i F y) ≤
      (s.T*s.A/s.p)*(ip e (along i (s.tilt F) y))^2 + ∫ t in I,s.costAt i F (i.insertNth t y) := by
  rw [s.cost_fiber hF i hy]
  have h₁ := he _ (slice_bdd (s.tilt_fit hF).toBFn i y)
  change exp s.σ/s.m*(ip s.V0 (along i (s.tilt F) y))^2 ≤
    (s.T*s.A/s.p)*(ip e (along i (s.tilt F) y))^2+s.T*weighted s.W0 (along i (s.tilt F) y) at h₁
  rcases le_or_gt 0 (remLen y) with hL|hL
  · have ht : remLen y ∈ I := ⟨hL,sub_le_self _ (totalX_pos hy)⟩
    have h₂ := line_comparison (show BFn (along i F y) from slice_bdd hF.toBFn i y)
      hL (h.first _ ht)
    rw [s.shift_identity hF i hy] at h₂
    unfold d at h₂;unfold rate;linarith only [h₁,h₂]
  have hp : 0 ≤ exp s.σ/s.m*(ip s.V0 (along i (s.tilt F) y))^2 :=
    mul_nonneg (div_nonneg (exp_pos _).le h.pos.le) (sq_nonneg _)
  simp only [gain,lineMoment,Icc_eq_empty_of_lt hL,setIntegral_empty,mul_zero,add_zero]
  exact hp.trans h₁

lemma Valid.coordinate (h : Valid s) (hF : Fit 1 F) (i : Fin (n+1))
    (he : Directed s e) (hb : BFn e) :
    (∫ x,interaction i F x) ≤ (s.T*s.A/s.p)*cube (fun x => coefficient e i (s.tilt F) x ^ 2)
      + cube (s.costAt i F) := by
  have hf := (coeff_bdd hb i (s.tilt_fit hF).toBFn).sq
  have hg := (BFn.const (s.T*s.A/s.p)).mul hf
  have hc := s.cost_bdd hF i
  rw [cube_interaction hF,← cube_scal,← cube_add hg hc]
  refine cubewise (interaction_bdd hF i) (hg.add hc) i (fun y hy => ?_)
  rw [interaction_along hF i hy,integral_add (slice_bdd hg i y |>.intervalInt 0 1)
    (slice_bdd hc i y |>.intervalInt 0 1)]
  simp only [coeff_along,setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,one_mul]
  exact h.fiber hF i he hy

end Data

end
end MaynardTaoAnalytic.Low

