module

public import MaynardTaoAnalytic.DecayIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Low.Decay
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pass the decay factor through each simplex section. -/
open Set Relative
variable {n : ℕ} {σ p : ℝ} {F : Vec (n+1) → ℝ} {φ e ψ : ℝ → ℝ}

def tilt {n : ℕ} (σ : ℝ) (F : Vec n → ℝ) (x : Vec n) :=
  exp (-(σ*totalX x)/2)*F x

lemma fit_tilt (σ : ℝ) (hf : Fit 1 F) : Fit 1 (tilt σ F) :=
  times_fit hf (by unfold totalX;fun_prop)

lemma test_scale (σ : ℝ) (φ : ℝ → ℝ) (hf : Fit 1 F) (i : Fin (n+1))
    {y : Vec n} (hy : y ∈ unitCube n) :
    exp (-(σ*(1-remLen y)))*(lineTest (remLen y) φ (along i F y))^2 =
      ip (V σ φ) (along i (tilt σ F) y)^2 := by
  have he : lineTest (remLen y) φ (along i F y) =
      exp (σ*totalX y/2)*ip (V σ φ) (along i (tilt σ F) y) := by
    rw [lineTest,← along_int hf i hy (g:=fun t => φ t*along i F y t)
      (fun t h => by rw [h,mul_zero]),ip,total1,← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    simp only [along,V,indicator_of_mem (show t ∈ I from ht),tilt,sum_insert]
    have hh : exp (σ*totalX y/2)*exp (σ*t/2)*exp (-(σ*(t+totalX y))/2) = 1 := by
      rw [← exp_add,← exp_add,show σ*totalX y/2+σ*t/2+ -(σ*(t+totalX y))/2=0 by ring,exp_zero]
    linear_combination -φ t * F (i.insertNth t y) * hh
  rw [he,mul_pow,sq (exp (σ*totalX y/2)),← exp_add,← mul_assoc,← exp_add,
    show 1-remLen y=totalX y by unfold remLen totalX;ring,
    show -(σ*totalX y)+(σ*totalX y/2+σ*totalX y/2)=0 by ring,exp_zero,one_mul]

lemma coordinate (hp : Profile plane ψ) (hs : σ ≤ log (1+2*plane))
    (hf : Fit 1 F) (i : Fin (n+1)) :
    (∫ x,interaction i F x) ≤ plane * cube
      (fun x => coefficient (V σ (normalized ψ)) i (tilt σ F) x ^ 2) := by
  have h₀ := (coeff_bdd (v_bdd σ (normalized_bdd hp.toBFn)) i (fit_tilt σ hf).toBFn).sq
  rw [cube_interaction hf,← cube_scal]
  refine cubewise (interaction_bdd hf i) ((BFn.const _).mul h₀) i fun y hy => ?_
  simp only [interaction_along hf i hy,coeff_along,setIntegral_const,Measure.real,I,
    Real.volume_Icc,sub_zero,ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,one_mul]
  rcases le_or_gt 0 (remLen y) with h|h
  · have ht : remLen y ∈ I := ⟨h,sub_le_self _ (totalX_pos hy)⟩
    have hv := hp.exponential_line (g:=along i F y) (slice_bdd hf.toBFn i y) ht hs
    rw [mul_assoc,test_scale σ _ hf i hy] at hv
    exact hv
  have hi := plane_pos
  simp only [gain,Icc_eq_empty_of_lt h,setIntegral_empty]
  positivity

def cash {n : ℕ} (σ : ℝ) (i : Fin n) (G : Vec n → ℝ) (x : Vec n) :=
  W σ (x i)*G x^2

lemma cash_bdd (σ : ℝ) (hf : BFn F) (i : Fin (n+1)) :
    BFn (cash σ i F) := ((w_bdd σ).comp (measurable_pi_apply i)).mul hf.sq

lemma controlled (hf : BFn F) (hφ : BFn φ) (he : BFn e) (i : Fin (n+1))
    (h : ∀ f,BFn f → ip (V σ φ) f^2 ≤ star σ (p-1) φ*
      (ip e f^2+p*weighted (W σ) f)) :
    cube (fun x => coefficient (V σ φ) i F x ^ 2) ≤
    star σ (p-1) φ * (cube (fun x => coefficient e i F x ^ 2)+p*cube (cash σ i F)) := by
  have h₁ := (coeff_bdd (v_bdd σ hφ) i hf).sq
  have h₂ := (coeff_bdd he i hf).sq
  have h₃ := (BFn.const p).mul (cash_bdd σ hf i)
  rw [← cube_scal,← cube_add h₂ h₃,← cube_scal]
  refine cubewise h₁ ((BFn.const _).mul (h₂.add h₃)) i fun y _ => ?_
  rw [integral_const_mul,integral_add (slice_bdd h₂ i y |>.intervalInt 0 1)
    (slice_bdd h₃ i y |>.intervalInt 0 1)]
  simp only [coeff_along,setIntegral_const,Measure.real,Real.volume_Icc,sub_zero,
    ENNReal.toReal_ofReal zero_le_one,smul_eq_mul,one_mul,cash,Fin.insertNth_apply_same,integral_const_mul]
  simpa only [weighted,bracket,total1,along,sq] using h (along i F y) (slice_bdd hf i y)

end
end MaynardTaoAnalytic.Low.Decay

