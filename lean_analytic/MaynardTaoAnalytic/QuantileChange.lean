module

public import MaynardTaoAnalytic.QuantileCovariance

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Replacing any one coordinate quantile by an independent uniform
costs at most twice the error of testing against the factorized density. -/
open Set Topology
variable {b : ℝ} {n : ℕ}

lemma quantile_change (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ x, shape b x ^ 2 * g (quantile b x)) = ∫ t in Icc (0:ℝ) 1, g t := by
  have he : quantile b '' Ici 0 = Ico (0:ℝ) 1 := by
    ext t;constructor
    · rintro ⟨x,hx,rfl⟩
      change 0 ≤ x at hx
      rw [quantile_formula hb.le hx]
      exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩
    · intro h
      obtain ⟨ht,ht'⟩ := h
      have hp := sub_pos.mpr ht'
      refine ⟨t/(b*(1-t)),by exact show 0 ≤ t/(b*(1-t)) by positivity,?_⟩
      rw [quantile_formula hb.le (by positivity)]
      field_simp;ring
  have hinj : InjOn (quantile b) (Ici 0) := by
    intro x hx y hy h
    unfold quantile at h
    have h₁ := inv_injective (sub_right_injective h)
    exact mul_left_cancel₀ hb.ne' (add_left_cancel h₁)
  rw [integral_Icc_eq_integral_Ico,← he,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ici (fun x hx => (shape_deriv hb x hx).hasDerivWithinAt) hinj,
    ← integral_indicator measurableSet_Ici]
  congr 1;ext x
  by_cases hx : x ∈ Ici (0:ℝ)
  · rw [indicator_of_mem hx,abs_of_nonneg (sq_nonneg _),smul_eq_mul]
  · rw [indicator_of_notMem hx,shape,indicator_of_notMem hx];simp

def zeroMeanAt (H : Vec (n+2) → ℝ) (i : Fin (n+2)) :=
  ∀ y : Vec (n+1), (∫ t, (shape (scale n) t)^2 * H (i.insertNth t y)) = 0

lemma factor_zero_integrable {f : L2Simplex (n+2)} (i : Fin (n+2))
    (hf : Integrable (fun x => (factorized f i x)^2) volume)
    {H : Vec (n+2) → ℝ} (hm : Measurable H) (hb : ∀ x, |H x| ≤ 1)
    (he : zeroMeanAt H i) :
    (∫ x, (factorized f i x)^2 * H x) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  let F (x : Vec (n+2)) := (factorized f i x)^2 * H x
  have hI : Integrable (fun p : ℝ × Vec (n+1) => F (e.symm p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr
      (integrable_test hf hm hb)
  change (∫ x,F x) = 0
  rw [← hmp.integral_comp' (g:=F),Measure.volume_eq_prod,integral_prod_symm _ hI]
  have hz (y : Vec (n+1)) : (∫ t, F (e.symm (t,y))) = 0 := by
    let B := (√(((n+2:ℕ):ℝ)/Mk_val (n+2)) * T_op i f y)^2
    have hval (t : ℝ) : F (e.symm (t,y)) = B * ((shape (scale n) t)^2*H (i.insertNth t y)) := by
      change F (i.insertNth t y) = _
      simp only [F,B,scale,factorized,productTrial,A_raw,Fin.insertNth_apply_same,
        Fin.insertNth_apply_succAbove]
      ring
    simp_rw [hval,integral_const_mul,he y,mul_zero]
  change (∫ y, ∫ t, F (e.symm (t,y))) = 0
  simp_rw [hz,integral_zero]

lemma factor_zero {f : L2Simplex (n+2)} (hf : Maximizing f) (i : Fin (n+2))
    {H : Vec (n+2) → ℝ} (hm : Measurable H) (hb : ∀ x, |H x| ≤ 1)
    (he : zeroMeanAt H i) :
    (∫ x, (factorized f i x)^2 * H x) = 0 :=
  factor_zero_integrable i (factor_norm hf i).1 hm hb he

lemma coordinate_test {f : L2Simplex (n+2)} (hf : Maximizing f) (i : Fin (n+2))
    {H : Vec (n+2) → ℝ} (hm : Measurable H) (hh : ∀ x, |H x| ≤ 1)
    (he : zeroMeanAt H i) {β : ℝ} (hβ : 0 < β) :
    |∫ x, (onSimplex (n+2) f x)^2 * H x| ≤ (productLoss n + 4*β^2)/(2*β) := by
  have hn : ∀ x, |(-H) x| ≤ 1 := fun x => by simpa using hh x
  have hne : zeroMeanAt (-H) i := by
    intro y
    simp only [Pi.neg_apply,mul_neg,integral_neg,he y,neg_zero]
  have h₁ := top_test hf i hβ hm hh
  have h₂ := top_test hf i hβ hm.neg hn
  rw [factor_zero hf i hm hh he,sub_zero] at h₁
  rw [factor_zero hf i hm.neg hn hne,sub_zero] at h₂
  simp only [Pi.neg_apply,mul_neg,integral_neg] at h₂
  rw [le_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < 2*β),← abs_mul,abs_le]
  constructor <;> linarith

end
end MaynardTaoAnalytic.Fock
