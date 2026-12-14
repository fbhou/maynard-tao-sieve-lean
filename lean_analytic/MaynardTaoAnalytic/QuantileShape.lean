module

public import MaynardTaoAnalytic.SectionLimit

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A normalized product with the exact half-line profile in the
quantile coordinates of Paper IV. -/
open Set Topology
variable {n : ℕ} {N T b : ℝ}

def quantile (b t : ℝ) := 1-(1+b*t)⁻¹
def shape (b : ℝ) := (Ici (0:ℝ)).indicator (fun t => √b/(1+b*t))

lemma quantile_formula (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    quantile b t = b*t/(1+b*t) := by
  unfold quantile;field_simp;ring

lemma shape_deriv (hb : 0 < b) (t : ℝ) (ht : t ∈ Ici (0:ℝ)) :
    HasDerivAt (quantile b) (shape b t ^ 2) t := by
  have ht0 : 0 ≤ t := ht
  have hp : 0 < 1+b*t := by positivity
  rw [shape,indicator_of_mem ht,div_pow,Real.sq_sqrt hb.le]
  convert (((hasDerivAt_id' t).const_mul b).const_add 1).inv hp.ne' |>.const_sub 1 using 1
  · rfl
  · simp;ring

theorem shape_norm (hb : 0 < b) : Integrable (fun x => shape b x ^ 2) volume ∧
    (∫ x, shape b x ^ 2) = 1 := by
  have ht : Tendsto (quantile b) atTop (𝓝 1) := by
    have h := (tendsto_atTop_add_const_left _ (1:ℝ)
      (tendsto_id.const_mul_atTop hb)).inv_tendsto_atTop
    unfold quantile
    simpa only [sub_zero,Pi.inv_apply,id_eq] using h.const_sub 1
  have he : (fun x => shape b x ^ 2) = (Ici (0:ℝ)).indicator (fun x => shape b x ^ 2) := by
    ext x;by_cases hx : x ∈ Ici (0:ℝ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx,shape,indicator_of_notMem hx];ring
  constructor
  · rw [he]
    rw [integrable_indicator_iff measurableSet_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
    exact integrableOn_Ioi_deriv_of_nonneg' (shape_deriv hb) (fun _ _ => sq_nonneg _) ht
  · rw [he,integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_Ioi_of_hasDerivAt_of_nonneg' (shape_deriv hb) (fun _ _ => sq_nonneg _) ht]
    simp [quantile]

def productTrial (N T : ℝ) (i : Fin (n+1)) (f : L2Simplex (n+1)) (x : Vec (n+1)) :=
  shape (N*T) (x i) * (√(N/T)*A_raw i f x)

lemma product_sq (i : Fin (n+1)) (f : L2Simplex (n+1)) (hN : 0 < N) (hT : 0 < T)
    (hJ : J_func i f = T/N) : Integrable (fun x => productTrial N T i f x ^ 2) volume ∧
    (∫ x, productTrial N T i f x ^ 2) = 1 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  have he : (fun p : ℝ × Vec n => productTrial N T i f (e.symm p)^2) =
      fun p => (shape (N*T) p.1)^2 * (N/T * T_op i f p.2 ^ 2) := by
    ext p
    change (productTrial N T i f (i.insertNth p.1 p.2))^2 = _
    simp only [productTrial,A_raw,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,
      mul_pow,Real.sq_sqrt (by positivity : 0 ≤ N/T)]
  have hn := shape_norm (mul_pos hN hT)
  constructor
  · refine (hmp.integrable_comp_emb e.symm.measurableEmbedding).mp ?_
    change Integrable (fun p : ℝ × Vec n => productTrial N T i f (e.symm p)^2) volume
    rw [he,Measure.volume_eq_prod]
    exact hn.1.mul_prod ((T_op_sq_integrable i f).const_mul _)
  · rw [← hmp.integral_comp' (g := fun x => productTrial N T i f x ^ 2),Measure.volume_eq_prod]
    change (∫ p : ℝ × Vec n, productTrial N T i f (e.symm p)^2 ∂volume.prod volume) = _
    rw [he,integral_prod_mul (fun t => shape (N*T) t ^ 2) (fun y => N/T * T_op i f y ^ 2),
      hn.2,one_mul,integral_const_mul]
    change N/T * J_func i f = 1
    rw [hJ];field_simp

lemma product_on (hN : 0 < N) (hT : 0 < T) (i : Fin (n+1)) (f : L2Simplex (n+1)) :
    productTrial N T i f =ᵐ[μSimplex (n+1)]
      fun x => N * A_op i f x / (1+N*T*x i) := by
  filter_upwards [A_op_ae_eq i f,ae_restrict_mem (simplex_measurableSet _)] with x h hx
  rw [productTrial,shape,indicator_of_mem (show x i ∈ Ici (0:ℝ) from hx.1 i),h]
  have he : √(N*T)*√(N/T) = N := by
    rw [← Real.sqrt_mul (by positivity),show N*T*(N/T) = N^2 by field_simp,Real.sqrt_sq hN.le]
  rw [div_mul_eq_mul_div,← mul_assoc,he]

end
end MaynardTaoAnalytic.Fock
