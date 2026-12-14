module

public import MaynardTaoAnalytic.QuantileIntegral

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Marginal covariance via one replacement by the normalized product. -/
open Set Topology
variable {n : ℕ} {f : L2Simplex (n+2)} {q : ℝ}

lemma top_test (hf : Maximizing f) (i : Fin (n+2)) {β : ℝ} (_hβ : 0 < β)
    {H : Vec (n+2) → ℝ} (hm : Measurable H) (hh : ∀ x, |H x| ≤ 1) :
    2*β*((∫ x, (onSimplex (n+2) f x)^2 * H x) - ∫ x, (factorized f i x)^2 * H x) ≤
      productLoss n + 4*β^2 := by
  let u := onSimplex (n+2) f
  let v := factorized f i
  have h₁ := L2Simplex.integrable_sq_onSimplex f
  have h₂ := (factor_norm hf i).1
  have h₃ := distance_int hf i
  have hs : Integrable (fun x => (u x)^2+(v x)^2) volume := h₁.add h₂
  have hu := integrable_test h₁ hm hh
  have hv := integrable_test h₂ hm hh
  have hd : Integrable (fun x => u x^2*H x-v x^2*H x) volume := hu.sub hv
  have h : 2*β*((∫ x, u x^2 * H x) - ∫ x, v x^2 * H x) ≤
      (∫ x,(u x-v x)^2) + 2*β^2*((∫ x,u x^2)+∫ x,v x^2) := by
    rw [← integral_sub hu hv,← integral_const_mul,← integral_add h₁ h₂,← integral_const_mul,
      ← integral_add h₃ (hs.const_mul _)]
    refine integral_mono (hd.const_mul _) (h₃.add (hs.const_mul _)) fun x => ?_
    change 2*β*(u x^2*H x-v x^2*H x) ≤ (u x-v x)^2 + 2*β^2*(u x^2+v x^2)
    have he : (H x)^2 ≤ 1 := by nlinarith [(abs_le.mp (hh x)).1,(abs_le.mp (hh x)).2]
    linarith [sq_nonneg (u x - v x - β*(u x+v x)*H x),sq_nonneg (β*(u x-v x)),
      mul_le_mul_of_nonneg_left he (sq_nonneg (β*(u x+v x)))]
  have ha : (∫ x,u x^2) = 1 := top_norm hf
  have hb : (∫ x,v x^2) = 1 := (factor_norm hf i).2
  rw [ha,hb] at h
  unfold u v at h
  linarith [maximizing_product hf i]

lemma product_center (f : L2Simplex (n+2)) (i : Fin (n+2)) (hq : q ∈ Icc (0:ℝ) 1)
    (g : Vec (n+1) → ℝ) :
    (∫ x, (factorized f i x)^2 * (centered (scale n) q (x i) *
      g (fun j => x (i.succAbove j)))) = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) i
  have hmp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  let A (t : ℝ) := shape (scale n) t ^ 2 * centered (scale n) q t
  let B (x : Vec (n+1)) := (√(((n+2:ℕ):ℝ)/Mk_val (n+2)) * T_op i f x)^2 * g x
  rw [← hmp.integral_comp',Measure.volume_eq_prod]
  refine Eq.trans (b:=∫ p : ℝ × Vec (n+1), A p.1*B p.2 ∂volume.prod volume) ?_ ?_
  · congr 1;ext p
    have he : e.symm p = i.insertNth (α:=fun _ => ℝ) p.1 p.2 := rfl
    simp only [he,factorized,productTrial,A_raw,A,B,scale,Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove]
    ring
  · rw [integral_prod_mul,show (∫ t,A t) = 0 from centered_zero (scale_pos n) hq,zero_mul]

def covariance (f : L2Simplex (n+2)) (q : ℝ) (i j : Fin (n+2)) :=
  ∫ x, (onSimplex (n+2) f x)^2 * (centered (scale n) q (x i)*centered (scale n) q (x j))

lemma pair_meas (q : ℝ) (i j : Fin (n+2)) :
    Measurable (fun x : Vec (n+2) => centered (scale n) q (x i)*centered (scale n) q (x j)) :=
  ((centered_meas _ _).comp (measurable_pi_apply _)).mul
    ((centered_meas _ _).comp (measurable_pi_apply _))

lemma pair_le_one (hq : q ∈ Icc (0:ℝ) 1) (i j : Fin (n+2)) (x : Vec (n+2)) :
    |centered (scale n) q (x i)*centered (scale n) q (x j)| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (centered_range _ hq _)).trans (centered_range _ hq _)

lemma covariance_bound (hf : Maximizing f) (hq : q ∈ Icc (0:ℝ) 1)
    {β : ℝ} (hβ : 0 < β) (i j : Fin (n+2)) :
    covariance f q i j ≤ (if i = j then 1 else 0) + (productLoss n + 4*β^2)/(2*β) := by
  by_cases h : i = j
  · rw [ite_eq_left h]
    have he : 0 ≤ productLoss n :=
      (integral_nonneg fun _ => sq_nonneg _).trans (maximizing_product hf i)
    refine le_trans (b:=1) ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans (b:=∫ x, (onSimplex (n+2) f x)^2) ?_ (top_norm hf).le
    have hI := L2Simplex.integrable_sq_onSimplex f
    exact integral_mono (integrable_test hI (pair_meas q i j) (pair_le_one hq i j))
      hI fun x => mul_le_of_le_one_right (sq_nonneg _) (le_of_abs_le (pair_le_one hq i j x))
  rw [ite_eq_right h,zero_add,le_div_iff₀ (by positivity),mul_comm]
  have ht := top_test hf i hβ (pair_meas q i j) (pair_le_one hq i j)
  obtain ⟨k,hk⟩ : ∃ k,i.succAbove k = j := by
    revert h;refine i.succAboveCases ?_ ?_ j
    · exact fun h => (h rfl).elim
    · exact fun k _ => ⟨k,rfl⟩
  have he := product_center f i hq (fun y => centered (scale n) q (y k))
  simp only [hk] at he
  rw [he,sub_zero] at ht
  exact ht

end
end MaynardTaoAnalytic.Fock
