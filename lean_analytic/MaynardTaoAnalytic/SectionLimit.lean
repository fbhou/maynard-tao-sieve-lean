module

public import MaynardTaoAnalytic.SectionProfile

public import MaynardTaoAnalytic.PointwiseIncrement

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

open Set Topology
variable {n : ℕ} {T m : ℝ} {f : L2Simplex (n+2)}

lemma correlation_perm (hs : ∀ σ, permL2 σ f = f) (i j : Fin (n+2)) :
    (∫ x in simplex (n+2), f x * (A_op j f x / denom T m (x j))) =
      ∫ x in simplex (n+2), f x * (A_op i f x / denom T m (x i)) := by
  let σ := Equiv.swap i j
  have hσ : σ i = j := Equiv.swap_apply_left _ _
  have hσ' : σ.symm j = i := Equiv.swap_apply_right _ _
  have h := permL2_ae_eq σ (A_op i f)
  have h' := A_op_permL2 j σ f
  rw [hσ',hs] at h'
  rw [← h'] at h
  have hf := permL2_ae_eq σ f
  rw [hs] at hf
  have hm : MeasurableEmbedding (fun x : Vec (n+2) => x ∘ σ) := by
    have heq : (fun v : Vec (n+2) => v ∘ σ) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ.symm) := by
      ext; simp [MeasurableEquiv.piCongrLeft,Equiv.piCongrLeft]
    rw [heq]; exact MeasurableEquiv.measurableEmbedding _
  rw [← (permL2_measurePreserving σ).integral_comp hm (fun x => f x * (A_op i f x / denom T m (x i)))]
  apply integral_congr_ae
  filter_upwards [h,hf] with x hx hy
  simp only [Function.comp_apply,hσ,hx,hy]

lemma symmetric_energy (he : A_u (fun _ => 1) f = T • f) (hf : ‖f‖ = 1)
    (hs : ∀ σ, permL2 σ f = f) (i : Fin (n+2)) :
    J_func i f = T / ((n+2:ℕ):ℝ) := by
  have ha := eigen_energy he hf
  have hj (j : Fin (n+2)) : J_func j f = J_func i f := by
    have h := J_func_permL2 j (Equiv.swap i j) f
    rw [hs,Equiv.symm_swap,Equiv.swap_apply_right] at h
    exact h
  rw [inner_A_u_self] at ha
  simp only [one_mul] at ha
  rw [Finset.sum_congr rfl (fun j _ => hj j),Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at ha
  rw [eq_div_iff (by positivity),mul_comm]
  exact ha

theorem section_L2 (he : A_u (fun _ => 1) f = T • f) (hf : ‖f‖ = 1)
    (hs : ∀ σ, permL2 σ f = f) (hm : m = Mk_val (n+1)) (hm0 : 0 ≤ m) (ht : m < T)
    (i : Fin (n+2)) :
    (∫ x, (onSimplex (n+2) f x - profile T m i f x)^2) ≤
      1 / (((n+2:ℕ):ℝ)*(T-m)) - 1 := by
  have hl := section_correlation he hm hm0 ht
  dsimp only at hl
  rw [correlation_perm hs i,hf,one_pow] at hl
  rw [profile_error i f hm0 ht,hf,symmetric_energy he hf hs i]
  have hT := hm0.trans_lt ht
  have h₁ : (T*(T-m))⁻¹ * (T/((n+2:ℕ):ℝ)) = 1/(((n+2:ℕ):ℝ)*(T-m)) := by
    have hx := sub_pos.mpr ht
    field_simp
  rw [h₁];linarith

theorem section_L2_limit (F : ∀ n, L2Simplex (n+2))
    (he : ∀ n, A_u (fun _ => 1) (F n) = Mk_val (n+2) • F n)
    (hf : ∀ n, ‖F n‖ = 1) (hs : ∀ n σ, permL2 σ (F n) = F n)
    (i : ∀ n, Fin (n+2)) :
    Tendsto (fun n => ∫ x, (onSimplex (n+2) (F n) x -
        profile (Mk_val (n+2)) (Mk_val (n+1)) (i n) (F n) x)^2) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).div pointwise_increment one_ne_zero).sub_const 1
  rw [div_one,sub_self] at ht
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) ht
  have h := section_L2 (he n) (hf n) (hs n) rfl (M_var_nonneg _) (Mk_val_strict_mono
    (Nat.lt_succ_self _)) (i n)
  rw [Nat.cast_add,Nat.cast_ofNat] at h
  exact h

end
end MaynardTaoAnalytic.Fock
