module

public import MaynardTaoAnalytic.CompleteDecrease

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Normalized powers approach a positive trial when its deficit is
tiny. After removing incomplete words the remaining representative is
decreasing in every coordinate. -/
open Set
variable {n : ℕ} {lam N T : ℝ} {f : L2Simplex (n+2)}

lemma complete_order {f : L2Simplex (n+1)}
    (hp : 0 ≤ᵐ[μSimplex (n+1)] (f : Vec (n+1) → ℝ)) (k : ℕ)
    (T : ℝ) (ht : 0 < T) (x y : simplex (n+1)) (h : ∀ i,x.1 i ≤ y.1 i) :
    let F := (T^k)⁻¹ • C_to_C (units (n+1)) k f
    0 ≤ F y ∧ F y ≤ F x := by
  intro F
  have he (z : simplex (n+1)) : F z =
      (T^k)⁻¹ * ∑ w : {w : Word n k // IsCompleteWord w},wordToC w.1 w.2 f z := by
    simp only [F,C_to_C,units,wordWeight,Finset.prod_const_one,one_smul,sum_apply,
      FunLike.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [he,he]
  exact ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ =>
      (complete_anti w.1 w.2 hp h).1),
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ =>
      (complete_anti w.1 w.2 hp h).2) (by positivity)⟩

lemma normalized_contract (ht : T = Mk_val (n+2)) (ht0 : 0 < T)
    (g : L2Simplex (n+2)) :
    ‖T⁻¹ • A_u (units (n+2)) g‖ ≤ ‖g‖ := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ht0).le]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (inv_pos.mpr ht0).le).trans_eq ?_
  change T⁻¹ * (Mk_val (n+2)*‖g‖) = _
  rw [← ht,inv_mul_cancel_left₀ ht0.ne']

lemma normalized_step (hf : Branch lam f) (ht : T = Mk_val (n+2)) (ht1 : 1 ≤ T)
    (hl : lam ≤ T) :
    ‖f-T⁻¹ • A_u (units (n+2)) f‖ ≤ 2*√(T-lam) := by
  have ht0 := zero_lt_one.trans_le ht1
  have h₀ := (normalized_contract ht ht0 f).trans_eq hf.unit
  have he := pow_le_one₀ (n:=2) (norm_nonneg _) h₀
  have h₁ : 1-(T-lam) ≤ T⁻¹ * ⟪f,A_u (units (n+2)) f⟫ := by
    rw [le_inv_mul_iff₀ ht0]
    nlinarith [hf.energy]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real,hf.unit,real_inner_smul_right,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hl)]
  linarith

lemma normalized_power (hf : Branch lam f) (ht : T = Mk_val (n+2)) (ht1 : 1 ≤ T)
    (hl : lam ≤ T) (k : ℕ) :
    ‖f-(T^k)⁻¹ • ((A_u (units (n+2)))^k) f‖ ≤ k * (2*√(T-lam)) := by
  let A := A_u (units (n+2))
  induction k with
  | zero => simp
  | succ k ih =>
    let v := (T^k)⁻¹ • (A^k) f
    have he : (T^(k+1))⁻¹ • (A^(k+1)) f = T⁻¹ • A v := by
      unfold v
      rw [pow_succ',pow_succ',mul_apply_eq_comp,map_smul,smul_smul,mul_inv_rev,mul_comm]
    change ‖f-(T^(k+1))⁻¹ • (A^(k+1)) f‖ ≤ _
    rw [he]
    refine (norm_sub_le_norm_sub_add_norm_sub f (T⁻¹ • A f) (T⁻¹ • A v)).trans ?_
    rw [← smul_sub,← map_sub,Nat.cast_succ,add_mul,one_mul,add_comm ((k:ℝ)*_)]
    exact add_le_add (normalized_step hf ht ht1 hl)
      ((normalized_contract ht (by linarith) (f-v)).trans ih)

lemma complete_bound (hf : Branch lam f) (ht : T = Mk_val (n+2)) (ht1 : 1 ≤ T)
    (hl : lam ≤ T) (hN : N = (↑(n+2:ℕ):ℝ)) (k : ℕ) :
    ‖f-toL2 ((T^k)⁻¹ • C_to_C (units (n+2)) k f)‖ ≤
      k*(2*√(T-lam)) + N*(Mk_val (n+1)/T)^k := by
  let u := units (n+2)
  have ht0 := zero_lt_one.trans_le ht1
  have hv : ‖(T^k)⁻¹ • R_op u k f‖ ≤ N*(Mk_val (n+1)/T)^k := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (T^k)⁻¹)]
    have hr := R_op_norm_le (u:=u) (fun _ => zero_le_one) k
    rw [boundary] at hr
    have h := ContinuousLinearMap.le_opNorm (R_op u k) f
    rw [hf.unit,mul_one] at h
    refine (mul_le_mul_of_nonneg_left (h.trans hr) (by positivity : 0 ≤ (T^k)⁻¹)).trans_eq ?_
    rw [hN,Nat.cast_add,Nat.cast_ofNat,div_pow];ring
  rw [map_smul,toL2_C_to_C]
  refine le_trans (norm_sub_le_norm_sub_add_norm_sub _ ((T^k)⁻¹ • (A_u u ^ k) f) _) ?_
  refine add_le_add (normalized_power hf ht ht1 hl k) ?_
  rw [A_u_pow_eq_C_add_R,add_apply,smul_add,add_sub_cancel_left]
  exact hv

end
end MaynardTaoAnalytic.Gap

