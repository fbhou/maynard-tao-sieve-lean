module

public import Charge
public import MaynardTaoAnalytic.OmittedForm
public import MaynardTaoAnalytic.SymmetricRaw

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Finite-codimension bounds from the complete and incomplete words. -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Kills (s : Set E) (x : E) := ∀ z ∈ s, ⟪z,x⟫ = 0

lemma compact_net (T : E →L[ℝ] E) (hT : IsCompactOperator T)
    {ε : ℝ} (he : 0 < ε) :
    ∃ s : Set E, s.Finite ∧ ∀ x, Kills s x → ⟪T x,x⟫ ≤ ε*‖x‖^2 := by
  obtain ⟨K,hK,hit⟩ := (isCompactOperator_iff_image_closedBall_subset_compact
    T.toLinearMap zero_lt_one).mp hT
  obtain ⟨s,_,hs,hcover⟩ := hK.finite_cover_balls he
  refine ⟨s,hs,fun x hx => ?_⟩
  by_cases hz : x = 0
  · simp [hz]
  let y := ‖x‖⁻¹ • x
  have hn : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hy : T y ∈ K := hit ⟨y, by rw [Metric.mem_closedBall,dist_zero_right,hn], rfl⟩
  obtain ⟨v,hv⟩ := Set.mem_iUnion.mp (hcover hy)
  obtain ⟨hvs,hvv⟩ := Set.mem_iUnion.mp hv
  have hi : ‖T y - v‖ < ε := by rwa [Metric.mem_ball,dist_eq_norm] at hvv
  have h := (le_abs_self _).trans (abs_real_inner_le_norm (T y - v) x)
  rw [inner_sub_left,hx _ hvs,sub_zero] at h
  have h' : ⟪T y,x⟫ ≤ ε*‖x‖ :=
    h.trans (mul_le_mul_of_nonneg_right hi.le (norm_nonneg x))
  have heq : x = ‖x‖ • y := by
    unfold y
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]
  conv_lhs => lhs; rw [heq,map_smul]
  rw [real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left h' (norm_nonneg x)]

lemma power_symmetric (A : E →L[ℝ] E) (h : A.toLinearMap.IsSymmetric) (p : ℕ) (x y : E) :
    ⟪(A^p) x,y⟫ = ⟪x,(A^p) y⟫ := by
  induction p generalizing x y with
  | zero => simp
  | succ p ih =>
    have hs (a b : E) : ⟪A a,b⟫ = ⟪a,A b⟫ := h a b
    conv_lhs => rw [pow_succ,mul_apply_eq_comp,ih,hs]
    rw [pow_succ',mul_apply_eq_comp]

lemma power_test (A : E →L[ℝ] E) (hs : A.toLinearMap.IsSymmetric)
    (x : E) {t : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (h : ⟪(A^(2^k:ℕ)) x,x⟫ ≤ t^(2^k:ℕ)*‖x‖^2) :
    ⟪A x,x⟫ ≤ t*‖x‖^2 := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    apply ih
    rw [pow_succ,pow_mul,pow_mul _ (2^k:ℕ) 2,sq,mul_apply_eq_comp,
      power_symmetric A hs,real_inner_self_eq_norm_sq] at h
    have h0 : ‖(A^(2^k:ℕ)) x‖ ≤ t^(2^k:ℕ)*‖x‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow]
      exact h
    have z := (le_abs_self _).trans (abs_real_inner_le_norm ((A^(2^k:ℕ)) x) x)
    exact z.trans ((mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans_eq (by ring))

variable {n : ℕ}
def smallAt (n k : ℕ) (x : L2Simplex (n+2)) :=
  ⟪C_op (units (n+2)) (2^k) x,x⟫ ≤
    (Mk_val (n+1))^(2^k:ℕ)/4*‖x‖^2

lemma smallAt_finite (n k : ℕ) :
    ∃ s : Set (L2Simplex (n+2)), s.Finite ∧ ∀ x,Kills s x → smallAt n k x := by
  have hm : 0 < Mk_val (n+1) := (Mk_val_nonneg n).trans_lt
    (Mk_val_strict_mono (Nat.lt_succ_self _))
  exact compact_net _ (isCompactOperator_C_op (units (n+2)) (2^k)) (by positivity)

lemma finite_power (k : ℕ) {x : L2Simplex (n+2)} (hx : smallAt n k x)
    {e t : ℝ} (ht : 0 ≤ t)
    (he : (1/4+e)*Mk_val (n+1)^(2^k:ℕ) ≤ t^(2^k:ℕ))
    (hr : ‖R_op (units (n+2)) (2^k) x‖ ≤ e*Mk_val (n+1)^(2^k:ℕ)*‖x‖) :
    ⟪A_u (units (n+2)) x,x⟫ ≤ t*‖x‖^2 := by
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (R_op (units _) (2^k) x) x)
  refine power_test _ (A_u_isSymmetric _) x ht k ?_
  rw [A_u_pow_eq_C_add_R,add_apply,inner_add_left]
  unfold smallAt at hx
  linarith only [hx,hb,mul_le_mul_of_nonneg_right hr (norm_nonneg x),
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖x‖)]

lemma essential_bound (k : ℕ) {x : L2Simplex (n+2)} (hx : smallAt n k x)
    {a : ℝ} (ha : 0 ≤ a) (hs : (n+2:ℝ) ≤ (2^k:ℕ)*a) :
    -Mk_val (n+1)*a*‖x‖^2 ≤ form (n+1) x x := by
  have hm := Mk_val_nonneg (n+1)
  have hr := R_op_norm_le (u:=units (n+2)) (fun _ => zero_le_one) (2^k)
  rw [boundary] at hr
  have hp : 1/4+(n+2:ℝ) ≤ (1+a)^(2^k:ℕ) :=
    le_trans (by linarith only [hs]) (one_add_mul_le_pow (by linarith : -2 ≤ a) (2^k:ℕ))
  have hf := finite_power k hx (e:=n+2) (t:=(1+a)*Mk_val (n+1)) (by positivity)
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right hp (by positivity))
    (((R_op _ _).le_opNorm x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  rw [form,real_inner_self_eq_norm_sq,real_inner_comm (A_u _ x) x]
  linarith only [hf]

lemma R_le_deletions {p : ℕ} (f : L2Simplex (n+2)) :
    ‖R_op (units (n+2)) p f‖ ≤
      ∑ i, ‖(T_del (units (n+2)) i ^ p) (absL2 f)‖ := by
  have hu : ∀ i,0 ≤ units (n+2) i := fun _ => zero_le_one
  refine le_trans (L2Simplex.norm_le_of_abs_le_ae ?_) (norm_sum_le _ _)
  filter_upwards [R_op_abs_le hu f, R_op_le_sum_T_del_pow (N:=p) hu (absL2_nonneg f)]
    with x hx hy
  exact hx.trans hy

end
end XorOpenProblems.Count

