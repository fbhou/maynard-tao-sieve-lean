module

public import WeightedCore

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A power of the weighted operator on the complement of finitely
many tests. All smallness choices are made for the fixed positive weights. -/
variable {n : ℕ} {u : Fin (n+2) → ℝ}
def smallAt (u : Fin (n+2) → ℝ) (k : ℕ) (x : L2Simplex (n+2)) :=
  ⟪C_op u (2^k) x,x⟫ ≤
    (B_const u)^(2^k:ℕ)/4*‖x‖^2

lemma smallAt_finite (hm : 0 < B_const u) (k : ℕ) :
    ∃ s : Set (L2Simplex (n+2)), s.Finite ∧ ∀ x,Kills s x → smallAt u k x := by
  exact compact_net _ (isCompactOperator_C_op u (2^k)) (by positivity)

lemma finite_power (k : ℕ) {x : L2Simplex (n+2)} (hx : smallAt u k x)
    {e t : ℝ} (ht : 0 ≤ t)
    (he : (1/4+e)*B_const u^(2^k:ℕ) ≤ t^(2^k:ℕ))
    (hr : ‖R_op u (2^k) x‖ ≤ e*B_const u^(2^k:ℕ)*‖x‖) :
    ⟪A_u u x,x⟫ ≤ t*‖x‖^2 := by
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (R_op u (2^k) x) x)
  refine power_test _ (A_u_isSymmetric _) x ht k ?_
  rw [A_u_pow_eq_C_add_R,add_apply,inner_add_left]
  unfold smallAt at hx
  linarith only [hx,hb,mul_le_mul_of_nonneg_right hr (norm_nonneg x),
    mul_le_mul_of_nonneg_right he (sq_nonneg ‖x‖)]

lemma essential_bound (hu : ∀ i,0 < u i) (k : ℕ) {x : L2Simplex (n+2)} (hx : smallAt u k x)
    {a : ℝ} (ha : 0 ≤ a) (hs : (n+2:ℝ) ≤ (2^k:ℕ)*a) :
    -B_const u*a*‖x‖^2 ≤ form u (B_const u) x x := by
  have hm := B_const_nonneg u
  have hr := R_op_norm_le (u:=u) (fun i => (hu i).le) (2^k)
  have hp : 1/4+(n+2:ℝ) ≤ (1+a)^(2^k:ℕ) :=
    le_trans (by linarith only [hs]) (one_add_mul_le_pow (by linarith : -2 ≤ a) (2^k:ℕ))
  have hf := finite_power k hx (e:=n+2) (t:=(1+a)*B_const u) (by positivity)
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right hp (by positivity))
    (((R_op _ _).le_opNorm x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _)))
  rw [form,real_inner_self_eq_norm_sq,real_inner_comm (A_u _ x) x]
  linarith only [hf]

lemma R_le_deletions (hh : ∀ i,0 < u i) {p : ℕ} (f : L2Simplex (n+2)) :
    ‖R_op u p f‖ ≤
      ∑ i, ‖(T_del u i ^ p) (absL2 f)‖ := by
  have hu : ∀ i,0 ≤ u i := fun i => (hh i).le
  refine le_trans (L2Simplex.norm_le_of_abs_le_ae ?_) (norm_sum_le _ _)
  filter_upwards [R_op_abs_le hu f, R_op_le_sum_T_del_pow (N:=p) hu (absL2_nonneg f)]
    with x hx hy
  exact hx.trans hy


lemma all_tests (hm : 0 < B_const u) (k : ℕ) (a : ℝ) :
    ∃ W : Set (L2Simplex (n+2)), W.Finite ∧ ∀ f,Kills W f →
      smallAt u k f ∧ ∀ i,smallAt u k (f-band i a f) := by
  obtain ⟨S,hS,hc⟩ := smallAt_finite hm k
  let X := fun i : Fin (n+2) => (fun v => v-band i a v) '' S
  have hx : (⋃ i, X i).Finite := Set.finite_iUnion (fun i => hS.image _)
  refine ⟨S ∪ ⋃ i, X i, hS.union hx,fun f hf =>
      ⟨hc _ (fun v hv => hf v (Or.inl hv)),fun i => hc _ ?_⟩⟩
  intro v hv
  rw [inner_sub_right,←band_symm,←inner_sub_left]
  exact hf _ (Or.inr (Set.mem_iUnion.mpr ⟨i,v,hv,rfl⟩))

def cost (u : Fin (n+2) → ℝ) : ℝ := B_const u/(64*(n+2:ℝ))

lemma cost_pos (hm : 0 < B_const u) : 0 < cost u :=
  div_pos hm (by positivity)

variable {a : ℝ}

lemma power_separation (hu : ∀ i,0 < u i) (k : ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (hscale : (2^k:ℕ)*a = 16*(n+2:ℝ))
    (r : L2Simplex (n+2)) (hc : smallAt u k r)
    (hs : ∀ i, ‖band i a r‖ ≤ 1/(8*(n+2:ℝ))*‖r‖) :
    cost u * a * ‖r‖^2 ≤ form u (B_const u) r r := by
  have hm := B_const_nonneg u
  have hnorm : ‖R_op u (2^k) r‖ ≤ 1/4*B_const u^(2^k:ℕ)*‖r‖ := by
    refine (R_le_deletions hu r).trans ?_
    refine le_trans (b:=∑ _i : Fin (n+2), B_const u^(2^k:ℕ) *
      (1/(8*(n+2:ℝ))*‖r‖ + 1/(8*(n+2:ℝ))*‖r‖)) ?_ ?_
    · apply Finset.sum_le_sum
      intro i _
      refine (split_power hu i (absL2 r) (by positivity : 0 < (2^k:ℕ)) ha').trans ?_
      rw [band_abs,absL2_norm]
      exact mul_le_mul_of_nonneg_left (add_le_add (hs i)
        (mul_le_mul_of_nonneg_right (decay_scale k ha.le ha' hscale) (norm_nonneg _))) (by positivity)
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      apply le_of_eq
      field_simp
      ring
  let ρ := a/(64*(n+2:ℝ))
  have hρ : ρ ≤ 1 := by unfold ρ;rw [div_le_iff₀ (by positivity)];linarith [(Nat.cast_nonneg (α:=ℝ) n)]
  have he : (1:ℝ)/4+1/4 ≤ (1-ρ)^(2^k:ℕ) := by
    have h1 : (2^k:ℕ)*ρ = (1:ℝ)/4 := by
      unfold ρ
      rw [← mul_div_assoc, hscale]
      field_simp
      ring
    rw [sub_eq_add_neg]
    exact le_trans (by linarith only [h1]) (one_add_mul_le_pow (by linarith : -2 ≤ -ρ) (2^k:ℕ))
  have hf := finite_power k hc (t:=(1-ρ)*B_const u) (mul_nonneg (sub_nonneg.mpr hρ) hm)
    (by rw [mul_pow];exact mul_le_mul_of_nonneg_right he (by positivity)) hnorm
  rw [form,real_inner_self_eq_norm_sq,real_inner_comm (A_u _ r) r]
  unfold ρ at hf
  unfold cost
  change _ ≤ B_const u*‖r‖^2 - ⟪A_u u r,r⟫
  simp only [div_eq_mul_inv] at hf ⊢
  linarith only [hf]

end
end XorOpenProblems.Weighted
