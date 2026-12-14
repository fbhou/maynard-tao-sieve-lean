module

public import MaynardTaoAnalytic.SharpInterpolation
public import MaynardTaoAnalytic.ThresholdRoundingAndCliqueCollapse

@[expose] public section

/-! Paper III, Lemma 2.5(a) for arbitrary maximizing sequences.
Take a backward difference of the relative interpolation inequality.
The argument also covers zero weights and the empty core. -/
namespace MaynardTaoAnalytic
open Real Filter Topology Finset
open scoped Classical RealInnerProductSpace

private lemma deletion_secant_aux {b t m x y : ℝ}
    (ht : 0 < t) (htb : t < b) (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y)
    (hr : (x-m)/x ≤ exp (-m*(1/t-1/b))*((y-m)/y)) :
    y*(x-m)/(b*t) ≤ (y-x)/(b-t) := by
  have hb := ht.trans htb
  have hx0 := hm.trans_le hx
  have hy0 := hm.trans_le hy
  have h := (mul_le_mul_of_nonneg_left hr (exp_pos (m*(1/t-1/b))).le)
  rw [← mul_assoc, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_mul] at h
  have h' := (mul_le_mul_of_nonneg_right (Real.add_one_le_exp (m*(1/t-1/b)))
    (div_nonneg (sub_nonneg.mpr hx) hx0.le)).trans h
  have hbt := sub_pos.mpr htb
  field_simp at h' ⊢
  apply le_of_mul_le_mul_left _ hm
  linarith

variable {k : ℕ}

lemma deletion_secant {a : Fin (k+1) → ℝ} (ha : ∀ i, 0 ≤ a i) (hm : 0 < M_var a)
    {t b : ℝ} (ht : 0 < t) (htb : t < b) :
    M_var (Fin.snoc a b) * (M_var (Fin.snoc a t) - M_var a) / (b*t) ≤
      (M_var (Fin.snoc a b) - M_var (Fin.snoc a t)) / (b-t) := by
  have hb := ht.trans htb
  have hu (r : ℝ) (hr : 0 < r) : M_var a ≤ M_var (Fin.snoc a r) := by
    rw [← M_var_snoc_zero ha]
    exact M_var_mono (Fin.lastCases (by simp) (fun i => by simpa using ha i))
      (Fin.lastCases (by simpa using hr.le) (fun _ => by simp))
  have hs (x : ℝ) : Fin.snoc (α := fun _ => ℝ) (b⁻¹ • a) (x/b) =
      b⁻¹ • Fin.snoc (α := fun _ => ℝ) a x := by
    ext i; refine Fin.lastCases ?_ ?_ i
    · simp [div_eq_mul_inv, mul_comm]
    · intro j; simp
  have hs1 := hs b
  rw [div_self hb.ne'] at hs1
  have hm' : 0 < M_var (b⁻¹ • a) := by
    rw [M_var_smul (inv_nonneg.mpr hb.le)]; positivity
  have h := weighted_relative_interpolation_le
    (a := b⁻¹ • a) (fun i => mul_nonneg (inv_nonneg.mpr hb.le) (ha i)) hm'
    (div_pos ht hb) ((div_le_one hb).mpr htb.le)
  rw [hs, hs1, M_var_smul (inv_nonneg.mpr hb.le), M_var_smul (inv_nonneg.mpr hb.le),
    M_var_smul (inv_nonneg.mpr hb.le), ← mul_sub, ← mul_sub,
    mul_div_mul_left _ _ (inv_ne_zero hb.ne'), mul_div_mul_left _ _ (inv_ne_zero hb.ne'),
    show -(b⁻¹ * M_var a)*((t/b)⁻¹-1) = -M_var a*(1/t-1/b) by field_simp] at h
  exact deletion_secant_aux ht htb hm (hu t ht) (hu b hb) h

lemma marginal_le_one (i : Fin (k+1)) {F : L2Simplex (k+1)} (hF : ‖F‖ = 1) :
    J_func i F ≤ 1 := by
  rw [← inner_A_op_self]
  calc
    _ ≤ |⟪F,A_op i F⟫| := le_abs_self _
    _ = ‖⟪F,A_op i F⟫‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖F‖ * ‖A_op i F‖ := norm_inner_le_norm _ _
    _ ≤ ‖F‖ * (‖A_op i‖ * ‖F‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ 1 := by simpa [hF] using A_op_norm_le_one i

theorem weighted_deletion_liminf {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    {b : ℝ} (hb : 0 < b) (F : ℕ → L2Simplex (k+1)) (hn : ∀ j, ‖F j‖ = 1)
    (hq : Tendsto (fun j => ⟪F j, A_u (Fin.snoc a b) (F j)⟫)
      atTop (𝓝 (M_var (Fin.snoc a b)))) :
    M_var (Fin.snoc a b) * (M_var (Fin.snoc a b) - M_var_any a) ≤
      b^2 * liminf (fun j => J_func (Fin.last k) (F j)) atTop := by
  let J := fun j => J_func (Fin.last k) (F j)
  let Q := fun j => ⟪F j, A_u (Fin.snoc a b) (F j)⟫
  let M := fun t : ℝ => M_var (Fin.snoc a t)
  have hj (j) : J j ≤ 1 := marginal_le_one _ (hn j)
  have hbound (t : ℝ) (j : ℕ) : Q j - M t ≤ (b-t)*J j := by
    have h := inner_A_u_le_M_var (Fin.snoc a t) (F j)
    rw [hn j, one_pow, mul_one, inner_A_u_self, Fin.sum_univ_castSucc] at h
    unfold Q M J
    rw [inner_A_u_self, Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at h ⊢
    linarith
  have hsec (t : ℝ) (ht : t < b) : (M b - M t)/(b-t) ≤ liminf J atTop := by
    by_contra! hne
    obtain ⟨x,hx',hx⟩ := exists_between hne
    apply hx'.not_ge
    have hlim := (hq.sub_const (M t)).div_const (b-t)
    apply le_liminf_of_le (isCoboundedUnder_ge_of_le _ hj)
    filter_upwards [hlim.eventually (lt_mem_nhds hx)] with j h
    exact h.le.trans ((div_le_iff₀' (sub_pos.mpr ht)).mpr (hbound t j))
  rcases (M_var_any_nonneg a).eq_or_lt with hzero | hpos
  · have hz : M 0 = 0 := (M_var_any_snoc_zero ha).trans hzero.symm
    have hmb : M b ≤ b := by
      apply le_of_tendsto hq
      exact Eventually.of_forall fun j => by
        have h := hbound 0 j
        rw [hz, sub_zero, sub_zero] at h
        exact h.trans (mul_le_of_le_one_right hb.le (hj j))
    have h0 := hsec 0 hb
    rw [hz, sub_zero, sub_zero, div_le_iff₀' hb] at h0
    rw [← hzero, sub_zero]
    change M b * M b ≤ b^2 * liminf J atTop
    have hm : 0 ≤ M b := M_var_nonneg _
    linarith [mul_le_mul_of_nonneg_right hmb hm, mul_le_mul_of_nonneg_left h0 hb.le]
  · cases k with
    | zero => exact (lt_irrefl 0 hpos).elim
    | succ k =>
      change 0 < M_var a at hpos
      have ht : Tendsto M (𝓝[<] b) (𝓝 (M b)) := by
        have hsn : Continuous (fun t : ℝ => Fin.snoc (α := fun _ => ℝ) a t) := by
          refine continuous_pi fun i => ?_
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last]; exact continuous_id
          · intro j; simp only [Fin.snoc_castSucc]; exact continuous_const
        exact (((continuous_M_var _).tendsto _).comp (hsn.tendsto b)).mono_left nhdsWithin_le_nhds
      have hi : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
      have h := ((ht.sub_const (M_var a)).const_mul (M b)).div (hi.const_mul b) (by positivity)
      rw [sq, ← div_le_iff₀' (mul_pos hb hb)]
      apply le_of_tendsto h
      filter_upwards [hi.eventually (lt_mem_nhds hb), self_mem_nhdsWithin] with t ht' ht''
      exact (deletion_secant ha hpos ht' ht'').trans (hsec t ht'')

end MaynardTaoAnalytic
