module

public import MaynardTaoAnalytic.HighDimensionalGap

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Every eigenvector above the essential threshold has a continuous
representative, including sign-changing vectors. This is the same
contraction argument used for the positive top vector in Paper I. -/
open Set Topology
variable {n : ℕ}

theorem continuous_eigen {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    {lam : ℝ} (hgap : B_const u < lam) {g : L2Simplex (n+2)}
    (hg_eig : A_u u g = lam • g) : ∃ F : CSimplex (n+2),toL2 F = g := by
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hex_cm : ∀ m : Fin (n + 2), ∃ c : ℝ, 0 ≤ c ∧
      ∀ N : ℕ, 1 ≤ N → ‖(T_del_C u m) ^ N‖ ≤ c * (B_const u) ^ N := by
    intro m
    obtain ⟨g_m, hgm_pos, hgm_eig, _, _⟩ :=
      maximizer_continuous_pos_lipschitz n (delWeight u m) (fun j => hu (m.succAbove j))
    have hne : (Set.univ : Set (simplex (n + 1))).Nonempty := ⟨⟨0, by simp [simplex]⟩, Set.mem_univ _⟩
    obtain ⟨x_min, _, hmin⟩ := isCompact_univ.exists_isMinOn hne g_m.continuous.continuousOn
    obtain ⟨x_max, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne g_m.continuous.continuousOn
    have hα_pos : 0 < g_m x_min := hgm_pos x_min
    have hβ_nn : 0 ≤ g_m x_max := le_of_lt (hgm_pos x_max)
    refine ⟨g_m x_max / g_m x_min, div_nonneg hβ_nn (le_of_lt hα_pos), fun N hN => ?_⟩
    have h1 := T_del_C_pow_norm_le hu_nn m hα_pos (fun y => hmin (Set.mem_univ y))
      (fun y => hmax (Set.mem_univ y)) hgm_eig hN
    exact le_trans h1 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (M_var_nonneg _) (M_var_delWeight_le_B_const u m) N)
      (div_nonneg hβ_nn (le_of_lt hα_pos)))
  choose c_m hc_m_nn hc_m_bd using hex_cm
  let Csum : ℝ := ∑ m : Fin (n + 2), c_m m
  have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun m _ => hc_m_nn m
  have hRC_bd : ∀ N : ℕ, 1 ≤ N → ‖R_C u N‖ ≤ Csum * (B_const u) ^ N := fun N hN =>
    le_trans (R_C_norm_le_sum_T_del_C hu_nn N) (by
      calc ∑ m : Fin (n + 2), ‖(T_del_C u m) ^ N‖
          ≤ ∑ m : Fin (n + 2), c_m m * (B_const u) ^ N := Finset.sum_le_sum fun m _ => hc_m_bd m N hN
        _ = Csum * (B_const u) ^ N := by rw [Finset.sum_mul])
  have hlam_pos : 0 < lam := lt_of_le_of_lt (B_const_nonneg u) hgap
  -- Choose `N ≥ 1` such that `‖R_C u N‖ < lam^N` AND `‖R_op u N‖ < lam^N`!
  have hex_N : ∃ N : ℕ, 1 ≤ N ∧ ‖R_C u N‖ < lam ^ N ∧ ‖R_op u N‖ < lam ^ N := by
    have hq_nn : 0 ≤ B_const u / lam := div_nonneg (B_const_nonneg u) (le_of_lt hlam_pos)
    have hq_lt1 : B_const u / lam < 1 := (div_lt_one hlam_pos).mpr hgap
    let K_tot : ℝ := max Csum ((n + 2 : ℝ)) + 1
    have hK_pos : 0 < K_tot := by positivity
    have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt1
    have hmem := hlim (Iio_mem_nhds (show (0 : ℝ) < 1 / K_tot by positivity))
    rw [Filter.mem_map, Filter.mem_atTop_sets] at hmem
    obtain ⟨N₀, hN₀⟩ := hmem
    let N : ℕ := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have h1 : (B_const u / lam) ^ N < 1 / K_tot := hN₀ N (le_max_left N₀ 1)
    rw [div_pow, div_lt_div_iff₀ (pow_pos hlam_pos N) hK_pos, one_mul] at h1
    have hC_lt : Csum * (B_const u) ^ N < lam ^ N := by
      have hle : Csum ≤ K_tot := le_trans (le_max_left _ _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hle (pow_nonneg (B_const_nonneg u) N)
      linarith
    have hL2_lt : (n + 2 : ℝ) * (B_const u) ^ N < lam ^ N := by
      have hle : (n + 2 : ℝ) ≤ K_tot := le_trans (le_max_right _ _) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hle (pow_nonneg (B_const_nonneg u) N)
      linarith
    exact ⟨N, hN1, lt_of_le_of_lt (hRC_bd N hN1) hC_lt, lt_of_le_of_lt (R_op_norm_le hu_nn N) hL2_lt⟩
  obtain ⟨N, hN1, hRC_lt, hRop_lt⟩ := hex_N
  have hlamN_pos : 0 < lam ^ N := pow_pos hlam_pos N
  let Q_C : CSimplex (n + 2) →L[ℝ] CSimplex (n + 2) := (lam ^ N)⁻¹ • R_C u N
  let Q_L2 : L2Simplex (n + 2) →L[ℝ] L2Simplex (n + 2) := (lam ^ N)⁻¹ • R_op u N
  have hQC_lt1 : ‖Q_C‖ < 1 := by
    have hle : ‖Q_C‖ ≤ (lam ^ N)⁻¹ * ‖R_C u N‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      change ‖(lam ^ N)⁻¹ • R_C u N h‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlamN_pos)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (R_C u N) h) (by positivity)
    exact lt_of_le_of_lt hle ((inv_mul_lt_iff₀ hlamN_pos).mpr (by linarith))
  have hQL2_lt1 : ‖Q_L2‖ < 1 := by
    have hle : ‖Q_L2‖ ≤ (lam ^ N)⁻¹ * ‖R_op u N‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      change ‖(lam ^ N)⁻¹ • R_op u N h‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hlamN_pos)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (R_op u N) h) (by positivity)
    exact lt_of_le_of_lt hle ((inv_mul_lt_iff₀ hlamN_pos).mpr (by linarith))
  let v₀ : CSimplex (n + 2) := (lam ^ N)⁻¹ • C_to_C u N g
  have hsumm : Summable (fun j : ℕ => (Q_C ^ j) v₀) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => ‖Q_C‖ ^ j * ‖v₀‖)
      ((summable_geometric_of_lt_one (norm_nonneg Q_C) hQC_lt1).mul_right ‖v₀‖) fun j => ?_
    have hpow : ‖Q_C ^ j‖ ≤ ‖Q_C‖ ^ j := by
      cases j with
      | zero => rw [pow_zero, pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun _ => by simp
      | succ j => exact norm_pow_le' Q_C (Nat.succ_pos j)
    exact le_trans (ContinuousLinearMap.le_opNorm _ _) (mul_le_mul_of_nonneg_right hpow (norm_nonneg v₀))
  let gC : CSimplex (n + 2) := ∑' j : ℕ, (Q_C ^ j) v₀
  -- The convergent Neumann series supplies a continuous representative.
  have hneumann_C : gC - Q_C gC = v₀ := by
    have hshift : Q_C gC = ∑' j : ℕ, (Q_C ^ (j + 1)) v₀ := by
      rw [Q_C.map_tsum hsumm]
      refine tsum_congr fun j => ?_
      rw [pow_succ']; rfl
    have hsplit := hsumm.tsum_eq_zero_add
    simp only [pow_zero] at hsplit
    change gC = v₀ + ∑' j : ℕ, (Q_C ^ (j + 1)) v₀ at hsplit
    rw [← hshift] at hsplit
    exact sub_eq_of_eq_add hsplit
  -- Uniqueness of the fixed point in L² identifies it with the eigenvector.
  have htoL2_gC : toL2 gC = g := by
    have hQ_toL2 : toL2 (Q_C gC) = Q_L2 (toL2 gC) := by
      simp only [Q_C, Q_L2, FunLike.coe_smul, Pi.smul_apply, map_smul, toL2_R_C]
    have hv0_toL2 : toL2 v₀ = (lam ^ N)⁻¹ • C_op u N g := by
      simp only [v₀, map_smul, toL2_C_to_C]
    have h1 : toL2 gC - Q_L2 (toL2 gC) = (lam ^ N)⁻¹ • C_op u N g := by
      rw [← hQ_toL2, ← map_sub, hneumann_C, hv0_toL2]
    have hpow_g : ∀ k : ℕ, ((A_u u) ^ k) g = (lam ^ k) • g := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        change A_u u (((A_u u) ^ k) g) = (lam ^ (k + 1)) • g
        rw [ih, map_smul, hg_eig, smul_smul, pow_succ']
        congr 1; change lam ^ k * lam = lam * lam ^ k; ring
    have h2 : g - Q_L2 g = (lam ^ N)⁻¹ • C_op u N g := by
      have hCR : (lam ^ N) • g = C_op u N g + R_op u N g := by
        rw [← hpow_g N, A_u_pow_eq_C_add_R]; rfl
      have hsub : (lam ^ N) • g - R_op u N g = C_op u N g := by rw [hCR, add_sub_cancel_right]
      calc g - Q_L2 g = (lam ^ N)⁻¹ • ((lam ^ N) • g - R_op u N g) := by
            rw [smul_sub, inv_smul_smul₀ (ne_of_gt hlamN_pos)]; rfl
        _ = (lam ^ N)⁻¹ • C_op u N g := by rw [hsub]
    have hdiff_eq : (toL2 gC - g) = Q_L2 (toL2 gC - g) := by
      rw [map_sub]
      have heq : toL2 gC - Q_L2 (toL2 gC) = g - Q_L2 g := h1.trans h2.symm
      calc toL2 gC - g = (toL2 gC - Q_L2 (toL2 gC)) + Q_L2 (toL2 gC) - g := by abel
        _ = (g - Q_L2 g) + Q_L2 (toL2 gC) - g := by rw [heq]
        _ = Q_L2 (toL2 gC) - Q_L2 g := by abel
    have hnorm0 : ‖toL2 gC - g‖ = 0 := by
      have hle : ‖toL2 gC - g‖ ≤ ‖Q_L2‖ * ‖toL2 gC - g‖ := by
        conv_lhs => rw [hdiff_eq]
        exact ContinuousLinearMap.le_opNorm Q_L2 (toL2 gC - g)
      nlinarith [norm_nonneg (toL2 gC - g), hQL2_lt1]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact ⟨gC,htoL2_gC⟩

end
end MaynardTaoAnalytic.Low

