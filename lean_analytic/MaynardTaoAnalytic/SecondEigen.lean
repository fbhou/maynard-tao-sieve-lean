module

public import MaynardTaoAnalytic.TopLevelBridges
public import MaynardTaoAnalytic.RelativeAsymptotics
public import MaynardTaoAnalytic.SpectralSubspace

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Above the essential spectrum, the norm on the perpendicular
complement is attained. This also applies to arbitrary positive weights. -/
open Topology

def units (n : ℕ) := fun _ : Fin n => (1:ℝ)
theorem units_pos (n : ℕ) : ∀ i,0 < units n i := fun _ => zero_lt_one

def second (n : ℕ) := lambda2 (units_pos (n+2))
def gap (n : ℕ) := spectralGap (units_pos (n+2))

lemma gap_eq (n : ℕ) : gap n = Mk_val (n+2) - second n := rfl

lemma boundary (n : ℕ) : B_const (units (n+2)) = Mk_val (n+1) := by
  obtain ⟨m,hm⟩ := exists_delWeight_eq_B_const (units (n+2))
  rw [← hm];rfl

theorem second_attained {n : ℕ} {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    (hB_lt : B_const u < lambda2 hu) :
    ∃ g : L2Simplex (n+2), g ≠ 0 ∧ ⟪g,Fhat hu⟫ = 0 ∧ A_u u g = lambda2 hu • g := by
  have hlam2_pos : 0 < lambda2 hu := lt_of_le_of_lt (B_const_nonneg u) hB_lt
  -- Extract unit sequence `h_k ∈ H_perp hu` with `‖A_u_perp hu h_k‖ → lambda2 hu`
  have hex_seq : ∀ k : ℕ, ∃ h : H_perp hu, ‖h‖ = 1 ∧
      lambda2 hu - 1 / ((k : ℝ) + 1) ≤ ‖A_u_perp hu h‖ := by
    intro k
    by_cases hneg : lambda2 hu - 1 / ((k : ℝ) + 1) < 0
    · have hne : ∃ v : H_perp hu, v ≠ 0 := by
        by_contra htriv; push Not at htriv
        have h0 : lambda2 hu = 0 := by
          unfold lambda2
          exact le_antisymm
            (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => by rw [htriv v, map_zero, norm_zero, zero_mul])
            (norm_nonneg (A_u_perp hu))
        linarith
      obtain ⟨v, hv⟩ := hne
      refine ⟨(‖v‖)⁻¹ • v, ?_, le_trans (le_of_lt hneg) (norm_nonneg _)⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    · push Not at hneg
      have hnot : ¬ ‖A_u_perp hu‖ ≤ lambda2 hu - 1 / ((k : ℝ) + 1) := by
        change ¬ lambda2 hu ≤ lambda2 hu - 1 / ((k : ℝ) + 1)
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        linarith
      have hex_v : ∃ v : H_perp hu, (lambda2 hu - 1 / ((k : ℝ) + 1)) * ‖v‖ < ‖A_u_perp hu v‖ := by
        by_contra hall; push Not at hall
        exact hnot (ContinuousLinearMap.opNorm_le_bound (A_u_perp hu) hneg hall)
      obtain ⟨v, hv⟩ := hex_v
      have hv_ne : v ≠ 0 := fun h0 => by rw [h0, map_zero, norm_zero, mul_zero] at hv; exact lt_irrefl 0 hv
      have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      refine ⟨(‖v‖)⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn)), inv_mul_cancel₀ (ne_of_gt hvn)]
      · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hvn))]
        have hlt := (lt_div_iff₀ hvn).mpr hv
        rw [div_eq_inv_mul ‖A_u_perp hu v‖ ‖v‖] at hlt; linarith
  choose hseq hh_norm hh_lb using hex_seq
  have hu_nn : ∀ i, 0 ≤ u i := fun i => le_of_lt (hu i)
  have hh_app : Tendsto (fun k => ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖) atTop (𝓝 0) := by
    have hsq_bd : ∀ k, ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖ ^ 2 ≤
        (lambda2 hu) ^ 2 - ‖A_u_perp hu (hseq k)‖ ^ 2 := fun k => by
      have hreid := symmetric_pos_norm_sq_le (A_u_perp_isSymmetric hu)
        (fun h => inner_A_u_nonneg hu_nn h.1) (le_rfl : ‖A_u_perp hu‖ ≤ lambda2 hu) (hseq k)
      change ‖A_u_perp hu (hseq k)‖ ^ 2 ≤ lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫ at hreid
      have hmid : ⟪A_u u (hseq k).1, lambda2 hu • (hseq k).1⟫ =
          lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫ := by
        rw [real_inner_smul_right, real_inner_comm]
      have hnorm_rhs : ‖lambda2 hu • (hseq k).1‖ = lambda2 hu := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hlam2_pos),
          show ‖(hseq k).1‖ = 1 from hh_norm k, mul_one]
      rw [norm_sub_sq_real, hmid, hnorm_rhs]
      change ‖A_u_perp hu (hseq k)‖ ^ 2 - 2 * (lambda2 hu * ⟪(hseq k).1, A_u u (hseq k).1⟫) + (lambda2 hu) ^ 2 ≤ _
      linarith
    have hnorm_lim : Tendsto (fun k => ‖A_u_perp hu (hseq k)‖) atTop (𝓝 (lambda2 hu)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by
          have hinv : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) := by
            simpa only [Function.comp_def, one_div] using
              tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa only [sub_zero] using tendsto_const_nhds.sub hinv)
        tendsto_const_nhds (fun k => hh_lb k)
        (fun k => by
          have := ContinuousLinearMap.le_opNorm (A_u_perp hu) (hseq k)
          rwa [hh_norm k, mul_one] at this)
    have hrhs0 : Tendsto (fun k => (lambda2 hu) ^ 2 - ‖A_u_perp hu (hseq k)‖ ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := (lambda2 hu) ^ 2)).sub (hnorm_lim.pow 2)
      rwa [sub_self] at h1
    have hsq0 : Tendsto (fun k => ‖A_u u (hseq k).1 - lambda2 hu • (hseq k).1‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ => sq_nonneg _) hsq_bd hrhs0
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq0
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨g, φ, _, hφ, hg_ne, hg_eig⟩ :=
    approx_eigen_is_eigen_above_B hu hB_lt (f := fun k => (hseq k).1) (fun k => hh_norm k) hh_app
  refine ⟨g,hg_ne,?_,hg_eig⟩
  have hx : (fun j => ⟪(hseq (φ j)).1,Fhat hu⟫) = fun _ => (0:ℝ) :=
    funext fun j => (mem_H_perp_iff hu _).mp (hseq (φ j)).2
  have hlim := hφ (Fhat hu)
  rw [hx] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma second_symmetric {n : ℕ} (h : Mk_val (n+1) < second n) :
    ∃ g : L2Simplex (n+2),g ≠ 0 ∧ ⟪g,Fhat (units_pos (n+2))⟫ = 0 ∧
      A_u (units (n+2)) g = second n • g ∧ ∀ σ,permL2 σ g = g := by
  obtain ⟨g,hg,ho,he⟩ := second_attained (units_pos (n+2)) ((boundary n).trans_lt h)
  exact ⟨g,hg,ho,he,eigenspace_above_Mk_prev_symmetric h he⟩

end
end MaynardTaoAnalytic.Gap

