module

public import MaynardTaoAnalytic.TaperMarginal

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Thin radial lifts and their exact normalizations. -/
open Set
namespace Ground
variable {n : ℕ} (u : Ground n) {A : ℝ}

def thin (A : ℝ) (p : Space (n+1)) := if rad p ≤ A then u.lift p else 0

lemma thin_good (A : ℝ) : Good 3 (u.thin A) := by
  have hm : Measurable (@rad (n+1)) := by unfold rad;fun_prop
  obtain ⟨B,hB,h⟩ := u.lift_good.bdd
  refine ⟨Measurable.ite (measurableSet_le hm measurable_const) u.lift_good.meas measurable_const,
    ⟨B,hB,fun p => ?_⟩,fun p hp => ?_⟩
  · unfold thin;split
    · exact h _
    · rw [abs_zero];exact hB
  · unfold thin at hp;split at hp
    · exact u.lift_good.supp p hp
    · exact (hp rfl).elim

lemma thin_pos (A : ℝ) (p) : 0 ≤ u.thin A p := by
  unfold thin;split
  · exact u.lift_pos p
  · exact le_rfl

lemma thin_sec (A t : ℝ) : (u.thin_good A).sec t =
    if t ≤ A then u.lift_good.sec t else 0 := by
  apply Lp.ext
  filter_upwards [(u.thin_good A).sec_ae t,u.lift_good.sec_ae t,Lp.coeFn_zero ℝ 2 (μSimplex (n+1))]
    with x h₁ h₂ h₃
  rw [h₁,thin,rad_point]
  split
  · exact h₂.symm
  · exact h₃.symm

lemma thin_top (A : ℝ) : Top (Mk_val (n+1)) (u.thin A) := by
  intro g hg
  refine H_eigen ((u.thin_good A).mono (show (3:ℝ) ≤ 3+1 by norm_num)) ?_ hg
  intro t ht
  change A_u _ ((u.thin_good A).sec t) = _ • ((u.thin_good A).sec t)
  rw [u.thin_sec]
  split
  · rw [u.lift_sec t ht,map_smul,u.eig,smul_comm]
  · rw [map_zero,smul_zero]

lemma thin_radius (A : ℝ) : pair (u.thin A) (R (u.thin A)) ≤ A*pair (u.thin A) (u.thin A) := by
  have h := u.thin_good A
  unfold pair
  rw [← integral_const_mul]
  refine integral_mono (h.mul h.R).int ((h.mul h).int.const_mul _) fun p => ?_
  change u.thin A p * (rad p*u.thin A p) ≤ A * (u.thin A p*u.thin A p)
  unfold thin
  split
  · rename_i hp;linarith [mul_le_mul_of_nonneg_right hp (sq_nonneg (u.lift p))]
  · simp

lemma thin_norm (ha : 1 ≤ A) (ha' : A ≤ 3) :
    pair (u.thin A) (u.thin A) = A-1 := by
  rw [pair_radius (u.thin_good A) (u.thin_good A)]
  have he : (∫ t in Ioi (0:ℝ), (Icc (1:ℝ) A).indicator (fun _ => (1:ℝ)) t) = A-1 := by
    rw [setIntegral_indicator measurableSet_Icc,Set.inter_eq_self_of_subset_right
      (show Icc (1:ℝ) A ⊆ Ioi (0:ℝ) from fun _ h => lt_of_lt_of_le zero_lt_one h.1),
      setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr ha),mul_one]
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  rw [real_inner_self_eq_norm_sq,u.thin_sec]
  by_cases h : t ∈ Icc (1:ℝ) A
  · have h' : t ∈ Icc (1:ℝ) 3 := ⟨h.1,h.2.trans ha'⟩
    rw [ite_eq_left h.2,u.lift_sec t ht,ite_eq_left h',norm_smul,u.unit,mul_one,Real.norm_eq_abs,
      sq_abs,indicator_of_mem h,inv_pow,Real.sq_sqrt (by positivity),mul_inv_cancel₀ (by positivity)]
  · rw [indicator_of_notMem h]
    split_ifs with h₁
    · have h₂ : t ∉ Icc (1:ℝ) 3 := fun he => h ⟨he.1,h₁⟩
      simp [u.lift_sec t ht,h₂]
    · simp

lemma thin_symm (w : Window) (i : Fin (n+1)) (δ A : ℝ) :
    D w i δ (u.thin A) = D w 0 δ (u.thin A) := by
  ext p
  unfold D thin
  simp_rw [u.lift_put i p,rad_put]

end Ground
end
end MaynardTaoAnalytic.Fock
