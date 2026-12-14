module

public import MaynardTaoAnalytic.FockGround

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A ground state spread over the radius interval [1,3]. -/
open Set
variable {n : ℕ}

namespace Ground
variable (u : Ground n)

def lift (p : Space (n+1)) :=
  if rad p ∈ Icc (1:ℝ) 3 then u.raw ((rad p)⁻¹ • p.2) / √(rad p ^ (n+1)) else 0

lemma lift_pos (p : Space (n+1)) : 0 ≤ u.lift p := by
  unfold lift;split
  · exact div_nonneg (u.pos _) (sqrt_nonneg _)
  · exact le_rfl

lemma lift_good : Good 3 u.lift := by
  obtain ⟨B,hB,h⟩ := u.bdd
  constructor
  · have hr : Measurable (@rad (n+1)) := by unfold rad;fun_prop
    exact Measurable.ite (measurableSet_Icc.preimage hr)
      ((u.meas.comp (hr.inv.smul measurable_snd)).div (continuous_sqrt.measurable.comp
        (hr.pow_const _))) measurable_const
  · refine ⟨B,hB,fun p => ?_⟩
    rw [abs_of_nonneg (u.lift_pos p),lift]
    split_ifs with hp
    · exact (div_le_self (u.pos _) (Real.one_le_sqrt.mpr (one_le_pow₀ hp.1))).trans (h _)
    · exact hB
  · intro p hp
    unfold lift at hp
    split_ifs at hp with he
    · have ht : 0 < rad p := lt_of_lt_of_le zero_lt_one he.1
      have hx : (rad p)⁻¹ • p.2 ∈ simplex (n+1) := by
        by_contra hm; rw [u.off _ hm,zero_div] at hp;contradiction
      have hc := (point_mem ht _).mpr hx
      have hid : point (rad p) ((rad p)⁻¹ • p.2) = p := by
        unfold point
        rw [smul_inv_smul₀ ht.ne',rad,add_sub_cancel_right]
      rw [hid] at hc
      exact ⟨hc.1,hc.2,he.2⟩
    · contradiction

lemma lift_sec (t : ℝ) (ht : 0 < t) :
    u.lift_good.sec t = (if t ∈ Icc (1:ℝ) 3 then (√(t^(n+1)))⁻¹ else 0) • u.v := by
  apply Lp.ext
  filter_upwards [u.lift_good.sec_ae t,u.ae,
    Lp.coeFn_smul (if t ∈ Icc (1:ℝ) 3 then (√(t^(n+1)))⁻¹ else 0) u.v] with x hx hv hc
  rw [hx,hc,Pi.smul_apply,smul_eq_mul,hv,lift,rad_point]
  simp only [point,inv_smul_smul₀ ht.ne']
  split <;> simp [div_eq_mul_inv,mul_comm]

lemma lift_top : Top (Mk_val (n+1)) u.lift := by
  intro g hg
  refine H_eigen (u.lift_good.mono (show (3:ℝ) ≤ 3+1 by norm_num)) ?_ hg
  intro t ht
  change A_u _ (u.lift_good.sec t) = _ • (u.lift_good.sec t)
  rw [u.lift_sec t ht,map_smul,u.eig,smul_comm]

lemma lift_norm : pair u.lift u.lift = 2 := by
  rw [pair_radius u.lift_good u.lift_good]
  have he : (∫ t in Ioi (0:ℝ), (Icc (1:ℝ) 3).indicator (fun _ => (1:ℝ)) t) = 2 := by
    rw [setIntegral_indicator measurableSet_Icc,Set.inter_eq_self_of_subset_right
      (show Icc (1:ℝ) 3 ⊆ Ioi (0:ℝ) from fun _ h => lt_of_lt_of_le zero_lt_one h.1),
      setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  refine Eq.trans ?_ he
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  rw [real_inner_self_eq_norm_sq,u.lift_sec t ht,norm_smul,u.unit,mul_one,Real.norm_eq_abs,sq_abs]
  by_cases h : t ∈ Icc (1:ℝ) 3
  · rw [ite_eq_left h,indicator_of_mem h,inv_pow,Real.sq_sqrt (by positivity),
      mul_inv_cancel₀ (by positivity)]
  · simp [h]

lemma lift_put (i : Fin (n+1)) (p : Space n) (y : ℝ) :
    u.lift (put i p y) = u.lift (put 0 p y) := by
  unfold lift
  rw [rad_put,rad_put]
  have hh (a : ℝ) (j : Fin (n+1)) : u.raw (a • (put j p y).2) =
      u.raw (a • (Fin.cons y p.2 : Vec (n+1))) := by
    conv_rhs => rw [← u.symm _ j.cycleRange]
    exact congrArg u.raw (congrArg (fun x : Vec (n+1) => a • x) (Fin.cons_comp_cycleRange y p.2 j).symm)
  rw [hh,hh]

lemma D_symm (w : Window) (i : Fin (n+1)) (δ : ℝ) : D w i δ u.lift = D w 0 δ u.lift := by
  ext p
  unfold D
  simp_rw [u.lift_put i p]

end Ground
end
end MaynardTaoAnalytic.Fock
