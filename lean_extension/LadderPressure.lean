module

public import LadderReturn

@[expose] public section

namespace XorOpenProblems.Ladder
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Limiting pressure from the finite radius test. The cutoff stays
fixed until this comparison has been made. -/
variable {a η R : ℝ} {U : Profile}

lemma logs_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma power_small (j : ℕ) : ∀ᶠ n : ℕ in atTop,(log n)^j ≤ n := by
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp logs_top
  filter_upwards [eventually_gt_atTop 0,h.eventually (gt_mem_nhds zero_lt_one)] with n hn he
  change (log n)^j*exp (-log n) < 1 at he
  have hp : 0 < (n:ℝ) := by positivity
  rw [exp_neg,exp_log hp,←div_eq_mul_inv,div_lt_one hp] at he
  exact he.le

lemma room_eventually (hr : 0 < R) (hp : 0 < η) (hs : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop,Room n R (η^2) η := by
  filter_upwards [eventually_gt_atTop 0,power_small 2,logs_top.eventually
    (eventually_ge_atTop (2*η-log (η^2))), logs_top.eventually (eventually_ge_atTop 2),
    logs_top.eventually (eventually_ge_atTop (2*(R+2)/η^3))] with n hn h₂ hh hl he
  refine ⟨by positivity,hr,hp,hs,rfl,by linarith only [hh],?_⟩
  rw [div_le_iff₀ (by positivity)] at he
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ log n by linarith),
    mul_le_mul_of_nonneg_right h₂ (pow_nonneg hp.le 3),
    mul_le_mul_of_nonneg_left hl (show 0 ≤ R+2 by positivity)]

theorem pressure (hu : Sectors (η^2) R U) (hp : 0 < η) (hs : η ≤ 1) :
    2*prod U (remove U) ≤ (sieveConstant-1-log (η^2)+R+7*η)*size U := by
  have hc : Tendsto center atTop (𝓝 sieveConstant) := sieveConstant_spec.2.1
  have hv := ((((hc.sub_const 1).sub_const (log (η^2))).add_const R).add_const
    (7*η)).mul_const (size U)
  refine ge_of_tendsto hv ?_
  filter_upwards [room_eventually hu.radius hp hs,eventually_gt_atTop 0,
    logs_top.eventually (eventually_ge_atTop 2)] with n hn he hl
  exact return_full hu hn (by linarith only [lower_norm n he,hl])

lemma pressure_unit (hu : Sectors (η^2) R U) (hp : 0 < η) (hs : η ≤ 1) (ht : size U = 1) :
    score (η^2) R U ≤ sieveConstant + 7*η := by
  have h := pressure hu hp hs
  rw [ht,mul_one] at h
  unfold score
  linarith only [h]

def excess (n : ℕ) := log n * (center n-sieveConstant)

lemma excess_nn (n : ℕ) (hn : 0 < n) : 0 ≤ excess n :=
  mul_nonneg (log_nonneg (by exact_mod_cast hn)) (sub_nonneg.mpr (center_bounds hn).1)

end
end XorOpenProblems.Ladder
