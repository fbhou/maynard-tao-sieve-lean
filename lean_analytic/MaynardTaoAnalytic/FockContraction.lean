module

public import MaynardTaoAnalytic.FockOverlap

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A quantitative lower bound on the radius-weighted norm after
contraction. This supplies the denominator in the one-step estimate. -/
open Set ShortFiber
namespace Ground
variable {n : ℕ} (u : Ground n) {t δ : ℝ}

lemma part_int (δ : ℝ) : Integrable (fun x => (T_op 0 (u.part δ) x)^2) volume := by
  have ha : (short 0 δ u.v : Vec (n+1) → ℝ) =ᵐ[μSimplex (n+1)] u.part δ := by
    filter_upwards [u.ae,short_ae 0 δ u.v] with x hx hy
    rw [hy,hx];rfl
  exact (T_op_sq_integrable 0 (short 0 δ u.v)).congr ((T_congr 0 ha).pow_const 2)

lemma part_support (δ : ℝ) {x : Vec n} (hx : x ∉ simplex n) : T_op 0 (u.part δ) x = 0 := by
  have hs (y : ℝ) : onSimplex (n+1) (u.part δ) ((0:Fin (n+1)).insertNth y x) = 0 :=
    indicator_of_notMem (fun h => hx ((mem_simplex_insertNth _ _ _).mp h).1) _
  simp only [T_op,hs,integral_zero]

lemma contract_radius (ht : t ∈ Icc (1:ℝ) 2) (hd : ((n+1:ℕ):ℝ)*δ ≤ 1)
    (hd' : δ ≤ 1/2) :
    let hw := D_good flat u.lift_good 0 (2*δ)
    J_func 0 (u.part δ)/4 ≤ t^n * ⟪hw.sec t,hw.R.sec t⟫ := by
  intro hw
  have ht0 : 0 < t := by linarith [ht.1]
  have hj : J_func 0 (u.part δ) = ∫ x in simplex n, (T_op 0 (u.part δ) x)^2 := by
    rw [← integral_indicator (simplex_measurableSet _)]
    unfold J_func
    congr 1;ext x
    by_cases h : x ∈ simplex n
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,u.part_support δ h];ring
  rw [hj,← integral_div,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (u.part_int δ |>.integrableOn |>.div_const 4)
    ((L2.integrable_inner _ _).const_mul _) ?_
  filter_upwards [hw.sec_ae t,hw.R.sec_ae t] with x h₁ h₂
  simp only [h₁,h₂,Real.inner_apply,R,rad_point]
  have hp : 0 ≤ T_op 0 (u.part δ) x := by
    rw [T_op,u.part_extend];exact integral_nonneg (fun _ => u.part_pos _ _)
  have hq := pow_le_pow_left₀ (by positivity) (u.contract_point ht hd hd' x) 2
  rw [div_pow,mul_pow (2:ℝ),Real.sq_sqrt (by positivity)] at hq
  rw [div_le_iff₀ (by positivity),pow_succ t] at hq
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ t^2 from one_le_pow₀ ht.1)
    (sq_nonneg (T_op 0 (u.part δ) x))
  linarith

theorem contraction_bound {T : ℝ} (hM : T = Mk_val (n+1)) (hT : 256 ≤ T)
    (hN : 42 ≤ log ((n+1:ℕ):ℝ)) (he : δ = exp 42 / (((n+1:ℕ):ℝ)*T))
    (hd : ((n+1:ℕ):ℝ)*δ ≤ 1) (hd' : δ ≤ 1/2) :
    let w := D flat 0 (2*δ) u.lift
    1 / (((n+1:ℕ):ℝ)*T) / 4 ≤ pair w (R w) := by
  intro w
  have hw : Good 3 w := D_good flat u.lift_good 0 (2*δ)
  let Z (t : ℝ) := t^n * ⟪hw.sec t,hw.R.sec t⟫
  have hi : IntegrableOn Z (Ioi 0) volume := pair_radius_int hw hw.R
  have hs : Icc (1:ℝ) 2 ⊆ Ioi (0:ℝ) := fun _ h => lt_of_lt_of_le zero_lt_one h.1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] Z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ Z t
    unfold Z
    rw [hw.R_sec,inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  rw [pair_radius hw hw.R]
  refine le_trans ?_ (setIntegral_mono_set hi hpos (Filter.Eventually.of_forall fun _ => @hs _))
  have hmain := setIntegral_mono_on (integrableOn_const (C:=J_func 0 (u.part δ)/4)
    (isCompact_Icc.measure_lt_top.ne : volume (Icc (1:ℝ) 2) ≠ ⊤))
    (hi.mono_set hs) measurableSet_Icc (fun t ht => u.contract_radius ht hd hd')
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by norm_num)] at hmain
  exact le_trans (by linarith [u.part_mass hM hT hN he]) hmain

end Ground
end
end MaynardTaoAnalytic.Fock
