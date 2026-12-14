module

public import MaynardTaoAnalytic.TaperLower

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrating the tapered lower estimate in radius. -/
open Set
namespace Ground
variable {n : ℕ} (u : Ground n) {b k t δ α : ℝ}

lemma taper_radius (ha : 0 < α) (ha1 : α ≤ 1) (ht : t ∈ Icc (1:ℝ) (1+α))
    (hb : 0 < b) (hk : 0 ≤ k) (he : δ = 2*(k/b)) (hd : ((n+1:ℕ):ℝ)*δ ≤ α)
    (hu : 1+α+δ ≤ 3) :
    let hw := D_good (taper b) (u.thin_good (1+α+δ)) 0 δ
    J_func 0 (u.trimmed b k)/(factor α)^2 ≤ t^n * ⟪hw.sec t,hw.R.sec t⟫ := by
  intro hw
  have ht0 : 0 < t := by linarith [ht.1]
  have hF := factor_positive ha.le
  have hj : J_func 0 (u.trimmed b k) = ∫ x in simplex n, (T_op 0 (u.trimmed b k) x)^2 := by
    rw [← integral_indicator (simplex_measurableSet _)]
    unfold J_func
    congr 1;ext x
    by_cases h : x ∈ simplex n
    · rw [indicator_of_mem h]
    · have hz (y : ℝ) : onSimplex (n+1) (u.trimmed b k) ((0:Fin (n+1)).insertNth y x) = 0 :=
        indicator_of_notMem (fun h' => h ((mem_simplex_insertNth _ _ _).mp h').1) _
      rw [indicator_of_notMem h]
      simp only [T_op,hz,integral_zero];ring
  rw [hj,← integral_div,L2.inner_def,← integral_const_mul]
  refine integral_mono_ae (u.trim_int b k |>.integrableOn |>.div_const _)
    ((L2.integrable_inner _ _).const_mul _) ?_
  filter_upwards [hw.sec_ae t,hw.R.sec_ae t] with x h₁ h₂
  simp only [h₁,h₂,Real.inner_apply,R,rad_point]
  have hp : 0 ≤ T_op 0 (u.trimmed b k) x := by
    rw [T_op,u.trim_extend];exact integral_nonneg (fun _ => (u.trim_range b k _).1)
  have hq := pow_le_pow_left₀ (by positivity) (u.thin_contract ha.le ha1 ht hb hk he hd hu x) 2
  rw [div_pow,mul_pow (factor α),Real.sq_sqrt (by positivity),div_le_iff₀ (by positivity),
    pow_succ t] at hq
  have hx := mul_le_mul_of_nonneg_left (show 1 ≤ t^2 from one_le_pow₀ ht.1)
    (sq_nonneg (T_op 0 (u.trimmed b k) x))
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem taper_contraction (ha : 0 < α) (ha1 : α ≤ 1)
    (hb : 0 < b) (hk : 0 ≤ k) (he : δ = 2*(k/b)) (hd : ((n+1:ℕ):ℝ)*δ ≤ α)
    (hu : 1+α+δ ≤ 3) :
    let v := D (taper b) 0 δ (u.thin (1+α+δ))
    α * (J_func 0 (u.trimmed b k)/(factor α)^2) ≤ pair v (R v) := by
  intro v
  have hw : Good 3 v := D_good (taper b) (u.thin_good _) 0 δ
  let Z (t : ℝ) := t^n * ⟪hw.sec t,hw.R.sec t⟫
  have hi : IntegrableOn Z (Ioi 0) volume := pair_radius_int hw hw.R
  have hs : Icc (1:ℝ) (1+α) ⊆ Ioi (0:ℝ) := fun _ h => lt_of_lt_of_le zero_lt_one h.1
  have hpos : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] Z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    change 0 ≤ Z t
    unfold Z
    rw [hw.R_sec,inner_smul_right,real_inner_self_eq_norm_sq]
    positivity
  rw [pair_radius hw hw.R]
  refine le_trans ?_ (setIntegral_mono_set hi hpos (Filter.Eventually.of_forall fun _ => @hs _))
  have hmain := setIntegral_mono_on (integrableOn_const (C:=J_func 0 (u.trimmed b k)/(factor α)^2)
    (isCompact_Icc.measure_lt_top.ne : volume (Icc (1:ℝ) (1+α)) ≠ ⊤))
    (hi.mono_set hs) measurableSet_Icc (fun t ht => u.taper_radius ha ha1 ht hb hk he hd hu)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,add_sub_cancel_left,
    ENNReal.toReal_ofReal ha.le] at hmain
  exact hmain

end Ground
end
end MaynardTaoAnalytic.Fock
