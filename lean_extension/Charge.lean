module

public import ChargeForm

@[expose] public section

namespace XorOpenProblems.Charge
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Gap
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! An exact threshold criterion on continuous trial functions. The functional
in the correction is fixed by the previous top vector. -/

variable {n : ℕ}

lemma coeff_pos (n : ℕ) : 0 < coeff n :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (Nat.cast_nonneg _) (Mk_val_nonneg _))

lemma negative_eigen {mu : ℝ} {f : L2Simplex (n+1)}
    (hl : Mk_val n < mu) (hf : f ≠ 0) (he : A_u (units _) f = mu • f) :
    form n f f < 0 := by
  rw [form,he,real_inner_smul_right,real_inner_self_eq_norm_sq]
  linarith only [mul_lt_mul_of_pos_right hl (pow_pos (norm_pos_iff.mpr hf) 2)]

theorem charge_sufficient {v : CSimplex (n+1)} (H : Inequality v) :
    second n ≤ Mk_val (n+1) := by
  by_contra! hx
  have htop : Mk_val (n+1) < Mk_val (n+2) := Mk_val_strict_mono (Nat.lt_succ_self _)
  let u := units_pos (n+2)
  let V := toL2 (total (column v))
  have hT : A_u (units (n+2)) (Fhat u) = Mk_val (n+2) • Fhat u := (Fhat_spec u).2.2
  obtain ⟨w,hne,how,hew,_⟩ := second_symmetric hx
  obtain ⟨f,hf⟩ := Low.continuous_eigen u ((boundary n).trans_lt htop) hT
  obtain ⟨g,hg⟩ := Low.continuous_eigen u ((boundary n).trans_lt hx) hew
  have hv : Fhat u ≠ 0 := norm_ne_zero_iff.mp (by rw [(Fhat_spec u).1];norm_num)
  have hd := negative_eigen htop hv hT
  have hw := negative_eigen hx hne hew
  have hq : form (n+1) (Fhat u) w = 0 := by
    change ⟪w,Fhat u⟫ = 0 at how
    rw [form,hew,real_inner_smul_right,real_inner_comm w (Fhat u),how]
    ring
  let a := ⟪V,w⟫
  let b := ⟪V,Fhat u⟫
  have hc : 0 < ((n+2:ℕ):ℝ)*coeff (n+1) := mul_pos (by positivity) (coeff_pos _)
  have hb : b ≠ 0 := by
    intro h
    have ht := H f
    rw [hf] at ht
    change 0 ≤ ((n+2:ℕ):ℝ)*coeff (n+1)*form (n+1) (Fhat u) (Fhat u)+b^2 at ht
    rw [h,zero_pow (by decide : 2 ≠ 0),add_zero] at ht
    exact ht.not_gt (mul_neg_of_pos_of_neg hc hd)
  have hn : form (n+1) (a • Fhat u-b • w) (a • Fhat u-b • w) < 0 := by
    rw [form_diagonal,hq,mul_zero,sub_zero]
    exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hd.le)
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hb) hw)
  have hz : ⟪V,a • Fhat u-b • w⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hc' := H (a • f-b • g)
  rw [map_sub,map_smul,map_smul,hf,hg,hz,zero_pow (by decide : 2 ≠ 0),add_zero] at hc'
  exact hc'.not_gt (mul_neg_of_pos_of_neg hc hn)

theorem charge_iff (v : CSimplex (n+2)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v) :
    Inequality v ↔ second (n+1) ≤ Mk_val (n+2) := by
  have h : Mk_val (n+1) < Mk_val (n+2) := Mk_val_strict_mono (Nat.lt_succ_self _)
  exact ⟨charge_sufficient,charge_necessary v hv he (eigenspace_above_Mk_prev_symmetric h he)⟩

theorem threshold_iff (v : CSimplex (n+2)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v) :
    Inequality v ↔
      (spectrum ℝ (A_u (units (n+3))) ∩ Ioi (Mk_val (n+2)) = {Mk_val (n+3)} ∧
         gap (n+1) = Mk_val (n+3)-Mk_val (n+2)) := by
  rw [charge_iff v hv he]
  refine ⟨Low.exact_of_second,fun h => ?_⟩
  have hh := h.2
  rw [gap_eq] at hh
  linarith only [hh]

theorem overlap_test (v : CSimplex (n+2)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v)
    (f : CSimplex (n+3)) (hf : ‖toL2 f‖=1)
    (ht : A_u (units (n+3)) (toL2 f) = Mk_val (n+3) • toL2 f)
    (hb : second (n+1) ≤ Mk_val (n+2)) :
    coeff (n+2) * (Mk_val (n+3) - Mk_val (n+2)) ≤
        ((n+3:ℕ):ℝ)*⟪toL2 v,toL2 (integrated f)⟫^2 := by
  have htop : Mk_val (n+2) < Mk_val (n+3) := Mk_val_strict_mono (Nat.lt_succ_self _)
  have h := (charge_iff v hv he).mpr hb f
  have hs := total_fixed f fun i => eigenspace_above_Mk_prev_symmetric htop ht (sw i)
  rw [form,ht,real_inner_smul_right,real_inner_self_eq_norm_sq,hf,total_pair,
      hs,real_inner_smul_right,column_pair] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((n+3:ℕ):ℝ))
  linarith only [h]

theorem extra_of_overlap (v : CSimplex (n+2)) (hv : ‖toL2 v‖=1)
    (he : A_u (units (n+2)) (toL2 v) = Mk_val (n+2) • toL2 v)
    (f : CSimplex (n+3)) (hf : ‖toL2 f‖=1)
    (ht : A_u (units (n+3)) (toL2 f) = Mk_val (n+3) • toL2 f)
    (hb : ((n+3:ℕ):ℝ)*⟪toL2 v,toL2 (integrated f)⟫^2 <
        coeff (n+2) * (Mk_val (n+3) - Mk_val (n+2))) :
    Mk_val (n+2) < second (n+1) := by
  exact lt_of_not_ge fun h => hb.not_ge (overlap_test v hv he f hf ht h)

/-- In each dimension the trial functional can be selected using the actual
unit top eigenfunction of the preceding operator. -/
theorem canonical_test (n : ℕ) :
    ∃ v : CSimplex (n+2), toL2 v = Fhat (units_pos (n+2)) ∧
      (Inequality v ↔
       (spectrum ℝ (A_u (units (n+3))) ∩ Ioi (Mk_val (n+2)) = {Mk_val (n+3)} ∧
        gap (n+1) = Mk_val (n+3)-Mk_val (n+2))) := by
  let hp := units_pos (n+2)
  have htop : Mk_val (n+1) < Mk_val (n+2) := Mk_val_strict_mono (Nat.lt_succ_self _)
  have ht : A_u (units _) (Fhat hp) = Mk_val (n+2) • Fhat hp := (Fhat_spec hp).2.2
  obtain ⟨v,hv⟩ := Low.continuous_eigen hp ((boundary n).trans_lt htop) ht
  exact ⟨v,hv,threshold_iff v (by rw [hv];exact (Fhat_spec hp).1) (by rw [hv];exact ht)⟩

end
end XorOpenProblems.Charge

