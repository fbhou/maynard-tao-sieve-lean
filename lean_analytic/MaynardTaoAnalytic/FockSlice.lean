module

public import MaynardTaoAnalytic.FockRadius

@[expose] public section

namespace MaynardTaoAnalytic.Fock
open Real Filter MeasureTheory
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The radius-wise operator bound and symmetry on the cone. -/
open Set
variable {n : ℕ} {t b : ℝ} {f g : State (n+1)}

lemma K_point (hf : Good b f) (i : Fin (n+1)) (ht : 0 < t)
    {x : Vec (n+1)} (hx : x ∈ simplex (n+1)) :
    K i f (point t x) = t * A_raw i (fun y => f (point t y)) x := by
  obtain ⟨hs,hu⟩ := (point_mem ht x).mpr hx
  rw [K,ite_eq_left ⟨hs,hu i⟩]
  let y (a : ℝ) := i.insertNth (α := fun _ => ℝ) a (fun j => x (i.succAbove j))
  have hmove (a : ℝ) : move i (point t x) a = point t (y (t⁻¹*a)) := by
    have he : (move i (point t x) a).2 = (point t (y (t⁻¹*a))).2 := by
      ext j
      refine i.succAboveCases ?_ ?_ j
      · simp only [move,Function.update_self,point,Pi.smul_apply,smul_eq_mul,y,
          Fin.insertNth_apply_same,mul_inv_cancel_left₀ ht.ne']
      · intro l
        simp only [move,Function.update_of_ne (i.succAbove_ne l),point,Pi.smul_apply,y,
          Fin.insertNth_apply_succAbove]
    refine Prod.ext ?_ he
    have h := rad_move i (point t x) a
    rw [rad_point] at h
    unfold rad at h
    rw [he] at h
    exact eq_sub_of_add_eq h
  let F (a : ℝ) := onSimplex (n+1) (fun z => f (point t z)) (y a)
  have he (a : ℝ) : f (move i (point t x) a) = F (t⁻¹*a) := by
    unfold F;rw [hmove,onSimplex]
    by_cases hy : y (t⁻¹*a) ∈ simplex (n+1)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy];exact hf.off ht hy
  simp_rw [he]
  have hsc := Measure.integral_comp_inv_smul_of_nonneg (μ := (volume : Measure ℝ)) F ht.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at hsc
  exact hsc

lemma Good.K_sec (hf : Good b f) (i : Fin (n+1)) (ht : 0 < t) :
    (hf.K i).sec t = t • A_op i (hf.sec t) := by
  apply Lp.ext
  filter_upwards [(hf.K i).sec_ae t,Lp.coeFn_smul t (A_op i (hf.sec t)),
    A_op_ae_eq i (hf.sec t),A_raw_ae_congr i (hf.sec_ae t),
    ae_restrict_mem (simplex_measurableSet _)] with x h₁ h₂ h₃ h₄ hx
  rw [h₁,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul,K_point hf i ht hx]

lemma Good.H_sec (hf : Good b f) (ht : 0 < t) :
    hf.H.sec t = t • A_u (fun _ => 1) (hf.sec t) := by
  have he : hf.H.sec t = ∑ i, (hf.K i).sec t := by
    apply Lp.ext
    refine (hf.H.sec_ae t).trans (EventuallyEq.symm ?_)
    refine (Lp.coeFn_fun_finsetSum Finset.univ (fun i => (hf.K i).sec t)).trans ?_
    filter_upwards [eventually_all.mpr (fun i => (hf.K i).sec_ae t)] with x hx
    exact Finset.sum_congr rfl fun i _ => hx i
  simp only [he,hf.K_sec _ ht,A_u,sum_apply,one_smul,Finset.smul_sum]

theorem K_symm (hf : Good b f) (hg : Good b g) (i : Fin (n+1)) :
    pair f (K i g) = pair (K i f) g := by
  rw [pair_radius hf (hg.K i),pair_radius (hf.K i) hg]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hf.K_sec i ht,hg.K_sec i ht,inner_smul_right,real_inner_smul_left,
    show ⟪A_op i (hf.sec t),hg.sec t⟫ = ⟪hf.sec t,A_op i (hg.sec t)⟫ from A_op_isSymmetric i _ _]

theorem H_symm (hf : Good b f) (hg : Good b g) :
    pair f (H g) = pair (H f) g := by
  rw [pair_H hf hg,swap_pair (H f),pair_H hg hf]
  exact Finset.sum_congr rfl fun i _ => (K_symm hf hg i).trans (swap_pair _ _)

theorem H_upper (hf : Good b f) :
    pair f (H f) ≤ Mk_val (n+1) * pair f (R f) := by
  rw [pair_radius hf hf.H,pair_radius hf hf.R,← integral_const_mul]
  refine setIntegral_mono_on (pair_radius_int hf hf.H) ((pair_radius_int hf hf.R).const_mul _)
    measurableSet_Ioi fun t ht => ?_
  change 0 < t at ht
  rw [hf.H_sec ht,hf.R_sec,inner_smul_right,inner_smul_right,real_inner_self_eq_norm_sq]
  have h : ⟪hf.sec t,A_u (fun _ => 1) (hf.sec t)⟫ ≤ Mk_val (n+1)*‖hf.sec t‖^2 :=
    inner_A_u_le_M_var _ _
  linarith [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t^(n+1)*t)]

theorem H_eigen (hf : Good b f) {T : ℝ}
    (he : ∀ t, 0 < t → A_u (fun _ => 1) (hf.sec t) = T • hf.sec t) (hg : Good b g) :
    pair g (H f) = T * pair g (R f) := by
  rw [pair_radius hg hf.H,pair_radius hg hf.R,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [hf.H_sec ht,hf.R_sec,he _ ht,inner_smul_right,inner_smul_right,inner_smul_right]
  ring

end
end MaynardTaoAnalytic.Fock
