module

public import Trace

@[expose] public section

/-!
# An adjacent-dimension bound without any input certificates

This file gives a uniform inequality between the two variational gaps in
successive dimensions. It uses the exact shape identity, including for a
sign-changing continuous eigenvector above the essential spectrum.
-/
namespace XorOpenProblems.Face
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open scoped Classical RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma two_marginals (v f h : E) (hv : ‖v‖ = 1) (hf : f ≠ 0) (hh : h ≠ 0)
    (ho : ⟪f,h⟫ = 0) :
    ⟪f,v⟫^2 / ‖f‖^2 + ⟪h,v⟫^2 / ‖h‖^2 ≤ 1 := by
  let a := ⟪f,v⟫ / ‖f‖^2
  let b := ⟪h,v⟫ / ‖h‖^2
  have hf0 : ‖f‖ ≠ 0 := norm_ne_zero_iff.mpr hf
  have hh0 : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have h₁ : a * ‖f‖^2 = ⟪f,v⟫ := div_mul_cancel₀ _ (pow_ne_zero 2 hf0)
  have h₂ : b * ‖h‖^2 = ⟪h,v⟫ := div_mul_cancel₀ _ (pow_ne_zero 2 hh0)
  have h₃ : a * ⟪f,v⟫ = ⟪f,v⟫^2 / ‖f‖^2 := by unfold a; ring
  have h₄ : b * ⟪h,v⟫ = ⟪h,v⟫^2 / ‖h‖^2 := by unfold b; ring
  have hs := sq_nonneg ‖v-a • f-b • h‖
  rw [norm_sub_sq_real,norm_sub_sq_real,inner_sub_left,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm h v,real_inner_comm f v,ho,hv,norm_smul,norm_smul,
      Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at hs
  linarith only [hs,h₃,h₄,congrArg (fun x => a*x) h₁,congrArg (fun x => b*x) h₂]

lemma scalar_projection (y h v : E) {x c m : ℝ} (hv : ‖v‖ = 1)
    (hx : 0 ≤ x) (hc : 0 ≤ c) (hh : h ≠ 0)
    (h₁ : ⟪h,v⟫ = x*⟪y,v⟫)
    (h₂ : ⟪h,y⟫ = m*‖h‖^2)
    (h₃ : (x+c)*‖y‖^2 ≤ ⟪h,y⟫+c*⟪y,v⟫^2) :
    x*(m*(x+c)-1) ≤ c*(⟪h,v⟫^2 / ‖h‖^2) := by
  have hcs := abs_real_inner_le_norm (h-(x+c) • y) v
  have hsq := mul_self_le_mul_self (abs_nonneg _) hcs
  rw [← sq, ← sq, sq_abs,hv,mul_one,inner_sub_left,real_inner_smul_left,h₁,
    norm_sub_sq_real,real_inner_smul_right,norm_smul, Real.norm_eq_abs, mul_pow,sq_abs] at hsq
  have h₄ : (x+c)*⟪h,y⟫ ≤ ‖h‖^2+c*x*⟪y,v⟫^2 := by
    linarith only [hsq,mul_le_mul_of_nonneg_left h₃ (add_nonneg hx hc)]
  rw [h₂] at h₄
  rw [h₁, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hh) 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left h₄ hx]

variable {n : ℕ}

lemma previous_upper (hu : ∀ i,0 < units (n+2) i) (y : L2Simplex (n+2)) :
    ⟪A_u (units _) y,y⟫ ≤ second n * ‖y‖^2 + gap n * ⟪y,Fhat hu⟫^2 := by
  let v := Fhat hu
  let a := ⟪y,v⟫
  let w := y - a • v
  have hv : ‖v‖ = 1 := (Fhat_spec hu).1
  have he : A_u (units (n+2)) v = Mk_val (n+2) • v := (Fhat_spec hu).2.2
  have hw : w ∈ H_perp hu := by
    rw [mem_H_perp_iff]
    change ⟪y-a • v,v⟫ = 0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv]
    unfold a
    ring
  have hb : ‖A_u (units (n+2)) w‖ ≤ second n * ‖w‖ :=
    (A_u_perp hu).le_opNorm ⟨w,hw⟩
  have hi : ⟪A_u (units (n+2)) w,w⟫ ≤ second n * ‖w‖^2 := by
    have hc := (abs_real_inner_le_norm (A_u (units _) w) w).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
    linarith only [(le_abs_self _).trans hc]
  have hs : ⟪A_u (units _) y,v⟫ = ⟪y,A_u (units _) v⟫ :=
    A_u_isSymmetric (units _) y v
  rw [he,real_inner_smul_right] at hs
  have ho : ⟪v,y⟫ = a := real_inner_comm y v
  have hn : ‖w‖^2 = ‖y‖^2 - a^2 := by
    unfold w
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
        mul_pow,sq_abs,hv]
    unfold a
    ring
  rw [hn] at hi
  unfold w at hi
  rw [map_sub,map_smul,he,inner_sub_left,inner_sub_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hv,hs,ho] at hi
  rw [gap_eq]
  change _ ≤ _ + _ * a^2
  change ⟪A_u (units _) y,y⟫ - a * (Mk_val (n+2)*a) -
    (a*(Mk_val (n+2)*a)-a*(a*(Mk_val (n+2)*1^2))) ≤ _ at hi
  linarith only [hi]

lemma marginal_above {lam : ℝ} {f : CSimplex (n+3)}
    (hne : toL2 f ≠ 0) (hl : Mk_val (n+2) < lam)
    (he : A_u (units (n+3)) (toL2 f) = lam • toL2 f) :
    let h := toL2 (integrated f)
    let x := lam-Mk_val (n+2)
    h ≠ 0 ∧ x*((↑(n+3:ℕ):ℝ)*(x+gap n)-1) ≤
      gap n * (⟪h,Fhat (units_pos (n+2))⟫^2 / ‖h‖^2) := by
  intro h x
  let y := toL2 (section0 f)
  let u := units_pos (n+2)
  let v := Fhat u
  have hv : A_u (units _) v = Mk_val (n+2) • v := (Fhat_spec u).2.2
  have hs : ∀ σ,permL2 σ (toL2 f) = toL2 f :=
    eigenspace_above_Mk_prev_symmetric hl he
  have hi : ⟪h,y⟫ = lam*‖toL2 f‖^2 := by
    unfold h y
    rw [real_inner_comm, inner_section, trace_pair _ f he]
  have heq : ⟪h,y⟫ = (↑(n+3:ℕ):ℝ)*‖h‖^2 := by
    have hu := Low.sum_line_pair hs hs
    rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,← inner_integrated,
        real_inner_self_eq_norm_sq] at hu
    exact hi.trans hu
  have hh : h ≠ 0 := by
    intro hz
    have hp : 0 < lam := (Mk_val_nonneg _).trans_lt hl
    rw [hz,inner_zero_left] at hi
    exact (mul_pos hp (pow_pos (norm_pos_iff.mpr hne) 2)).ne hi
  have hy : h = lam • y - A_u (units _) y := (section_equation f he).symm
  have hp : 0 ≤ gap n := by
    rw [gap_eq]
    exact sub_nonneg.mpr (lambda2_lt_M_var u).le
  refine ⟨hh, scalar_projection y h v (Fhat_spec u).1 (sub_nonneg.mpr hl.le) hp hh ?_ heq ?_⟩
  · have hb : ⟪A_u (units _) y,v⟫ = ⟪y,A_u (units _) v⟫ :=
      A_u_isSymmetric (units _) y v
    rw [hy,inner_sub_left,real_inner_smul_left,hb,hv,real_inner_smul_right]
    unfold x
    ring
  · rw [hy,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hbound := previous_upper u y
    unfold x
    rw [gap_eq] at hbound ⊢
    linarith only [hbound]


/-- A bound on the excess of the second spectral level in dimension n+3.
The right-hand side is small when the top increment is close to 1/(n+3). -/
theorem adjacent_excess (n : ℕ) :
    let d := Mk_val (n+3) - Mk_val (n+2)
    let x := second (n+1) - Mk_val (n+2)
    let N : ℝ := ↑(n+3:ℕ)
    x*(N*(x+gap n)-1) ≤ (1-N*d)*(d+gap n) := by
  intro d x N
  have hprev : 0 ≤ gap n := by
    rw [gap_eq]
    exact sub_nonneg.mpr (lambda2_lt_M_var (units_pos (n+2))).le
  have htop : Mk_val (n+2) < Mk_val (n+3) := Mk_val_strict_mono (Nat.lt_succ_self _)
  by_cases hh : Mk_val (n+2) < second (n+1)
  · let u := units_pos (n+3)
    let v := Fhat u
    have hT : A_u (units (n+3)) v = Mk_val (n+3) • v := (Fhat_spec u).2.2
    obtain ⟨w,hne,how,hew,hsw⟩ := second_symmetric hh
    obtain ⟨f,hf⟩ := Low.continuous_eigen u ((boundary (n+1)).trans_lt htop) hT
    obtain ⟨k,hk⟩ := Low.continuous_eigen u ((boundary (n+1)).trans_lt hh) hew
    have hnf : toL2 f ≠ 0 := by
      rw [hf]
      exact norm_ne_zero_iff.mp (by rw [(Fhat_spec u).1];norm_num)
    have hnk : toL2 k ≠ 0 := by rw [hk];exact hne
    have he1 : A_u (units _) (toL2 f) = Mk_val (n+3) • toL2 f := by rw [hf];exact hT
    have he2 : A_u (units _) (toL2 k) = second (n+1) • toL2 k := by rw [hk];exact hew
    have h1 := marginal_above (n := n) hnf htop he1
    have h2 := marginal_above (n := n) hnk hh he2
    dsimp only at h1 h2
    have ho : ⟪toL2 (integrated k), toL2 (integrated f)⟫ = 0 := by
      rw [inner_integrated,hf,hk]
      have hs := Low.sum_line_pair hsw (eigenspace_above_Mk_prev_symmetric htop hT)
      rw [hew,real_inner_smul_left,how,mul_zero] at hs
      exact (mul_eq_zero.mp hs.symm).resolve_left (by positivity)
    have hB := two_marginals (Fhat (units_pos (n+2))) _ _
      (Fhat_spec (units_pos (n+2))).1 h2.1 h1.1 ho
    unfold x N d
    linarith only [h1.2,h2.2,mul_le_mul_of_nonneg_left hB hprev]
  · have hx : x = 0 := sub_eq_zero.mpr (le_antisymm (le_of_not_gt hh)
        ((boundary (n+1)).symm.le.trans (B_const_le_lambda2 (units_pos (n+3)))))
    have hN : 0 < N := by unfold N;positivity
    have hd : d ≤ 1/N := Mk_val_increment_le_inv (n+2)
    have hcost : 0 ≤ 1-N*d := sub_nonneg.mpr (by
      rw [mul_comm]
      exact (le_div_iff₀ hN).mp hd)
    rw [hx,zero_mul]
    exact mul_nonneg hcost (add_nonneg (sub_nonneg.mpr htop.le) hprev)

/-- Equivalent form stated only with the top increment and the two gaps. -/
theorem adjacent_gap (n : ℕ) :
    let d := Mk_val (n+3) - Mk_val (n+2)
    let x := d - gap (n+1)
    let N : ℝ := ↑(n+3:ℕ)
    x*(N*(x+gap n)-1) ≤ (1-N*d)*(d+gap n) := by
  intro d x N
  have hx : x = second (n+1) - Mk_val (n+2) := by
    unfold x d
    rw [gap_eq]
    ring
  rw [hx]
  exact adjacent_excess n

end
end XorOpenProblems.Face

