module

public import MarkedLimit

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Exact criterion for arbitrary positive core weights. -/
open XorOpenProblems.Charge

variable {n : ℕ} {u : Fin (n+2) → ℝ} {q : ℝ}

def Test (u : Fin (n+2) → ℝ) (q : ℝ) (v : CSimplex (n+2)) :=
  ∀ f : CSimplex (n+3), ⟪toL2 f,A_u (Fin.snoc u q) (toL2 f)⟫ ≤
      M_var u*‖toL2 f‖^2+q*⟪toL2 (column v),toL2 f⟫^2

lemma test_sufficient (hu : ∀ i,0 < u i) (hq : 0 < q) {v : CSimplex (n+2)}
    (h : Test u q v) : lambda2 (snoc_positive hu hq) = M_var u := by
  have hb := (marked_lower u q).trans (B_const_le_lambda2 (snoc_positive hu hq))
  exact le_antisymm (isolated_bound (snoc_positive hu hq) (M_var_nonneg _)
    (hb.trans_lt (lambda2_lt_M_var _)) (extend_bound _ _ _ h)) hb

lemma def_symm (u : Fin (n+2) → ℝ) (q : ℝ) (x y : L2Simplex (n+3)) :
    defect u q x y = defect u q y x := by
  unfold defect
  have h : ⟪A_u (Fin.snoc u q) x,y⟫ = ⟪x,A_u (Fin.snoc u q) y⟫ := A_u_isSymmetric _ _ _
  rw [← h,real_inner_comm y x, real_inner_comm y (A_u _ x)]

def pivot (u : Fin (n+2) → ℝ) (q : ℝ) (y x z : L2Simplex (n+3)) :=
  (-defect u q y y)*defect u q x z+defect u q x y*defect u q z y

lemma pivot_symm (u : Fin (n+2) → ℝ) (q : ℝ) (y x z : L2Simplex (n+3)) :
    pivot u q y x z = pivot u q y z x := by
  unfold pivot
  rw [def_symm u q x z,mul_comm (defect _ _ x y)]

lemma pivot_add (u : Fin (n+2) → ℝ) (q : ℝ) (y x z w : L2Simplex (n+3)) :
    pivot u q y (x+z) w = pivot u q y x w + pivot u q y z w := by
  simp only [pivot,defect,inner_add_left]
  ring

lemma def_diag (u : Fin (n+2) → ℝ) (q a b : ℝ) (f g : L2Simplex (n+3)) :
    defect u q (a • f-b • g) (a • f-b • g) =
      a^2 * defect u q f f - 2*a*b * defect u q f g + b^2 * defect u q g g := by
  have hs := def_symm u q g f
  simp only [defect,map_sub,map_smul,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right] at *
  linarith only [congrArg (fun z => a*b*z) hs]

lemma pivot_psd (hu : ∀ i,0 < u i) (hq : 0 < q)
    (hb : lambda2 (snoc_positive hu hq) = M_var u)
    (y : L2Simplex (n+3)) (hy : defect u q y y < 0) (x : L2Simplex (n+3)) :
    0 ≤ pivot u q y x x := by
  let v := Fhat (snoc_positive hu hq)
  have h (z : L2Simplex (n+3)) (h₀ : ⟪z,v⟫=0) : 0 ≤ defect u q z z := by
    have hw := loss_perp (snoc_positive hu hq) z
    change ⟪z,Fhat (snoc_positive hu hq)⟫ = 0 at h₀
    rw [spectralGap,hb,h₀,zero_pow (by decide : 2 ≠ 0),sub_zero] at hw
    rw [defect,real_inner_self_eq_norm_sq]
    linarith only [hw]
  let a := ⟪y,v⟫
  let b := ⟪x,v⟫
  have ha : a ≠ 0 := fun h₀ => hy.not_ge (h y h₀)
  have ho : ⟪a • x-b • y,v⟫=0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_smul_left]
    exact sub_eq_zero.mpr (mul_comm _ _)
  have hx := h _ ho
  rw [def_diag] at hx
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_ne_zero ha)
  have hi := add_nonneg (mul_nonneg (neg_nonneg.mpr hy.le) hx)
    (sq_nonneg (a*defect u q x y-b*defect u q y y))
  unfold pivot
  linarith only [hi]

theorem test_necessary (hu : ∀ i,0 < u i) (hq : 0 < q)
    {v : CSimplex (n+2)} (hv : toL2 v = Fhat hu)
    (hb : lambda2 (snoc_positive hu hq) = M_var u) : Test u q v := by
  intro y
  have he : A_u u (toL2 v) = M_var u • toL2 v := by rw [hv,(Fhat_spec hu).2.2]
  have hn : ‖toL2 v‖ = 1 := by rw [hv,(Fhat_spec hu).1]
  by_cases h : 0 ≤ defect u q (toL2 y) (toL2 y)
  · rw [defect,real_inner_self_eq_norm_sq] at h
    exact (sub_nonneg.mp h).trans (le_add_of_nonneg_right (mul_nonneg hq.le (sq_nonneg _)))
  have hp := pivot_psd hu hq hb (toL2 y) (lt_of_not_ge h)
  let f := fun k => toL2 (trial v k)
  let d := defect u q (toL2 y) (toL2 y)
  let a := ⟪toL2 (column v),toL2 y⟫
  let L := fun i => -d * (-q*⟪toL2 (column v),f i⟫)+
      (-q*a)*defect u q (f i) (toL2 y)
  obtain ⟨C,hC⟩ := spike_bounded v he hq
  obtain ⟨B,hB⟩ := ((spike_limit v he y q).pow 2).bddAbove_range
  have hcost (k : ℕ) : pivot u q (toL2 y) (f k) (f k) ≤ -d*C+B := by
    rw [pivot,←sq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hC k)
      (neg_nonneg.mpr (lt_of_not_ge h).le)) (hB (Set.mem_range_self k))
  have hi (i : ℕ) : Tendsto (fun j => pivot u q (toL2 y) (f i) (f j)) atTop (𝓝 (L i)) := by
    simp_rw [pivot_symm u q (toL2 y) (f i)]
    exact ((spike_limit v he (trial v i) q).const_mul (-d)).add
      ((spike_limit v he y q).mul_const _)
  have ht : Tendsto (fun i => ⟪toL2 (column v),f i⟫) atTop (𝓝 1) := by
    have hw := trial_pair v (column v)
    rw [column_face,real_inner_self_eq_norm_sq,hn,one_pow] at hw
    exact hw.congr fun i => real_inner_comm _ _
  have hl : Tendsto L atTop (𝓝 (-d * (-q*1)+(-q*a)*(-q*a))) :=
    ((ht.const_mul (-q)).const_mul (-d)).add ((spike_limit v he y q).const_mul (-q*a))
  have hw := nonneg_iterated_limit (pivot u q (toL2 y)) (pivot_symm _ _ _) (pivot_add _ _ _)
    hp f L hcost hi hl
  have hx : 0 ≤ d+q*a^2 := by
    apply nonneg_of_mul_nonneg_right _ hq
    linarith only [hw]
  unfold d defect a at hx
  rw [real_inner_self_eq_norm_sq] at hx
  linarith only [hx]

theorem test_iff (hu : ∀ i,0 < u i) (hq : 0 < q)
    {v : CSimplex (n+2)} (hv : toL2 v = Fhat hu) :
    Test u q v ↔ lambda2 (snoc_positive hu hq) = M_var u :=
  ⟨test_sufficient hu hq, test_necessary hu hq hv⟩

end
end XorOpenProblems.Marked

