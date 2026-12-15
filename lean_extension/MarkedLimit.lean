module

public import MarkedBound

@[expose] public section

namespace XorOpenProblems.Marked
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A weighted spike in the added position. Its weak interaction is carried
by one column, independently of the multiplicity of the maximizing deletion. -/

open XorOpenProblems.Charge

variable {n : ℕ} {u : Fin (n+2) → ℝ} {q : ℝ}

def defect (u : Fin (n+2) → ℝ) (q : ℝ) (f g : L2Simplex (n+3)) :=
  M_var u * ⟪f,g⟫ - ⟪f,A_u (Fin.snoc u q) g⟫

lemma field_apply {d : ℕ} (w : Fin (d+1) → ℝ) (f : CSimplex (d+1)) (x : simplex (d+1)) :
    A_u_C w f x = ∑ i,w i * A_C_op i f x := by
  simp only [A_u_C,sum_apply,smul_apply,smul_eq_mul]

lemma field (u : Fin (n+2) → ℝ) (q : ℝ) (f : CSimplex (n+3)) :
    section0 (A_u_C (Fin.snoc u q) f) =
      A_u_C u (section0 f) + q • integrated f := by
  ext y
  change A_u_C (Fin.snoc u q) f (embedZero _ y) =
    A_u_C u (section0 f) y + q * A_C_op (Fin.last _) f (embedZero _ y)
  rw [field_apply,Fin.sum_univ_castSucc,field_apply]
  simp only [Fin.snoc_castSucc,Fin.snoc_last,line_trace]

lemma spike_limit (v : CSimplex (n+2))
    (he : A_u u (toL2 v) = M_var u • toL2 v) (h : CSimplex (n+3)) (q : ℝ) :
    Tendsto (fun k => defect u q (toL2 (trial v k)) (toL2 h)) atTop
       (𝓝 (-q*⟪toL2 (column v),toL2 h⟫)) := by
  have ht := ((trial_pair v h).const_mul (M_var u)).sub
    (trial_pair v (A_u_C (Fin.snoc u q) h))
  have hs : ⟪A_u u (toL2 v),toL2 (section0 h)⟫ =
    ⟪toL2 v,A_u u (toL2 (section0 h))⟫ := A_u_isSymmetric _ _ _
  rw [field,map_add,map_smul,inner_add_right,toL2_A_u_C,toL2_A_u_C,← hs,he,
      real_inner_smul_left,real_inner_smul_right,← column_pair,sub_add_eq_sub_sub,
      sub_self,zero_sub,← neg_mul] at ht
  exact ht

def discrepancy (u : Fin (n+2) → ℝ) (v : CSimplex (n+2)) (k : ℕ) : CSimplex (n+3) :=
  M_var u • trial v k - A_u_C (Fin.snoc u 0) (trial v k)

lemma discrepancy_bound (v : CSimplex (n+2))
    (he : A_u u (toL2 v) = M_var u • toL2 v)
    (k : ℕ) (x : simplex (n+3)) :
    ‖discrepancy u v k x‖ ≤ ∑ i,‖u i‖*(2*‖v‖) := by
  let Y := atZero (Fin.last (n+2)) x
  have hc : A_u_C u v = M_var u • v := by
    apply toL2_injective
    rw [toL2_A_u_C,he,map_smul]
  have hv : ∑ i : Fin (n+2),u i*A_C_op i.castSucc (column v) Y =
      M_var u * column v x := by
    have ha : A_u_C u v (down _ x) = M_var u * v (down _ x) := by rw [hc];rfl
    unfold Y
    rw [zero_down]
    simp_rw [line_trace,column_face]
    rw [←field_apply]
    exact ha
  let C := fun i : Fin (n+2) => u i*(spike (n+2) k x *
    (A_C_op i.castSucc (column v) Y - A_C_op i.castSucc (column v) x))
  have hq : discrepancy u v k x = ∑ i,C i := by
    change M_var u*(spike (n+2) k x*column v x) -
      A_u_C (Fin.snoc u 0) (trial v k) x = _
    unfold C
    rw [field_apply,Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
    simp_rw [off_line _ (Fin.castSucc_ne_last _),mul_left_comm (u _) (spike _ _ x),
      ← Finset.mul_sum,mul_sub (u _),Finset.sum_sub_distrib,hv]
    ring
  rw [hq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  unfold C
  rw [norm_mul,norm_mul,spike_value,Real.norm_of_nonneg (pulse_nonneg _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hb := column_change i.castSucc (Fin.castSucc_ne_last i) v x
  refine (mul_le_mul_of_nonneg_left hb (pulse_nonneg k _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (pulse_mul k (x.2.1 (Fin.last (n+2)))) (norm_nonneg v)]

theorem spike_bounded (v : CSimplex (n+2)) (he : A_u u (toL2 v) = M_var u • toL2 v)
    (hq : 0 < q) :
    ∃ C, ∀ k, defect u q (toL2 (trial v k)) (toL2 (trial v k)) ≤ C := by
  let c := ‖v‖ * (∑ i,‖u i‖*(2*‖v‖))
  let h := BoundedContinuousFunction.const (↥(simplex (n+3))) c
  obtain ⟨C,hC⟩ := (spike_weak h).bddAbove_range
  refine ⟨C,fun k => ?_⟩
  let f := trial v k
  have hb : defect u q (toL2 f) (toL2 f) ≤ ⟪toL2 f,toL2 (discrepancy u v k)⟫ := by
    rw [defect,discrepancy,map_sub,map_smul,toL2_A_u_C,inner_sub_right,real_inner_smul_right]
    apply sub_le_sub_left
    rw [inner_A_u_self,inner_A_u_self]
    apply Finset.sum_le_sum
    intro i _
    have hj : 0 ≤ J_func i (toL2 f) := integral_nonneg fun _ => sq_nonneg _
    apply mul_le_mul_of_nonneg_right _ hj
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simpa using hq.le
    · simp
  refine hb.trans (le_trans ?_ (hC (Set.mem_range_self k)))
  rw [inner_ext]
  simp_rw [← ext_mult]
  refine integral_mono (extSimplex_integrable_vol _) (extSimplex_integrable_vol _) (fun x => ?_)
  by_cases hx : x ∈ simplex (n+3)
  · rw [extSimplex_of_mem _ hx,extSimplex_of_mem _ hx]
    let y : simplex (n+3) := ⟨x,hx⟩
    change spike (n+2) k y * column v y * discrepancy u v k y ≤ spike (n+2) k y * c
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pulse_nonneg k _)
    refine (le_abs_self _).trans ?_
    rw [abs_mul,← Real.norm_eq_abs,←Real.norm_eq_abs]
    exact mul_le_mul (v.norm_coe_le_norm (down _ y)) (discrepancy_bound v he k y)
      (norm_nonneg _) (norm_nonneg _)
  rw [extSimplex_of_notMem _ hx,extSimplex_of_notMem _ hx]

end
end XorOpenProblems.Marked

