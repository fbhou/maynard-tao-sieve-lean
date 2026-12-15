module

public import WeightedResidual

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Pairings of two lifts use the global threshold. The residual tested
against a free vector may use the local deletion norm instead. -/
variable {n : ℕ} {a m : ℝ} {p q : ℝ → ℝ}

def interaction (u : Fin (n+1) → ℝ) (m : ℝ) (i j : Fin (n+1))
    (v : Fin (n+1) → CSimplex n) :=
  node i (v i) * frozen u m j (v j) -
    (u j • A_C_op j (node i (v i))) * node j (v j)

lemma smooth_interaction (u : Fin (n+1) → ℝ) (m : ℝ)
    {v : Fin (n+1) → CSimplex n} (hv : ∀ i,Smooth (v i)) (i j : Fin (n+1)) :
    Smooth (interaction u m i j v) :=
  (((hv i).node i).mul (smooth_frozen u m j (hv j))).sub
    (((((hv i).node i).axis j).smul _).mul ((hv j).node j))

theorem wave_cross {u : Fin (n+1) → ℝ} {i j : Fin (n+1)} (hji : j ≠ i)
    (v : Fin (n+1) → CSimplex n) (hp : BFn p) (hq : BFn q) :
    form u m (wave i (v i) hp) (wave j (v j) hq) =
       ∫ x, p (x i)*q (x j)*extSimplex (interaction u m i j v) x := by
  let w := wave i (v i) hp
  let z := wave j (v j) hq
  have h : ⟪w,A_op j z⟫ = ⟪A_op j w,z⟫ := (A_op_isSymmetric _ _ _).symm
  change form u m w z = _
  rw [←diff_pair,diff_split u m j,inner_sub_right,real_inner_smul_right,h,L2.inner_def,L2.inner_def,
    ←integral_const_mul,←integral_sub (L2.integrable_inner (𝕜:=ℝ) _ _)
      ((L2.integrable_inner (𝕜:=ℝ) _ _).const_mul _),
    ←integral_indicator (simplex_measurableSet _)]
  have h₁ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_ae i (v i) hp)
  have h₂ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_ae j (v j) hq)
  have h₃ := (ae_restrict_iff' (simplex_measurableSet _)).mp (hold_ae u m j (v j) hq)
  have h₄ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_axis hji (v i) hp)
  apply integral_congr_ae
  filter_upwards [h₁,h₂,h₃,h₄] with x hx hy hz hw
  by_cases hm : x ∈ simplex (n+1)
  · unfold w z
    simp only [indicator_of_mem hm,Real.inner_apply,hx hm,hy hm,hz hm,hw hm,atom,
      extSimplex_of_mem _ hm]
    let y : simplex (n+1) := ⟨x,hm⟩
    change (p (x i)*node i (v i) y)*(q (x j)*frozen u m j (v j) y) -
      u j*(p (x i)*A_C_op j (node i (v i)) y*(q (x j)*node j (v j) y)) =
      p (x i)*q (x j)*(node i (v i) y*frozen u m j (v j) y-
         u j*A_C_op j (node i (v i)) y*node j (v j) y)
    ring
  rw [indicator_of_notMem hm,extSimplex_of_notMem _ hm,mul_zero]

lemma wave_support (u : Fin (n+1) → ℝ) (m : ℝ) (i : Fin (n+1)) (v : CSimplex n)
    (hp : Local a p) (h0 : MeanZero a p) :
    band i a (diffOp u m (wave i v hp.toBFn)) = diffOp u m (wave i v hp.toBFn) := by
  rw [diff_split u m i,map_sub,map_smul,line_band i v hp h0,hold,map_sub,map_smul,
    ←core_comm,wave_band i v hp]

def PairCost (u : Fin (n+1) → ℝ) (m : ℝ) (v : Fin (n+1) → CSimplex n) (i j : Fin (n+1)) (C : ℝ) :=
  j ≠ i → ∀ (a : ℝ), 0 < a → a ≤ 1/4 → ∀ (p q : ℝ → ℝ)
    (hp : Local a p) (hq : Local a q), MeanZero a p → MeanZero a q →
    |form u m (wave i (v i) hp.toBFn) (wave j (v j) hq.toBFn)| ≤ C*a*(bill a p + bill a q)

theorem cross_costs (u : Fin (n+2) → ℝ) (m : ℝ)
    {v : Fin (n+2) → CSimplex (n+1)} (hv : ∀ i,Smooth (v i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, PairCost u m v i j C := by
  have hex (i j : Fin (n+2)) : ∃ C, 0 ≤ C ∧ PairCost u m v i j C := by
    refine i.succAboveCases ?_ ?_ j
    · exact ⟨0,le_rfl,fun h => (h rfl).elim⟩
    intro l
    obtain ⟨C,hC,hK⟩ := two_kernel i l _ (smooth_interaction u m hv i (i.succAbove l))
    refine ⟨2*C,by positivity,?_⟩
    intro hi a ha ha' p q hp hq h₀ h₁
    rw [wave_cross hi v,integral_two i l _ hp hq]
    exact edge_bound (hK a ha ha') ha.le hp.toBFn hq.toBFn h₀ h₁
  have hm (i j : Fin (n+2)) (x y : ℝ) (h : x ≤ y)
      (hx : PairCost u m v i j x) : PairCost u m v i j y := by
    intro hi a ha ha' p q hp hq h₀ h₁
    exact (hx hi a ha ha' p q hp hq h₀ h₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha.le)
        (add_nonneg (bill_nonneg _ _) (bill_nonneg _ _)))
  exact uniform_constants (fun i C => ∀ j, PairCost u m v i j C)
    (fun i => uniform_constants _ (hex i) (hm i))
    (fun i x y h hx j => hm i j x y h (hx j))

variable {u : Fin (n+2) → ℝ} {v : Fin (n+2) → CSimplex (n+1)}

def LiftCost (u : Fin (n+2) → ℝ) (v : Fin (n+2) → CSimplex (n+1)) (i : Fin (n+2)) (C : ℝ) :=
  ∀ (a : ℝ), 0 < a → a ≤ 1/4 → ∀ (p : ℝ → ℝ)
    (hp : Local a p), MeanZero a p →
    ‖diffOp u (M_var (delWeight u i)) (wave i (v i) hp.toBFn)‖^2 ≤ C*a*bill a p

theorem lift_costs (hv : ∀ i,Smooth (v i))
    (he : ∀ i,A_u_C (delWeight u i) (v i) = M_var (delWeight u i) • v i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, LiftCost u v i C := by
  apply uniform_constants (LiftCost u v)
  · intro i
    obtain ⟨L,_,h⟩ := frozen_bound i (hv i) (he i)
    have hv' := vol_pos (n+1)
    have hd := diagCost_nonneg (v i)
    refine ⟨2*(L^2*vol (n+1)+(u i)^2*4*diagCost (v i)),by positivity,?_⟩
    intro a ha ha' p hp h0
    let f := wave i (v i) hp.toBFn
    let M := M_var (delWeight u i)
    have hb : ‖diffOp u M f‖^2 ≤ (‖hold u M i f‖+‖u i • A_op i f‖)^2 := by
      rw [diff_split u M i]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le _ _)
    have hz := (sq_nonneg (‖hold u M i f‖-‖u i • A_op i f‖))
    have hw : ‖u i • A_op i f‖^2 ≤ (u i)^2*(4*diagCost (v i)*a*bill a p) := by
      rw [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
      exact mul_le_mul_of_nonneg_left (wave_line_sq i (v i) hp h0 ha.le ha') (sq_nonneg _)
    unfold f at hb hz hw
    unfold M at hb hz
    linarith only [hb,hz,hold_sq i (v i) h hp,hw]
  intro i x y h hx a ha ha' p hp h0
  exact (hx a ha ha' p hp h0).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ha.le) (bill_nonneg _ _))

lemma lift_lower (hu : ∀ i,0 < u i) (i : Fin (n+2)) (w : CSimplex (n+1))
    (hp : Local a p) (h0 : MeanZero a p) (ha : 0 ≤ a) (ha' : a ≤ 1/4) :
    (M_var (delWeight u i)*halfMass w - (u i*4*diagCost w)*a)*bill a p ≤
        form u (B_const u) (wave i w hp.toBFn) (wave i w hp.toBFn) := by
  let f := wave i w hp.toBFn
  have hs := core_slice hu i f
  have hw := (le_abs_self _).trans (edge_bound (gram_kernel i w ha') ha
    hp.toBFn hp.toBFn h0 h0)
  rw [← wave_diag i w hp] at hw
  have hm := mul_le_mul_of_nonneg_left (lift_coord i w hp (by linarith))
    (M_var_nonneg (delWeight u i))
  rw [form,weighted_split u i,inner_add_right,real_inner_smul_right,inner_A_op_self,
    real_inner_self_eq_norm_sq]
  have ht := mul_le_mul_of_nonneg_right (M_var_delWeight_le_B_const u i) (sq_nonneg ‖f‖)
  unfold f at hs ht
  linarith only [hs,ht,hm,mul_le_mul_of_nonneg_left hw (hu i).le]

end
end XorOpenProblems.Weighted
