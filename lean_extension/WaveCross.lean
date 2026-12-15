module

public import WaveError

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Estimates uniform over the finitely many positions. -/
variable {n : ℕ} {a : ℝ} {p q : ℝ → ℝ}

def interaction (i j : Fin (n+1)) (v : CSimplex n) :=
  node i v * frozen j v - (A_C_op j (node i v)) * node j v

lemma smooth_interaction {v : CSimplex n} (hv : Smooth v) (i j : Fin (n+1)) :
    Smooth (interaction i j v) :=
  ((hv.node i).mul (smooth_frozen j hv)).sub (((hv.node i).axis j).mul (hv.node j))

theorem wave_cross {i j : Fin (n+1)} (hji : j ≠ i) (v : CSimplex n)
    (hp : BFn p) (hq : BFn q) :
    form n (wave i v hp) (wave j v hq) =
       ∫ x, p (x i)*q (x j)*extSimplex (interaction i j v) x := by
  let u := wave i v hp
  let z := wave j v hq
  have h : ⟪u,A_op j z⟫ = ⟪A_op j u,z⟫ := (A_op_isSymmetric _ _ _).symm
  change form n u z = _
  rw [←diff_pair,diff_split j, inner_sub_right,h,L2.inner_def,L2.inner_def,
    ←integral_sub (L2.integrable_inner (𝕜:=ℝ) _ _) (L2.integrable_inner (𝕜:=ℝ) _ _),
    ←integral_indicator (simplex_measurableSet _)]
  have h₁ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_ae i v hp)
  have h₂ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_ae j v hq)
  have h₃ := (ae_restrict_iff' (simplex_measurableSet _)).mp (hold_ae j v hq)
  have h₄ := (ae_restrict_iff' (simplex_measurableSet _)).mp (wave_axis hji v hp)
  apply integral_congr_ae
  filter_upwards [h₁,h₂,h₃,h₄] with x hx hy hz hw
  by_cases hm : x ∈ simplex (n+1)
  · unfold u z
    simp only [indicator_of_mem hm,Real.inner_apply,hx hm,hy hm,hz hm,hw hm,atom,
      extSimplex_of_mem _ hm]
    let y : simplex (n+1) := ⟨x,hm⟩
    change (p (x i)*node i v y)*(q (x j)*frozen j v y) -
      p (x i)*A_C_op j (node i v) y*(q (x j)*node j v y) =
      p (x i)*q (x j)*(node i v y*frozen j v y-A_C_op j (node i v) y*node j v y)
    ring
  rw [indicator_of_notMem hm,extSimplex_of_notMem _ hm,mul_zero]

lemma wave_support (i : Fin (n+1)) (v : CSimplex n) (hp : Local a p)
    (h0 : MeanZero a p) :
    band i a (diffOp n (wave i v hp.toBFn)) = diffOp n (wave i v hp.toBFn) := by
  rw [diff_split i, map_sub,line_band i v hp h0,hold,map_sub,map_smul,
    ←core_comm,wave_band i v hp]

lemma uniform_constants {ι : Type} [Fintype ι] (P : ι → ℝ → Prop)
    (h : ∀ i,∃ c, 0 ≤ c ∧ P i c)
    (hm : ∀ i x y, x ≤ y → P i x → P i y) :
    ∃ c,0 ≤ c ∧ ∀ i,P i c := by
  choose c hc hx using h
  refine ⟨∑ i,c i,Finset.sum_nonneg (fun i _ => hc i),fun i => ?_⟩
  exact hm i _ _ (Finset.single_le_sum (f:=c) (fun j _ => hc j) (Finset.mem_univ i)) (hx i)

def PairCost (v : CSimplex n) (i j : Fin (n+1)) (C : ℝ) :=
  j ≠ i → ∀ (a : ℝ), 0 < a → a ≤ 1/4 → ∀ (p q : ℝ → ℝ)
    (hp : Local a p) (hq : Local a q), MeanZero a p → MeanZero a q →
    |form n (wave i v hp.toBFn) (wave j v hq.toBFn)| ≤ C*a*(bill a p + bill a q)

theorem cross_costs {v : CSimplex (n+1)} (hv : Smooth v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i j, PairCost v i j C := by
  have hex (i j : Fin (n+2)) : ∃ C, 0 ≤ C ∧ PairCost v i j C := by
    refine i.succAboveCases ?_ ?_ j
    · exact ⟨0,le_rfl,fun h => (h rfl).elim⟩
    intro l
    obtain ⟨C,hC,hK⟩ := two_kernel i l _ (smooth_interaction hv i (i.succAbove l))
    refine ⟨2*C,by positivity,?_⟩
    intro hi a ha ha' p q hp hq h₀ h₁
    rw [wave_cross hi v,integral_two i l _ hp hq]
    exact edge_bound (hK a ha ha') ha.le hp.toBFn hq.toBFn h₀ h₁
  have hm (i j : Fin (n+2)) (x y : ℝ) (h : x ≤ y)
      (hx : PairCost v i j x) : PairCost v i j y := by
    intro hi a ha ha' p q hp hq h₀ h₁
    exact (hx hi a ha ha' p q hp hq h₀ h₁).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h ha.le)
        (add_nonneg (bill_nonneg _ _) (bill_nonneg _ _)))
  exact uniform_constants (fun i C => ∀ j, PairCost v i j C)
    (fun i => uniform_constants _ (hex i) (hm i))
    (fun i x y h hx j => hm i j x y h (hx j))

def LiftCost (v : CSimplex n) (i : Fin (n+1)) (C : ℝ) :=
  ∀ (a : ℝ), 0 < a → a ≤ 1/4 → ∀ (p : ℝ → ℝ)
    (hp : Local a p), MeanZero a p →
    ‖diffOp n (wave i v hp.toBFn)‖^2 ≤ C*a*bill a p

theorem lift_costs {v : CSimplex (n+1)} (hv : Smooth v)
    (he : A_u_C (units (n+1)) v = Mk_val (n+1) • v) :
    ∃ C, 0 ≤ C ∧ ∀ i, LiftCost v i C := by
  apply uniform_constants (LiftCost v)
  · intro i
    obtain ⟨L,_,h⟩ := frozen_bound i hv he
    have hv' := vol_pos (n+1)
    have hd := diagCost_nonneg v
    refine ⟨2*(L^2*vol (n+1)+4*diagCost v),by positivity,?_⟩
    intro a ha ha' p hp h0
    let f := wave i v hp.toBFn
    have hb : ‖diffOp (n+1) f‖^2 ≤ (‖hold i f‖+‖A_op i f‖)^2 := by
      rw [diff_split i]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (norm_sub_le _ _)
    have hu := sq_nonneg (‖hold i f‖-‖A_op i f‖)
    unfold f at hb hu
    linarith only [hb,hu,hold_sq i v h hp,wave_line_sq i v hp h0 ha.le ha']
  intro i x y h hx a ha ha' p hp h0
  exact (hx a ha ha' p hp h0).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h ha.le) (bill_nonneg _ _))

end
end XorOpenProblems.Count

