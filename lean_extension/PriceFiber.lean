module

public import MaynardTaoAnalytic.FiberAndRadiusBounds
public import MaynardTaoAnalytic.WeightedGround
public import MaynardTaoAnalytic.EigenLocalization
public import MaynardTaoAnalytic.SecondEigen

@[expose] public section

namespace XorOpenProblems.DirectUpper
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A general upper criterion on the original simplex. The fraction
assigned to a position may depend on the entire configuration. -/
open Finset
variable {n : ℕ}

structure Weights (n : ℕ) (A : ℝ) where
  w : Fin (n+1) → Vec (n+1) → ℝ
  meas : ∀ i,Measurable (w i)
  pos : ∀ i,∀ x ∈ simplex (n+1),0 < w i x
  total : ∀ x ∈ simplex (n+1),∑ i,w i x = 1
  along : ∀ i,∀ y ∈ simplex n,ContinuousOn (fun t : ℝ => w i (i.insertNth t y)) (Icc 0 (1-∑ j,y j))
  bound : ∀ i,∀ y ∈ simplex n,(∫ t in Icc 0 (1-∑ j,y j),(w i (i.insertNth t y))⁻¹) ≤ A

variable {A : ℝ} (W : Weights n A) {F : Vec (n+1) → ℝ}

lemma Weights.int (i : Fin (n+1)) (hf : Fit 1 F) :
    Integrable (fun x => W.w i x*F x^2) := by
  refine hf.square.mono' ((W.meas i).mul (hf.meas.pow_const _)).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (F x))]
  by_cases h : F x = 0
  · simp [h]
  have hx : x ∈ simplex (n+1) := hf.supp _ h
  rw [abs_of_pos (W.pos i _ hx)]
  exact mul_le_of_le_one_left (sq_nonneg _) ((single_le_sum (f:=fun j => W.w j x)
    (fun j _ => (W.pos j x hx).le) (mem_univ i)).trans_eq (W.total x hx))

lemma Weights.point (i : Fin (n+1)) (hf : Fit 1 F) (y : Vec n) :
    (T_op i F y)^2 ≤ A * (∫ t : ℝ,W.w i (i.insertNth t y)*F (i.insertNth t y)^2) := by
  let g := fun t : ℝ => F (i.insertNth t y)
  let w := fun t : ℝ => W.w i (i.insertNth t y)
  let L := 1-∑ j,y j
  rw [T_op,hf.trial.extended]
  by_cases hy : y ∈ simplex n
  · have hL : 0 ≤ L := sub_nonneg.mpr hy.2
    have hs (t : ℝ) (h : t ∉ Icc 0 L) : F (i.insertNth t y) = 0 := by
      by_contra hz
      exact h ((mem_simplex_insertNth i t y).mp (hf.supp _ hz)).2
    rw [zero_extend_int measurableSet_Icc hs,zero_extend_int (f:=fun t : ℝ => w t*g t^2)
      measurableSet_Icc (fun t h => by simp only [g,hs t h,zero_pow two_ne_zero,mul_zero])]
    rcases hL.eq_or_lt with h|h
    · change (∫ t in Icc 0 L,g t)^2 ≤ A*(∫ t in Icc 0 L,w t*g t^2)
      rw [←h];simp
    have hw (t) (ht : t ∈ Icc 0 L) : 0 < w t :=
      W.pos i _ ((mem_simplex_insertNth i t y).mpr ⟨hy,ht⟩)
    have hg : BFn g := hf.toBFn.comp (u:=fun t : ℝ => i.insertNth t y) (by
      apply Measurable.of_eval
      intro j
      refine i.succAboveCases ?_ ?_ j
      · simp only [Fin.insertNth_apply_same];exact measurable_id
      intro a; simp only [Fin.insertNth_apply_succAbove];exact measurable_const)
    exact (weighted_cauchy_schwarz_Icc h hw (W.along i y hy)
      (hg.intervalInt _ _) (hg.sq.intervalInt _ _)).trans
      (mul_le_mul_of_nonneg_right (W.bound i y hy)
        (setIntegral_nonneg measurableSet_Icc (fun t ht => mul_nonneg (hw t ht).le (sq_nonneg _))))
  have hs (t : ℝ) : F (i.insertNth t y) = 0 :=
    not_ne_iff.mp (fun h => hy ((mem_simplex_insertNth i t y).mp (hf.supp _ h)).1)
  simp [hs]

lemma Weights.axis (i : Fin (n+1)) (hf : Fit 1 F) :
    energy i F ≤ A*(∫ x,W.w i x*F x^2) := by
  have hi := W.int i hf
  rw [hf.trial.energy_J,J_func,slice_integral i hi,
    integral_integral_swap (slice_integrable i hi),←integral_const_mul]
  have hh := (slice_integrable i hi).swap.integral_prod_left
  exact integral_mono (hf.trial.J_int i) (hh.const_mul _) (W.point i hf)

include W in
lemma Weights.sum (hf : Fit 1 F) :
    (∑ i,energy i F) ≤ A*mass F := by
  have h := Finset.sum_le_sum (s:=univ) fun i _ => W.axis i hf
  rw [←mul_sum,←integral_finsetSum _ (fun i _ => W.int i hf)] at h
  refine h.trans_eq (congrArg (A * ·) ?_)
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : F x = 0
  · simp [hx]
  rw [←sum_mul,W.total x (hf.supp x hx),one_mul]

theorem criterion {n : ℕ} (W : Weights (n+1) A) : Mk_val (n+2) ≤ A := by
  obtain ⟨F,hF,he⟩ := weighted_model (units_pos (n+2))
  have h := W.sum hF.toFit
  simp_rw [he,hF.unit,mul_one] at h
  have hv := eigen_energy (Fhat_spec (units_pos (n+2))).2.2 (Fhat_spec (units_pos (n+2))).1
  rw [inner_A_u_self] at hv
  simp only [units,one_mul] at hv
  exact hv.symm.le.trans h

end
end XorOpenProblems.DirectUpper
