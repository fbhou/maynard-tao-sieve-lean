module

public import SignedIntegral

@[expose] public section

namespace XorOpenProblems.Signed
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical
open MaynardTaoAnalytic.Relative
open XorOpenProblems.Face MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Scaling a single position. Integrals in this file are over the
whole Euclidean space, so the part crossing the boundary is included. -/
variable {n : ℕ} {r R S : ℝ} {F G : Vec n → ℝ}

def axis (i : Fin n) (r : ℝ) (x : Vec n) := Function.update x i (r*x i)

lemma axis_at (i : Fin (n+1)) (r t : ℝ) (x : Vec n) :
    axis i r (i.insertNth t x) = i.insertNth (r*t) x := by
  ext j
  refine i.succAboveCases ?_ ?_ j
  · simp [axis]
  intro j
  simp [axis,Fin.succAbove_ne]

lemma axis_fit (i : Fin n) (hr : 0 < r) (hu : r ≤ 1) (hf : Fit R F) :
    Fit (R/r) (F ∘ axis i r) := by
  refine ⟨hf.toBFn.comp (by unfold axis;fun_prop),fun x h => ?_⟩
  obtain ⟨hp,hx⟩ := hf.supp (axis i r x) h
  have hn (j) : 0 ≤ x j := by
    by_cases hj : j=i
    · subst j
      have h₁ := hp i
      rw [axis,Function.update_self] at h₁
      exact nonneg_of_mul_nonneg_right h₁ hr
    simpa only [axis,Function.update_of_ne hj] using hp j
  refine ⟨hn,(le_div_iff₀ hr).mpr ?_⟩
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (g:=axis i r x) ?_).trans hx
  intro j _
  by_cases hj : j=i
  · subst j;rw [axis,Function.update_self,mul_comm]
  rw [axis,Function.update_of_ne hj]
  exact mul_le_of_le_one_right (hn _) hu

lemma axis_integral (i : Fin (n+1)) {u : Vec (n+1) → ℝ} (hr : 0 < r)
    (h : Integrable u) (h' : Integrable (fun x => u (axis i r x))) :
    r*(∫ x,u (axis i r x)) = ∫ x,u x := by
  conv_rhs => rw [slice_integral i h,integral_integral_swap (slice_integrable i h)]
  conv_lhs => rw [slice_integral i h',integral_integral_swap (slice_integrable i h'),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [axis_at]
  have h0 := Measure.integral_comp_inv_smul_of_nonneg (μ:=(volume : Measure ℝ))
    (fun t : ℝ => u (i.insertNth (r*t) x)) hr.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul,mul_inv_cancel_left₀ hr.ne'] at h0
  exact h0.symm

lemma axis_mass {F : Vec (n+1) → ℝ} (i : Fin (n+1)) (hr : 0 < r) (hu : r ≤ 1)
    (hf : Fit R F) : r*mass (F ∘ axis i r) = mass F :=
  axis_integral i (u:=fun x => F x ^ 2) hr hf.square (axis_fit i hr hu hf).square

lemma jump_int (hf : Fit R F) (hg : Fit S G) : Integrable (fun x => |J (F x)-J (G x)|) := by
  have hf' := hf.widen (le_max_left R S)
  have hg' := hg.widen (le_max_right R S)
  exact (hf'.prod (abs_bfn hf'.toBFn)).sub (hg'.prod (abs_bfn hg'.toBFn)) |>.abs

lemma move_jump {F G : Vec (n+1) → ℝ} (i : Fin (n+1)) (hr : 0 < r) (hu : r ≤ 1)
    (hf : Fit R F) (hg : Fit S G) :
    r*jump (F ∘ axis i r) (G ∘ axis i r) = jump F G :=
  axis_integral i (u:=fun x => |J (F x)-J (G x)|) hr (jump_int hf hg)
      (jump_int (axis_fit i hr hu hf) (axis_fit i hr hu hg))

lemma J_abs (x : ℝ) : |J x|=x^2 := by rw [J,abs_mul,abs_abs,←sq,sq_abs]

lemma jump_cut {F G : Vec (n+1) → ℝ} (i : Fin (n+1)) (hf : Fit 1 F) (hg : Fit S G) :
    jump G F + mass F ≤ mass G +
      2*∫ t in Icc (0:ℝ) 1, jump (slice i G t) (slice i F t) := by
  let B := {x : Vec (n+1) | x i ∈ Icc (0:ℝ) 1}
  let u := fun x => |J (G x)-J (F x)|
  have hu : Integrable u := jump_int hg hf
  have hi := hu.indicator (show MeasurableSet B from
    measurableSet_Icc.preimage (measurable_pi_apply i))
  have he : (∫ x, B.indicator u x) = ∫ t in Icc (0:ℝ) 1,jump (slice i G t) (slice i F t) := by
    rw [slice_integral i hi,←integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with t
    by_cases ht : t ∈ Icc (0:ℝ) 1
    · rw [indicator_of_mem ht,jump]
      apply integral_congr_ae
      filter_upwards with x
      rw [indicator_of_mem (show i.insertNth t x ∈ B by simpa [B] using ht)]
      rfl
    rw [indicator_of_notMem ht]
    apply integral_eq_zero_of_ae
    filter_upwards with x
    exact indicator_of_notMem (show i.insertNth t x ∉ B by simpa only [B,mem_ofPred_eq,
      Fin.insertNth_apply_same] using ht) u
  rw [←he,jump,mass,mass,←integral_add hu hf.square,←integral_const_mul,
     ← integral_add hg.square (hi.const_mul _)]
  refine integral_mono (hu.add hf.square) (hg.square.add (hi.const_mul _)) ?_
  intro x
  change u x+F x^2 ≤ G x^2 + 2*B.indicator u x
  by_cases h : x ∈ B
  · rw [indicator_of_mem h]
    have h1 := abs_add_le (J (F x)-J (G x)) (J (G x))
    rw [sub_add_cancel,J_abs,J_abs,abs_sub_comm] at h1
    unfold u
    linarith only [h1,abs_nonneg (J (G x)-J (F x))]
  have hx : F x=0 := by
    by_contra hn;exact h (simplex_subset_unitCube _ (hf.supp x hn) i trivial)
  rw [indicator_of_notMem h]
  unfold u
  rw [hx,show J 0=0 by simp [J],sub_zero,J_abs]
  simp

end
end XorOpenProblems.Signed
