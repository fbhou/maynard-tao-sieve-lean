module

public import FiniteDefect

@[expose] public section

namespace XorOpenProblems.Count
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Charge MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The count is finite on the actual simplex. First pass from the
finite-codimension inequality to finiteness for any orthogonal family.
Then obtain the same result for the set of points of the real spectrum. -/

open Finset

variable {n : ℕ} {ι : Type}

lemma eigen_sum (f : ι → L2Simplex (n+1)) (t : ι → ℝ)
    (h : ∀ i, A_u (units (n+1)) (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (s : Finset ι) (c : ι → ℝ) :
    form n (∑ i ∈ s, c i • f i) (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, (Mk_val n-t i) * (c i)^2 * ‖f i‖^2 := by
  rw [form_sum_first]
  refine sum_congr rfl fun i hi => ?_
  rw [form_sum_second,sum_eq_single_of_mem i hi]
  · rw [form,map_smul,h,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    ring
  · intro j _ hj
    rw [form,map_smul,h,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,ho i j hj.symm]
    ring

lemma negative_family (U : Submodule ℝ (L2Simplex (n+1)))
    (_hd : FiniteDimensional ℝ ↥(Uᗮ)) (hu : ∀ x ∈ U,0 ≤ form n x x)
    (f : ι → L2Simplex (n+1)) (t : ι → ℝ)
    (h : ∀ i, A_u (units (n+1)) (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (ht : ∀ i,Mk_val n < t i) (hn : ∀ i,f i ≠ 0) :
    LinearIndependent ℝ (fun i => Uᗮ.orthogonalProjectionOnto (f i)) := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  let v := ∑ i ∈ s, c i • f i
  have hz : Uᗮ.orthogonalProjectionOnto v = 0 := by
    unfold v
    rw [map_sum]
    simp_rw [map_smul]
    exact hc
  have he : Uᗮ.starProjection v = 0 := by
    exact congrArg (fun z : ↥(Uᗮ) => (z : L2Simplex (n+1))) hz
  have hv := (Uᗮ.starProjection_apply_eq_zero_iff).mp he
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hv
  have hq := on_closure hu _ hv
  unfold v at hq
  rw [eigen_sum f t h ho s c] at hq
  by_contra hne
  have hb (j) (_ : j ∈ s) : (Mk_val n-t j)*(c j)^2*‖f j‖^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht j).le) (sq_nonneg _)) (sq_nonneg _)
  have hh : (Mk_val n-t i)*(c i)^2*‖f i‖^2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (ht i))
      (sq_pos_of_ne_zero hne)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hn i)))
  exact hq.not_gt (Finset.sum_neg' hb ⟨i,hi,hh⟩)

/-- An orthogonal family is finite even when the spectral parameters repeat. -/
theorem finite_family (f : ι → L2Simplex (n+3)) (t : ι → ℝ)
    (h : ∀ i, A_u (units (n+3)) (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (ht : ∀ i,Mk_val (n+2) < t i) (hn : ∀ i,f i ≠ 0) : Finite ι := by
  obtain ⟨U,hd,hu⟩ := finite_defect n
  exact (negative_family U hd hu f t h ho ht hn).finite

section Approximation

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

lemma unit_of_bound (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric)
    {ε : ℝ} (he : 0 < ε) (hb : ∀ x,ε*‖x‖ ≤ ‖T x‖) : IsUnit T := by
  have hT : AntilipschitzWith ⟨ε⁻¹,(inv_pos.mpr he).le⟩ T :=
    T.antilipschitz_of_bound fun x => by
      change ‖x‖ ≤ ε⁻¹*‖T x‖
      rw [le_inv_mul_iff₀ he]
      exact hb x
  have hI : Function.Injective T := hT.injective
  have hc : IsClosed (T.toLinearMap.range : Set E) := hT.isClosed_range T.uniformContinuous
  have : CompleteSpace ↥T.toLinearMap.range := hc.completeSpace_coe
  have ho : T.toLinearMap.rangeᗮ = ⊥ :=
    hs.orthogonal_range.trans (LinearMap.ker_eq_bot.mpr hI)
  have hr := Submodule.orthogonal_eq_bot_iff.mp ho
  refine ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hI,fun x => ?_⟩
  have hx : x ∈ T.toLinearMap.range := by rw [hr]; exact Submodule.mem_top
  exact hx

lemma unit_test (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric)
    (h : ¬ IsUnit T) {ε : ℝ} (he : 0 < ε) :
    ∃ x,‖x‖=1 ∧ ‖T x‖ ≤ ε := by
  have hn : ¬∀ x,ε*‖x‖ ≤ ‖T x‖ := fun hz => h (unit_of_bound T hs he hz)
  push Not at hn
  obtain ⟨x,hx⟩ := hn
  have hp : 0 < ‖x‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hx) he.le
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_cancel₀ hp.ne']
  rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp,mul_comm]
  exact hx.le

lemma spectrum_tests (T : E →L[ℝ] E) (hs : T.toLinearMap.IsSymmetric) {t : ℝ}
    (ht : t ∈ spectrum ℝ T) :
    ∃ f : ℕ → E,(∀ i, ‖f i‖=1) ∧
      Tendsto (fun i => ‖T (f i) - t • f i‖) atTop (𝓝 0) := by
  let A := algebraMap ℝ (E →L[ℝ] E) t - T
  have hA : A.toLinearMap.IsSymmetric := by
    intro x y
    change ⟪A x,y⟫=⟪x,A y⟫
    have hh : ⟪T x,y⟫=⟪x,T y⟫ := hs x y
    simp only [A,sub_apply,ContinuousLinearMap.algebraMap_apply,inner_sub_left,
      inner_sub_right,real_inner_smul_left,real_inner_smul_right,hh]
  have hu : ¬IsUnit A := (spectrum.mem_iff).mp ht
  have hex (i : ℕ) : ∃ x,‖x‖=1 ∧ ‖A x‖ ≤ 1/((i:ℝ)+1) :=
    unit_test A hA hu (by positivity)
  choose f hf hq using hex
  refine ⟨f,hf,squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩
  rw [norm_sub_rev]
  exact hq i

end Approximation

theorem upper_point {t : ℝ} (ht : t ∈ spectrum ℝ (A_u (units (n+2))))
    (hm : Mk_val (n+1) < t) :
    ∃ f : L2Simplex (n+2), f ≠ 0 ∧ A_u (units (n+2)) f = t • f := by
  obtain ⟨f,hf,ha⟩ := spectrum_tests _ (A_u_isSymmetric _) ht
  obtain ⟨g,_,_,_,hg,h⟩ := approx_eigen_is_eigen_above_B
    (units_pos (n+2)) ((boundary n).trans_lt hm) hf ha
  exact ⟨g,hg,h⟩

/-- Only finitely many spectral values lie strictly above the essential
threshold. This uses the full, unweighted simplex operator. -/
theorem finite_upper_spectrum (n : ℕ) :
    (spectrum ℝ (A_u (units (n+3))) ∩ Ioi (Mk_val (n+2))).Finite := by
  let S := spectrum ℝ (A_u (units (n+3))) ∩ Ioi (Mk_val (n+2))
  have hex (t : S) : ∃ f : L2Simplex (n+3), f ≠ 0 ∧
      A_u (units (n+3)) f = (t:ℝ) • f := upper_point t.2.1 t.2.2
  choose f hn hf using hex
  have ho (i j : S) (hne : i ≠ j) : ⟪f i,f j⟫ = 0 := by
    have h : ⟪A_u (units (n+3)) (f i),f j⟫ =
        ⟪f i,A_u (units (n+3)) (f j)⟫ := A_u_isSymmetric _ _ _
    rw [hf,hf,real_inner_smul_left,real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show ((i:ℝ)-j)*⟪f i,f j⟫=0 by linarith only [h])).resolve_left
      (sub_ne_zero.mpr (fun e => hne (Subtype.ext e)))
  exact Set.finite_coe_iff.mp (finite_family f (fun i => (i:ℝ)) hf ho (fun i => i.2.2) hn)

end
end XorOpenProblems.Count

