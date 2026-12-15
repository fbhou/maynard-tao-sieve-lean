module

public import WeightedDefect

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

open Finset

variable {n : ℕ} {ι : Type} {u : Fin (n+1) → ℝ} {m : ℝ}

lemma eigen_sum (f : ι → L2Simplex (n+1)) (t : ι → ℝ)
    (h : ∀ i, A_u u (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (s : Finset ι) (c : ι → ℝ) :
    form u m (∑ i ∈ s, c i • f i) (∑ i ∈ s, c i • f i) =
      ∑ i ∈ s, (m-t i) * (c i)^2 * ‖f i‖^2 := by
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
    (_hd : FiniteDimensional ℝ ↥(Uᗮ)) (hu : ∀ x ∈ U,0 ≤ form u m x x)
    (f : ι → L2Simplex (n+1)) (t : ι → ℝ)
    (h : ∀ i, A_u u (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (ht : ∀ i,m < t i) (hn : ∀ i,f i ≠ 0) :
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
  have hb (j) (_ : j ∈ s) : (m-t j)*(c j)^2*‖f j‖^2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht j).le) (sq_nonneg _)) (sq_nonneg _)
  have hh : (m-t i)*(c i)^2*‖f i‖^2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (ht i))
      (sq_pos_of_ne_zero hne)) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hn i)))
  exact hq.not_gt (Finset.sum_neg' hb ⟨i,hi,hh⟩)

/-- Repeated eigenvalues are allowed in this family. -/
theorem finite_family {w : Fin (n+3) → ℝ} (hw : ∀ i,0 < w i)
    (f : ι → L2Simplex (n+3)) (t : ι → ℝ)
    (h : ∀ i, A_u w (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (ht : ∀ i,B_const w < t i) (hn : ∀ i,f i ≠ 0) : Finite ι := by
  obtain ⟨U,hd,hu⟩ := finite_defect hw
  exact (negative_family U hd hu f t h ho ht hn).finite

lemma upper_point {w : Fin (n+2) → ℝ} (hw : ∀ i,0 < w i)
    {t : ℝ} (ht : t ∈ spectrum ℝ (A_u w))
    (hm : B_const w < t) :
    ∃ f : L2Simplex (n+2), f ≠ 0 ∧ A_u w f = t • f := by
  obtain ⟨f,hf,ha⟩ := spectrum_tests _ (A_u_isSymmetric _) ht
  obtain ⟨g,_,_,_,hg,h⟩ := approx_eigen_is_eigen_above_B hw hm hf ha
  exact ⟨g,hg,h⟩

/-- All positive weight vectors in all dimensions at least three. -/
theorem finite_upper_spectrum {w : Fin (n+3) → ℝ} (hw : ∀ i,0 < w i) :
    (spectrum ℝ (A_u w) ∩ Ioi (B_const w)).Finite := by
  let S := spectrum ℝ (A_u w) ∩ Ioi (B_const w)
  have hex (t : S) : ∃ f : L2Simplex (n+3), f ≠ 0 ∧
      A_u w f = (t:ℝ) • f := upper_point hw t.2.1 t.2.2
  choose f hn hf using hex
  have ho (i j : S) (hne : i ≠ j) : ⟪f i,f j⟫ = 0 := by
    have h : ⟪A_u w (f i),f j⟫ =
        ⟪f i,A_u w (f j)⟫ := A_u_isSymmetric _ _ _
    rw [hf,hf,real_inner_smul_left,real_inner_smul_right] at h
    exact (mul_eq_zero.mp (show ((i:ℝ)-j)*⟪f i,f j⟫=0 by linarith only [h])).resolve_left
      (sub_ne_zero.mpr (fun e => hne (Subtype.ext e)))
  exact Set.finite_coe_iff.mp (finite_family hw f (fun i => (i:ℝ)) hf ho (fun i => i.2.2) hn)

end
end XorOpenProblems.Weighted
