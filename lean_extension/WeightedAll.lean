module

public import WeightedSpectrum
public import MaynardTaoAnalytic.TopLevelBridges

@[expose] public section

namespace XorOpenProblems.Weighted
open MaynardTaoAnalytic MaynardTaoAnalytic.Fock MaynardTaoAnalytic.Gap
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative MaynardTaoAnalytic.Moments
open XorOpenProblems.Count MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The two-dimensional spectral theorem of Paper I closes the initial
case of the weighted count, including repeated spectral parameters. -/

lemma two_gap {u : Fin 2 → ℝ} (hu : ∀ i,0 < u i) :
    lambda2 hu = B_const u := by
  have h : ![u 0,u 1] = u := by funext i;fin_cases i <;> rfl
  let a := u 0
  let b := u 1
  have ha : 0 < a := hu 0
  have hb : 0 < b := hu 1
  have he : u = ![a,b] := h.symm
  clear h
  generalize ha₀ : a = a₀ at ha he
  generalize hb₀ : b = b₀ at hb he
  clear ha₀ hb₀ a b
  subst u
  exact (two_dim_complete_operator_spectrum ha hb).2.2.2.2.2.2.1.trans
    (B_const_two_dim ha hb).symm

theorem spectrum_finite {n : ℕ} {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i) :
    (spectrum ℝ (A_u u) ∩ Ioi (B_const u)).Finite := by
  cases n with
  | zero =>
    refine (Set.finite_singleton (M_var u)).subset ?_
    rintro x ⟨hx,ht⟩
    exact (Low.spectrum_upper hu ((two_gap hu).trans_lt ht)).mp hx
  | succ n => exact finite_upper_spectrum hu

theorem family_finite {n : ℕ} {u : Fin (n+2) → ℝ} (hu : ∀ i,0 < u i)
    {ι : Type} (f : ι → L2Simplex (n+2)) (t : ι → ℝ)
    (h : ∀ i, A_u u (f i) = t i • f i)
    (ho : ∀ i j,i ≠ j → ⟪f i,f j⟫ = 0)
    (ht : ∀ i,B_const u < t i) (hn : ∀ i,f i ≠ 0) : Finite ι := by
  cases n with
  | zero =>
    have he (i) : A_u u (f i) = M_var u • f i := by
      have hs : t i ∈ spectrum ℝ (A_u u) := by
        rw [spectrum.mem_iff]
        intro heq
        have hi := (ContinuousLinearMap.isUnit_iff_bijective.mp heq).1
        apply hn i
        apply hi
        simp [h i]
      rw [h i,(Low.spectrum_upper hu ((two_gap hu).trans_lt (ht i))).mp hs]
    have hh : Subsingleton ι := by
      constructor
      intro i j
      by_contra hne
      obtain ⟨r,hr⟩ := maximizer_unique hu (hn j) (he i) (he j)
      have hz := ho i j hne
      rw [hr,real_inner_smul_left,real_inner_self_eq_norm_sq] at hz
      have h0 := (mul_eq_zero.mp hz).resolve_right
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn j)))
      exact hn i (hr.trans (by rw [h0,zero_smul]))
    exact Finite.of_injective (fun _ : ι => ()) (fun _ _ _ => hh.allEq _ _)
  | succ n => exact finite_family hu f t h ho ht hn

end
end XorOpenProblems.Weighted
