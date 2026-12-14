module

public import MaynardTaoAnalytic.CellScaling

@[expose] public section

namespace MaynardTaoAnalytic.Empirical
open Real Filter MeasureTheory Fock
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Freeze arbitrary coordinates. Active coordinates can be required
to lie above a common threshold. -/
open Finset
variable {n : ℕ} {F : Vec (n+1) → ℝ} {S : Finset (Fin (n+1))} {i : Fin (n+1)}
  {R t : ℝ}

def rest (S : Finset (Fin n)) (R t : ℝ) (x : Vec n) :=
  R - (∑ i,x i) + ∑ i ∈ S,(x i - t)

def shrink (i : Fin (n+1)) (S : Finset (Fin (n+1))) :=
  univ.filter (fun j => i.succAbove j ∈ S)

lemma shrink_sum {E : Type*} [AddCommMonoid E] (hi : i ∉ S) (f : Fin (n+1) → E) :
    ∑ j ∈ S,f j = ∑ j ∈ shrink i S, f (i.succAbove j) := by
  have he : S = univ.filter (· ∈ S) := by ext;simp
  conv_lhs => lhs;rw [he]
  rw [sum_filter,Fin.sum_univ_succAbove _ i,ite_eq_right hi,zero_add,shrink,sum_filter]

lemma shrink_card (hi : i ∉ S) : (shrink i S).card = S.card := by
  simpa using (shrink_sum hi (fun _ => (1:ℕ))).symm

lemma rest_shrink (hi : i ∉ S) (z : ℝ) (y : Vec n) :
    rest S R t (i.insertNth z y) = rest (shrink i S) (R-z) t y := by
  rw [rest,rest,Fin.sum_univ_succAbove _ i,shrink_sum hi]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove];ring

lemma rest_int {F : Vec n → ℝ} {S : Finset (Fin n)} (hf : Trial F) (hr : R ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ x,F x ≠ 0 → (∀ j ∈ S,t < x j) ∧ ∑ j,x j ≤ R) :
    Integrable (fun x => rest S R t x * F x^2) volume := by
  have hm : Measurable (rest S R t) := by unfold rest;fun_prop
  refine hf.sq.mono' (hm.aestronglyMeasurable.mul hf.sq.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun x => ?_
  by_cases hz : F x = 0
  · simp [hz]
  have hx := hf.supp x hz
  obtain ⟨h₁,h₂⟩ := hs x hz
  have hnn : 0 ≤ rest S R t x :=
    add_nonneg (sub_nonneg.mpr h₂) (sum_nonneg fun i hi => sub_nonneg.mpr (h₁ i hi).le)
  have hle : rest S R t x ≤ 1 := by
    have h := (sum_le_sum (s:=S) (fun i _ => sub_le_self (x i) ht)).trans
      (sum_le_univ_sum_of_nonneg hx.1)
    unfold rest;linarith
  rw [Real.norm_of_nonneg (mul_nonneg hnn (sq_nonneg _))]
  exact mul_le_of_le_one_left (sq_nonneg _) hle

def slice (i : Fin (n+1)) (F : Vec (n+1) → ℝ) (t : ℝ) (x : Vec n) := F (i.insertNth t x)

lemma line_insert (j : Fin n) (t : ℝ) (x : Vec n) :
    line j (slice i F t) x = line (i.succAbove j) F (i.insertNth t x) := by
  unfold line slice
  simp only [Fin.insertNth_update]

lemma slice_integrable (i : Fin (n+1)) (hf : Integrable F volume) :
    Integrable (fun p : ℝ × Vec n => F (i.insertNth p.1 p.2)) (volume.prod volume) := by
  rw [← Measure.volume_eq_prod]
  exact (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integrable_comp_of_integrable hf

lemma slice_integral (i : Fin (n+1)) (hf : Integrable F volume) :
    (∫ x,F x) = ∫ t : ℝ, ∫ y : Vec n, F (i.insertNth t y) := by
  rw [← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.integral_comp' (g:=F),
    Measure.volume_eq_prod]
  exact integral_prod _ (slice_integrable i hf)

lemma Trial.slice_ae (hf : Trial F) (i : Fin (n+1)) :
    ∀ᵐ z : ℝ ∂volume, Trial (slice i F z) := by
  filter_upwards [(slice_integrable i hf.sq).prod_right_ae] with z hz
  have hp := (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm
  refine ⟨hf.meas.comp (hp.measurable.comp (measurable_const.prodMk measurable_id)),
    hz,fun x hx => ?_⟩
  exact ((mem_simplex_insertNth i z x).mp (hf.supp _ hx)).1

lemma slice_energy (hf : Trial F) (i : Fin (n+1)) (j : Fin n) :
    energy (i.succAbove j) F = ∫ t, energy j (slice i F t) := by
  rw [energy,slice_integral i (hf.mixed_int hf _)]
  simp only [energy,line_insert,slice]

lemma slice_energy_int (hf : Trial F) (i : Fin (n+1)) (j : Fin n) :
    Integrable (fun t => energy j (slice i F t)) volume := by
  simp only [energy,line_insert]
  exact (slice_integrable i (hf.mixed_int hf (i.succAbove j))).integral_prod_left

theorem active_bound {F : Vec n → ℝ} {S : Finset (Fin n)} (hf : Trial F)
    (hr : R ≤ 1) (ht : 0 ≤ t)
    (hs : ∀ x,F x ≠ 0 → (∀ j ∈ S,t < x j) ∧ ∑ j,x j ≤ R) :
    ∑ j ∈ S,energy j F ≤ Mk_val S.card * ∫ x,rest S R t x * F x^2 := by
  induction n generalizing R with
  | zero =>
    have he : S = ∅ := by ext x; exact x.elim0
    simp [he,Mk_val]
  | succ n ih =>
    by_cases hu : S = univ
    · subst S
      have he (x : Vec (n+1)) : rest univ R t x = R-(↑(n+1:ℕ):ℝ)*t := by
        rw [rest,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];ring
      simp_rw [he,card_univ,Fintype.card_fin]
      exact translated_bound hf (fun x hx => ⟨fun j => (hs x hx).1 j (mem_univ _),(hs x hx).2⟩)
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S := by
      by_contra! hh
      exact hu (eq_univ_of_forall hh)
    have hrest := rest_int hf hr ht hs
    rw [shrink_sum hi,slice_integral i hrest,← integral_const_mul]
    simp_rw [slice_energy hf i]
    have ha := fun j (_ : j ∈ shrink i S) => slice_energy_int hf i j
    rw [← integral_finsetSum _ ha]
    refine integral_mono_ae (integrable_finsetSum _ ha)
      ((slice_integrable i hrest).integral_prod_left.const_mul _) ?_
    filter_upwards [hf.slice_ae i] with z hz
    by_cases hzz : 0 ≤ z
    · have he (x) (hx : slice i F z x ≠ 0) :
          (∀ j ∈ shrink i S,t < x j) ∧ ∑ j,x j ≤ R-z := by
        obtain ⟨h₁,h₂⟩ := hs (i.insertNth z x) hx
        constructor
        · intro j hj
          simpa only [Fin.insertNth_apply_succAbove] using h₁ _ (mem_filter.mp hj).2
        · rw [Fin.sum_univ_succAbove _ i] at h₂
          simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] at h₂
          linarith
      have hh := ih hz (by linarith : R-z ≤ 1) he
      rw [shrink_card hi] at hh
      simp only [rest_shrink hi]
      exact hh
    · have he (x : Vec n) : F (i.insertNth z x) = 0 := by
        by_contra hn
        exact hzz ((mem_simplex_insertNth _ _ _).mp (hf.supp _ hn)).2.1
      simp [energy,slice,he]

end
end MaynardTaoAnalytic.Empirical
