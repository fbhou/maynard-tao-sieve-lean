module

public import MaynardTaoAnalytic.BranchOverlap

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! After every coordinate has been integrated at least once, the
final evaluation point is independent of the starting coordinates.
Only the intermediate simplex constraints remain. -/
open Set
variable {n N : ℕ}

lemma mask_mono {w : Word n N} {x y : Vec (n+1)} (h₀ : ∀ i,0 ≤ x i) (hxy : ∀ i,x i ≤ y i)
    (s : Vec N) (h : wordMask w y s) : wordMask w x s := by
  induction N generalizing x y with
  | zero => trivial
  | succ N ih =>
    rw [wordMask] at h ⊢
    have hx : ∀ i,0 ≤ Function.update x (w 0) (s 0) i := by
      intro i;by_cases he : i = w 0
      · subst i;simpa using h.1.1 (w 0)
      simp only [Function.update_of_ne he];exact h₀ i
    have hz (i) : Function.update x (w 0) (s 0) i ≤ Function.update y (w 0) (s 0) i := by
      by_cases he : i = w 0
      · simp [he]
      simp only [Function.update_of_ne he];exact hxy i
    exact ⟨⟨hx,(Finset.sum_le_sum fun i _ => hz i).trans h.1.2⟩,ih hx hz _ h.2⟩

lemma last_point_ae (w : Word n N) (hw : IsCompleteWord w)
    {P : Vec (n+1) → Prop} (hp : ∀ᵐ x ∂(volume : Measure (Vec (n+1))),P x) :
    ∀ᵐ s ∂(volume : Measure (Vec N)),P (wordPt w 0 s) := by
  let S : Finset (Fin N) := Finset.univ.image (lastIdx w hw)
  let eS := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => ℝ) (fun t : Fin N => t ∈ S)
  have hmpS : MeasurePreserving eS volume volume := volume_preserving_piEquivPiSubtypeProd_finset S
  let e_idx : Fin (n + 1) ≃ {t : Fin N // t ∈ S} :=
    Equiv.ofBijective (fun j => ⟨lastIdx w hw j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
      ⟨fun a b h => lastIdx_injective w hw (congrArg Subtype.val h),
       fun ⟨t, ht⟩ => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact ⟨j, rfl⟩⟩
  let eL : ({t : Fin N // t ∈ S} → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ => ℝ) e_idx.symm
  have hmpL : MeasurePreserving eL volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ => ℝ) e_idx.symm
  have h₁ := hmpL.quasiMeasurePreserving.ae hp
  have h₂ : ∀ᵐ p : ({t : Fin N // t ∈ S} → ℝ) × ({t : Fin N // t ∉ S} → ℝ) ∂volume,P (eL p.1) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h₁
  filter_upwards [hmpS.quasiMeasurePreserving.ae h₂] with s hs
  have he : wordPt w 0 s = eL (eS s).1 := by
    ext j
    rw [wordPt_complete_eq_lastIdx w hw 0 s j]
    have ht := Equiv.piCongrLeft_apply_apply (fun _ => ℝ) e_idx.symm (eS s).1 (e_idx j)
    rw [e_idx.symm_apply_apply] at ht
    exact ht.symm
  rw [he];exact hs

lemma complete_anti (w : Word n N) (hw : IsCompleteWord w)
    {f : L2Simplex (n+1)} (hf : 0 ≤ᵐ[μSimplex (n+1)] (f : Vec (n+1) → ℝ))
    {x y : simplex (n+1)} (h : ∀ i,x.1 i ≤ y.1 i) :
    0 ≤ wordToC w hw f y ∧ wordToC w hw f y ≤ wordToC w hw f x := by
  let u := fun s : Vec N => (unitCube N).indicator
    (fun s => onSimplex (n+1) f (wordPt w 0 s)) s
  have hu : Integrable u := complete_word_L1_pullback w hw f
  have hp : 0 ≤ᵐ[volume] u := by
    have hf' : ∀ᵐ x ∂(volume : Measure (Vec (n+1))),0 ≤ onSimplex (n+1) f x := by
      filter_upwards [(ae_restrict_iff' (simplex_measurableSet _)).mp hf] with z hz
      by_cases h' : z ∈ simplex (n+1)
      · rw [onSimplex,indicator_of_mem h'];exact hz h'
      rw [onSimplex,indicator_of_notMem h']
    filter_upwards [last_point_ae w hw hf'] with s hs
    by_cases h' : s ∈ unitCube N
    · rw [show u s = _ from indicator_of_mem h' _];exact hs
    unfold u;rw [indicator_of_notMem h'];exact le_rfl
  let S := fun z : simplex (n+1) => {s : Vec N | wordMask w z.1 s}
  have he (z : simplex (n+1)) : wordToC w hw f z = ∫ s in S z,u s := by
    change wordRaw w (onSimplex (n+1) f) z.1 = _
    rw [wordRaw,← integral_indicator (wordMask_measurableSet _ _)]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    have hi : wordPt w z.1 s = wordPt w 0 s := by
      ext j;rw [wordPt_complete_eq_lastIdx w hw,wordPt_complete_eq_lastIdx w hw]
    by_cases hm : wordMask w z.1 s
    · simp [hi,hm,u,wordMask_imp_unitCube w z.1 s hm]
    simp [hm]
  rw [he,he]
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae hp),
    setIntegral_mono_set hu.integrableOn (ae_restrict_of_ae hp)
      (Eventually.of_forall fun s hs => mask_mono x.2.1 h s hs)⟩

end
end MaynardTaoAnalytic.Gap

