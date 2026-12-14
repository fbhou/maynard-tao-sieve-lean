module

public import MaynardTaoAnalytic.PowerChord
public import MaynardTaoAnalytic.DisjointCorner

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Transfer a test under dilation by scaling its two signs
separately. The exact mass then gives the rational decay factor. -/
open Set Relative
variable {f g ψ : ℝ → ℝ} {v L : ℝ}

lemma Profile.error_factor (hp : Profile plane ψ) (hf : BFn f)
    (hf0 : ∀ x,0 ≤ f x) (hv : v ∈ I) :
    ∃ r ∈ Icc (v^9) v,err (dil ψ (v^18)) f = v^9*r*err ψ f := by
  have hu : v^9 ≤ v := by
    simpa only [pow_one] using pow_le_pow_of_le_one hv.1 hv.2 (show 1 ≤ 9 by decide)
  have h₁ := ((BFn.const 1).sub hp.toBFn).mul hf
  have h₂ := ((BFn.const 1).sub (dil_bdd hp.toBFn (v^18))).mul hf
  have hl : v^18*err ψ f ≤ err (dil ψ (v^18)) f := by
    unfold err total1
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((h₁.intervalInt _ _).integrable.const_mul _)
      (h₂.intervalInt _ _) measurableSet_Icc fun t ht => ?_
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (hp.power_chord ht hv).1 (hf0 _)
  have hr : err (dil ψ (v^18)) f ≤ v^10*err ψ f := by
    unfold err total1
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h₂.intervalInt _ _)
      ((h₁.intervalInt _ _).integrable.const_mul _) measurableSet_Icc fun t ht => ?_
    rw [← mul_assoc];exact mul_le_mul_of_nonneg_right (hp.power_chord ht hv).2 (hf0 _)
  obtain ⟨r,hr',he⟩ := intermediate_value_Icc hu (f:=fun r => v^9*r*err ψ f) (by fun_prop)
    (show err (dil ψ (v^18)) f ∈ Icc _ _ from
      ⟨by rw [← pow_add];exact hl,by rw [← pow_succ];exact hr⟩)
  exact ⟨r,hr',he.symm⟩

lemma err_combine (hψ : BFn ψ) (hf : BFn f) (hg : BFn g) (r s : ℝ) :
    err ψ (fun x => r*f x-s*g x) = r*err ψ f-s*err ψ g := by
  have h₁ := ((BFn.const 1).sub hψ).mul hf
  have h₂ := ((BFn.const 1).sub hψ).mul hg
  unfold err total1
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    ((h₁.intervalInt _ _).integrable.const_mul _) ((h₂.intervalInt _ _).integrable.const_mul _)]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by ring

lemma signs (hf : BFn f) :
    ∃ u v : ℝ → ℝ,BFn u ∧ BFn v ∧ (∀ x,0 ≤ u x) ∧ (∀ x,0 ≤ v x) ∧
    (∀ x,u x*v x=0) ∧ f = fun x => u x-v x := by
  let u := fun x => max (f x) 0
  let v := fun x => max (-f x) 0
  obtain ⟨C,hC,h⟩ := hf.bounded
  have hu : BFn u := ⟨hf.meas.max measurable_const,C,hC,fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((le_abs_self _).trans (h _)) hC⟩
  have hv : BFn v := ⟨hf.meas.neg.max measurable_const,C,hC,fun x => by
    rw [abs_of_nonneg (le_max_right _ _)]
    exact max_le ((neg_le_abs _).trans (h _)) hC⟩
  refine ⟨u,v,hu,hv,fun x => le_max_right _ _,fun x => le_max_right _ _,?_,?_⟩
  · intro x;unfold u v;rcases le_total (f x) 0 with hh|hh
    · rw [max_eq_right hh,zero_mul]
    rw [max_eq_right (neg_nonpos.mpr hh),mul_zero]
  funext x;unfold u v;grind

theorem Profile.square_decay (hp : Profile plane ψ) (hL : L ∈ I) (hf : BFn f) :
    err (dil ψ L) f^2 ≤ L*((1-size ψ/plane)*form1 1 f) := by
  obtain ⟨v,hv,rfl⟩ := root18 hL
  obtain ⟨u,w,hu,hw,hu',hw',hud,hf'⟩ := signs hf
  obtain ⟨r,hr,he⟩ := hp.error_factor hu hu' hv
  obtain ⟨s,hs,he'⟩ := hp.error_factor hw hw' hv
  let g := fun x => r*u x-s*w x
  have hg : BFn g := ((BFn.const r).mul hu).sub ((BFn.const s).mul hw)
  have hl : err (dil ψ (v^18)) f = v^9*err ψ g := by
    have hi := err_combine (dil_bdd hp.toBFn (v^18)) hu hw 1 1
    simp only [one_mul] at hi
    rw [hf',hi,he,he']
    unfold g;rw [err_combine hp.toBFn hu hw];ring
  have h₀ : 0 ≤ 1-size ψ/plane := sub_nonneg.mpr (hp.size_le plane_pos)
  have ht : form1 1 g ≤ form1 1 f := by
    rw [hf'];exact sign_contraction hu hw hud hv hr hs
  rw [hl,mul_pow,← pow_mul,show 9*2=18 by decide]
  exact mul_le_mul_of_nonneg_left ((hp.err_square plane_pos hg).trans
    (mul_le_mul_of_nonneg_left ht h₀)) hL.1

end
end MaynardTaoAnalytic.Low

