module

public import MaynardTaoAnalytic.TensorFiber

@[expose] public section

namespace MaynardTaoAnalytic.Low
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The general tensor comparison. The lower dimension uses the
bound on each projection separately. The next dimension uses their
sum on the complement of the full tensor direction. -/
open Relative Gap Set
namespace Data
variable {s : Data} {n : ℕ} {F : Vec (n+1) → ℝ} {e : ℝ → ℝ}

lemma Valid.sum_comparison (h : Valid s) (hf : Fit 1 F) (hz : BFn e) (he : Directed s e)
    (hs : ∑ i,cube (fun x => coefficient e i (s.tilt F) x^2) ≤ s.p*square (s.tilt F)) :
    marginalQ F ≤ s.T*mass F := by
  have hH := h.total_cost hf
  have hp := h.ppos
  have hT := h.tpos
  have hA := h.apos
  have hx := Finset.sum_le_sum (s:=Finset.univ) fun i _ => h.coordinate hf i he hz
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hx
  have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ s.T*s.A/s.p)
  rw [← mul_assoc _ s.p,div_mul_cancel₀ _ hp.ne'] at hh
  rw [marginalQ,cube_mass hf]
  linarith only [hx,hh,hH]

lemma Valid.lower_cap (h : Valid s) (hp : s.p = (↑(n+1:ℕ):ℝ)) :
    Cap (n+1) s.T := by
  obtain ⟨e,h₁,h₂,h₃⟩ := h.direction
  intro F hF
  refine h.sum_comparison hF.toFit h₁ h₃ ?_
  have he (i : Fin (n+1)) := square_proj h₁ h₂ i (s.tilt_fit hF.toFit).toBFn
  refine (Finset.sum_le_sum (fun i _ =>
    (proj_square h₁ h₂ i (s.tilt_fit hF.toFit).toBFn).symm.le.trans (he i))).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hp]

lemma Valid.upper_rank (h : Valid s) (hp : s.p = (n:ℝ)) : Rank (n+1) s.T := by
  obtain ⟨e,h₁,h₂,h₃⟩ := h.direction
  let w := fun x : Vec (n+1) => (unitCube _).indicator
    (fun x => exp (-(s.σ*totalX x)/2)) x * tensor e x
  have hw : BFn w := (restricted_bdd (g:=fun x => exp (-(s.σ*totalX x)/2))
    (by unfold totalX;fun_prop)).mul (tensor_bdd h₁ _)
  refine rank_from_dot hw ?_
  intro f hf ho
  have h₀ : cube (fun x => s.tilt f x*tensor e x) = 0 := by
    rw [← cube_ext (s.tilt_fit hf.toFit) _ (fun _ h => by rw [h,zero_mul]),← ho]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : f x = 0
      · simp [tilt,hx]
      simp only [w,indicator_of_mem (simplex_subset_unitCube _ (hf.supp x hx)),tilt]
      ring)
  refine h.sum_comparison hf.toFit h₁ h₃ ?_
  rw [hp]
  exact tensor_bound h₁ h₂ (s.tilt_fit hf.toFit).toBFn h₀

theorem Valid.comparison (h : Valid s) (hp : s.p = (↑(n+1:ℕ):ℝ)) :
    Mk_val (n+2) ≤ 1+s.T ∧ Gap.second (n+1) ≤ 1+s.T := by
  have h₁ := (h.lower_cap hp).top
  exact ⟨h₁,(h.upper_rank hp).second_le h₁⟩

end Data

end
end MaynardTaoAnalytic.Low

