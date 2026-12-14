module

public import MaynardTaoAnalytic.ExponentialSum

@[expose] public section

namespace MaynardTaoAnalytic.Low.Decay
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A universal integral bound for the second variational value.
The weight exponent is valid up to log(1+2a), including the earlier
choice 14/25. -/
open Relative Gap Set
variable {σ : ℝ} {ψ : ℝ → ℝ}

theorem comparison (hp : Profile plane ψ) (hs : 0 ≤ σ) (hσ : σ ≤ log (1+2*plane))
    (n : ℕ) :
    Mk_val (n+2) ≤ 1+costFactor σ (n+1) ψ ∧
    second (n+1) ≤ 1+costFactor σ (n+1) ψ := by
  have p : 0 < (n:ℝ)+1 := by positivity
  obtain ⟨e,h₁,h₂,h₃⟩ := one_direction hs p (normalized_bdd hp.toBFn)
  have h₄ : Cap (n+1) (costFactor σ (n+1) ψ) := by
    intro F hF
    refine general_sum hp hs hσ hF.toFit p h₁ h₃ ?_
    have hv (i : Fin (n+1)) := square_proj h₁ h₂ i (fit_tilt σ hF.toFit).toBFn
    refine (Finset.sum_le_sum (fun i _ =>
      (proj_square h₁ h₂ i (fit_tilt σ hF.toFit).toBFn).symm.le.trans (hv i))).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  have h₅ : Rank (n+2) (costFactor σ (n+1) ψ) := by
    let w := fun x : Vec (n+2) =>
      (unitCube _).indicator (fun x => exp (-(σ*totalX x)/2)) x*tensor e x
    have hw : BFn w := (restricted_bdd (g:=fun x => exp (-(σ*totalX x)/2))
      (by unfold totalX;fun_prop)).mul (tensor_bdd h₁ _)
    refine rank_from_dot hw ?_
    intro f hf ho
    have h₀ : cube (fun x => tilt σ f x*tensor e x)=0 := by
      rw [← cube_ext (fit_tilt σ hf.toFit) _ (fun _ h => by rw [h,zero_mul]),← ho]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : f x=0
      · simp [tilt,hx]
      simp only [w,indicator_of_mem (simplex_subset_unitCube _ (hf.supp x hx)),tilt]
      ring
    refine general_sum hp hs hσ hf.toFit p h₁ h₃ ?_
    simpa only [Nat.cast_succ] using tensor_bound h₁ h₂ (fit_tilt σ hf.toFit).toBFn h₀
  exact ⟨h₄.top,h₅.second_le h₄.top⟩

theorem universal :
    ∃ ψ,Profile plane ψ ∧
      ∀ σ ∈ Icc (0:ℝ) (log (1+2*plane)),∀ n : ℕ,
        Mk_val (n+2) ≤ 1+(n+1)*plane*star σ n (normalized ψ) ∧
        second (n+1) ≤ 1+(n+1)*plane*star σ n (normalized ψ) := by
  obtain ⟨ψ,hp⟩ := plane_profile
  refine ⟨ψ,hp,fun σ hσ n => ?_⟩
  simpa only [costFactor,add_sub_cancel_right] using comparison hp hσ.1 hσ.2 n

theorem exponent_fourteen :
    ∃ ψ,Profile plane ψ ∧ ∀ n : ℕ,
      second (n+1) ≤ 1+(n+1)*plane*star (14/25) n (normalized ψ) := by
  obtain ⟨ψ,hp,h⟩ := universal
  exact ⟨ψ,hp,fun n => (h _ ⟨by norm_num,plane_log⟩ n).2⟩

end
end MaynardTaoAnalytic.Low.Decay

