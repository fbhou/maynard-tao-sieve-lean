module

public import MaynardTaoAnalytic.ScoreBound
public import MaynardTaoAnalytic.ProductDensity

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Each accurate monotone approximation has a point with a typical
quantile profile and a value comparable to the product density. -/
open Moments
variable {n : ℕ} {N T α lam : ℝ}

structure Down (F : Vec n → ℝ) : Prop extends Trial F where
  pos : ∀ x,0 ≤ F x
  dec : ∀ x y,(∀ i,0 ≤ x i) → (∀ i,x i ≤ y i) → F y ≤ F x
  sym : ∀ x,∀ σ : Equiv.Perm (Fin n),F (x ∘ σ) = F x

lemma sq_norm (f : L2Simplex n) :
    (∫ x,f x^2 ∂μSimplex n) = ‖f‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [sq,Real.inner_apply]

lemma Narrow.find_point {f : L2Simplex (n+2)} {F : Vec (n+2) → ℝ}
    (hn : Narrow n N T α) (hf : Branch lam f) (hl : lam ≤ T) (hd : T-lam ≤ 1/N^4)
    (hF : Down F) (hx : ‖f-hF.toTrial.lift‖ ≤ 1/4) :
    ∃ x ∈ simplex (n+2),Typical (quant (N*T) x) (10*α) ∧ density (N*T) x ≤ 4*F x^2 := by
  obtain ⟨S,hs⟩ := fine_grid hn.small (by linarith [hn.tiny])
  have he := hn.total_score hf hl hd hs
  let Z := score (n:=n+2) (N*T) N α S
  let g := f-hF.toTrial.lift
  have h₂ : ‖g‖^2 ≤ (1/4:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) hx _
  let d := density (n:=n+2) (N*T)
  have h₃ : (∫ x,d x ∂μSimplex (n+2)) ≤ 1 :=
    (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (density_nonneg _)) (density_int hn.bpos _)).trans_eq
      (density_one hn.bpos _)
  by_contra! h
  have h₄ : (∫ x,f x^2 ∂μSimplex (n+2)) ≤
      (∫ x,Z x*f x^2 ∂μSimplex (n+2)) + 2*(∫ x,g x^2 ∂μSimplex (n+2)) +
      (∫ x,d x ∂μSimplex (n+2))/2 := by
    have hi : Integrable (fun x => Z x*f x^2) (μSimplex (n+2)) := score_int _ hn.npos hn.small _ _
    have hj := (Lp.memLp g).integrable_sq.const_mul (2:ℝ)
    have hk : Integrable d (μSimplex (n+2)) := (density_int hn.bpos _).integrableOn
    rw [← integral_const_mul,← integral_div,← integral_add hi hj,← integral_add
      (Relative.plusInt hi hj) (hk.div_const _)]
    refine integral_mono_ae (Lp.memLp f).integrable_sq
      (Relative.plusInt (Relative.plusInt hi hj) (hk.div_const _)) ?_
    filter_upwards [ae_restrict_mem (simplex_measurableSet _),Lp.coeFn_sub f hF.toTrial.lift,hF.toTrial.ae]
      with x hm h₁ h₅
    have hg : g x = f x-F x := by unfold g;rw [h₁,Pi.sub_apply,h₅]
    have hz : 0 ≤ Z x := score_pos hn.npos hn.small _ _ _
    have hd' : 0 ≤ d x := density_nonneg _ _
    by_cases hu : Z x < 1
    · have hp := hs.typical hn.dim hn.small (by linarith [hn.tiny]) hu
      have hc : 4*F x^2 < d x := h x hm hp
      rw [hg]
      nlinarith only [hc,mul_nonneg hz (sq_nonneg (f x)),sq_nonneg (f x-2*F x)]
    nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_gt hu) (sq_nonneg (f x)),
      sq_nonneg (g x),hd']
  rw [sq_norm,hf.unit,one_pow,sq_norm] at h₄
  change (∫ x,Z x*f x^2 ∂μSimplex (n+2)) ≤ 1/8 at he
  linarith

end
end MaynardTaoAnalytic.Gap

