module

public import MaynardTaoAnalytic.ResidualChange

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A single quadratic estimate valid up to both ends of the
section parameter interval. -/
open Set Relative

lemma correction_square {u v b : ℝ} (hb : |u+v| ≤ b) :
    u^2 ≤ 26/25*v^2+26*b^2 := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at hh
  linarith only [hh,sq_nonneg (v+25*(u+v))]

lemma residual_estimate {t G : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (he : (1-t)^2*density t*G ≤ (25/1000)^2*t) :
    (1-t)^2 * (26*(30*t*(1-t)*tol)^2*1^2/2 + 26/25*(1-t)^4*G) ≤
      (26/1000)^2*cost t := by
  have hr : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have h₀ := (density_range ht).2
  have h₁ : t^2*density t ≤ t := by
    exact (mul_le_of_le_one_right (sq_nonneg t) (by linarith)).trans
      (by nlinarith [ht.1,ht.2])
  rw [cost,← mul_div_assoc,le_div_iff₀ (density_pos ht)]
  have ht' : 0 ≤ (1-t)^4 := by positivity
  unfold tol
  linarith only [mul_le_mul_of_nonneg_left he ht',mul_le_mul_of_nonneg_left h₁ ht',
    mul_nonneg ht.1 ht']

theorem Profile.residual_norm {q : Binary} (hq : Profile q) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    wedge (1-t) (fun y z => residual (Mk_val 3) q t y z ^2) ≤ (26/1000)^2*cost t := by
  let A := fun y z => residual (Mk_val 3) q t ((1-t)*y) ((1-t)*z)^2
  let B := fun y z => 26/25*(1-t)^4*displacement (1-t) y z^2
  let c := 26*(30*t*(1-t)*tol)^2
  have ha : R2 A := fun hy hz => (residual_reg hq.reg (Mk_val 3) (BFn.const _)
    ((BFn.const _).mul hy) ((BFn.const _).mul hz)).sq
  have hb : R2 B := fun hy hz => (BFn.const _).mul (Section.disp_reg _ hy hz).sq
  have hc : R2 (fun y z => c+B y z) := fun hy hz => (BFn.const c).add (hb hy hz)
  rw [stretch_wedge _ (sub_nonneg.mpr ht.2)]
  refine le_trans (b:= (1-t)^2*wedge 1 (fun y z => c+B y z))
    (mul_le_mul_of_nonneg_left
      (wedge_mono (f:=A) (g:=fun y z => c+B y z) ha hc ?_) (sq_nonneg _)) ?_
  · intro y z hy hz hs
    refine (correction_square (hq.transfer ht ⟨hy,hz,hs⟩)).trans_eq ?_
    unfold B c;ring
  rw [wedge_add (r2_const c) hb,wedge_const zero_le_one]
  unfold B
  rw [wedge_scale]
  exact residual_estimate ht (Section.dispersion ht)

end
end MaynardTaoAnalytic.Quartic

