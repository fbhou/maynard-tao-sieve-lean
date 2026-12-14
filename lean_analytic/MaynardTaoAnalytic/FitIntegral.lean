module

public import MaynardTaoAnalytic.RowSize

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The integrated projection correction stays in the space of
lifts. This lets us work with approximate best approximations even
if the range of the lift is not closed. -/
open Set Relative

def refit (q : Binary) (t : ℝ) := liftSum q (fitted t)
def fitIntegral (f : Unary) (x : ℝ) := ∫ t in Icc (0:ℝ) 1,f t*fitted t x

variable {q : Binary} {f : Unary}

lemma refit_reg (hq : R2 q) : R4 (refit q) := by
  intro α _ t x y z ht hx hy hz
  exact (((fitted_reg ht hx).mul (channel_reg hq hx hy hz)).add
    ((fitted_reg ht hy).mul (channel_reg hq hy hz hx))).add
    ((fitted_reg ht hz).mul (channel_reg hq hz hx hy))

lemma fitIntegral_reg (hf : R1 f) : R1 (fitIntegral f) := by
  intro α _ x hx
  exact bInt 0 1 fun ht => (hf ht).mul (fitted_reg ht (hx.comp measurable_fst))

lemma integral_fitted (q : Binary) (hf : R1 f) :
    sweep (refit q) f = liftSum q (fitIntegral f) := by
  funext x y z
  let v := fun x y z t => f t*liftRow q (fitted t) x y z
  have hi (x y z : ℝ) : IntegrableOn (v x y z) (Icc 0 1) := by
    apply R1.int
    exact fun ht => (hf ht).mul ((fitted_reg ht (BFn.const _)).mul (BFn.const _))
  have hh : IntegrableOn (fun t => v x y z t+v y z x t) (Icc 0 1) :=
    (hi x y z).add (hi y z x)
  have he (x y z : ℝ) : (∫ t in Icc (0:ℝ) 1,v x y z t) = liftRow q (fitIntegral f) x y z := by
    simp only [v,liftRow,fitIntegral,← integral_mul_const,mul_assoc]
  rw [sweep,liftSum,turns,← he,← he,← he,← integral_add (hi x y z) (hi y z x),
    ← integral_add hh (hi z x y)]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by
    unfold refit liftSum turns v;ring

theorem Profile.refit_size (hq : Profile q) (hf : R1 f) :
    length3 (liftSum q (fitIntegral f)) ≤ 2100*length1 f := by
  rw [← integral_fitted q hf]
  refine sweep_bound (v:=refit q) (refit_reg hq.reg) hf (by norm_num) ?_
  intro t ht
  have hp := sub_nonneg.mpr ht.2
  have hr : R3 (refit q t) := fun hx hy hz => refit_reg hq.reg (BFn.const t) hx hy hz
  have hs : R3 (fun x y z => refit q t x y z^2) := fun hx hy hz => (hr hx hy hz).sq
  have he (x y z : ℝ) (h : solid x y z) :
      |liftRow q (fitted t) x y z| ≤ 700*t*(1-t)^2 := by
    have h₁ : |channel q x y z| ≤ 7 := (channel_bound hq.bounded h).trans (by linarith [h.1])
    rw [liftRow,abs_mul]
    have := ht.1
    exact (mul_le_mul (fitted_bound ht h.first_mem) h₁ (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine (cone_mono (g:=fun _ _ _ => (2100*t*(1-t)^2)^2) hs (r3_const _) (R:=1) ?_).trans ?_
  · intro x y z hx hy hz h
    have h₀ : solid x y z := ⟨hx,hy,hz,h⟩
    apply sq_le_sq.mpr
    refine le_trans ?_ (le_abs_self _)
    unfold refit liftSum turns
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [he _ _ _ h₀,he _ _ _ h₀.turn,he _ _ _ h₀.turn.turn]
  rw [cone_const zero_le_one]
  linarith only [cost_lower ht,cost_nn ht,mul_le_mul_of_nonneg_right
    (show t^2 ≤ t by nlinarith [ht.1,ht.2]) (pow_nonneg hp 4)]

end
end MaynardTaoAnalytic.Quartic

