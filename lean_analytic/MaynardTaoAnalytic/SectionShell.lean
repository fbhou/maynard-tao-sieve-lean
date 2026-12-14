module

public import MaynardTaoAnalytic.InteractionFormula

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Shell estimates for a triangle or an interval with a moving
right endpoint. These estimates include an empty inner domain. -/
open Relative Set
variable {R t C A : ℝ}

lemma wedge_nested {f : Binary} (hf : R2 f) (ht : 0 ≤ t)
    (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → 0 ≤ f x y) :
    wedge (R-t) f ≤ wedge R f := by
  let v := fun x => ∫ y in Icc 0 (R-x),f x y
  have hi : IntegrableOn v (Icc 0 R) := hf.outInt R
  have hsub : Icc (0:ℝ) (R-t) ⊆ Icc 0 R := Icc_subset_Icc le_rfl (sub_le_self _ ht)
  have hp (x : ℝ) (hx : x ∈ Icc 0 R) : 0 ≤ v x :=
    setIntegral_nonneg measurableSet_Icc fun y hy => h x y hx.1 hy.1 (by linarith [hy.2])
  refine le_trans (b:=∫ x in Icc 0 (R-t),v x)
    (setIntegral_mono_on (hf.outInt _) (hi.mono_set hsub) measurableSet_Icc ?_)
    (setIntegral_mono_set hi ?_ (Eventually.of_forall hsub))
  · intro x hx
    refine setIntegral_mono_set (R1.int (hf.section₂ x) 0 (R-x)) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact h x y hx.1 hy.1 (by linarith [hy.2])
    exact Eventually.of_forall (Icc_subset_Icc le_rfl (by linarith))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hp x hx

lemma wedge_shell {f : Binary} (hf : R2 f) (hr : 0 ≤ R) (ht : 0 ≤ t) (hc : 0 ≤ C)
    (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → |f x y| ≤ C) :
    |wedge (R-t) f-wedge R f| ≤ C*R*t := by
  rcases le_total R t with hl|hl
  · rw [wedge_empty _ (sub_nonpos.mpr hl),zero_sub,abs_neg]
    exact (wedge_short hf hr h).trans (by
      linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg hc hr),
        mul_nonneg hc (sq_nonneg R)])
  have ha : R2 (fun x y => C+f x y) := fun hx hy => (BFn.const _).add (hf hx hy)
  have hb : R2 (fun x y => C-f x y) := fun hx hy => (BFn.const _).sub (hf hx hy)
  have he := wedge_nested (R:=R) (f:=fun x y => C+f x y) ha ht fun x y hx hy hz => by linarith [(abs_le.mp (h x y hx hy hz)).1]
  have hd := wedge_nested (R:=R) (f:=fun x y => C-f x y) hb ht fun x y hx hy hz => by linarith [(abs_le.mp (h x y hx hy hz)).2]
  simp only [wedge_add (f:=fun _ _ => C) (r2_const C) hf,wedge_sub (f:=fun _ _ => C) (r2_const C) hf,wedge_const hr,
    wedge_const (sub_nonneg.mpr hl)] at he hd
  rw [abs_le]
  constructor <;> linarith only [he,hd,mul_nonneg hc (sq_nonneg t)]

lemma change_wedge {f g : Binary} (hf : R2 f) (hg : R2 g)
    (hr : 0 ≤ R) (ht : 0 ≤ t) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (h : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R → |f x y| ≤ C)
    (he : ∀ x y,0 ≤ x → 0 ≤ y → x+y ≤ R-t → |g x y-f x y| ≤ A) :
    |wedge (R-t) g-wedge R f| ≤ A*R^2/2+C*R*t := by
  have hh := wedge_shell hf hr ht hc h
  refine (abs_sub_le _ (wedge (R-t) f) _).trans (add_le_add ?_ hh)
  rcases le_total R t with hl|hl
  · rw [wedge_empty _ (sub_nonpos.mpr hl),wedge_empty _ (sub_nonpos.mpr hl),sub_zero,abs_zero]
    positivity
  have hi : R2 (fun x y => g x y-f x y) := fun hx hy => (hg hx hy).sub (hf hx hy)
  rw [← wedge_sub hg hf]
  refine (wedge_short hi (sub_nonneg.mpr hl) he).trans ?_
  gcongr;linarith

lemma change_interval {f g : Unary} (hf : R1 f) (hg : R1 g)
    (hr : 0 ≤ R) (ht : 0 ≤ t) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (h : ∀ x ∈ Icc 0 R,|f x| ≤ C)
    (he : ∀ x ∈ Icc 0 (R-t),|g x-f x| ≤ A) :
    |(∫ x in Icc 0 (R-t),g x)-(∫ x in Icc 0 R,f x)| ≤ R*A+t*C := by
  rcases le_total R t with hl|hl
  · have hz : (∫ x in Icc 0 (R-t),g x) = 0 := by
      rcases hl.eq_or_lt with e|e
      · simp [e]
      simp [Icc_eq_empty_of_lt (sub_neg.mpr e)]
    rw [hz,zero_sub,abs_neg]
    exact (row_abs hr h).trans (by linarith [mul_le_mul_of_nonneg_right hl hc,mul_nonneg hr ha])
  have hs := sub_nonneg.mpr hl
  have hb : |∫ x in Icc (R-t) R,f x| ≤ (R-(R-t))*C :=
    integral_abs_const (sub_le_self R ht) fun x hx => h x ⟨hs.trans hx.1,hx.2⟩
  rw [row_join hf hs (sub_le_self R ht),← sub_sub,← integral_sub (hg.int _ _) (hf.int _ _)]
  exact (abs_sub _ _).trans (by linarith only [row_abs hs he,hb,mul_nonneg ht ha])

end
end MaynardTaoAnalytic.Quartic

