module

public import MaynardTaoAnalytic.ScaledResidual

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Convexity removes the mixed terms between different Bernstein
layers. It is applied only after subtraction of the value at radius one. -/
open Finset Set Certificate Grid Relative

lemma bSum {α β : Type} [MeasurableSpace α] {f : β → α → ℝ}
    (s : Finset β) (h : ∀ j,BFn (f j)) :
    BFn (fun a => ∑ j ∈ s,f j a) := by
  induction s using Finset.induction_on with
  | empty => simpa using (BFn.const (α:=α) 0)
  | @insert b s hb ih =>
    simp only [sum_insert hb]
    exact (h b).add ih

lemma wedge_sum {β : Type} (s : Finset β) (f : β → Binary) (hf : ∀ i,R2 (f i)) (R : ℝ) :
    wedge R (fun x y => ∑ i ∈ s,f i x y) = ∑ i ∈ s,wedge R (f i) := by
  have hi (i) (_ : i ∈ s) := R2.outInt (f:=f i) (hf i) R
  unfold wedge
  rw [← integral_finsetSum _ hi]
  exact setIntegral_congr_fun measurableSet_Icc fun x _ =>
    integral_finsetSum s fun i _ => R1.int (R2.section₂ (f:=f i) (hf i) x) 0 (R-x)

lemma sq_mean {α : Type} (s : Finset α) (f w : α → ℝ)
    (hw : ∀ i ∈ s,0 ≤ w i) (h : ∑ i ∈ s,w i = 1) :
    (∑ i ∈ s,w i*f i)^2 ≤ ∑ i ∈ s,w i*(f i)^2 := by
  let m := ∑ i ∈ s,w i*f i
  have he (i) : w i*(f i-m)^2 = w i*f i^2 - 2*m*(w i*f i) + m^2*w i := by ring
  have hh : 0 ≤ ∑ i ∈ s,w i*(f i-m)^2 :=
    sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  simp_rw [he,sum_add_distrib,sum_sub_distrib,← mul_sum,h] at hh
  unfold m at hh;linarith only [hh]

namespace Section

lemma disp_reg (R : ℝ) : R2 (displacement R) := by
  intro α _ x y hx hy
  simp only [displacement_eq]
  exact bSum (f:=fun i a => bern 22 R i * component i (x a) (y a)) _ fun i =>
    (BFn.const _).mul (component_cont i hx hy)

lemma mean_bound {R : ℝ} (hr : R ∈ Icc (0:ℝ) 1) :
    wedge 1 (fun x y => displacement R x y^2) ≤
      ∑ j ∈ range 23,bern 22 R j*((level j:ℝ)/1000000000) := by
  let F := fun j x y => bern 22 R j * component j x y^2
  have hf (j) : R2 (F j) :=
    fun hx hy => (BFn.const _).mul (component_cont j hx hy).sq
  have hg : R2 (fun x y => ∑ j ∈ range 23,F j x y) := by
    intro α _ x y hx hy
    exact bSum (f:=fun j a => F j (x a) (y a)) _ fun j => hf j hx hy
  have hd : R2 (fun x y => displacement R x y^2) := fun hx hy => (disp_reg R hx hy).sq
  refine (wedge_mono (g:=fun x y => ∑ j ∈ range 23,F j x y) hd hg (R:=1) ?_).trans ?_
  · intro x y _ _ _
    rw [displacement_eq]
    exact sq_mean (range 23) (fun i => component i x y) (bern 22 R)
      (fun i _ => bern_nn hr _ _) (bern_sum 22 R)
  rw [wedge_sum _ F hf]
  refine sum_le_sum fun i hi => ?_
  change wedge 1 (fun x y => bern 22 R i*component i x y^2) ≤ _
  rw [wedge_scale]
  exact mul_le_mul_of_nonneg_left (component_bound i (Nat.le_of_lt_succ (mem_range.mp hi)))
    (bern_nn hr _ _)

theorem dispersion {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)^2*density t*wedge 1 (fun x y => displacement (1-t) x y^2) ≤ (25/1000)^2*t :=
  (mul_le_mul_of_nonneg_left (mean_bound ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩)
    (mul_nonneg (sq_nonneg _) (density_pos ht).le)).trans (envelope_bound ht)

end Section

end
end MaynardTaoAnalytic.Quartic

