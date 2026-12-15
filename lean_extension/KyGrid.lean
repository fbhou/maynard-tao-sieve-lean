module

public import KyKernel

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock hiding D move
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded Borel kernels restricted to a square, with no continuity
assumption on the two rows that are paired. -/
structure Grid (q : ℝ) (F : ℝ → ℝ → ℝ) : Prop where
  meas : Measurable (fun p : ℝ × ℝ => F p.1 p.2)
  bound : ∃ C : ℝ,0 ≤ C ∧ ∀ u ∈ Icc 0 q,∀ v ∈ Icc 0 q,|F u v| ≤ C

variable {q : ℝ} {F G : ℝ → ℝ → ℝ}

lemma Grid.global (h : BFn (fun p : ℝ × ℝ => F p.1 p.2)) (q : ℝ) : Grid q F := by
  obtain ⟨C,hC,hc⟩ := h.bounded
  exact ⟨h.meas,_,hC,fun x _ y _ => hc (x,y)⟩

lemma Grid.const (c q : ℝ) : Grid q (fun _ _ => c) := Grid.global (BFn.const c) _

lemma Grid.add (h : Grid q F) (g : Grid q G) : Grid q (fun x y => F x y+G x y) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := g.bound
  exact ⟨h.meas.add g.meas,_,add_nonneg hC hD,fun x hx y hy =>
    (abs_add_le _ _).trans (add_le_add (hc _ hx _ hy) (hd _ hx _ hy))⟩

lemma Grid.mul (h : Grid q F) (g : Grid q G) : Grid q (fun x y => F x y*G x y) := by
  obtain ⟨C,hC,hc⟩ := h.bound
  obtain ⟨D,hD,hd⟩ := g.bound
  refine ⟨h.meas.mul g.meas,_,mul_nonneg hC hD,fun x hx y hy => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hc x hx y hy) (hd x hx y hy) (abs_nonneg _) hC

lemma Grid.sub (h : Grid q F) (g : Grid q G) : Grid q (fun x y => F x y-G x y) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((Grid.const (-1) q).mul g)

lemma Grid.int (h : Grid q F) :
    Integrable (fun p : ℝ × ℝ => F p.1 p.2)
      ((volume.restrict (Icc 0 q)).prod (volume.restrict (Icc 0 q))) := by
  have hs : MeasurableSet (Icc 0 q ×ˢ Icc 0 q) := measurableSet_Icc.prod measurableSet_Icc
  have hu := (isCompact_Icc (a:=0) (b:=q)).prod (isCompact_Icc (a:=0) (b:=q))
  obtain ⟨C,_,hc⟩ := h.bound
  rw [Measure.prod_restrict,←Measure.volume_eq_prod]
  refine (integrableOn_const (C:=C) hu.measure_lt_top.ne).mono'
    h.meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with p hp
  exact hc _ hp.1 _ hp.2

lemma Grid.as_integral (h : Grid q F) :
    squareInt q F = ∫ p : ℝ × ℝ,F p.1 p.2
      ∂((volume.restrict (Icc 0 q)).prod (volume.restrict (Icc 0 q))) :=
  (integral_prod _ h.int).symm

lemma Grid.sum (h : Grid q F) (g : Grid q G) :
    squareInt q (fun x y => F x y+G x y) = squareInt q F + squareInt q G := by
  rw [(h.add g).as_integral,h.as_integral,g.as_integral,integral_add h.int g.int]

lemma Grid.difference (h : Grid q F) (g : Grid q G) :
    squareInt q (fun x y => F x y-G x y) = squareInt q F - squareInt q G := by
  rw [(h.sub g).as_integral,h.as_integral,g.as_integral,integral_sub h.int g.int]

lemma scale_square (q c : ℝ) (F : ℝ → ℝ → ℝ) :
    squareInt q (fun x y => c*F x y) = c*squareInt q F := by
  simp only [squareInt,integral_const_mul]

lemma Grid.dom (h : Grid q F) (g : Grid q G)
    (hv : ∀ x ∈ Icc 0 q,∀ y ∈ Icc 0 q,|F x y| ≤ G x y) :
    |squareInt q F| ≤ squareInt q G := by
  rw [h.as_integral,g.as_integral]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae h.int.abs g.int ?_)
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact hv _ hp.1 _ hp.2

end
end XorOpenProblems.Ky
