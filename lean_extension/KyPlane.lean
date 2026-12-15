module

public import KyWave

@[expose] public section

namespace XorOpenProblems.Ky
open MaynardTaoAnalytic hiding dot
open MaynardTaoAnalytic.Fock
open MaynardTaoAnalytic.Empirical hiding form bill
open MaynardTaoAnalytic.Relative
open MaynardTaoAnalytic.Rates (Sym)
open MaynardTaoAnalytic.Gap
open XorOpenProblems.Signed XorOpenProblems.Face
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Bounded measurable families of sections, before passing to L².
The support radius is uniform in the real parameter. -/

abbrev Sheet (j : ℕ) := ℝ → Vec j → ℝ

structure Plane {j : ℕ} (R : ℝ) (u : Sheet j) : Prop where
  bdd : BFn (fun p : ℝ × Vec j => u p.1 p.2)
  fit : ∀ t,Fit R (u t)

variable {j : ℕ} {R S r : ℝ} {u v : Sheet j}

lemma Plane.mono (h : Plane R u) (hs : R ≤ S) : Plane S u :=
  ⟨h.bdd,fun t => (h.fit t).widen hs⟩

lemma Plane.sub (h : Plane R u) (h' : Plane R v) : Plane R (fun t => u t-v t) :=
  ⟨h.bdd.sub h'.bdd,fun t => fit_sub (h.fit t) (h'.fit t)⟩

lemma Plane.mul (h : Plane R u) {w : ℝ → ℝ} (hw : BFn w) :
    Plane R (fun t X => w t*u t X) :=
  ⟨(hw.comp measurable_fst).mul h.bdd,fun t => (h.fit t).scale _⟩

lemma Plane.const {F : Vec j → ℝ} (hf : Fit R F) : Plane R (fun _ => F) :=
  ⟨hf.toBFn.comp measurable_snd,fun _ => hf⟩

lemma Plane.rows {F : Vec (j+1) → ℝ} (hf : Fit 1 F) : Plane 1 (row F) :=
  ⟨hf.toBFn.rows measurable_fst measurable_snd,hf.row_unit⟩

lemma Plane.sq_prod (h : Plane R u) (a b : ℝ) :
    Integrable (fun p : ℝ × Vec j => u p.1 p.2^2)
      ((volume.restrict (Icc a b)).prod volume) := by
  refine h.bdd.sq.extInt (MeasurableSet.univ.prod (scaledSimplex_measurableSet _ R)) ?_ ?_
  · rw [Measure.prod_prod]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (scaled_finite _ _)
  exact fun p hp => ⟨trivial,(h.fit p.1).supp p.2 (by simpa using hp)⟩

lemma Plane.sq_int (h : Plane R u) (a b : ℝ) :
    IntegrableOn (fun t => mass (u t)) (Icc a b) :=
  (h.sq_prod a b).integral_prod_left

lemma Plane.swap_mass (h : Plane R u) (a b : ℝ) :
    (∫ t in Icc a b,mass (u t)) = ∫ X,∫ t in Icc a b,u t X^2 :=
  integral_integral_swap (h.sq_prod a b)

def rescaled (r : ℝ) (F : Vec j → ℝ) : Vec j → ℝ := fun X => F (r • X)

lemma rescaled_fit {F : Vec j → ℝ} (hf : Fit R F) (hr : 0 < r) :
    Fit (R/r) (rescaled r F) := by
  refine ⟨hf.toBFn.comp (u:=fun X : Vec j => r • X) (by fun_prop),fun X hx => ?_⟩
  have h := hf.supp (r • X) hx
  have ht := h.2
  simp only [Pi.smul_apply,smul_eq_mul,←Finset.mul_sum] at ht
  exact ⟨fun i => nonneg_of_mul_nonneg_right (h.1 i) hr,
    (le_div_iff₀ hr).mpr ((mul_comm _ _).le.trans ht)⟩

lemma rescaled_mass (hr : 0 < r) (F : Vec j → ℝ) :
    mass F = r^j*mass (rescaled r F) :=
  scale_integral hr (fun X => F X^2)

lemma Plane.zoom (h : Plane R u) (hr : 0 < r) : Plane (R/r) (fun t => rescaled r (u t)) :=
  ⟨h.bdd.comp (u:=fun p : ℝ × Vec j => (p.1,r • p.2)) (by fun_prop),
    fun t => rescaled_fit (h.fit t) hr⟩

def average (v : Sheet j) (b : ℝ) (X : Vec j) := ∫ t in Icc 0 b,v t X

lemma Plane.avg (h : Plane R u) (b : ℝ) : Fit R (average u b) := by
  refine ⟨(h.bdd.comp (u:=Prod.swap) measurable_swap).integrate
    (volume.restrict (Icc (0:ℝ) b)),fun X he => ?_⟩
  by_contra hx
  exact he (setIntegral_eq_zero_of_forall_eq_zero
    (fun t _ => not_ne_iff.mp (mt ((h.fit t).supp X) hx)))

lemma Plane.evaluate (h : Plane R u) (X : Vec j) : BFn (fun t => u t X) :=
  h.bdd.comp (u:=fun t => (t,X)) (measurable_id.prodMk measurable_const)

end
end XorOpenProblems.Ky
