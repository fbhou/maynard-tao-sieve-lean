module

public import KySmallGram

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

/-! Bounded kernels and Fubini for the deletion map. -/
variable {j n : ℕ} {P Q : Sheet j} {B : ℝ}

lemma dot_simplex {F : Vec j → ℝ} (hf : Fit 1 F) (G : Vec j → ℝ) :
    dot F G = ∫ X,F X * G X ∂μSimplex j :=
  zero_extend_int (simplex_measurableSet _) fun X hx =>
    by rw [not_ne_iff.mp (mt (hf.supp X) hx),zero_mul]

lemma Plane.paired (hp : Plane 1 P) (hq : BFn (fun z : ℝ × Vec j => Q z.1 z.2)) :
    BFn (fun z : ℝ × ℝ => dot (P z.1) (Q z.2)) := by
  simp_rw [fun a b => dot_simplex (hp.fit a) (Q b)]
  have hx := hp.bdd.comp (u:=fun p : (ℝ × ℝ) × Vec j => (p.1.1,p.2)) (by fun_prop)
  have hy := hq.comp (u:=fun p : (ℝ × ℝ) × Vec j => (p.1.2,p.2)) (by fun_prop)
  exact (hx.mul hy).integrate (μSimplex j)

lemma Plane.line_bdd (hp : Plane 1 P) (i : Fin j) :
    BFn (fun p : ℝ × Vec j => line i (P p.1) p.2) := by
  have h := hp.bdd.comp (u:=fun p : (ℝ × Vec j) × ℝ => (p.1.1,Function.update p.1.2 i p.2))
    (by fun_prop)
  simp_rw [fun t => (hp.fit t).line_eq i]
  exact h.integrate (volume.restrict (Icc (0:ℝ) 1))

lemma Plane.D_bdd (hp : Plane 1 P) (T : ℝ) :
    BFn (fun p : ℝ × Vec j => D T (P p.1) p.2) := by
  have hb (s : Finset (Fin j)) : BFn (fun p : ℝ × Vec j =>
      ∑ i ∈ s,line i (P p.1) p.2) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty];exact BFn.const _
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hp.line_bdd i).add ih
  exact ((BFn.const T).mul hp.bdd).sub (hb Finset.univ)

lemma Plane.dot2 (hp : Plane 1 P) (hq : Plane 1 Q) :
    BFn (fun z : ℝ × ℝ => dot (P z.1) (Q z.2)) := hp.paired (Q:=Q) hq.bdd

lemma Plane.energy2 (hp : Plane 1 P) (hq : Plane 1 Q) (T : ℝ) :
    BFn (fun z : ℝ × ℝ => E T (P z.1) (Q z.2)) :=
  hp.paired (Q:=fun t => D T (Q t)) (hq.D_bdd T)

lemma Plane.average_dot (hp : Plane 1 P) (b : ℝ) {G : Vec j → ℝ} (hg : BFn G) :
    dot (average P b) G = ∫ t in Icc 0 b,dot (P t) G := by
  have hi := (hp.bdd.mul (hg.comp measurable_snd)).int
    ((volume.restrict (Icc (0:ℝ) b)).prod (μSimplex j))
  simp_rw [dot_simplex (hp.avg b),fun t => dot_simplex (hp.fit t)]
  rw [integral_integral_swap hi]
  simp only [average,integral_mul_const]

lemma Plane.average_E (hp : Plane 1 P) (b T : ℝ) {G : Vec j → ℝ} (hg : Fit 1 G) :
    E T (average P b) G = ∫ t in Icc 0 b,E T (P t) G :=
  hp.average_dot b (G:=D T G) (((BFn.const T).mul hg.toBFn).sub (op_bdd hg))

lemma E_scale_left (T r : ℝ) (F G : Vec j → ℝ) :
    E T (fun X => r*F X) G = r*E T F G := dot_scale _ _ r

lemma dot_fold (s : Large B n) (hp : Plane 1 P) {G : Vec j → ℝ} (hg : BFn G) :
    dot (foldIn B n P) G =
      ∫ t in Icc 0 (width B n),weight B n t*dot (P t) G := by
  rw [foldIn,(hp.mul (weight_bdd s)).average_dot _ hg]
  simp only [dot_scale]

lemma E_fold (s : Large B n) (hp : Plane 1 P) {G : Vec j → ℝ} (hg : Fit 1 G) (T : ℝ) :
    E T (foldIn B n P) G =
      ∫ t in Icc 0 (width B n),weight B n t*E T (P t) G := by
  rw [foldIn,(hp.mul (weight_bdd s)).average_E _ _ hg]
  simp only [E_scale_left]

end
end XorOpenProblems.Ky
