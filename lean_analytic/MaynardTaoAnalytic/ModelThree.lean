module

public import MaynardTaoAnalytic.GroundTriple

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A positive test function on the tetrahedron. The uniform
residual of its three marginals controls its operator residual. -/
open Relative Low Grid Set

def synthesized (f : Binary) (x y z : ℝ) := f x y + f x z + f y z

lemma synth_reg {f : Binary} (hf : R2 f) : R3 (synthesized f) :=
  fun hx hy hz => ((hf hx hy).add (hf hx hz)).add (hf hy hz)

lemma synth_sym {f : Binary} (hf : R2 f) (hs : ∀ x y,f x y=f y x) :
    S3 (synthesized f) := by
  refine ⟨synth_reg hf,fun x y z => ?_,fun x y z => ?_⟩
  · unfold synthesized;rw [hs x y];ring
  unfold synthesized;rw [hs x y,hs x z];ring

lemma segment_reg {q : Binary} (hq : R2 q) : R2 (Grid.segment q) := by
  intro α _ x y hx hy
  exact (((BFn.const _).sub hx).sub hy).mul (hq hx hy)

lemma segment_flip {q : Binary} (hs : ∀ x y,q x y = q y x) (x y : ℝ) :
    Grid.segment q x y = Grid.segment q y x := by
  rw [Grid.segment,Grid.segment,hs x y,sub_right_comm]

lemma average_step {q : Binary} (hq : R2 q) (x y : ℝ) :
    (∫ t in Icc (0:ℝ) 1,synthesized (Grid.segment q) x y (t*(1-x-y))) = step q x y := by
  have hh (a : ℝ) : IntegrableOn (fun t => Grid.segment q a (t*(1-x-y))) (Icc 0 1) := by
    apply R1.int
    exact fun ht => segment_reg hq (BFn.const _) (ht.mul (BFn.const _))
  have hi : IntegrableOn (fun _ : ℝ => Grid.segment q x y) (Icc 0 1) :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hj : IntegrableOn (fun t => Grid.segment q x y+Grid.segment q x (t*(1-x-y))) (Icc 0 1) := hi.add (hh x)
  unfold synthesized step leg
  rw [show 1-y-x=1-x-y by ring,integral_add hj (hh y),integral_add hi (hh x),
    setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc]
  norm_num

lemma synthesized_row {q : Binary} (hq : R2 q) {x y : ℝ} (h : tri x y) :
    lastRow (synthesized (Grid.segment q)) x y = (1-x-y)*step q x y := by
  rw [lastRow,scale_unit _ h.base,← average_step hq]
  unfold I
  apply congrArg (fun a => (1-x-y)*a)
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => by rw [mul_comm (1-x-y) t]

def err : ℝ := 1/250000000000
def model := synthesized (Grid.segment large)

lemma large_reg : R2 large := R2.cont (trial_cont fine)
lemma small_reg : R2 small := R2.cont (trial_cont coarse)

lemma model_sym : S3 model := synth_sym (segment_reg large_reg) (segment_flip large_flip)

lemma model_cont : Continuous (gather model) := by
  have h (i j : Fin 3) : Continuous (fun p : Vec 3 => large (p i) (p j)) :=
    (trial_cont fine).comp (by fun_prop : Continuous (fun p : Vec 3 => (p i,p j)))
  unfold gather model synthesized Grid.segment
  fun_prop

lemma scaled_range {x y : ℝ} (h : tri x y) :
    1-x-y ≤ Grid.segment large x y ∧ Grid.segment large x y ≤ 7*(1-x-y) := by
  unfold Grid.segment
  constructor
  · exact le_mul_of_one_le_right h.base (large_range h).1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (large_range h).2 h.base

lemma model_range {x y z : ℝ} (h : solid x y z) : 1 ≤ model x y z ∧ model x y z ≤ 21 := by
  unfold model synthesized
  constructor <;> linarith [scaled_range h.xy,scaled_range h.yz,scaled_range h.xz,
    h.1,h.2.1,h.2.2.1,h.2.2.2]

lemma model_row {x y : ℝ} (h : tri x y) :
    (target-err)*Grid.segment large x y ≤ lastRow model x y ∧
    lastRow model x y ≤ (target+err)*Grid.segment large x y := by
  rw [model,synthesized_row large_reg h,Grid.segment]
  have hr := abs_le.mp (large_residual h)
  have hv := large_range h
  rw [show err = 1/250000000000 by rfl]
  constructor
  · rw [mul_left_comm];exact mul_le_mul_of_nonneg_left (by linarith) h.base
  rw [mul_left_comm (target+_)]
  exact mul_le_mul_of_nonneg_left (by linarith) h.base

theorem model_residual {x y z : ℝ} (h : solid x y z) :
    (target-err)*model x y z ≤ opThree model x y z ∧
    opThree model x y z ≤ (target+err)*model x y z := by
  have h₁ := model_row h.xy
  have h₂ := model_row h.xz
  have h₃ := model_row h.yz
  rw [show model x y z = Grid.segment large x y + Grid.segment large x z + Grid.segment large y z by rfl]
  simp only [mul_add,opThree]
  exact ⟨add_le_add (add_le_add h₁.1 h₂.1) h₃.1,add_le_add (add_le_add h₁.2 h₂.2) h₃.2⟩

end
end MaynardTaoAnalytic.Quartic

