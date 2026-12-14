module

public import MaynardTaoAnalytic.ThreeRowRank

@[expose] public section

namespace MaynardTaoAnalytic.Quartic
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Link the iterated integrals to the original operator's
coordinate measure. The symmetric tests are extended by zero. -/
open Set Relative Low

def dropLast {n : ℕ} (F : Vec (n+1) → ℝ) (y : Vec n) :=
  ∫ t in I,F ((Fin.last n).insertNth t y)

lemma last_bounded {n : ℕ} {F : Vec (n+1) → ℝ} (h : BFn F) :
    BFn (dropLast F) := by
  have he : Measurable (fun p : Vec n × ℝ =>
      (Fin.last n).insertNth (α:=fun _ => ℝ) p.2 p.1) :=
    ((volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm.measurable).comp measurable_swap
  exact (h.comp he).integrate uni

lemma cube_drop {n : ℕ} {F : Vec (n+1) → ℝ} (h : BFn F) :
    Low.cube F = Low.cube (dropLast F) := cube_slice h (Fin.last n)

lemma empty_cube (f : Vec 0 → ℝ) : Low.cube f = f 0 := by
  have he : f=(fun _ => f 0) := by funext;exact congrArg f (Subsingleton.elim _ _)
  conv_lhs => rw [he,Low.cube,setIntegral_const,Measure.real,volume_unitCube,
    ENNReal.toReal_one,one_smul]

lemma three_cube {F : Vec 3 → ℝ} (h : BFn F) :
    Low.cube F=cubed (triple F) := by
  have h₁ : BFn (dropLast F) := last_bounded h
  have h₂ : BFn (dropLast (dropLast F)) := last_bounded h₁
  rw [cube_drop h,cube_drop h₁,cube_drop h₂,empty_cube]
  unfold cubed dropLast I
  refine setIntegral_congr_fun measurableSet_Icc fun x _ =>
    setIntegral_congr_fun measurableSet_Icc fun y _ =>
      setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
  change F ((Fin.last 2).insertNth z ((Fin.last 1).insertNth y
    ((Fin.last 0).insertNth x (0 : Vec 0))))= F (point x y z)
  congr 1;ext i;fin_cases i <;> rfl

lemma simplex_three {F : Vec 3 → ℝ} (h : BFn F)
    (hs : ∀ p,F p ≠ 0 → p ∈ simplex 3) :
    Low.cube F=cone 1 (triple F) := by
  rw [three_cube h,embed_cone _ le_rfl]
  apply cubed_congr
  intro x _ y _ z _
  split
  · rfl
  next he =>
    by_contra hn
    exact he ((point_mem _ _ _).mp (hs _ hn)).2.2.2

lemma simplex_mass {F : Vec 3 → ℝ} (h : Fit 1 F) :
    mass F=square3 (triple F) := by
  rw [cube_mass h,Low.square,simplex_three h.toBFn.sq]
  · rfl
  exact fun p hp => h.supp p (fun he => hp (by simp [he]))

end
end MaynardTaoAnalytic.Quartic

