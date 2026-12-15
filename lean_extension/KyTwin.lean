module

public import KyDiagonalForm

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

/-! Two designated positions. Swapping the twin insertions exchanges
the outer variables, leaving the other positions where they are. -/
variable {j n : ℕ} {B : ℝ}

def putEnd (x : ℝ) (Z : Vec j) : Vec (j+1) := (Fin.last _).insertNth x Z
def twin (x y : ℝ) (Z : Vec j) : Vec (j+2) := putEnd x (putEnd y Z)

lemma put_smul (r x : ℝ) (Z : Vec j) :
    r • putEnd x Z = putEnd (r*x) (r • Z) := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp [putEnd]

lemma put_zero (x : ℝ) (Z : Vec j) : putEnd x Z (Fin.last _) = x := by simp [putEnd]
lemma put_old (x : ℝ) (Z : Vec j) (i : Fin j) : putEnd x Z i.castSucc = Z i := by simp [putEnd]

lemma swap_two (x y : ℝ) (Z : Vec (n+2)) :
    twin x y Z ∘ Equiv.swap (last n) (penult n) = twin y x Z := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change twin x y Z (Equiv.swap (last n) (penult n) (last n)) = _
    rw [Equiv.swap_apply_left]
    simp [twin,penult,putEnd]
  intro i
  refine Fin.lastCases ?_ ?_ i
  · change twin x y Z (Equiv.swap (last n) (penult n) (penult n)) = _
    rw [Equiv.swap_apply_right]
    simp [twin,last,putEnd]
  intro k
  have h₁ : k.castSucc.castSucc ≠ last n := Fin.castSucc_ne_last _
  have h₂ : k.castSucc.castSucc ≠ penult n :=
    (Fin.castSucc_injective _).ne (Fin.castSucc_ne_last _)
  simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h₁ h₂,twin,put_old]

lemma seed_two (B : ℝ) (u : Wave n) (x y : ℝ) (Z : Vec (n+2)) :
    seed B u (twin x y Z) =
      win B n x * u.raw (putEnd ((1-x)⁻¹*y) ((1-x)⁻¹ • Z)) := by
  change seed B u ((Fin.last _).insertNth x (putEnd y Z)) = _
  rw [seed_at,put_smul]

lemma swapped_two (B : ℝ) (v : Wave n) (x y : ℝ) (Z : Vec (n+2)) :
    place B v (penult n) (twin x y Z) =
      win B n y * v.raw (putEnd ((1-y)⁻¹*x) ((1-y)⁻¹ • Z)) := by
  rw [place,←show last n = Fin.last (n+3) from rfl,swap_two,seed_two]

lemma line_two (B : ℝ) (v : Wave n) (x y : ℝ) (Z : Vec (n+2)) :
    line (last n) (place B v (penult n)) (twin x y Z) =
      ∫ t,win B n y * v.raw (putEnd ((1-y)⁻¹*t) ((1-y)⁻¹ • Z)) := by
  unfold line
  apply integral_congr_ae
  filter_upwards with t
  have he : Function.update (twin x y Z) (last n) t = twin t y Z := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [twin,putEnd,last]
    intro i;rw [last,Function.update_of_ne (Fin.castSucc_ne_last i),twin,twin,put_old,put_old]
  rw [he,swapped_two]

lemma swap_marginal (B : ℝ) (v : Wave n) (x y : ℝ) (Z : Vec (n+2)) (hy : 0 < 1-y) :
    line (last n) (place B v (penult n)) (twin x y Z) =
    win B n y * ((1-y)*marginal v.raw ((1-y)⁻¹ • Z)) := by
  rw [line_two,integral_const_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg (μ:=(volume : Measure ℝ))
    (fun t => v.raw (putEnd t ((1-y)⁻¹ • Z))) hy.le
  simp only [Module.finrank_self,pow_one,smul_eq_mul] at h
  exact congrArg (win B n y * ·) h

end
end XorOpenProblems.Ky
