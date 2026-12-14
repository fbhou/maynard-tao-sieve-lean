module

public import MaynardTaoAnalytic.LevelWindow

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The variational estimate for a nonnegative path of mutually
disjoint unit trials. Only one step on either side is used. -/
open Finset
variable {n W : ℕ} {f : ℕ → Vec (n+1) → ℝ}

structure Path (W : ℕ) (d b : ℝ) (f : ℕ → Vec (n+1) → ℝ) : Prop where
  regular : ∀ j ≤ W, Regular (f j)
  unit : ∀ j ≤ W, mass (f j) = 1
  separated : ∀ i ≤ W, ∀ j ≤ W, i ≠ j → ∀ x, f i x = 0 ∨ f j x = 0
  diag : ∀ j ≤ W, d ≤ form (f j) (f j)
  next : ∀ j < W, b ≤ form (f j) (f (j+1))

variable {d b : ℝ}

def pathTrial (f : ℕ → Vec (n+1) → ℝ) (W : ℕ) (x : Vec (n+1)) :=
  ∑ j ∈ range (W+1),bump W j * f j x

lemma Path.mass (h : Path W d b f) :
    Empirical.mass (pathTrial f W) = ∑ j ∈ range (W+1),bump W j^2 := by
  have he (x : Vec (n+1)) :
      pathTrial f W x ^ 2 = ∑ j ∈ range (W+1),bump W j^2*f j x^2 := by
    rw [pathTrial,sq,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum,sum_eq_single_of_mem i hi,← sq,mul_pow]
    intro j hj hji
    rcases h.separated i (Nat.le_of_lt_succ (mem_range.mp hi)) j
        (Nat.le_of_lt_succ (mem_range.mp hj)) hji.symm x with hi|hj
    · rw [hi,mul_zero,zero_mul]
    · rw [hj,mul_zero,mul_zero]
  have hi (i) (hi : i ∈ range (W+1)) :=
    ((h.regular i (Nat.le_of_lt_succ (mem_range.mp hi))).trial.sq).const_mul (bump W i^2)
  unfold Empirical.mass
  simp_rw [he]
  rw [integral_finsetSum _ hi]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_const_mul,show (∫ x,f i x^2) = 1 from h.unit i
    (Nat.le_of_lt_succ (mem_range.mp hi)),mul_one]

theorem Path.lower (h : Path W d b f) (hW : 2 ≤ W) :
    d + 2*b*(1-5/((W:ℝ)^2+1)) ≤ Mk_val (n+1) := by
  let F := fun j x => bump W j * f j x
  have hr (j) (hj : j ≤ W) : Regular (F j) :=
    (h.regular j hj).scale (bump_nonneg hj)
  have hi (i) (hi : i ∈ range (W+1)) := hr i (Nat.le_of_lt_succ (mem_range.mp hi))
  have hu : Regular (pathTrial f W) := Regular.finite_sum _ hi
  have hb : form (pathTrial f W) (pathTrial f W) ≤ Mk_val (n+1) * Empirical.mass (pathTrial f W) :=
    hu.power_le
  rw [h.mass] at hb
  have hs : form (pathTrial f W) (pathTrial f W) =
      ∑ i ∈ range (W+1),∑ j ∈ range (W+1), form (F i) (F j) := by
    rw [show form (pathTrial f W) (pathTrial f W) =
        ∑ i ∈ range (W+1),form (F i) (pathTrial f W) from form_sum_left hi hu]
    exact sum_congr rfl fun i hk => form_sum_right (hi i hk) hi
  rw [hs] at hb
  apply le_of_mul_le_mul_right _ (bump_mass_pos hW)
  refine le_trans (path_bound (q:=fun i j => form (F i) (F j)) ?_ ?_ ?_ ?_) hb
  · exact fun i hi j hj => form_nonneg (hr i hi) (hr j hj)
  · exact fun i hi j hj => (hr i hi).trial.form_symm (hr j hj).trial
  · intro i he
    unfold F
    rw [form_scale_left,form_scale_right]
    linarith [mul_le_mul_of_nonneg_right (h.diag i he) (sq_nonneg (bump W i))]
  · intro i he
    unfold F
    rw [form_scale_left,form_scale_right]
    linarith [mul_le_mul_of_nonneg_right (h.next i he)
      (mul_nonneg (bump_nonneg he.le) (bump_nonneg (show i+1 ≤ W from he)))]

end
end MaynardTaoAnalytic.Rates
