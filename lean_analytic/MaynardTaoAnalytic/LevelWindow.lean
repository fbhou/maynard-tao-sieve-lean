module

public import MaynardTaoAnalytic.NormalizedLayer

@[expose] public section

namespace MaynardTaoAnalytic.Rates
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A polynomial window on consecutive count levels. Its adjacent
overlap is exactly 1 - 5/(W²+1), avoiding trigonometric estimates. -/
open Finset
variable {W : ℕ}

def bump (W j : ℕ) := (j:ℝ)*((W:ℝ)-j)

lemma bump_nonneg {j : ℕ} (hj : j ≤ W) : 0 ≤ bump W j :=
  mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr hj))

lemma bump_square (W : ℕ) :
    ∑ j ∈ range (W+1), bump W j ^ 2 = ((W:ℝ)^5-W)/30 := by
  let P (v : ℕ) :=
    let n : ℝ := v
    (W:ℝ)^2 * n * (2*n-1) * (n-1)/6 -
      W * n^2 * (n-1)^2/2 + n*(n-1)*(2*n-1)*(3*n^2-3*n-1)/30
  have h (n : ℕ) : ∑ j ∈ range n, bump W j ^ 2 = P n := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [sum_range_succ,ih];unfold P bump
      push_cast;ring
  rw [h];unfold P
  push_cast;ring

lemma bump_product (W : ℕ) :
    ∑ j ∈ range (W+1), bump W j * bump W (j+1) =
      ((W:ℝ)^5 - 5*(W:ℝ)^3 + 4*(W:ℝ))/30 := by
  let P (v : ℕ) :=
    let n : ℝ := v
    n*(n-1)*(n+1)*(10*(W:ℝ)^2-15*n*W+6*n^2-4)/30
  have h (n : ℕ) : ∑ j ∈ range n, bump W j * bump W (j+1) = P n := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [sum_range_succ,ih];unfold P bump
      push_cast;ring
  rw [h];unfold P
  push_cast;ring

lemma bump_mass_pos (hW : 2 ≤ W) : 0 < ∑ j ∈ range (W+1), bump W j^2 := by
  refine sum_pos' (fun _ _ => sq_nonneg _) ⟨1,mem_range.mpr (by omega),?_⟩
  have h : (1:ℝ) < W := by exact_mod_cast (show 1 < W by omega)
  apply sq_pos_of_pos;simpa [bump] using sub_pos.mpr h

lemma bump_ratio (W : ℕ) :
    ∑ j ∈ range (W+1), bump W j * bump W (j+1) =
      (1-5/((W:ℝ)^2+1)) * ∑ j ∈ range (W+1),bump W j^2 := by
  rw [bump_square,bump_product]
  field_simp;ring

private lemma neighbor_sum (b : ℝ) (W : ℕ) :
    ∑ i ∈ range (W+1),∑ j ∈ range (W+1),
      (if j = i+1 then b*bump W i*bump W j else 0) =
    b * ∑ j ∈ range (W+1),bump W j*bump W (j+1) := by
  rw [Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_ite_eq']
  split
  · ring
  · rename_i he
    have hi' : i = W := by rw [mem_range] at hi he;omega
    simp [hi',bump]

lemma path_bound {d b : ℝ} {q : ℕ → ℕ → ℝ}
    (hp : ∀ i ≤ W,∀ j ≤ W, 0 ≤ q i j)
    (hs : ∀ i ≤ W,∀ j ≤ W, q i j = q j i)
    (hd : ∀ i ≤ W,d*bump W i^2 ≤ q i i)
    (hb : ∀ i < W,b*bump W i*bump W (i+1) ≤ q i (i+1)) :
    (d + 2*b*(1-5/((W:ℝ)^2+1)))*(∑ j ∈ range (W+1),bump W j^2) ≤
    ∑ i ∈ range (W+1),∑ j ∈ range (W+1),q i j := by
  let a (i j : ℕ) := if j = i+1 then b*bump W i*bump W j else 0
  let r := range (W+1)
  have h (i) (hi : i ∈ r) (j) (hj : j ∈ r) :
      (if j = i then d*bump W i^2 else 0)+a i j+a j i ≤ q i j := by
    have hi' := Nat.le_of_lt_succ (mem_range.mp hi)
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    unfold a
    split_ifs with h₁ h₂ h₃
    all_goals try omega
    all_goals simp only [add_zero,zero_add]
    all_goals first
      | subst j; exact hd i hi'
      | subst j; exact hb i (by omega)
      | subst i; rw [hs _ hi' _ hj'];exact hb j (by omega)
      | exact hp i hi' j hj'
  have hh := sum_le_sum (s:=r) (fun i hi => sum_le_sum (s:=r) (h i hi))
  simp only [sum_add_distrib] at hh
  have he : ∑ i ∈ r,∑ j ∈ r,(if j = i then d*bump W i^2 else 0) =
      d*∑ i ∈ r,bump W i^2 := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun i hi => by rw [sum_ite_eq',ite_eq_left hi]
  have ha : ∑ i ∈ r,∑ j ∈ r,a i j = b*(1-5/((W:ℝ)^2+1))*(∑ i ∈ r,bump W i^2) := by
    unfold r a
    rw [neighbor_sum,bump_ratio];ring
  have hs' : ∑ i ∈ r,∑ j ∈ r,a j i = ∑ i ∈ r,∑ j ∈ r,a i j := sum_comm
  rw [he,hs',ha] at hh
  change (d+_)*(∑ j ∈ r,bump W j^2) ≤ ∑ i ∈ r,∑ j ∈ r,q i j
  linarith

end
end MaynardTaoAnalytic.Rates
