module

public import MaynardTaoAnalytic.HarmonicSpan

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Total accumulated loss and comparison with the unshifted gain.
The bound on the final dimension also applies to every intermediate
dimension in the frame. -/
variable {n k m N l h : ℕ} {L r E : ℝ} {v : Fin h → ℝ}

def debt (n k m : ℕ) (L : ℝ) (v : Fin h → ℝ) :=
  integral n k (fun N => sample n m (defect N L v))
def profit (n k m : ℕ) (L : ℝ) (v : Fin h → ℝ) :=
  integral n k (fun N => sample n m (gain N L v))

namespace Frame
variable (F : Frame n k m L r)
include F

lemma nonnegative (hi : n ≤ N) (hv : ∀ i,0<v i) :
    0 ≤ sample n m (gain N L v) := by
  have hn := F.start
  refine le_mean F.width fun j _ => ?_
  exact gain_nonneg hv (scale_pos (by omega) F.pos (node_pos n (j+1)))

lemma debt_nn (hv : ∀ i,0<v i) (l : ℕ) : 0 ≤ debt n l m L v := by
  have hn := F.start
  rw [show (0:ℝ) = integral n l (fun _ => 0) by rw [integral_const,mul_zero]]
  apply integral_mono
  intro N hi _
  refine le_mean F.width fun j _ => ?_
  exact defect_nn (by omega : 2 ≤ N) hv
    (scale_pos (by omega) F.pos (node_pos n (j+1)))

lemma run (hv : ∀ i,0<v i) (hl : l ≤ k) :
    potential n m (n+l) L v + debt n l m L v/2 ≤
      extra n v + 2/(n:ℝ) + span n l*penalty m r := by
  induction l with
  | zero =>
    simp only [span_zero,zero_mul,add_zero,debt,integral_zero,zero_div]
    exact F.initial_upper hv
  | succ l ih =>
    have hx := F.transfer (by omega : n ≤ n+l) (by omega) hv
    rw [span_succ,← Nat.add_assoc,debt,integral_succ]
    have hi := ih (by omega)
    unfold debt at hi
    linarith only [hi,hx]

lemma budget (hv : ∀ i,0<v i) (hl : l ≤ k)
    (he : 2/(n:ℝ) + span n k*penalty m r ≤ E) :
    sample n m (gain (n+l) L v)+debt n l m L v/2 ≤ extra n v + E := by
  have hr := F.regular
  have hp := mul_le_mul_of_nonneg_right (span_mono n hl) (by unfold penalty;positivity :
    0 ≤ penalty m r)
  linarith only [F.run hv hl,F.le_potential (Nat.le_add_right n l) hv,hp,he]

theorem payoff (hv : ∀ i,0<v i) (he : 2/(n:ℝ) + span n k*penalty m r ≤ E) :
    profit n k m L v ≤ span n k*(extra n v + E) ∧
    debt n k m L v ≤ 2*(extra n v + E) := by
  constructor
  · apply integral_le
    intro N hi hi'
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hi.le
    linarith only [F.budget hv (show l ≤ k by omega) he,F.debt_nn hv l]
  linarith only [F.budget hv le_rfl he,F.nonnegative (Nat.le_add_right n k) hv]

end Frame

end
end MaynardTaoAnalytic.Relative.Adapt

