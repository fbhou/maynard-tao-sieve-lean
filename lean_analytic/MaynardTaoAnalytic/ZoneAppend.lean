module

public import MaynardTaoAnalytic.AppendZone

@[expose] public section

namespace MaynardTaoAnalytic.Relative.Adapt
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Integrate the one-term bound over the rectangle, allowing
large deletion surplus on a small part of the weighted mesh. -/
variable {n k m N j h : ℕ} {v : Fin h → ℝ} {ε δ L H U V q r a t : ℝ}

lemma integral_add_const (n k : ℕ) (f : ℕ → ℝ) (b c : ℝ) :
    integral n k (fun N => b*f N+c)=b*integral n k f+span n k*c := by
  rw [integral_add,integral_const,integral_mul]

namespace Zone
variable (Z : Zone n k m L H U ε δ V q r)
include Z

lemma debt_cap (hv : Bounded L H U v) :
    4*L*debt n k m L v ≤ δ*ε*span n k := by
  have hh := (Z.frame.payoff hv.pos Z.drift).2
  have hu := Z.start_upper hv
  have hl := Z.frame.pos
  refine le_trans ?_ Z.rare
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma column (hv : Bounded L H U v) (ht : 0 < t) (hi : n < N) (hi' : N ≤ n+k) :
    δ*sample n m (gain N L v)+δ*((1-4*ε)*price (L+V) t) ≤
      δ*sample n m (gain N L (Fin.snoc v t))+(4*L*price (L+V) t)*sample n m (defect N L v) := by
  have h := mean_mono (fun j hj => Z.point hv hi hi' (j:=j) hj ht)
  simp only [mean_add,mean_mul,mean_const Z.frame.width] at h
  exact h

theorem addition (hv : Bounded L H U v) (ht : 0 < t) :
    profit n k m L v + span n k*((1-5*ε)*price (L+V) t) ≤
      profit n k m L (Fin.snoc v t) := by
  have hh := integral_mono (fun N hi hi' => Z.column hv ht (N:=N) hi hi')
  rw [integral_add_const,integral_add,integral_mul,integral_mul] at hh
  have he := mul_le_mul_of_nonneg_right (Z.debt_cap hv)
    (by unfold price;positivity : 0 ≤ price (L+V) t)
  apply le_of_mul_le_mul_left _ Z.delta
  unfold profit
  unfold debt at he
  linarith only [hh,he]

end Zone

end
end MaynardTaoAnalytic.Relative.Adapt

