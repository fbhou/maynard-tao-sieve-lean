module

public import MaynardTaoAnalytic.FineGrid
public import MaynardTaoAnalytic.QuantileEnds

@[expose] public section

namespace MaynardTaoAnalytic.Gap
open Real Filter MeasureTheory Fock Empirical
open scoped Classical RealInnerProductSpace
noncomputable section

/-! A small score certifies closeness of the empirical distribution
and two endpoint estimates. We keep explicit dimension factors. -/
open Finset Moments
variable {n : ℕ} {α a N b : ℝ} {S : Finset ℝ}

def gridScore (b α : ℝ) (S : Finset ℝ) (x : Vec n) :=
  ∑ q ∈ S,(exceptional b α (event (Set.Iic q)) x + exceptional b α (event (Set.Ioi q)) x)

def endScore (b N a : ℝ) (x : Vec n) :=
  N/(128*a)*(avg b (guardFn N a) x + avg b (reflected (guardFn N a)) x)

def score (b N α : ℝ) (S : Finset ℝ) (x : Vec n) :=
  gridScore b α S x + endScore b N (10*α) x

structure Typical (u : Vec n) (a : ℝ) : Prop where
  inside : ∀ i,0 < u i ∧ u i < 1
  cdf : near u a
  left : ∑ i,endCost a (u i) ≤ 128*n*a
  right : ∑ i,endCost a (1-u i) ≤ 128*n*a

lemma avg_nonneg {g : ℝ → ℝ} (hg : Band g) (x : Vec n) (b : ℝ) : 0 ≤ avg b g x :=
  div_nonneg (sum_nonneg fun _ _ => (hg.range _).1) (Nat.cast_nonneg _)

lemma end_nonneg (hn : 0 < N) (ha : 0 < a) (b : ℝ) (x : Vec n) :
    0 ≤ endScore b N a x :=
  mul_nonneg (by positivity) (add_nonneg (avg_nonneg (guard_band hn a) x _)
    (avg_nonneg (guard_band hn a).reflect x _))

lemma grid_nonneg (b α : ℝ) (S : Finset ℝ) (x : Vec n) : 0 ≤ gridScore b α S x :=
  sum_nonneg fun _ _ => add_nonneg (exceptional_nonneg _ _ _ _) (exceptional_nonneg _ _ _ _)

lemma score_pos (hn : 0 < N) (ha : 0 < α) (b : ℝ) (S : Finset ℝ) (x : Vec n) :
    0 ≤ score b N α S x := add_nonneg (grid_nonneg _ _ _ _) (end_nonneg hn (by positivity) _ _)

lemma end_sum (hn : 0 < N) (ha : 128*a < 1) (u : Vec n)
    (h : ∑ i,guardFn N a (u i) ≤ 128*a) :
    (∀ i,0 < u i) ∧ ∑ i,endCost a (u i) ≤ 128*N*a := by
  have h₁ (i) := guard_recover hn (t:=u i) (a:=a) ((single_le_sum
    (fun j _ => ((guard_band hn a).range (u j)).1) (mem_univ i)).trans_lt (h.trans_lt ha))
  refine ⟨fun i => (h₁ i).1,?_⟩
  simp_rw [(fun i => (h₁ i).2),← mul_sum]
  linarith [mul_le_mul_of_nonneg_left h hn.le]

lemma Grid.typical (hs : Grid α S) {x : Vec (n+1)} (hn : N = (↑(n+1:ℕ):ℝ))
    (ha : 0 < α) (ha' : 128*(10*α) < 1) (h : score b N α S x < 1) :
    Typical (quant b x) (10*α) := by
  have hn0 : 0 < N := by rw [hn];positivity
  have he := end_nonneg hn0 (by positivity : 0 < 10*α) b x
  have hg := grid_nonneg b α S x
  unfold score at h
  have hu : endScore b N (10*α) x < 1 := by linarith
  have hv : gridScore b α S x < 1 := by linarith
  have hh : near (quant b x) (10*α) := by
    apply hs.near_of_checks x b ha
    intro q hq
    have hp (t : ℝ) := add_nonneg (exceptional_nonneg b α (event (Set.Iic t)) x)
      (exceptional_nonneg b α (event (Set.Ioi t)) x)
    have hz := (single_le_sum (fun t _ => hp t) hq).trans_lt hv
    exact ⟨(le_add_of_nonneg_right (exceptional_nonneg _ _ _ _)).trans_lt hz,
      (le_add_of_nonneg_left (exceptional_nonneg _ _ _ _)).trans_lt hz⟩
  have hsum : (∑ i,guardFn N (10*α) (quant b x i)) +
      (∑ i,guardFn N (10*α) (1-quant b x i)) ≤ 128*(10*α) := by
    unfold endScore avg at hu
    rw [← hn,← add_div] at hu
    simp only [sample,reflected,quant] at hu ⊢
    field_simp at hu
    linarith
  have h₁ := end_sum hn0 ha' (quant b x) ((le_add_of_nonneg_right
    (sum_nonneg fun _ _ => ((guard_band hn0 (10*α)).range _).1)).trans hsum)
  have h₂ := end_sum hn0 ha' (fun i => 1-quant b x i) ((le_add_of_nonneg_left
    (sum_nonneg fun _ _ => ((guard_band hn0 (10*α)).range _).1)).trans hsum)
  refine ⟨fun i => ⟨h₁.1 i,sub_pos.mp (h₂.1 i)⟩,hh,?_,?_⟩
  · rw [← hn];exact h₁.2
  rw [← hn];exact h₂.2

end
end MaynardTaoAnalytic.Gap

