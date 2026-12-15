module

public import MeshSlope

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! Conditions on the three grids. The third grid is only used to
price the integrals at the nodes, never to define the actual test. -/

abbrev Tab := ℕ → ℕ → ℝ

def tip (i : ℕ) : ℝ := if i=0 then 1/20 else if i<300 then -(108/1000) else 0
def target : ℝ := -(25501/100000)

structure Guard (h b c : Tab) : Prop where
  range : ∀ i j,h i j ∈ Icc (-(3/10)) 10
  mid : ∀ i j,b i j ∈ Icc (-(3/10)) 10
  low : ∀ i j,c i j ∈ Icc (-(3/10)) 10
  floor : ∀ i j : ℕ,-(56/100) ≤ (min (400:ℝ) (j+1)/80)*h i j
  nonneg : ∀ i j,i=0 ∨ 300 ≤ i → 0 ≤ h i j
  first : ∀ i,400 ≤ i → ∀ j,h i j = 0
  last : ∀ i j,400 ≤ j → h i j = tip i
  cap : ∀ i j,400 ≤ j → c i j = c i 400
  hor : ∀ i,Below (b i) (h i)
  ver : ∀ j,Below (fun i => c i j) (fun i => b i j) 400
  init : c 0 = b 0
  head : ∀ j,0 ≤ b 0 j
  decrease : Antitone (b 0)
  follow : ∀ j,b 1 j ≤ b 0 j

def inside (h : Tab) (s p : ℝ) :=
  line (fun i => line (h i) (80*p)) (100*s)
def outside (i : ℕ) (p : ℝ) := if i=0 then min (1/20) (1/p)
  else if i<300 then -(54/100)/p else 0
def extend (h : Tab) (i : ℕ) (p : ℝ) :=
  if p ≤ 5 then line (h i) (80*p) else outside i p
def test (h : Tab) (s p : ℝ) := line (fun i => extend h i p) (100*s)

variable {h b c : Tab} {s p : ℝ} {i : ℕ}

lemma line_const {f : ℕ → ℝ} {v x : ℝ} (hf : ∀ i,f i=v) : line f x = v := by
  simp [line,hf]

lemma line_cap {f : ℕ → ℝ} {v x : ℝ} {i : ℕ}
    (hf : ∀ j,i ≤ j → f j=v) (hx : i ≤ x) : line f x = v := by
  have hi : i ≤ idx x := Nat.le_floor (hx.trans (le_max_left _ _))
  rw [line,hf _ hi,hf _ (hi.trans (Nat.le_succ _)),mix_self]

lemma line_lower_tail {f : ℕ → ℝ} {v x : ℝ} {i : ℕ}
    (hf : ∀ j,i ≤ j → v ≤ f j) (hx : i ≤ x) : v ≤ line f x := by
  have hi : i ≤ idx x := Nat.le_floor (hx.trans (le_max_left _ _))
  exact le_mix (frac_mem _) (hf _ hi) (hf _ (hi.trans (Nat.le_succ _)))

lemma line_commute (h : Tab) (x y : ℝ) :
    line (fun i => line (h i) y) x = line (fun j => line (fun i => h i j) x) y := by
  simp only [line]
  exact mix_swap _ _ _ _ _ _

lemma GridRange {f : Tab} (hf : ∀ i j,f i j ∈ Icc (-(3/10)) 10) (s p : ℝ) :
    inside f s p ∈ Icc (-(3/10)) 10 :=
  line_range (fun i => line_range (hf i) _) _

lemma outside_match (i : ℕ) : outside i 5 = tip i := by
  unfold outside tip
  split_ifs <;> norm_num

lemma outside_range (i : ℕ) (hp : 5 ≤ p) :
    -(54/100)/p ≤ outside i p ∧ outside i p ≤ 1/p := by
  have hp' : 0 < p := by linarith
  have hd : -(54/100)/p ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hp'.le
  have hv : 0 ≤ 1/p := by positivity
  unfold outside
  split_ifs
  · exact ⟨le_min (by linarith) (hd.trans hv),min_le_right _ _⟩
  · exact ⟨le_rfl,hd.trans hv⟩
  exact ⟨hd,hv⟩

lemma outer_ext (g : Guard h b c) (i : ℕ) (hp : 5 ≤ p) :
    extend h i p = outside i p := by
  rcases hp.eq_or_lt with h₀|h₀
  · subst p
    rw [extend,ite_eq_left le_rfl,outside_match]
    exact line_cap (g.last i) (by norm_num)
  rw [extend,ite_eq_right (not_le.mpr h₀)]

lemma inner_ext (h : Tab) (i : ℕ) (hp : p ≤ 5) :
    extend h i p = line (h i) (80*p) := ite_eq_left hp

lemma extend_range (g : Guard h b c) (i : ℕ) (p : ℝ) :
    extend h i p ∈ Icc (-(3/10)) 10 := by
  rcases le_total p 5 with h₀|h₀
  · rw [inner_ext h i h₀]
    exact line_range (g.range i) _
  rw [outer_ext g i h₀]
  have hv := outside_range i h₀
  have hp' : 0 < p := by linarith
  exact ⟨le_trans ((le_div_iff₀ hp').mpr (by linarith)) hv.1,
    hv.2.trans ((div_le_iff₀ hp').mpr (by linarith))⟩

lemma extend_nonneg (g : Guard h b c) (hi : i=0 ∨ 300 ≤ i) (p : ℝ) :
    0 ≤ extend h i p := by
  rcases le_total p 5 with h₀|h₀
  · rw [inner_ext h i h₀]
    exact le_mix (frac_mem _) (g.nonneg _ _ hi) (g.nonneg _ _ hi)
  rw [outer_ext g i h₀,outside]
  have hp' : 0 < p := by linarith
  split_ifs <;> first | positivity | omega

lemma test_range (g : Guard h b c) (s p : ℝ) : test h s p ∈ Icc (-(3/10)) 10 :=
  line_range (fun i => extend_range g i p) _

end
end XorOpenProblems.PriceTable
