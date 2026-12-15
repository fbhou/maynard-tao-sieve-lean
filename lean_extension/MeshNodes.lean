module

public import MeshRectangle

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The loss in interpolating p times the price, and the resulting
sufficient condition on finitely many nodes. -/
variable {h b c : Tab} {s p t w u : ℝ} {i j : ℕ}

def decrease (h : Tab) (i j : ℕ) :=
  max 0 (max (h i (j-1)-h i j) (h i j-h i (j+1)))

def bill (h : Tab) (i j : ℕ) := nodeP j*h i j+decrease h i j/320

lemma decrease_step (h : Tab) (i j : ℕ) (hu : u ∈ Icc 0 1) :
    ((j:ℝ)+u)/80*mix u (h i j) (h i (j+1)) ≤ mix u (bill h i j) (bill h i (j+1)) := by
  have h₀ : ∀ k,0 ≤ decrease h i k := fun _ => le_max_left _ _
  have h₁ : h i j-h i (j+1) ≤ decrease h i j :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₂ : h i j-h i (j+1) ≤ decrease h i (j+1) := by
    rw [decrease,Nat.add_sub_cancel]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h₃ := le_mix hu h₁ h₂
  have h₄ := le_mix hu (h₀ j) (h₀ (j+1))
  have h₅ : 4*u*(1-u)*(h i j-h i (j+1)) ≤ mix u (decrease h i j) (decrease h i (j+1)) := by
    have hu₁ : 0 ≤ 4*u*(1-u) :=
      mul_nonneg (mul_nonneg (by norm_num) hu.1) (weights hu).2
    exact (mul_le_mul_of_nonneg_left h₃ hu₁).trans
      (mul_le_of_le_one_left h₄ (by linarith only [sq_nonneg (2*u-1)]))
  unfold bill nodeP
  push_cast
  unfold mix at h₅ ⊢
  linarith only [h₅]

lemma bill_upper (h : Tab) (i j : ℕ) (hw : w ∈ Icc 0 1) (hu : u ∈ Icc 0 1) :
    (((j:ℝ)+u)/80)*inside h (((i:ℝ)+w)/100) (((j:ℝ)+u)/80) ≤ rectangle (bill h) i j w u := by
  rw [rectangle_value h _ _ hw hu,rectangle,mix_mul]
  exact mix_mono hw (decrease_step h i j hu) (decrease_step h (i+1) j hu)

def Nodes (h c : Tab) (a : ℕ → ℝ) :=
  ∀ i ≤ 400,∀ j ≤ 400,bill h i j ≤ a i+2*total c (nodeS i) (nodeP j)

def Tangents (a : ℕ → ℝ) :=
  ∀ i : ℕ,i < 400 → ∀ w ∈ Icc (0:ℝ) 1,0 < (i+w)/100 →
    mix w (a i) (a (i+1)) ≤ base (((i:ℝ)+w)/100)

lemma interior (g : Guard h b c) {a : ℕ → ℝ} (ht : Tangents a) (hn : Nodes h c a)
    (hs : 0 < s) (hs' : s < 4) (hp : 0 ≤ p) (hp' : p < 5) :
    p*test h s p ≤ base s+integralPrice h s p := by
  let i := idx (100*s)
  let j := idx (80*p)
  let w := frac (100*s)
  let u := frac (80*p)
  have hw : w ∈ Icc 0 1 := frac_mem _
  have hu : u ∈ Icc 0 1 := frac_mem _
  have hi : i < 400 := by
    unfold i idx
    rw [Nat.floor_lt (le_max_right _ _)]
    push_cast
    exact max_lt (by linarith only [hs']) (by norm_num)
  have hj : j < 400 := by
    unfold j idx
    rw [Nat.floor_lt (le_max_right _ _)]
    push_cast
    exact max_lt (by linarith only [hp']) (by norm_num)
  have he : s = ((i:ℝ)+w)/100 := by
    rw [show (i:ℝ)+w=100*s from frac_eq (by positivity)]
    ring
  have hf : p = ((j:ℝ)+u)/80 := by
    rw [show (j:ℝ)+u=80*p from frac_eq (by positivity)]
    ring
  have h₁ := bill_upper h i j hw hu
  rw [test_inside h s hp'.le]
  rw [←he,←hf] at h₁
  let f := fun i j => 2*total c (nodeS i) (nodeP j)
  have h₂ := rectangle_mono (f:=bill h) (g:=fun i j => a i+f i j) hi hj hw hu hn
  refine (h₁.trans h₂).trans ?_
  have h₃ := ht i hi w hw (by rwa [←he])
  rw [←he] at h₃
  have h₄ := integral_rect g hi hw hu ⟨hs.le,hs'.le⟩ ⟨hp,hp'.le⟩ he hf
  simp only [rectangle,←mix_add,mix_self]
  exact add_le_add h₃ h₄

theorem tables_upper (g : Guard h b c) {a : ℕ → ℝ} (ht : Tangents a) (hn : Nodes h c a) :
    sieveConstant ≤ target := by
  apply DirectUpper.direct_upper (regular g) (by unfold target;norm_num)
  intro s p hs hp
  have hh : p*test h s p ≤ base s+integralPrice h s p := by
    rcases lt_or_ge s 4 with hv|hv
    · rcases lt_or_ge p 5 with hz|hz
      · exact interior g ht hn hs hv hp hz
      · exact price_wide g hs hz
    exact price_far g hv hp
  unfold base integralPrice at hh
  unfold state
  linarith only [hh]

end
end XorOpenProblems.PriceTable
