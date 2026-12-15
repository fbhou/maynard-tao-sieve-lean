module

public import MeshConcave
public import MeshFar

@[expose] public section

namespace XorOpenProblems.PriceTable
open MaynardTaoAnalytic hiding dot
open XorOpenProblems.DirectUpper (F mark state term)
open Real MeasureTheory Set Filter Topology
open scoped Classical RealInnerProductSpace
noncomputable section

/-! The translations needed at a point in the integration interval.
We interpolate first in p, then in s. -/

variable {h b c : Tab} {f g : ℕ → ℝ} {w x y s p t : ℝ} {i j : ℕ}

def profile (h : Tab) (s p t : ℝ) := inside h (s-t^2) (p+t^3)
def costAt (h : Tab) (s p t : ℝ) := F t (profile h s p t)
def nodeS (i : ℕ) := (i:ℝ)/100
def nodeP (j : ℕ) := (j:ℝ)/80
def box (v : Tab) := ∀ i j,v i j ∈ Icc (-(3/10)) 10

lemma baseS (i : ℕ) : 0 ≤ nodeS i := by unfold nodeS;positivity
lemma baseP (j : ℕ) : 0 ≤ nodeP j := by unfold nodeP;positivity
lemma endS (hi : i ≤ 400) : nodeS i ≤ 4 := by
  have hv : (i:ℝ) ≤ 400 := by exact_mod_cast hi
  unfold nodeS;linarith

lemma sortS (hi : i ≤ 400) : √(nodeS i) ≤ 2 := by
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith only [endS hi]⟩

lemma horizontal (g : Guard h b c) (s : ℝ) :
    Below (fun j => line (fun i => b i j) s) (fun j => line (fun i => h i j) s) := by
  refine ⟨fun j => line_mono (fun i => (g.hor i).le j) s,?_⟩
  intro j _
  have h₁ := (g.hor (idx s)).middle j (Or.inl rfl)
  have h₂ := (g.hor (idx s+1)).middle j (Or.inl rfl)
  simp only [line,mix]
  linarith only [mul_le_mul_of_nonneg_left h₁ (weights (frac_mem s)).2,
    mul_le_mul_of_nonneg_left h₂ (frac_mem s).1]

lemma vertical (g : Guard h b c) (p : ℝ) :
    Below (fun i => line (c i) p) (fun i => line (b i) p) 400 := by
  refine ⟨fun i => line_mono (fun j => (g.ver j).le i) p,?_⟩
  intro i hi
  have h₁ := (g.ver (idx p)).middle i hi
  have h₂ := (g.ver (idx p+1)).middle i hi
  simp only [line,mix]
  linarith only [mul_le_mul_of_nonneg_left h₁ (weights (frac_mem p)).2,
    mul_le_mul_of_nonneg_left h₂ (frac_mem p).1]

lemma price_p (g : Guard h b c) (s : ℝ) (j : ℕ) (hw : w ∈ Icc 0 1) (ht : t ∈ Icc 0 2) :
    mix w (costAt b s (nodeP j) t) (costAt b s (nodeP (j+1)) t) ≤
      costAt h s (((j:ℝ)+w)/80) t := by
  let z := (j:ℝ)+80*t^3
  have hz : 0 ≤ z := by have := ht.1;unfold z;positivity
  have hl : mix w (profile b s (nodeP j) t) (profile b s (nodeP (j+1)) t) ≤
      profile h s (((j:ℝ)+w)/80) t := by
    have hx (u : Tab) (p : ℝ) : profile u s p t =
        line (fun k => line (fun i => u i k) (100*(s-t^2))) (80*(p+t^3)) :=
      line_commute u _ _
    rw [hx,hx,hx,nodeP,nodeP,show 80*((j:ℝ)/80+t^3)=z by unfold z;ring,
      show 80*((↑(j+1:ℕ):ℝ)/80+t^3)=z+1 by unfold z;push_cast;ring,
      show 80*(((j:ℝ)+w)/80+t^3)=z+w by unfold z;ring]
    exact (horizontal g _).shift hz hw
  have h₁ : profile b s (nodeP j) t ∈ Icc (-(3/10)) 10 := GridRange g.mid _ _
  have h₂ : profile b s (nodeP (j+1)) t ∈ Icc (-(3/10)) 10 := GridRange g.mid _ _
  exact (F_concave ht hw h₁ h₂).trans
    (F_mono ht (mix_range hw h₁ h₂) (GridRange g.range _ _) hl)

lemma price_s (g : Guard h b c) (p : ℝ) (hi : i < 400) (hw : w ∈ Icc 0 1)
    (ht : t ∈ Icc 0 2) :
    mix w (costAt c (nodeS i) p t) (costAt c (nodeS (i+1)) p t) ≤
      costAt b (((i:ℝ)+w)/100) p t := by
  let z := (i:ℝ)-100*t^2
  have hz : z+1 ≤ (↑(400:ℕ):ℝ) := by
    have hh : (↑(i+1:ℕ):ℝ) ≤ 400 := by exact_mod_cast (show i+1≤400 from hi)
    unfold z;push_cast at hh ⊢;linarith only [hh,sq_nonneg t]
  have hl : mix w (profile c (nodeS i) p t) (profile c (nodeS (i+1)) p t) ≤
      profile b (((i:ℝ)+w)/100) p t := by
    unfold profile inside nodeS
    rw [show 100*((i:ℝ)/100-t^2)=z by unfold z;ring,
      show 100*((↑(i+1:ℕ):ℝ)/100-t^2)=z+1 by unfold z;push_cast;ring,
      show 100*(((i:ℝ)+w)/100-t^2)=z+w by unfold z;ring]
    exact (vertical g _).back (line_mono g.follow _) z (Or.inr hz) hw
  have h₁ : profile c (nodeS i) p t ∈ Icc (-(3/10)) 10 := GridRange g.low _ _
  have h₂ : profile c (nodeS (i+1)) p t ∈ Icc (-(3/10)) 10 := GridRange g.low _ _
  exact (F_concave ht hw h₁ h₂).trans
    (F_mono ht (mix_range hw h₁ h₂) (GridRange g.mid _ _) hl)

end
end XorOpenProblems.PriceTable
